#!/usr/bin/env python3
"""Arithmetic and data movement for two fitted blocks per request.

Standard library only. Run from the repository root, e.g.
python3 experiments/paid_grammar.py --out results/paid_grammar.csv
The output uses analytical sums and seeded execution, without fitted constants.
"""
import argparse
from collections import Counter
import csv
from functools import lru_cache
from itertools import product
from math import comb, expm1, fsum, isclose, log1p, sqrt
from pathlib import Path
from random import Random
from statistics import mean, stdev

from mpi_grammar import LETTERS, S, hit, word

# Two equal letters are allowed in a tuple. Left/right blocks are disjoint.
# Probability of a word with exponents (a,b) is S * 4^-a * 9^-b.
# The coefficients of (1-x-y-xy)^(-k) count k ordered, possibly empty words.
@lru_cache(None)
def groups(k, stops, limit=85):
    old = {(0,0): 1}
    for _ in range(k):
        new = {}
        for i in range(limit+1):
            for j in range(limit+1):
                new[i,j] = (old.get((i,j),0) + new.get((i-1,j),0) +
                            new.get((i,j-1),0) + new.get((i-1,j-1),0))
        old = new
    rows = [(S**stops * 4.**(-i) * 9.**(-j), n) for (i,j),n in old.items()]
    if limit>=85:
        assert isclose(fsum(p*n for p,n in rows), S**(stops-k), rel_tol=2e-13)
    return rows


def width(w, order):
    return comb(len(w)+order, order)


@lru_cache(None)
def terms(m, lam, k, stops):
    rows=groups(k,stops)
    cnt=fsum(n for p,n in rows if hit(p,m)>lam)
    post=fsum(n*hit(p,m) for p,n in rows if hit(p,m)<=lam)
    return cnt, post


def threshold(m, lam):
    return -expm1(log1p(-lam)/m) if lam<1 else 1.


def plan(m,lam):
    cut=threshold(m,lam)
    def walk(w,p):
        if p<=cut:
            return
        yield w,p
        for a,t in zip('abc',LETTERS):
            yield from walk(w+a,p*t)
    items=list(walk('',S))
    # For each prepared left word, visit only eligible right prefixes.
    keys=[(u,v) for u,p in items for v,_ in walk('',S*p)]
    return [(side,w) for side in (0,1) for w,_ in items], keys


def theory(m,lam,b):
    # h(w) = binom(length+b,b). Splitting a word into b+1 parts
    # weights its occurrence by exactly this number, keeping ONE stop.
    ph,qh=terms(m,lam,b+1,1)
    pv,qv=terms(m,lam,1,1)
    pd,qd=terms(m,lam,2,2)
    H=2*(lam*ph+qh)
    D=lam*pd+qd
    V=2*(lam*pv+qv)
    V1=2*terms(m,1.,1,1)[1]
    # A one-sample block is a copy. For b>0 this occurs at the empty word only.
    a=hit(S,m)
    sp,sq=(pv,qv) if b==0 else (int(a>lam), a if a<=lam else 0.)
    G=H-2*(lam*sp+sq)
    nonterminal=0. if b==0 else H-2*V+2*min(lam,a)
    return dict(early=2*(ph-sp)+pd, online=2*(qh-sq)+qd, weighted=G+D,
                gate_lb=D+nonterminal, raw=H, pairs=D, vertices=V,
                ram_lb=m+max(0.,H-V1)+D+nonterminal,
                ram_ub=m+H+G+4*D+V)


class Machine:
    """An executed scalar least-squares fit with charged operations."""
    def __init__(self, source):
        self.source=source
        self.params={}
        self.scores={}
        self.bill=Counter()

    def fit(self,key):
        ys=self.source(key)
        z=ys[0]
        self.bill['raw']+=1
        for y in ys[1:]:
            z+=y
            self.bill['add']+=1
            self.bill['raw']+=1
        if len(ys)>1:
            z/=len(ys)
            self.bill['div']+=1
        self.params[key]=z
        self.bill['store']+=1
        return z

    def compose(self,x):
        args=[]
        for side,w in enumerate(x):
            k=side,w
            self.bill['lookup']+=1
            z=self.params.get(k)
            if z is None:
                z=self.fit(k)
            args.append(z)
        ans=args[0]+args[1]
        self.bill['add']+=1
        self.scores[x]=ans
        self.bill['store']+=1
        return ans

    def serve(self,x):
        self.bill['lookup']+=1
        z=self.scores.get(x)
        return self.compose(x) if z is None else z


def check_ledger(ledger, n, vertices, pairs, b):
    raw=sum(width(key[1],b) for key in vertices)
    assert ledger==Counter(raw=raw, add=raw-len(vertices)+len(pairs),
                           div=sum(width(k[1],b)>1 for k in vertices),
                           store=len(vertices)+len(pairs),
                           lookup=n+2*len(pairs)),ledger


def trial(stream,prep,b,seed):
    @lru_cache(None)
    def source(k):
        # Independent synthetic training labels. The learner sees these only in fit.
        rng=Random(f'{seed}/{k[0]}/{k[1]}')
        return tuple(float(rng.randrange(-2048,2049)) for _ in range(width(k[1],b)))
    a=Machine(source)
    vertices,edges=prep
    for k in vertices:
        a.fit(k)
    for x in edges:
        a.compose(x)
    check_ledger(a.bill,0,set(vertices),set(edges),b)
    early=a.bill
    a.bill=Counter()
    for x in stream:
        z=a.serve(x)
        assert z==a.scores[x]
    post=a.bill
    pairs=set(stream)
    active={k for x in pairs for k in enumerate(x)}
    check_ledger(post,len(stream),active-set(vertices),pairs-set(edges),b)
    assert set(a.params)==set(vertices)|active and set(a.scores)==set(edges)|pairs
    # The total number of served hits is checked above. Independently check
    # each distinct materialized score, including prepared scores never served.
    for x,val in a.scores.items():
        direct=sum(fsum(source(k))/len(source(k)) for k in enumerate(x))
        assert val==direct
    return early,post


def sample(m,seed):
    rng=Random(seed)
    return [(word(rng),word(rng)) for _ in range(m)]


def self_test():
    # Direct count on a short alphabet, independent of the recurrence.
    for b in range(3):
        cnt=Counter()
        for n in range(9):
            for w in product('abc',repeat=n):
                i,j=n-w.count('b'),n-w.count('a')
                if i<=4 and j<=4:
                    cnt[i,j]+=width(w,b)
        for (i,j),(_,a) in zip(product(range(5),repeat=2),groups(1+b,1,4)):
            assert a==cnt[i,j]
    for m,lam in product((1,2,32,4096,16384,65536),(.25,.5,.75,1.)):
        vertices,pairs=plan(m,lam)
        assert len(pairs)==terms(m,lam,2,2)[0]
        for b in range(3):
            assert sum(width(k[1],b) for k in vertices)==2*terms(m,lam,b+1,1)[0]
            t=theory(m,lam,b)
            assert isclose(t['weighted'],lam*t['early']+t['online'])
            assert t['gate_lb']<=t['weighted']+1e-9<=t['ram_ub'] and t['ram_lb']<=t['ram_ub']
    for b in range(3):
        for lam in (.25,1.):
            trial([('',''),('a','b'),('a','c'),('a','b')],plan(4,lam),b,7)
    # Truncation error per group, for m up to 10^12, b<=2.
    for k in (1,2,3):
        n=86
        upper=10**12*comb(n+k-1,k-1)*(1-S)**n/(1-(1-S)*(n+k)/(n+1))
        assert upper<1e-15


def runs():
    self_test()
    rows=[]
    for m in (4096,65536):
        for lam in (1.,.5,.25):
            prep=plan(m,lam)
            for b in (0,1,2):
                t=theory(m,lam,b)
                costs=[]
                for seed in range(12):
                    first,post=trial(sample(m,53000+100*seed+m),prep,b,8400+seed)
                    p,q=(a['add']+a['div'] for a in (first,post))
                    assert p==t['early']
                    costs.append((q,lam*p+q,lam*sum(first.values())+sum(post.values())))
                q,g,j=zip(*costs)
                rows.append(dict(m=m,price=lam,b=b,reps=len(q),
                                 **t,obs_post=mean(q),obs_gate=mean(g),
                                 se_gate=stdev(g)/sqrt(len(g)),obs_ram=mean(j),
                                 se_ram=stdev(j)/sqrt(len(j))))
    return rows


def emit(rows,out):
    fields=rows[0].keys()
    with Path(out).open('w',newline='',encoding='utf8') as f:
        w=csv.DictWriter(f,fields,lineterminator='\n')
        w.writeheader()
        for row in rows:
            w.writerow({k:format(v,'.6f') if isinstance(v,float) else v for k,v in row.items()})


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled.')
    p=argparse.ArgumentParser()
    p.add_argument('--out')
    a=p.parse_args()
    if a.out:
        rows=runs()
        emit(rows,a.out)
        print('verified',len(rows),'configurations')
    else:
        self_test()
        print('PASS  arithmetic prices, generation, ledger and recomputation')
