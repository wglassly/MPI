#!/usr/bin/env python3
"""Finite passive recovery, active experiment selection and transfer.
Python 3.10+, standard library. No external files or data.
   python3 discovery.py
   python3 discovery.py --formula '(...)'   # see --help
"""
from __future__ import annotations
from functools import lru_cache
from itertools import combinations, product
from collections import Counter, defaultdict, deque
from math import log2, fsum
from argparse import ArgumentParser

N = 6
X = tuple(range(1 << N))
VARS = "abcdef"
ALL = (1 << len(X))-1
LEAF = {ch: sum(((x>>j)&1)<<x for x in X) for j,ch in enumerate(VARS)}
OPS = {"&":int.__and__, "|":int.__or__, "^":int.__xor__}


def eval_expr(code):
    """Parse a fully parenthesized read-once program and evaluate all inputs."""
    seen = set()
    def get(i):
        c=code[i]
        if c in VARS:
            if c in seen: raise ValueError('duplicate variable')
            seen.add(c)
            return LEAF[c],i+1
        if c!='(': raise ValueError('expected left parenthesis')
        a,i=get(i+1)
        op=OPS[code[i]]
        b,i=get(i+1)
        if code[i]!=')': raise ValueError('expected right parenthesis')
        return op(a,b),i+1
    value,i=get(0)
    if i!=len(code) or len(seen)!=N: raise ValueError('use each variable once')
    return value


@lru_cache(None)
def rules(mask):
    """One executable representative per distinct function on these variables."""
    if mask & (mask-1) == 0:
        c=VARS[mask.bit_length()-1]
        return {LEAF[c]:c}
    result={}
    left=(mask-1)&mask
    while left:
        right=mask ^ left
        if left<right:  # unordered child pair suffices for commutative gates
            for a,u in rules(left).items():
                for b,v in rules(right).items():
                    for op,gate in OPS.items():
                        value=gate(a,b)
                        if value not in result:
                            result[value]='('+u+op+v+')'
        left=(left-1)&mask
    return result


def independent_enum():
    """Different recursion: start with leaves and merge any two expressions.
    This is an audit of the hypothesis list, not a second learner."""
    @lru_cache(None)
    def merge(state):
        if len(state)==1: return frozenset(state)
        result=set()
        for i,j in combinations(range(len(state)),2):
            a,b=state[i],state[j]
            rest=state[:i]+state[i+1:j]+state[j+1:]
            for gate in OPS.values():
                result.update(merge(tuple(sorted(rest+(gate(a,b),)))))
        return frozenset(result)
    out=merge(tuple(sorted(LEAF.values())))
    merge.cache_clear()
    return out


def mask_for(test):
    return sum(1<<x for x in X if test(x))


def learn(label,mask,hs):
    """Return a program given only the observation and the public grammar."""
    return next((prog for truth,prog in hs.items() if (truth&mask)==label),None)


def partition(hs,mask):
    blocks=defaultdict(list)
    for h in hs:
        blocks[h&mask].append(h)
    return blocks


def extra(block):
    first=block[0]
    diff=0
    for h in block[1:]:
        diff |= h^first
    return diff


def split_gain(size, yes):
    """Information in this binary answer, multiplied by its block size."""
    no=size-yes
    return size*log2(size)-yes*log2(yes)-no*log2(no) if yes and no else 0.0


def audit(hs,mask,label):
    obs=partition(hs,mask)
    # A batch audit over all possible targets. We can count all successes
    # by checking one output per distinct transcript of observed labels.
    good=last=0
    multi=0
    score=Counter()
    first_gain=[]
    best_gain=[]
    fixed_gain=defaultdict(list)
    equal_choices=0
    adaptive=0
    hold=ALL^mask
    for known,block in obs.items():
        p1=eval_expr(hs[block[0]])
        p2=eval_expr(hs[block[-1]])
        assert p1&mask==p2&mask==known
        good+=sum(((p1^h)&hold)==0 for h in block)
        last+=sum(((p2^h)&hold)==0 for h in block)
        vary=extra(block)
        assert vary&mask==0
        if not vary:
            adaptive+=1
            continue
        multi+=1
        # One adaptive example. Pick a disagreement, then return one
        # consistent formula from the updated version space.
        query=vary&-vary
        for ans in (0,query):
            selected=[h for h in block if h&query==ans]
            assert len(selected)>0
            prediction=eval_expr(hs[selected[0]])
            adaptive+=sum(h==prediction for h in selected)
        size=len(block)
        counts=[]
        while vary:
            bit=vary&-vary
            x=bit.bit_length()-1
            score[x]+=1
            yes=sum(bool(h&bit) for h in block)
            counts.append(min(yes,size-yes))
            fixed_gain[x].append(split_gain(size,yes))
            vary-=bit
        # The first disagreement and the most balanced one both split
        # this block in two. Only the latter maximizes expected information.
        first_gain.append(split_gain(size,counts[0]))
        best_gain.append(split_gain(size,max(counts)))
        equal_choices+=int(counts[0]==max(counts))
    assert good==last==len(obs)
    assert adaptive==len(obs)+multi
    x=max(score,key=score.get)
    nonadaptive=len(obs)+score[x]
    assert nonadaptive==max(len({h&(mask|1<<i) for h in hs})
                         for i in X if (1<<i)&hold)
    print(label, "seen",mask.bit_count(),"classes",len(obs),"singletons",len(obs)-multi,
          "largest",max(map(len,obs.values())),"fixed+1",nonadaptive,"x",x,"adaptive+1",adaptive)
    print("  exact recovery, forward/reverse",good,last,
          "one best fixed vs adaptive vs zero",*(f"{r/len(hs):.6%}"
          for r in (nonadaptive,adaptive,good)))
    total=len(hs)
    observed=log2(total)-fsum(len(c)*log2(len(c)) for c in obs.values())/total
    best_fixed,where=max((fsum(v)/total,k) for k,v in fixed_gain.items())
    first=fsum(first_gain)/total
    best=fsum(best_gain)/total
    assert 0 < first <= best <= 1 and best_fixed <= best+1e-12
    print(f"  bits observed {observed:.8f} best fixed +{best_fixed:.8f} at {where}"
          f" first disagreement +{first:.8f} balanced +{best:.8f}"
          f" improved classes {multi-equal_choices}")
    return len(obs),nonadaptive,adaptive


def odd_girth(n,edges):
    # Shortest closed odd walk is a shortest odd cycle.
    adj=[[] for _ in range(n)]
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    best=None
    for root in range(n):
        todo=deque([(root,0)])
        dist={(root,0):0}
        while todo:
            i,c=todo.popleft()
            for j in adj[i]:
                k=j,1-c
                if k not in dist:
                    todo.append(k)
                    dist[k]=1+dist[i,c]
        if (root,1) in dist:
            d=dist[root,1]
            best=d if best is None else min(d,best)
    return best


def tokens(n,edges):
    """Map a color assignment to its observed edge vector for b=0."""
    imgs=set()
    for s in range(1<<n):
        y=sum((((s>>i)^(s>>j))&1)<<k for k,(i,j) in enumerate(edges))
        imgs.add(y)
    return imgs


def min_witness(n,edges):
    """Independently search for a smallest subset that can distinguish b.
    To witness b, the two projected supports must be disjoint. An
    overlap for b=0 and b=1 occurs iff the all-ones vector is attainable
    on the subset, since the b=0 image is closed under XOR."""
    ys=tokens(n,edges)
    for k in range(1,len(edges)+1):
        for pick in combinations(range(len(edges)),k):
            mask=sum(1<<i for i in pick)
            if all(y&mask!=mask for y in ys):
                return k
    return None


def graph_audit():
    for n in range(2,6):
        edges=list(combinations(range(n),2))
        counts=Counter()
        for sel in range(1<<len(edges)):
            graph=[e for k,e in enumerate(edges) if sel>>k&1]
            g=odd_girth(n,graph)
            s0=tokens(n,graph)
            s1={t ^ ((1<<len(graph))-1) for t in s0}
            assert (s0==s1 if g is None else s0.isdisjoint(s1))
            assert min_witness(n,graph)==g
            counts[g]+=1
        print("all labelled graphs",n,sum(counts.values()),"counts by girth",dict(counts))

    # A fresh test uses independent colors, with only the hidden law shared.
    # Each training example here is a full assignment; no original
    # vertex participates in the test. Exhaustive rather than Monte Carlo.
    n=9
    for k in (3,5,9,4):
        graph=[(j,(j+1)%k) for j in range(k)]+[(0,i) for i in range(k,n)]
        s0=tokens(n,graph)
        assert odd_girth(n,graph)==(k if k%2 else None)
        if k%2:
            assert len(s0)==1<<(n-1)
            assert {z^((1<<n)-1) for z in s0} == set(range(1<<n))-s0
        for d,q in [(0,1),(2,1),(2,2),(3,1),(4,1)]:
            available=min(k,q*(1<<d))
            # Concrete learner using disjoint XOR blocks. On an even ring
            # there is no valid witness. The learner defaults to b=0.
            ok=tot=0
            for b in (0,1):
                for zero_y in s0:
                    y=zero_y ^ (((1<<n)-1)*b)
                    b_hat=0
                    if k%2:
                        for left in range(0,available,1<<d):
                            end=min(available,left+(1<<d))
                            b_hat^=((y>>left)&((1<<(end-left))-1)).bit_count()%2
                    for x1,x2,x3 in product((0,1),repeat=3):
                        a=x1^x2^b
                        c=x2^x3^b
                        expected=x1^x3^b
                        ok+= (a^c^b_hat)==expected
                        tot+=1
            assert 2*ok==(2 if k%2 and available==k else 1)*tot
            print('cycle',k,'depth',d,'reads',q,'frozen success',ok,'/',tot)


def main():
    p=ArgumentParser()
    p.add_argument('--formula',help="target such as '((a&b)^((c|d)&(e^f)))'; use all six letters")
    args=p.parse_args()
    hs=rules((1<<N)-1)
    counts=[len(rules((1<<k)-1)) for k in range(1,N+1)]
    print("distinct functions",counts)
    assert counts==[1,3,21,243,3933,81819]
    assert set(hs)==independent_enum()
    assert all(eval_expr(p)==h for h,p in hs.items())
    assert all(any((h>>i^h>>(i^1<<j))&1 for i in X) for h in hs for j in range(N))
    sets=[('a=0',mask_for(lambda x: x&1==0)),
          ('a!=b',mask_for(lambda x: x&1!=(x>>1)&1)),
          ('odd input',mask_for(lambda x: x.bit_count()%2)),
          ('even input',mask_for(lambda x: x.bit_count()%2==0))]
    for label,mask in sets:
        if args.formula:
            truth=eval_expr(args.formula)
            program=learn(truth&mask,mask,hs)
            print(label, 'learned',program,'unseen errors', (truth^eval_expr(program)).bit_count())
        else:
            audit(hs,mask,label)
    if not args.formula:
        graph_audit()


if __name__=='__main__':
    main()
