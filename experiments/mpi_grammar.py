#!/usr/bin/env python3
"""Reproduce the MPI grammar note with Python 3.10+ and no dependencies.

The deterministic table computes expected query counts from the word law.
The streaming audit actually queries complete noncommutative functions.
No fitting, neural network, external datasets, or network requests.
"""
from bisect import bisect_left
from itertools import combinations, permutations, product
from math import comb, erf, exp, expm1, factorial, fsum, log, log1p, pi, sqrt
from random import Random

S = 11/18
LETTERS = (1/4, 1/9, 1/36)
MU = fsum(sqrt(x)*log(1/x) for x in LETTERS)
D = 3
LIMIT = 120
MS = [10**k for k in (3, 6, 9, 12, 18, 24)]
assert abs(fsum(LETTERS)+S-1) < 1e-14
assert abs(fsum(map(sqrt,LETTERS))-1) < 1e-14


def distributions(d, limit=LIMIT):
    """Entries (p,w) mean w total probability mass in a class of probability p.
    [x^i y^j] ((x+y+xy)/(1-x-y-xy))^k counts k nonempty words.
    The missing probability beyond the square is bounded separately.
    """
    prev = {(0,0):1}
    dist = [[(1.,1.)]]
    for k in range(1,d+1):
        cur, rows = {}, []
        for a in range(limit+1):
            for b in range(limit+1):
                v = sum(cur.get(e,0)+prev.get(e,0)
                        for e in ((a-1,b),(a,b-1),(a-1,b-1)))
                if v:
                    p = S**k * 4.**(-a) * 9.**(-b)
                    cur[a,b] = v
                    rows.append((p, p*v))
        assert abs(fsum(w for p,w in rows)-(1-S)**k) < 1e-12
        dist.append(sorted(rows))
        prev = cur
    return dist


def tail(k,limit=LIMIT):
    if not k:
        return 0.0
    n = limit+1
    return S**k*comb(n-1,k-1)*(1-S)**n/(1-(1-S)*n/(n-k+1))


def hit(p,m):
    return 1.0 if p>=1 else -expm1(m*log1p(-p))


def price(rows,m,lam,scale=1.0):
    return fsum(w*min(lam,hit(p*scale,m))/p for p,w in rows)


def hot(rows,m,lam):
    return fsum(w/p for p,w in rows if hit(p,m)>lam)


def simultaneous(shared,private,m):
    """Sum P(new A and new B) over m draws, upper bound using max.
    Conditional private masses at max(p,u) are grouped before summation.
    """
    wprev = 0.
    vals, ww, pref = [], [], [0.]
    for p,w in private:
        mass = w*(2*wprev+w)
        vals.append(p)
        ww.append(mass)
        pref.append(pref[-1]+mass)
        wprev += w
    suff = [0.]*(len(vals)+1)
    for i in reversed(range(len(vals))):
        suff[i] = suff[i+1]+ww[i]/vals[i]
    def bound(p,w):
        j = bisect_left(vals,1/(m*p))
        return w*(m*pref[j]+suff[j]/p)
    return fsum(bound(p,w) for p,w in shared)


def finite(dist,d,r,m,lam):
    # F, lower certificates, full-table comparator, and preparation count
    f = fsum(comb(d,k)*price(dist[k],m,lam) for k in range(r+1))
    b = fsum(comb(d,k)*hot(dist[k],m,lam) for k in range(r+1))
    gap = fsum(comb(d,k)*price(dist[k],m,1.) for k in range(r))
    for k in range(r):
        if r-k>d-r:
            continue
        pairs = comb(d,r)*comb(r,k)*comb(d-r,r-k)//2
        gap += pairs*simultaneous(dist[k],dist[r-k],m)
    all_cost = fsum(comb(d,k)*price(dist[k],m,lam,S**(d-k))
                    for k in range(d+1))
    return f, max(0,f-gap), all_cost, b, gap


def asymptotic(d,r,m,lam):
    a = comb(d,r)*S**(r/2)/(.5*factorial(r-1)*MU**r)
    integral = sqrt(pi) if lam==1 else sqrt(pi)*erf(sqrt(-log1p(-lam)))
    return a*sqrt(m)*log(m)**(r-1)*integral


def tables():
    dist = distributions(D)
    # Each missing sum is <= m times its omitted probability mass.
    # 100 is a conservative factor for this d=3 finite table.
    omissions = 100*max(MS)*sum(tail(k) for k in range(1,D+1))
    assert omissions<1e-12
    print('Truncation bound (floating-point rounding separate)', omissions)
    for lam in (.5,1.):
        print('lambda',lam)
        print(' r          m     lower       F       full     hot    F/lead  gap/F')
        for r in (1,2,3):
            for m in MS:
                f,lo,full,b,gap = finite(dist,D,r,m,lam)
                lead = asymptotic(D,r,m,lam)
                assert lo<=min(f,full)*(1+1e-10)
                print(f'{r:2} {m:10.0e} {lo:9.4g} {f:9.4g} {full:9.4g} '
                      f'{b:9.4g} {f/lead:8.5f} {gap/f:9.5f}')
    return dist


# Noncommutative test. Tables in the evaluator remain private to the oracle.
PERMS = tuple(permutations(range(3)))
E = PERMS[0]
def mul(a,b):
    return tuple(a[i] for i in b)
def inv(a):
    return tuple(a.index(i) for i in E)
def prod(values):
    z=E
    for v in values:
        z=mul(z,v)
    return z
assert mul(PERMS[1],PERMS[2])!=mul(PERMS[2],PERMS[1])


def subkeys(x,r):
    active=[i for i,a in enumerate(x) if a]
    for k in range(min(r,len(active))+1):
        for slots in combinations(active,k):
            yield tuple(x[i] if i in slots else '' for i in range(len(x)))


def oracle(seed,r):
    rng=Random(seed)
    private={}
    def ask(x):
        # Lazy sampling is equivalent to drawing the whole product function.
        for a in subkeys(x,r):
            if a not in private:
                private[a]=rng.choice(PERMS)
        return prod(private[a] for a in subkeys(x,r))
    return ask


class Learner:
    def __init__(self,r,ask):
        self.r,self.ask,self.mem,self.count=r,ask,{},0
    def acquire(self,a):
        if a in self.mem:
            return
        keys=list(subkeys(a,self.r))
        assert keys[-1]==a and all(t in self.mem for t in keys[:-1])
        z=prod(self.mem[t] for t in keys[:-1])
        self.mem[a]=mul(inv(z),self.ask(a))
        self.count+=1
    def solve(self,x):
        keys=list(subkeys(x,self.r))
        for a in keys:
            self.acquire(a)
        return prod(self.mem[a] for a in keys)


def word(rng):
    w=''
    while True:
        u=rng.randrange(36)
        if u<22:
            return w
        w+='a' if u<31 else ('b' if u<35 else 'c')


def prepare(d,r,m,lam):
    # Products decrease with every appended letter, so a failed prefix prunes.
    cutoff=-expm1(log1p(-lam)/m) if lam<1 else 1.
    def words(w,p,depth):
        if depth==0:
            yield w
            return
        for c,t in zip('abc',LETTERS):
            if p*S*t>cutoff:
                yield from more(w,c,p*S*t,depth)
    def more(w,v,p,depth):
        yield from words(w+(v,),p,depth-1)
        for c,t in zip('abc',LETTERS):
            if p*t>cutoff:
                yield from more(w,v+c,p*t,depth)
    if lam<1:
        for k in range(r+1):
            for slots in combinations(range(d),k):
                for w in words((),1.,k):
                    it=iter(w)
                    yield tuple(next(it) if i in slots else '' for i in range(d))


def streaming(dist,m=10000,reps=12,lam=.5):
    for r in (1,2):
        prep=list(prepare(D,r,m,lam))
        f,lo,full,b,gap=finite(dist,D,r,m,lam)
        assert abs(len(prep)-b)<1e-7
        costs,overlaps=[],[]
        for seed in range(reps):
            ask=oracle(3400+seed,r)
            agent=Learner(r,ask)
            for a in prep:
                agent.acquire(a)
            rng=Random(1900+seed)
            seen=set()
            overlap=0
            for _ in range(m):
                x=tuple(word(rng) for i in range(D))
                now=set(subkeys(x,r))
                overlap+=max(0,len(now-seen)-1)
                seen.update(now)
                # Check the delivered answer out of band, never give it to the learner.
                assert agent.solve(x)==ask(x)
            assert agent.count==len(seen|set(prep))
            costs.append(agent.count-(1-lam)*len(prep))
            overlaps.append(overlap)
        avg=fsum(costs)/reps
        se=sqrt(fsum((x-avg)**2 for x in costs)/(reps*(reps-1)))
        print('S3',r,'horizon',m,'reps',reps,'prep',len(prep),'mean',avg,
              'SE',se,'pred',f,'mean excess',fsum(overlaps)/reps,'bound',gap)


def small():
    # Verify entropy and the two-sided bound without assuming full disclosure.
    # Two independent binary slots, one nonempty word each. All four queries,
    # all 8 worlds, and all deterministic pre-query trees of depth <= 3.
    from functools import lru_cache
    from fractions import Fraction as Q
    states=tuple(product(range(2),repeat=3))
    tasks=tuple(product(range(2),repeat=2))
    def answer(w,x):
        o,a,b=w
        i,j=x
        return (o+i*a+j*b)%2
    partitions={x:frozenset(w for w in states if answer(w,x)) for x in tasks}
    def split(s):
        for cut in partitions.values():
            if s&cut and s-cut:
                yield (s&cut,s-cut)
    @lru_cache(None)
    def on(s,t):
        if not t:
            return Q()
        if len({answer(w,t[0]) for w in s})==1:
            return on(s,t[1:])
        return 1+min(sum(Q(len(z),len(s))*on(z,t) for z in parts) for parts in split(s))
    # At this tiny scale also allow perfect future knowledge after setup.
    for n in (1,2,3):
        streams=tuple(product(tasks,repeat=n))
        delta=Q()
        for t in streams:
            seen=set()
            for i,j in t:
                u={0}|({1} if i else set())|({2} if j else set())
                delta+=max(0,len(u-seen)-1)
                seen.update(u)
        delta/=len(streams)
        for lam in (Q(1,3),Q(2,3),Q(1)):
            @lru_cache(None)
            def pre(s):
                now=sum(on(s,t) for t in streams)/len(streams)
                return min([now]+[lam+sum(Q(len(z),len(s))*pre(z) for z in parts)
                                  for parts in split(s)])
            optimum=pre(frozenset(states))
            f=lam+2*min(lam,1-Q(1,2)**n)
            assert f-delta<=optimum<=f
            print('tiny offline',n,lam,'certificate',f-delta,'opt',optimum,'policy',f)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    small()
    streaming(tables())
