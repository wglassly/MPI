#!/usr/bin/env python3
"""Shortest shared natural-deduction proofs of T -> U for conjunctions.
Python 3.9+ standard library. Formula syntax: atomic integers, ordered pairs.
The reusable lower-bound principle is proved in ConjunctionCost.lean.
This program checks the closed formula against an independent shortest-path
search, and tests the repeated-atom extension. No enumeration of negations
or implications is necessary by the projection-closure theorem.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations, product
from math import factorial, inf
from argparse import ArgumentParser


@lru_cache(None)
def shapes(xs):
    if len(xs) == 1:
        return xs
    return tuple((a,b) for i in range(1,len(xs))
                 for a in shapes(xs[:i]) for b in shapes(xs[i:]))


@lru_cache(None)
def parts(t):
    if isinstance(t,int):
        return frozenset([t])
    return parts(t[0]) | parts(t[1]) | {t}


def inner(t):
    return {a for a in parts(t) if isinstance(a,tuple)}


def leaves(t):
    if isinstance(t,int):
        return (t,)
    return leaves(t[0])+leaves(t[1])


def spine(xs):
    first,*tail=xs
    return (first,spine(tail)) if tail else first


def bfs(src,dst):
    """Unpruned rule choices over subterms. Cost includes implication I."""
    world=parts(src)|parts(dst)
    bit={x: 1<<i for i,x in enumerate(world)}
    rules=set()
    for x in world:
        if isinstance(x,int):
            continue
        a,b=x
        rules.add((bit[x],bit[a]))
        rules.add((bit[x],bit[b]))
        rules.add((bit[a]|bit[b],bit[x]))
    goal=bit[dst]
    start=bit[src]
    q=deque([(start,1)])
    seen={start}
    while q:
        have,cost=q.popleft()
        if have & goal:
            return cost
        for pre,add in rules:
            if have&pre==pre and not have&add:
                nxt=have|add
                if nxt not in seen:
                    seen.add(nxt)
                    q.append((nxt,cost+1))
    return inf


def projection_search(src,dst):
    """Alternative enumeration: project first, then construct missing pairs."""
    @lru_cache(None)
    def best(have):
        need=set()
        def build(t):
            if t in have or t in need:
                return True
            if isinstance(t,int):
                return False
            need.add(t)
            return build(t[0]) and build(t[1])
        ans=len(need) if build(dst) else inf
        for t in have:
            if isinstance(t,tuple):
                for child in t:
                    if child not in have:
                        ans=min(ans,1+best(have|{child}))
        return ans
    value=1+best(frozenset([src]))
    best.cache_clear()
    return value


def actions(src,dst):
    """Produce a witness for the read-once formula, without search."""
    def expose(t):
        if t in parts(dst) or isinstance(t,int):
            return
        yield 'left',t
        yield 'right',t
        yield from expose(t[0])
        yield from expose(t[1])
    def assemble(t):
        if t in parts(src) or isinstance(t,int):
            return
        yield from assemble(t[0])
        yield from assemble(t[1])
        yield 'join',t
    return list(expose(src))+list(assemble(dst))


def replay(src,dst,tags):
    known={src}
    for op,x in tags:
        a,b=x
        if op=='join':
            assert a in known and b in known
            known.add(x)
        else:
            assert op in ('left','right') and x in known
            known.add(a if op=='left' else b)
    assert dst in known


def refutes(src,dst,op,pair):
    # Disable one local rule and try to make the source true, target false.
    dead=leaves(pair[op=='right'])[0] if op!='join' else None
    def value(t):
        if isinstance(t,int):
            return t!=dead
        if t==pair:
            if op=='join':
                return False
            return value(t[op=='left'])
        return value(t[0]) and value(t[1])
    return value(src) and not value(dst)


def certificate(src,dst):
    xs=leaves(src)
    assert len(set(xs))==len(xs) and sorted(xs)==sorted(leaves(dst))
    tags=actions(src,dst)
    replay(src,dst,tags)
    assert len(tags)==len(set(tags))
    assert all(refutes(src,dst,*t) for t in tags)
    expected=1+3*(len(xs)-1-len(inner(src)&inner(dst)))
    assert len(tags)+1==expected
    return expected


def audit(upto):
    total=canonical=paths=0
    for n in range(1,upto+1):
        ids=tuple(range(n))
        targets=[t for xs in permutations(ids) for t in shapes(xs)]
        hist=Counter()
        for src in shapes(ids):
            for dst in targets:
                h=certificate(src,dst)
                canonical+=1
                assert bfs(src,dst)==h
                paths+=1
                hist[h]+=factorial(n)
        assert sum(hist.values())==len(targets)**2
        total+=sum(hist.values())
        print('distinct atoms',n,'full ordered pairs by cost',dict(sorted(hist.items())))
    print('checked after bijective relabeling',canonical,'represented',total,'BFS',paths)
    repeated=[t for n in range(1,5) for xs in product(range(2),repeat=n) for t in shapes(xs)]
    counts=Counter()
    for src in repeated:
        for dst in repeated:
            h=bfs(src,dst)
            assert h==projection_search(src,dst)
            assert (h<inf)==(set(leaves(dst))<=set(leaves(src)))
            counts['finite' if h<inf else 'infinite']+=1
    print('two-symbol alphabet, all shapes of lengths 1..4',len(repeated)**2,dict(counts))
    a=((0,0),(0,0))
    b=(0,(0,(0,0)))
    assert bfs(a,b)==5
    print('repeated atom counterexample',a,'->',b,'actual',bfs(a,b),
          'naive read-once extrapolation',1+3*(3-len(inner(a)&inner(b))))
    for n in (2,3,5,8,16,32,64,100):
        a=spine(range(n))
        b=spine(reversed(range(n)))
        assert certificate(a,a)==1 and certificate(a,b)==3*n-2
        head,tail=list(range(n)),list(range(n))
        head[0],head[1]=head[1],head[0]
        tail[-2],tail[-1]=tail[-1],tail[-2]
        first=certificate(a,spine(head))
        last=certificate(a,spine(tail))
        assert first==(7 if n>2 else 4) and last==3*n-2
        print('right spines',n,'identity',1,'front',first,'last',last,'reversal',3*n-2)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--upto',choices=range(1,6),type=int,default=5)
    args=p.parse_args()
    audit(args.upto)
