#!/usr/bin/env python3
"""Exact finite audits for proof savings and search. Python 3.10+ standard library.
Tasks use bits as SET membership. The experiment learns an incidence-preserving
match between two boards from example subsets. It never receives the target
board correspondence. A query means verifying one proposed complete answer.
"""
from collections import Counter, defaultdict, deque
from itertools import permutations, combinations
from math import comb, prod
from fractions import Fraction
from random import Random


def shortest(rules, goals):
    """Breadth first search, full persistent states. A rule is (inputs, output)."""
    req = [(sum(1 << i for i in set(xs)), 1 << y) for xs,y in rules]
    q=deque([0])
    d={0:0}
    while q:
        a=q.popleft()
        for inp,out in req:
            if inp & a != inp or a|out in d:
                continue
            d[a|out]=d[a]+1
            q.append(a|out)
    bits=[1<<g for g in goals]
    def get(s):
        need=sum(b for i,b in enumerate(bits) if s>>i&1)
        return min(cost for a,cost in d.items() if a&need==need)
    return [get(s) for s in range(1<<len(bits))]


def weights(values):
    """Invert H(all) - H(complement S) = sum_{nonempty U subset S} w[U]."""
    all_bits=len(values)-1
    w=[values[-1]-values[all_bits^s] for s in range(all_bits+1)]
    for i in range(all_bits.bit_length()):
        for s in range(all_bits+1):
            if (s>>i)&1:
                w[s]-=w[s^(1<<i)]
    return w


def reconstruct(w):
    return [sum(v for mask,v in enumerate(w) if mask&s) for s in range(len(w))]


def audit_overlap():
    # Goals 0,1,2. First all share one lemma. Second every pair has
    # its own lemma. Third the middle goal can choose either side's lemma.
    systems=[
        ([((),3)]+[((3,),j) for j in range(3)]+[((j,),4+j) for j in range(3)],
            [4,5,6]),
        ([((),3),((),4),((),5),((3,4),0),((3,5),1),((4,5),2)], [0,1,2]),
        ([((),3),((),4),((3,),0),((3,),1),((4,),1),((4,),2)], [0,1,2])]
    profiles=[]
    for rules,goals in systems:
        h=shortest(rules,goals)
        w=weights(h)
        assert reconstruct(w)==h
        profiles.append(h)
        print('by mask 0,A,B,AB,C,AC,BC,ABC',h,'weights',w)
    h1,h2,h3=profiles
    assert h1[:-1]==h2[:-1] and (h1[-1],h2[-1])==(7,6)
    assert weights(h1)[7]==1 and weights(h2)[7]==0 and weights(h3)[5]==-1
    # Audit all three-goal systems on three judgments. Test the joint
    # sharing identity for all target sets (including non-atomic goals).
    universe=range(8)
    edges=[(p,1<<i) for p in universe for i in range(3) if p & (1<<i)==0]
    counts=Counter()
    for rs in range(1<<len(edges)):
        r=[e for j,e in enumerate(edges) if rs>>j&1]
        reach={0}
        for _ in range(3):
            reach |= {s|x for s in reach for p,x in r if s&p==p}
        if 7 not in reach:
            continue
        # Each step adjoins exactly one missing bit in a minimum run.
        def costs(start):
            states={start}
            for _ in range(3):
                states|={s|x for s in states for p,x in r if s&p==p}
            return [min((s^start).bit_count() for s in states if s&t==t)
                    for t in universe]
        profile=tuple(tuple(costs(s)) for s in universe)
        counts[profile]+=1
    n=0
    for H in counts:
        for a,b,c in combinations(range(1,8),3):
            lhs=H[0][a|b|c]
            rhs=min(H[0][k]+sum(H[k][t] for t in (a,b,c)) for k in universe)
            assert lhs==rhs
            n+=1
    print('joint sharing checks',n,'distinct profiles',len(counts),
          'ground presentations',sum(counts.values()))


def transform(p,x):
    return sum(1<<p[i] for i in range(len(p)) if (x>>i)&1)


def training(d):
    n=2**d
    return tuple(sum(1<<i for i in range(n) if (i>>j)&1)
                 for j in range(d-1,-1,-1))


def challenge(d):
    # Balanced on every nontrivial cell for the nested training designs.
    return sum(1<<i for i in range(1<<d) if i.bit_count()%2)


def blocks(n,sets):
    parts=defaultdict(int)
    for j in range(n):
        parts[tuple((s>>j)&1 for s in sets)] |= 1<<j
    return dict(parts)


def count(n,train,x):
    return prod(comb(s.bit_count(),(s&x).bit_count())
                for s in blocks(n,train).values())


def learn(n,observed):
    # Only solved examples enter here. The code is identical across boards.
    inp=blocks(n,[x for x,_ in observed])
    out=blocks(n,[y for _,y in observed])
    assert inp.keys()==out.keys()
    assert all(inp[s].bit_count()==out[s].bit_count() for s in inp)
    assert all(m.bit_count()==1 for m in inp.values())
    return tuple(out[(next(s for s,v in inp.items() if v>>i&1))].bit_length()-1
                 for i in range(n))


def audit_search():
    # Exhaust the 8! assignments. For each training record, every admissible
    # future answer must occur equally often, including for partial training.
    d=3
    n=1<<d
    examples,x=training(d),challenge(d)
    hist=[defaultdict(Counter) for _ in range(d+1)]
    for p in permutations(range(n)):
        solutions=tuple(transform(p,a) for a in examples)
        y=transform(p,x)
        for r in range(d+1):
            hist[r][solutions[:r]][y]+=1
        assert transform(learn(n,tuple(zip(examples,solutions))),x)==y
    for r,table in enumerate(hist):
        expected=count(n,examples[:r],x)
        assert all(len(c)==expected and len(set(c.values()))==1 for c in table.values())
        print('8 cells',r,'training records',len(table),'answers per record',expected)
    d=4
    n=1<<d
    examples,x=training(d),challenge(d)
    allbits=(1<<n)-1
    redundant=(examples[0],examples[0]^allbits,examples[1],examples[1]^allbits)
    assert x not in examples+redundant
    assert all(z.bit_count()==8 for z in examples+redundant+(x,))
    assert count(n,redundant,x)==1296
    for r in range(5):
        M=count(n,examples[:r],x)
        assert M==[12870,4900,1296,256,1][r]
        print('16 cells',r,'worst',M,'expected',Fraction(M+1,2),
              'one-call success',Fraction(1,M))
    # Same hypothesis class, known only via examples. All 8-element
    # held-out inputs tested for each of 8 seeded board assignments.
    rng=Random(20261220)
    tests=errors=0
    for _ in range(8):
        p=list(range(n))
        rng.shuffle(p)
        seen=tuple((a,transform(p,a)) for a in examples)
        learned=learn(n,seen)
        for ids in combinations(range(n),8):
            z=sum(1<<i for i in ids)
            if z not in examples:
                tests+=1
                errors+=int(transform(learned,z)!=transform(p,z))
    print('held-out 16-cell trials',tests,'wrong',errors)
    assert tests==102928 and errors==0


if __name__=='__main__':
    audit_overlap()
    audit_search()
