#!/usr/bin/env python3
"""PA addition experiment. Python 3.10+; only the standard library.

0 -> empty word, S(t) -> s W(t), a+b -> ( W(b) ) W(a).
Each rewrite costs one. Full validation: python3 pa_geodesics.py --limit 9 --cap 6
Example: python3 pa_geodesics.py --path '(s)s' 'ss'
"""
from __future__ import annotations

import argparse
import itertools
import math
import random
from collections import Counter, deque
from functools import lru_cache

# A separate tree implementation checks emitted steps against the axioms.
# 0 = (), S(t) = (t,), Add(a,b) = (a,b).
def parse(word):
    def read(i):
        if i == len(word) or word[i] == ')':
            return (), i
        if word[i] == 's':
            t, j = read(i + 1)
            return (t,), j
        if word[i] != '(':
            raise ValueError(word)
        b, j = read(i + 1)
        if j == len(word) or word[j] != ')':
            raise ValueError(word)
        a, j = read(j + 1)
        return (a, b), j
    t, i = read(0)
    if i != len(word):
        raise ValueError(word)
    return t


def encode(t):
    if not t:
        return ''
    if len(t) == 1:
        return 's' + encode(t[0])
    return '(' + encode(t[1]) + ')' + encode(t[0])


def tree_steps(t):
    if len(t) == 2:
        a, b = t
        if b == ():
            yield a
        elif len(b) == 1:
            yield ((a, b[0]),)
    for i, sub in enumerate(t):
        for x in tree_steps(sub):
            yield t[:i] + (x,) + t[i+1:]


def checked_step(a, b):
    return b in tree_steps(a) or a in tree_steps(b)


def verify(path, left, right):
    if not path or path[0] != left or path[-1] != right:
        return False
    terms = [parse(w) for w in path]
    return all(checked_step(a, b) for a, b in zip(terms, terms[1:]))


def forward(w):
    for k, c in enumerate(w):
        if c == '(' and w[k+1] == ')':
            yield w[:k] + w[k+2:]
        if c == '(' and w[k+1] == 's':
            yield w[:k] + 's(' + w[k+2:]


def reverse(w):
    for k in range(len(w)+1):
        yield w[:k] + '()' + w[k:]
        if w[k:k+2] == 's(':
            yield w[:k] + '(s' + w[k+2:]


def forest(w):
    """Node i has S coordinates lo[i], hi[i] and links child[i], sib[i]."""
    lo, hi, child, sib = [], [], [], []
    stack, last, ns = [], {}, 0
    for c in w:
        if c == 's':
            ns += 1
        elif c == '(':
            parent = stack[-1] if stack else -1
            i = len(lo)
            if parent in last:
                sib[last[parent]] = i
            elif parent >= 0:
                child[parent] = i
            last[parent] = i
            stack.append(i)
            lo.append(ns)
            hi.append(-1)
            child.append(-1)
            sib.append(-1)
        elif c == ')' and stack:
            hi[stack.pop()] = ns
        else:
            raise ValueError(w)
    if stack:
        raise ValueError(w)
    return ns, lo, hi, child, sib


def rank(w):
    _, lo, hi, _, _ = forest(w)
    return sum(1 + b - a for a, b in zip(lo, hi))


def geodesic(x, y, certificate=True):
    """Returns distance, optional path, and number of nonempty subproblems."""
    n, l, r, c, s = forest(x)
    m, L, R, C, S = forest(y)
    if m != n:
        return math.inf, None, 0
    choices = {}
    @lru_cache(None)
    def best(i, j):
        if i == -1 or j == -1:
            return 0
        left = best(s[i], j)
        right = best(i, S[j])
        val, action = (left, 'x') if left >= right else (right, 'y')
        if r[i] == R[j]:
            keep = 1 + r[i] - max(l[i], L[j])
            alt = keep + best(c[i], C[j]) + best(s[i], S[j])
            if alt >= val:
                val, action = alt, 'both'
        choices[i, j] = action
        return val

    i0, j0 = (0 if l else -1), (0 if L else -1)
    common = best(i0, j0)
    cells = len(choices)
    best.cache_clear()
    distance = rank(x) + rank(y) - 2 * common
    if not certificate:
        return distance, None, cells
    tx, ty = {}, {}
    work = [(i0, j0)]
    while work:
        i, j = work.pop()
        if i < 0 or j < 0:
            continue
        action = choices[i, j]
        if action == 'x':
            work.append((s[i], j))
        elif action == 'y':
            work.append((i, S[j]))
        else:
            tx[i] = ty[j] = max(l[i], L[j])
            work.extend([(c[i], C[j]), (s[i], S[j])])

    def reduce(w, lo, hi, targets):
        path = [w]
        starts = [k for k, ch in enumerate(w) if ch == '(']
        for i in reversed(range(len(lo))):
            k = starts[i]
            # Later openings move or disappear strictly to the right of k.
            for _ in range(targets.get(i, hi[i]) - lo[i]):
                assert w[k:k+2] == '(s'
                w = w[:k] + 's(' + w[k+2:]
                k += 1
                path.append(w)
            if i not in targets:
                assert w[k:k+2] == '()'
                w = w[:k] + w[k+2:]
                path.append(w)
        return path

    p, q = reduce(x, l, r, tx), reduce(y, L, R, ty)
    assert p[-1] == q[-1] and rank(p[-1]) == common
    path = p + q[-2::-1]
    assert len(path)-1 == distance
    return distance, path, cells


def grow(n):
    """A_n = S(A_{n-1})+0, B_n = S^n(0)+0+...+0, C_n = C_{n-1}+1."""
    return '()s'*n, '()'*n+'s'*n, '(s)'*n


def reachable(start):
    seen, todo, edges = {start}, [start], 0
    while todo:
        w = todo.pop()
        for u in forward(w):
            edges += 1
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return len(seen), edges


@lru_cache(None)
def words(k):
    if k == 0:
        return ('',)
    seq = ['s'+u for u in words(k-1)]
    for a in range(k-1):
        seq.extend('('+u+')'+v for u in words(a) for v in words(k-2-a))
    return tuple(seq)


def exhaust(limit):
    universe = [u for k in range(limit+1) for u in words(k)]
    # Build every edge by the tree axioms. No geometric scores guide BFS.
    trees = {u: parse(u) for u in universe}
    adj = {u:set() for u in universe}
    for w, t in trees.items():
        neighbors = Counter(encode(b) for b in tree_steps(t))
        assert encode(t) == w and neighbors == Counter(forward(w))
        for v in neighbors:
            adj[w].add(v)
            adj[v].add(w)
            assert rank(v) == rank(w)-1
    for w in universe:
        assert adj[w] == set(forward(w)) | {z for z in reverse(w) if len(z)<=limit}
    score_tests(trees.values())
    tests = checks = nontrivial = 0
    for src in universe:
        queue, dist = deque([src]), {src:0}
        while queue:
            w = queue.popleft()
            for z in adj[w]:
                if z not in dist:
                    dist[z] = dist[w]+1
                    queue.append(z)
        assert len(dist) == sum(z.count('s') == src.count('s') for z in universe)
        for dst, d in dist.items():
            if src >= dst:
                continue
            actual, path, _ = geodesic(src, dst)
            assert actual == d and path[0] == src and path[-1] == dst
            assert all(b in adj[a] for a,b in zip(path,path[1:]))
            tests += 1
            checks += d
            nontrivial += int(d > abs(rank(src)-rank(dst)))
    print('all words length <=',limit, 'terms',len(universe), 'pairs',tests,
          'steps',checks, 'need both directions',nontrivial,'mismatches 0')


def extra_tests():
    rng = random.Random(20261220)
    def expand(n, k):
        w = 's'*n
        for _ in range(k):
            w = rng.choice(list(reverse(w)))
        return w
    for _ in range(250):
        n = rng.randrange(1,13)
        x, y = [expand(n, rng.randint(5,28)) for _ in range(2)]
        d, path, cells = geodesic(x, y)
        assert cells <= x.count('(')*y.count('(')
        assert verify(path,x,y)
        assert d == geodesic(y,x,False)[0]
        assert d <= rank(x)+rank(y)
    assert geodesic('s','ss')[0] == math.inf
    assert not verify(['(s)s','ss'],'(s)s','ss')
    assert not verify(['s','ss'],'s','ss')
    print('250 generated certificates and negative controls passed')


# ----- A small first-order induction kernel and lemma search -----
# Prefix terms: 0, x,y,z, sT, +TU. Lowercase s is successor.
# The matching variables of a proved identity may be instantiated;
# in contrast, the induction hypothesis has only fixed parameters.
EFFORT = Counter()
VARS = 'xyzuv'


@lru_cache(None)
def stop(t, k=0):
    if t[k] in VARS+'0':
        return k+1
    if t[k] == 's':
        return stop(t,k+1)
    if t[k] == '+':
        return stop(t,stop(t,k+1))
    raise ValueError(t)


def inst(t, env):
    return ''.join(env.get(ch,ch) for ch in t)


def ax(side):
    if side == 'R':
        return (('+x0','x'), ('+xsy','s+xy'))
    return (('+0x','x'), ('+sxy','s+xy'))


def match(t, lhs):
    env = {}
    j = 0
    for ch in lhs:
        if j >= len(t):
            return None
        if ch in VARS:
            k = stop(t,j)
            if env.setdefault(ch,t[j:k]) != t[j:k]:
                return None
            j = k
        elif t[j] == ch:
            j += 1
        else:
            return None
    return env if j == len(t) else None


def moves(t, rules, ih):
    EFFORT['expanded'] += 1
    for i in range(len(t)):
        j = stop(t,i)
        sub = t[i:j]
        for r,(l,h) in enumerate(rules):
            EFFORT['matches_tried'] += 1
            env = match(sub,l)
            if env is not None:
                yield t[:i]+inst(h,env)+t[j:], (i,r,env)
        if ih:
            EFFORT['matches_tried'] += 1
        if ih and sub == ih[0]:
            yield t[:i]+ih[1]+t[j:], (i,-1,{})


def follow(t, steps, rules, ih):
    """Replay the given proof, without invoking the search or matcher."""
    for i,k,env in steps:
        assert 0 <= i < len(t)
        if k == -1:
            assert ih is not None and not env
            before, after = ih
        else:
            assert 0 <= k < len(rules)
            l,h = rules[k]
            assert set(env) == set(l).intersection(VARS)
            assert all(stop(v) == len(v) for v in env.values())
            before,after = inst(l,env),inst(h,env)
        assert t[i:stop(t,i)] == before
        t = t[:i]+after+t[i+len(before):]
    return t


def obligations(goal, variable):
    if variable is None:
        return [(goal,None)]
    assert variable in VARS and variable in ''.join(goal)
    base,step = [tuple(inst(t,{variable:v}) for t in goal)
                 for v in ['0','s'+variable]]
    return [(base,None),(step,goal)]


def replay(goal, proof, rules):
    assert all(stop(t)==len(t) for t in goal)
    v,parts = proof
    obs = obligations(goal,v)
    assert len(parts)==len(obs)
    for ((a,b),ih),(lhs,rhs) in zip(obs,parts):
        assert follow(a,lhs,rules,ih) == follow(b,rhs,rules,ih)
    return sum(len(p)+len(q) for p,q in parts)


def closure(t,rules,ih,budget):
    paths = {t:[]}
    queue = deque([t])
    while queue:
        u = queue.popleft()
        if len(paths[u]) >= budget:
            continue
        for v,token in moves(u,rules,ih):
            if v not in paths:
                paths[v] = paths[u]+[token]
                queue.append(v)
    return paths


def join(goal,rules,ih,budget=8):
    left,right = [closure(t,rules,ih,budget) for t in goal]
    shared = left.keys() & right.keys()
    if not shared:
        return None
    cost, z = min((len(left[t])+len(right[t]),t) for t in shared)
    return (left[z],right[z]) if cost <= budget else None


def prove(goal,rules):
    good = []
    for var in [None]+[v for v in VARS if v in ''.join(goal)]:
        parts = []
        for eq,ih in obligations(goal,var):
            part = join(eq,rules,ih)
            if part is None:
                break
            parts.append(part)
        else:
            proof = (var,parts)
            good.append((replay(goal,proof,rules),proof))
    if good:
        return min(good,key=lambda item:item[0])[1]


def priority(t):
    # (addition nodes, sum of the number of + ancestors of each s)
    depth = sum(t[i:stop(t,i)].count('s') for i,ch in enumerate(t) if ch=='+')
    return t.count('+'),depth


def orient(a,b):
    if priority(a)==priority(b):
        return None
    if priority(a)<priority(b):
        a,b = b,a
    order = dict.fromkeys(ch for ch in a if ch in VARS)
    names = dict(zip(order,VARS))
    return inst(a,names),inst(b,names)


@lru_cache(None)
def templates(k):
    if k==1:
        return tuple('0xy')
    out = ['s'+t for t in templates(k-1)]
    for i in range(1,k-1):
        out.extend('+'+a+b for a in templates(i) for b in templates(k-1-i))
    return tuple(out)


def library(limit):
    groups = {}
    for k in range(1,limit+1):
        for t in templates(k):
            sig = (t.count('x'),t.count('y'),t.count('s'))
            if max(sig[:2])==1:
                groups.setdefault(sig,[]).append(t)
    out = {orient(a,b) for ts in groups.values()
           for a,b in itertools.combinations(ts,2)}
    out.discard(None)
    return sorted(out,key=lambda e:(max(map(len,e)),e))


def mine(goal,rules,ordered=True):
    # Try one induction variable. Reduce each branch until the first
    # available forward step no longer exists. Abstract the discrepancies.
    def reduce(t,ih):
        for _ in range(9):
            action = next(moves(t,rules,ih),None)
            if action is None:
                return t
            t = action[0]
        raise ValueError('residual reduction exceeded its budget')
    # The original y-first policy depends on variable names.
    # Prefer the base case that unlocks the left side of the written goal.
    variables = [v for v in reversed(VARS) if v in ''.join(goal)]
    if ordered:
        def enabled(v):
            t = inst(goal[0],{v:'0'})
            for lhs,_ in rules:
                EFFORT['matches_tried'] += 1
                if match(t,lhs) is not None:
                    return True
            return False
        variables.sort(key=lambda v:not enabled(v))
    attempts = []
    for v in variables:
        candidates = []
        for eq,ih in obligations(goal,v):
            a,b = [reduce(t,ih) for t in eq]
            if a!=b:
                lemma = orient(a,b)
                if lemma and lemma not in candidates:
                    candidates.append(lemma)
        attempts.append(tuple(candidates))
        certs = [prove(l,rules) for l in candidates]
        if all(certs):
            proof = prove(goal,rules+tuple(candidates))
            if proof:
                return candidates,certs,proof,attempts
    raise ValueError('no proof')


def solve_induction(side,limit=5):
    goal = ('+xy','+yx')
    rules = ax(side)
    EFFORT.clear()
    assert prove(goal,rules) is None
    print(side,'initial failed attempt',dict(EFFORT))
    for g in [goal,goal[::-1]]:
        for key in [False,True]:
            EFFORT.clear()
            lemmas,certs,proof,trials = mine(g,rules,key)
            print(side,g,'exposure' if key else 'y-first','pairs',len(trials),
                  'effort',dict(EFFORT))
            assert len(trials)==(1 if key or (side=='R')==(g==goal) else 2)
    lemmas,certs,proof,_ = mine(goal,rules)
    assert len(lemmas)==2 and set(lemmas)<=set(library(4))
    sizes = [replay(l,p,rules) for l,p in zip(lemmas,certs)]
    sizes.append(replay(goal,proof,rules+tuple(lemmas)))
    assert sizes == [3,5,5]
    print('induction',side, 'new:',lemmas,'proof steps',sizes,
          'variables',[p[0] for p in certs+[proof]])
    for k in range(4,limit+1):
        pool = library(k)
        ok = [l for l in pool if prove(l,rules)]
        assert not any(prove(goal,rules+(l,)) for l in ok)
        if k <= 6:
            wins = [ls for ls in itertools.combinations(ok,2)
                    if prove(goal,rules+ls)]
            assert any(set(ls)==set(lemmas) for ls in wins)
            pair_count = len(wins)
            assert pair_count == 1
        else:
            pair_count = 'not enumerated'
        print('cap',k,'proposed',len(pool),'proved',len(ok),
              'winning singletons 0; winning pairs',pair_count)
    # Independent transfer: no commutativity rule and no further induction.
    for k in [0,1,2,3,8,32,100]:
        bar = 's'*k+'0'
        pair = ('+'+bar+'z', '+z'+bar)
        steps = join(pair,rules+tuple(lemmas),None,2*k+2)
        assert steps and replay(pair,(None,[steps]),rules+tuple(lemmas))==2*k+2
    print('transfer k=0,1,2,3,8,32,100 passed')
    # A missing hypothesis, or a wrong base-case equality, must fail replay.
    for bogus in [('x','sy'),('x','y')]:
        try:
            replay(bogus,proof,rules+tuple(lemmas))
        except AssertionError:
            pass
        else:
            raise AssertionError('accepted a corrupted goal')
    reuse(side,lemmas)
    for n in (1,2,3,4,7,8,12,13,31,32,50,64,100):
        spent, symbols = compile_blocks(side,lemmas,certs,n)
        if n==100:
            print(side,'n=100 checked cost',spent,'block statement symbols',symbols)
    return lemmas,certs,proof


# ----- The unit-cost metric after proving and caching the two rules -----

def tree_score(t):
    """Value, right potential, left potential, two-sided potential."""
    if not t:
        return 0,0,0,0
    if len(t)==1:
        n,r,l,b = tree_score(t[0])
        return n+1,r,l,b
    x,r,l,b = tree_score(t[0])
    y,R,L,B = tree_score(t[1])
    return x+y, r+R+1+y, l+L+1+x, b+B+1+min(x,y)


def mirror(t):
    return tuple(mirror(x) for x in reversed(t))


def score_tests(terms):
    # Enumerate native forward steps in all three calculi, including
    # all choices of positions. Do not use the potentials for the search.
    @lru_cache(None)
    def min_steps(t,side):
        edges = set()
        if 'R' in side:
            edges.update(tree_steps(t))
        if 'L' in side:
            edges.update(mirror(a) for a in tree_steps(mirror(t)))
        if not edges:
            assert len(t)==0 or len(t)==1
            return 0
        return 1+min(min_steps(x,side) for x in edges)
    for t in terms:
        _,dr,dl,db = tree_score(t)
        assert (dr,dl,db)==tuple(min_steps(t,i) for i in ('R','L','RL'))
        assert rank(encode(t))==dr
    print('normalization potentials checked:',len(terms)*3)
    min_steps.cache_clear()


def reuse(side,proved):
    rules = ax(side)
    assert set(proved)==set(ax('L' if side=='R' else 'R'))
    for n in [1,2,3,4,5,6,10,12,20,50,100]:
        t = 's0'
        for _ in range(n):
            t = ('+s0'+t if side=='R' else '+'+t+'s0')
        target = 's'*(n+1)+'0'
        # First verify the exact trace for the long and short reductions.
        # Select the first rule at the outer node; then search under s.
        for extended in [False, True]:
            available = (tuple(proved)+rules) if extended else rules
            u,trace = t,[]
            while u!=target:
                start = len(u)-len(u.lstrip('s'))
                # Skip leading s's. Try the outer node first; if it cannot
                # fire, scan the remaining positions as usual.
                v, (i,k,env) = next(moves(u[start:],available,None))
                trace.append((i+start,k,env))
                u = u[:start]+v
            expect = 2*n if extended else n*(n+3)//2
            assert len(trace)==expect and follow(t,trace,available,None)==target
        if side=='R' and n in (5,6,12,100):
            print('reuse n',n,'base',n*(n+3)//2,'with lemmas',2*n)


def compile_blocks(side, lemmas, certs, n):
    """Compile F^(2^j)(z)=s^(2^j)(z) explicitly, not as assumed rules."""
    def power(k,t):
        if side=='R':
            return '+s0'*k+t
        return '+'*k+t+'s0'*k

    rules = ax(side)
    spent = 0
    for lemma,cert in zip(lemmas,certs):
        spent += replay(lemma,cert,rules) + int(cert[0] is not None)
    assert spent == 10
    rules += tuple(lemmas)
    # Binary decomposition of n. The block proofs have no induction.
    blocks = []
    for j in range(n.bit_length()):
        k = 1<<j
        start = power(k,'z')
        goal = (start,'s'*k+'z')
        if j==0:
            # Index 3 is the learned successor rule, 2 the learned zero rule.
            env = {'x':'0','y':'z'} if side=='R' else {'x':'z','y':'0'}
            path = [(0,3,env),(1,2,{'x':'z'})]
        else:
            half = k//2
            last = len(rules)-1
            path = [(0,last,{'z':power(half,'z')}),(half,last,{'z':'z'})]
        spent += replay(goal,(None,[(path,[])]),rules)
        rules += (goal,)
        blocks.append(goal)
    left = n
    path = []
    for j in reversed(range(n.bit_length())):
        k = 1<<j
        if left>=k:
            path.append((n-left,4+j,{'z':power(left-k,'s0')}))
            left -= k
    goal = (power(n,'s0'),'s'*(n+1)+'0')
    spent += replay(goal,(None,[(path,[])]),rules)
    assert spent==10+2*n.bit_length()+bin(n).count('1')
    return spent, sum(len(a)+len(b) for a,b in blocks)


def generalization(side):
    # Keep the proof search unchanged. Test all 132 ordered distinct pairs
    # of parenthesized sums containing x,y,z once per side.
    rules = ax(side)
    learned = tuple(mine(('+xy','+yx'),rules)[0])
    terms = [w for a,b,c in itertools.permutations(VARS[:3])
             for w in ('++'+a+b+c,'+'+a+'+'+b+c)]
    for label,available,adaptive in [('raw',rules,False),('mine',rules,True),
                                      ('reuse',rules+learned,False),
                                      ('reuse+mine',rules+learned,True)]:
        count = Counter()
        EFFORT.clear()
        for goal in itertools.permutations(terms,2):
            if prove(goal,available):
                count['direct'] += 1
            elif adaptive:
                try:
                    mine(goal,available)
                    count['learned'] += 1
                except ValueError as error:
                    if str(error)!='no proof':
                        raise
                    count['failed'] += 1
            else:
                count['failed'] += 1
        assert sum(count.values())==132
        print(side,label,dict(count),'total matching attempts',EFFORT['matches_tried'])


# ----- Follow-up: exact distance in chains of one-induction proofs -----
# Work only with fully parenthesized sums, one occurrence per variable.
@lru_cache(None)
def shapes(labels):
    if len(labels)==1:
        return (labels,)
    return tuple('+'+a+b for i in range(1,len(labels))
                 for a in shapes(labels[:i]) for b in shapes(labels[i:]))


def prune(t,keep):
    if len(t)==1:
        return t if t in keep else ''
    k = stop(t,1)
    a,b = prune(t[1:k],keep),prune(t[k:],keep)
    return '+'+a+b if a and b else a+b


def one_induction(pair,v,rules):
    # The base prunes v on both sides. In the step bubble the
    # successor to the root. Only then use the induction hypothesis.
    branches = []
    for (a,b),ih in obligations(pair,v):
        paths = []
        for t in [a,b]:
            path = []
            while True:
                z = next(moves(t,rules,None),None)
                if z is None:
                    break
                t,token = z
                path.append(token)
            paths.append(path)
        if ih:
            paths[0].append((1,-1,{}))
        branches.append(tuple(paths))
    return replay(pair,(v,branches),rules)


def tree_test(n,rules):
    labels = VARS[:n]
    ts = [t for p in itertools.permutations(labels)
          for t in shapes(''.join(p))]
    adj = [set() for t in ts]
    verified = 0
    for v in labels:
        buckets = {}
        for i,t in enumerate(ts):
            buckets.setdefault(prune(t,labels.replace(v,'')),[]).append(i)
        for group in buckets.values():
            for a,b in itertools.combinations(group,2):
                if b not in adj[a]:
                    one_induction((ts[a],ts[b]),v,rules)
                    one_induction((ts[b],ts[a]),v,rules)
                    verified += 2
                    adj[a].add(b)
                    adj[b].add(a)
    # All leaf subsets in descending order of size. Encode the set
    # of possible agreeing destinations for each subset as a bitset.
    classes = []
    for k in range(n,0,-1):
        for keep in itertools.combinations(labels,k):
            key = [prune(t,keep) for t in ts]
            sets = {}
            for i,u in enumerate(key):
                sets[u] = sets.get(u,0) | 1<<i
            classes.append((n-k,[sets[u] for u in key]))
    hist = Counter()
    for src in range(len(ts)):
        # Graph BFS only uses direct admissible induction edges.
        layers = [0]*n
        seen = {src}
        front = {src}
        d = 0
        while front:
            layers[d] = sum(1<<i for i in front)
            hist[d] += len(front)
            front = set().union(*(adj[u] for u in front))-seen
            seen.update(front)
            d += 1
        assert len(seen)==len(ts)
        # Independently group destinations by largest agreement subset.
        prediction, covered = [0]*n,0
        for j,groups in classes:
            prediction[j] |= groups[src] & ~covered
            covered |= groups[src]
        assert prediction==layers
    assert verified==hist[1]
    del hist[0]
    print('tree n',n,'terms',len(ts),'ordered pairs',sum(hist.values()),
          'proofs replayed',verified,'distances',dict(sorted(hist.items())))


def run(limit, cap):
    for x,y in [('(s)s','ss'), ('s()', '()s'), ('((s)s)s','(s)(s)s')]:
        d,p,cells = geodesic(x,y)
        assert verify(p,x,y)
        print('distance',d, 'proof',p)
    print('n   A(states,edges)  B(states,edges)   C(states,edges)')
    for n in (1,4,6,8,10,12):
        a,b,c = grow(n)
        ra,rb,rc = [reachable(q) for q in (a,b,c)]
        assert ra == (2**n,n*2**(n-1)) and rb == (n+1,n*(n+1)//2)
        assert rc == (3**n,2*n*3**(n-1))
        assert rank(a)==rank(b)==n and rank(c)==2*n
        assert geodesic(a,b)[0]==2*(n-1)
        print(n,ra,rb,rc,flush=True)
    exhaust(limit)
    extra_tests()
    for side in ('R','L'):
        solved = solve_induction(side,cap)
        generalization(side)
        if side=='R':
            for n in range(2,6):
                tree_test(n,ax(side)+tuple(solved[0]))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cap',type=int,default=5,choices=[4,5,6])
    parser.add_argument('--limit',type=int,default=8)
    parser.add_argument('--path',nargs=2,metavar=('LEFT','RIGHT'))
    args = parser.parse_args()
    if args.path:
        d, p, cells = geodesic(*args.path)
        if p is not None:
            assert verify(p,*args.path)
        print('distance',d,'DP cells',cells,'path',p)
    else:
        run(args.limit,args.cap)
