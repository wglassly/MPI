#!/usr/bin/env python3
"""Finite checks of MPI-Verified-Learning.md. No state bound enters either learner."""
from itertools import product
from random import Random


class Channel:
    def __init__(self, f):
        self.target = f
        self.cache = {}
        self.probes = self.misses = self.requests = 0

    def check(self, w, guess):
        self.requests += 1
        correct = self.target(w) == guess
        self.misses += int(not correct)
        # Each rejection triggers one charged fallback. An acceptance
        # confirms the submitted value. Both are safe to cache.
        self.cache[w] = guess if correct else self.target(w)
        return correct

    def member(self, w):
        if w not in self.cache:
            self.probes += 1
            self.cache[w] = self.target(w)
        return self.cache[w]


def machine(transitions, outputs, d):
    def run(w):
        s = 0
        for c in w:
            s = transitions[d*s+c]
        return outputs[s]
    return run


def candidates(r, d):
    for t in product(range(r), repeat=d*r):
        for y in product(range(2), repeat=r):
            yield machine(t, y, d)


def halve(d, channel, stream):
    r = 1
    pool = []
    for w in stream:
        if not pool:
            pool = list(candidates(r, d))
            r *= 2
        guesses = [f(w) for f in pool]
        y = int(2*sum(guesses) > len(pool))
        ok = channel.check(w, y)
        truth = y if ok else channel.member(w)
        pool = [f for f, z in zip(pool, guesses) if z == truth]
        yield truth


def table(d, channel, stream):
    """Closed table with one representative per row. No equivalence oracle."""
    reps, suffixes = [()], [()]

    def row(u):
        return tuple(channel.member(u+e) for e in suffixes)

    def close():
        index = {row(u): u for u in reps}
        assert len(index) == len(reps)
        edges = {}
        i = 0
        while i < len(reps):
            u = reps[i]
            for c in range(d):
                v = u+(c,)
                z = row(v)
                if z not in index:
                    reps.append(v)
                    index[z] = v
                edges[u, c] = index[z]
            i += 1
        return edges

    edges = None
    for w in stream:
        if edges is None:
            edges = close()
        path = [()]
        for c in w:
            path.append(edges[path[-1], c])
        prediction = channel.member(path[-1])
        if channel.check(w, prediction):
            yield prediction
            continue
        truth = channel.member(w)
        yield truth
        # Maintain unequal endpoints, even for non-monotone sequences.
        left, right, first = 0, len(w), truth
        while right-left > 1:
            mid = (left+right)//2
            if channel.member(path[mid]+w[mid:]) == first:
                left = mid
            else:
                right = mid
        e = w[right:]
        assert e not in suffixes
        suffixes.append(e)
        before = len(reps)
        edges = close()
        assert len(reps) > before


def witness(d, k, entries):
    """Explicit selector tree followed by a shared shift decoder."""
    n = 1 << k
    assert len(entries) == n*d
    start = 2*n-1
    edges = []
    for v in range(n-1):
        edges.extend([2*v+1, 2*v+2]+[start]*(d-2))
    edges.extend(start+j for j in entries)
    for j in range(n):
        edges.extend([start+(j >> 1)]+[start]*(d-1))
    assert len(edges) == (3*n-1)*d
    return machine(edges, [0]*start+[j % 2 for j in range(n)], d)


def index_words(d, k):
    return [u+(c,)+(0,)*j for u in product((0, 1), repeat=k)
            for c in range(d) for j in range(k)]


def run(learner, f, d, states, words):
    channel = Channel(f)
    assert list(learner(d, channel, words)) == list(map(f, words))
    assert channel.requests == len(words)
    if learner == table:
        assert channel.misses < states
        log = (max(1, max(map(len, words), default=0))-1).bit_length()
        assert channel.probes <= (d+1)*states**2 + (states-1)*log
    else:
        assert not channel.probes
        r, bound = 1, 0
        while True:
            bound += (r**(r*d)*2**r).bit_length()
            if r >= states:
                break
            r *= 2
        assert channel.misses <= min(bound, len(words))
    return channel.misses, channel.probes


def audit():
    rng = Random(1771)
    short = [w for j in range(7) for w in product(range(2), repeat=j)]
    for f in candidates(2, 2):
        rng.shuffle(short)
        for solver in halve, table:
            run(solver, f, 2, 2, short)
    for d, k in [(2, 1), (2, 2), (3, 3), (4, 5), (2, 6)]:
        n = 1 << k
        ws = index_words(d, k)
        assert len(set(ws)) == len(ws) == d*k*n
        tables = (product(range(n), repeat=d*n) if k <= 2 else
                  [[rng.randrange(n) for _ in range(n*d)] for _ in range(12)])
        count = 0
        for entries in tables:
            f = witness(d, k, entries)
            assert list(map(f, ws)) == [(j >> l) & 1 for j in entries for l in range(k)]
            count += 1
            if count <= 16:
                stream = ws.copy()
                rng.shuffle(stream)
                stream += [tuple(rng.randrange(d) for _ in range(rng.randrange(100)))
                           for _ in range(60)]
                run(table, f, d, 3*n-1, stream+ws)
        print(f"PASS selector d={d}, k={k}, bits={len(ws)}, tables={count}")
    for s in (1, 3, 7, 15, 26):
        for d in (2, 3):
            for _ in range(10):
                f = machine([rng.randrange(s) for _ in range(d*s)],
                            [rng.randrange(5) for _ in range(s)], d)
                stream = [tuple(rng.randrange(d) for _ in range(rng.randrange(1, 300)))
                          for _ in range(150)]
                run(table, f, d, s, stream)
    print("PASS 64 binary two-state machines and 100 random five-output machines")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    audit()
