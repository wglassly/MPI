"""Exact finite decision-tree audits. Run with Python 3.9+; no packages.

An answer is a pair (fee, set of worlds accepting it). Sets are bitsets.
Each binary question is the set of worlds where the reply is true.
A leaf may stop before the input is identified. The DP explores all
informative questions at each reachable information state.
"""
from functools import lru_cache
from math import inf


def optimum(worlds, questions, answers, cap=None):
    """cap=None minimizes worst path (queries + fee). Otherwise minimize
    worst queries, requiring a fee <= cap on every path."""
    eligible = sorted((price if cap is None else 0, mask)
                      for price, mask in answers if cap is None or price <= cap)
    @lru_cache(None)
    def solve(state):
        best = next((p for p, mask in eligible if state & mask == state), inf)
        for yes in questions:
            right = state & yes
            if not right or right == state:
                continue
            left = state ^ right
            best = min(best, 1 + max(solve(left), solve(right)))
        return best
    return solve(worlds)


def cube(n):
    size = 1 << n
    return (1 << size) - 1, [
        sum(1 << w for w in range(size) if w >> i & 1) for i in range(n)
    ]


def tradeoff(k, mode):
    worlds, tests = cube(2*k+1)
    by_output = {}
    for w in range(1 << (2*k+1)):
        bit = w & 1
        for long in (False, True):
            if long:
                need = k if mode == bit else 0
            else:
                need = k if bit else 2*k
            key = long, w & ((1 << (need+1))-1)
            by_output[key] = by_output.get(key, 0) | (1 << w)
    answers = [(k+1 if long else 1, mask)
               for (long, _), mask in by_output.items()]
    args = worlds, tests, answers
    # Only fees that actually occur can be breakpoints.
    d1, d2 = [optimum(*args, cap=l) for l in (1, k+1)]
    return d1, d2, min(d1+1, d2+k+1), optimum(*args)


def avoid(m):
    worlds, tests = cube(2*m)
    mask = (1 << m)-1
    answers = [0]*4
    for w in range(1 << (2*m)):
        excluded = 2*int((w & mask) == mask) + int((w >> m) == mask)
        for i in range(4):
            if i != excluded:
                answers[i] |= 1 << w
    for prefix in range(1 << m):
        state = sum(1 << (prefix + (j << m)) for j in range(1 << m))
        assert sum(bool(state & a) for a in answers) == 4
        assert sum(state & a == state for a in answers) == 2
    return optimum(worlds, tests, [(1, a) for a in answers], cap=1)


def run():
    print("k mode D(1) D(k+1) separate_caps path_cost")
    for k in range(1, 5):
        for mode in (0, 1):
            values = tradeoff(k, mode)
            assert values == (2*k+1, k+1, 2*k+2, k+2 if mode else 2*k+2)
            print(k, 'AB'[mode], *values)
    for m in range(1, 5):
        assert avoid(m) == m
        w, tests = cube(m)
        assert optimum(w, tests, [(1, 1 << i) for i in range(1 << m)], 1) == m
    for n in range(1, 12):
        worlds = (1 << n)-1
        tests = [1 << i for i in range(n)]
        answers = [(1, t) for t in tests]+[(2, worlds)]
        assert optimum(worlds, tests, answers, 1) == n-1
        assert optimum(worlds, tests, answers, 2) == 0
    print("PASS: tradeoffs, avoidance, words, one-hot with public fallback.")


if __name__ == "__main__":
    run()
