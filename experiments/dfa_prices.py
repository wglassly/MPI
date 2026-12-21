#!/usr/bin/env python3
"""Independent finite checks for MPI-DFA-Prices.md. Only the standard library."""
from functools import lru_cache
from itertools import product
from math import isqrt
from random import Random

from verified_dfa import Channel, candidates, machine


def parameters(s, r):
    assert 16 <= s and 1 <= r <= s
    a = (s//8).bit_length()-1
    h = max(1, min(a, r.bit_length()-1))
    return a, h, a//h


def packed(d, a, h, digits, entries):
    """Selector, radix shift register, bit matcher and dead state."""
    n, b = 1 << a, 1 << h
    bank = 2*n-1
    matcher = bank+b**digits   # register C_j is matcher + j, C_0 is dead
    dead = matcher
    count = matcher+2*b
    assert len(entries) == n*d
    edges = []
    for i in range(n-1):
        edges.extend([2*i+1, 2*i+2]+[dead]*(d-2))
    edges.extend(bank+v for v in entries)
    for value in range(b**digits):
        edges.extend([bank+value//b, matcher+b+value%b]+[dead]*(d-2))
    for j in range(2*b):
        edges.extend(matcher+j//2 if j > 1 and c == j%2 else dead for c in range(d))
    assert len(edges) == d*count and max(edges) < count
    return count, machine(edges, [int(i == matcher+1) for i in range(count)], d)


def little(i, length):
    return tuple((i >> j) & 1 for j in range(length))


def route(d, a, h, digits, w):
    """Return a constant bit, or a single equality (entry, digit, value)."""
    if len(w) <= a or any(c > 1 for c in w[:a]):
        return 0
    row = sum(c << j for j, c in enumerate(reversed(w[:a])))
    suffix = w[a+1:]
    j = 0
    while j < len(suffix) and suffix[j] == 0:
        j += 1
    if len(suffix) != j+1+h or suffix[j] != 1 or any(c > 1 for c in suffix[j+1:]):
        return 0
    value = sum(c << z for z, c in enumerate(suffix[j+1:]))
    if j >= digits:
        return int(value == 0)
    return row*d+w[a], j, value


def test_decoder():
    rng = Random(3361)
    shapes = [(16, 2, 1), (73, 3, 2), (128, 2, 4), (257, 3, 9),
              (512, 2, 32), (1024, 3, 7), (2048, 2, 2048)]
    trials = 0
    for s, d, r in shapes:
        a, h, digits = parameters(s, r)
        n, b = 1 << a, 1 << h
        entries = [rng.randrange(b**digits) for _ in range(n*d)]
        count, f = packed(d, a, h, digits, entries)
        assert count <= s and b <= 2*r and 16*b >= r
        def verify(w):
            address = route(d, a, h, digits, w)
            result = address
            if isinstance(address, tuple):
                i, j, v = address
                result = int(entries[i]//(b**j) % b == v)
            assert f(w) == result
        for i, j, v in product(range(n*d), range(digits), range(b)):
            w = little(i//d, a)[::-1]+(i%d,)+(0,)*j+(1,)+little(v, h)
            assert route(d, a, h, digits, w) == (i, j, v)
            verify(w)
            trials += 1
        for _ in range(2000):
            verify(tuple(rng.randrange(d) for _ in range(rng.randrange(35))))
            trials += 1
    print("PASS packed decoder, witness and off-stream words", trials)


def optimum(b, p, f):
    """Exact total over uniform digit values, with the full schedule public.
    Enumerate every informative probe and both guesses at every information set.
    The next request tests equality to j. No sampling or floating point.
    """
    @lru_cache(None)
    def solve(mask, j, end):
        n = mask.bit_count()
        if j == end or n <= 1:
            return 0
        if not mask & (1 << j):
            return solve(mask, j+1, end)  # the answer is already known
        no = mask ^ (1 << j)
        # Yes identifies the hidden value, so no further expenditure is needed.
        choices = [mistakes*f + solve(no, j+1, end) for mistakes in (1, n-1)]
        for i in range(b):
            if mask & (1 << i):
                choices.append(p*n + solve(mask ^ (1 << i), j, end))
        return min(choices)
    return [solve((1 << b)-1, 0, t) for t in range(b+1)]


def test_game():
    totals = 0
    for b in range(2, 13):
        for p, f in product((1, 2, 5), (1, 2, 3, 5, 8, 12, 23, 100)):
            costs = optimum(b, p, f)
            for t, bill in enumerate(costs):
                assert bill >= min(t, b//2) * min((b//2)*p, f)
                # Stronger value for the ordered distinct equality tests.
                assert bill == sum(min(p*i, f) for i in range(max(2, b-t+1), b+1))
                totals += 1
    print("PASS exact adaptive one-digit optima", totals)


def price_vote(d, r, channel, words):
    """Integer r. Use the true labels also for simulating the unthrottled policy."""
    cap, pool, raw, extra = 1, [], 0, 0
    scale = 2*(1+isqrt(r-1))
    for time, word in enumerate(words, 1):
        if not pool:
            pool = list(candidates(cap, d))
            cap *= 2
        answers = [f(word) for f in pool]
        ones = sum(answers)
        predict = int(ones*2 > len(answers))
        buy = scale*min(ones, len(answers)-ones) >= len(answers)
        spent = channel.probes + r*channel.misses
        guard = not buy and spent+r > 2*time
        if buy or guard:
            guess = channel.member(word)
            extra += int(guard)
        else:
            guess = predict
        ok = channel.check(word, guess)
        truth = guess if ok else channel.member(word)
        raw += 1 if buy else r*int(predict != truth)
        pool = [f for f, y in zip(pool, answers) if y == truth]
        bill = channel.probes+r*channel.misses
        assert bill <= 2*time and bill <= raw+extra and extra <= raw+r
        yield truth


def test_policy():
    words = [w for j in range(6) for w in product((0, 1), repeat=j)]
    rng = Random(569)
    for f in candidates(2, 2):
        rng.shuffle(words)
        for r in (1, 2, 3, 4, 7, 15, 64):
            channel = Channel(f)
            assert list(price_vote(2, r, channel, words)) == list(map(f, words))
    print("PASS guarded vote on 64 machines at seven prices")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    test_decoder()
    test_game()
    test_policy()
