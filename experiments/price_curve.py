"""Check the common price formula against finite optimization on both sides."""
from fractions import Fraction
from itertools import product
from math import log2

from dfa_prices import optimum


def curve(rows, price):
    return sum(w * min(price, z) for w, z in rows)


def check(rows, price, cost):
    assert curve(rows, price) == cost
    assert curve(rows, price+1)-cost == sum(w for w, z in rows if z > price)


def grammar():
    # Three equiprobable streams, three independently obtainable blocks.
    count = 0
    for streams in product(range(8), repeat=3):
        for sizes in ((1, 1, 1), (1, 3, 2)):
            work = [sum(w for i, w in enumerate(sizes) if mask >> i & 1)
                    for mask in range(8)]
            rows = [(w, sum(s >> i & 1 for s in streams)) for i, w in enumerate(sizes)]
            for price in range(4):
                best = min(price*work[early] + sum(work[s & ~early] for s in streams)
                           for early in range(8))
                check(rows, price, best)
                count += 1
    return count


def digits():
    count = 0
    for b, price, fee in product(range(2, 10), (1, 3), range(1, 16)):
        for t, cost in enumerate(optimum(b, price, fee)):
            rows = [(1, j*price) for j in range(max(2, b-t+1), b+1)]
            check(rows, fee, cost)
            count += 1
    return count


def midpoint():
    """Compute all radices from the schedule, in exact purchase units."""
    s, d, m = 64, 2, 64
    a = (s//8).bit_length()-1
    rows = []
    for h in range(1, a+1):
        b = 2**h
        remaining = m
        row = []
        for _ in range(d * (2**a) * (a//h)):
            t = min(remaining, b//2)
            remaining -= t
            row.extend((Fraction(1, b), j) for j in range(b-t+1, b+1))
        rows.append(row)
    grid = [[curve(row, r) for row in rows] for r in (5, 6, 7)]
    assert grid == [[48, 28, 40], [48, 28, 46], [48, 28, 50]]
    left, mid, right = map(max, grid)
    assert 2*mid < left+right


def packing():
    # Compute the entire family of radix choices, without choosing h from r.
    count = 0
    for s in (16, 31, 32, 72, 127, 128, 300, 1024):
        a = (s//8).bit_length()-1
        n = 2**a
        for r, m in product((1, 1.5, 2, 3, 7, s/2, s), (1, s, 10*s, s*s*3)):
            bounds = []
            for h in range(1, a+1):
                b = 2**h
                digits = 2*n*(a//h)
                full, end = divmod(min(m, digits*(b//2)), b//2)
                rows = [(Fraction(full + (j < end), b), b-j) for j in range(b//2)]
                bounds.append(curve(rows, Fraction(r)))
            target = min(m, 2*s*r*log2(s)/log2(1+r))
            assert target/10240 <= max(bounds) <= m
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    midpoint()
    print("PASS midpoint and price curves:", grammar(), "grammar,", digits(), "digit,", packing(), "DFA packings")
