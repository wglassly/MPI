"""Exact independent checks for the two polynomial devices. Python 3.10+."""
from fractions import Fraction
from functools import lru_cache
from itertools import product


def insert(rows, vector):
    """Append a new pivot iff this measurement increases rational row rank."""
    v = list(map(Fraction, vector))
    for pivot, row in rows:
        if v[pivot]:
            v = [x - v[pivot] * y for x, y in zip(v, row)]
    for i, x in enumerate(v):
        if x:
            rows.append((i, [y / x for y in v]))
            return 1
    return 0


def verify(k, d):
    def vector(side, t):
        return [t**j if side == w else 0 for w in range(2) for j in range(k + d)]

    @lru_cache(None)
    def cost(owner, seq):
        rows = []
        for i in range(d):
            assert insert(rows, vector(owner, -i - 1)) == 1
        return sum(insert(rows, vector(*q)) for q in seq)

    trials = 0
    alphabet = list(product(range(2), range(3)))
    for n in range(6):
        for word in product(alphabet, repeat=n):
            x, y = [cost(i, word) for i in range(2)]
            if n <= k:
                assert x == y
            for c in (0, 1, 3):
                base = d + n * c
                ratio = Fraction(base + max(x, y), base + min(x, y))
                assert ratio <= 1 + Fraction(min(d, max(n - k, 0)), base + k)
            trials += 1
    for n in range(35):
        word = tuple((0, i) for i in range(n))
        x, y = [cost(i, word) for i in range(2)]
        assert x == min(n, k) and y == min(n, k + d)
        if k == 2 and n in (2, 3, 6, 20):
            print("n, x, y, full ratio", n, x, y, Fraction(d + n + y, d + n + x))
    return trials


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this test.")
    count = sum(verify(k, d) for k, d in [(1, 3), (2, 4), (3, 2)])
    print(count, "mixed streams and 105 extremal prefixes verified")
