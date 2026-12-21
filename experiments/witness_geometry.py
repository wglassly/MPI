"""Exact finite checks for Sections 7 and 9, using only rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations, product


def crossings(lines):
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d:
            yield F(c-a, b-d)


def law_line(row):
    """p is the probability of the second world."""
    return row[0], row[1]-row[0]


def mix(row, p):
    return row[0]*(1-p) + row[1]*p


def bounds(rows):
    # Optimize the lower envelope over laws, and independently minimize
    # the upper envelope over action probabilities for a two-action game.
    ps = {F(0), F(1)} | {p for p in crossings(list(map(law_line, rows))) if 0 < p < 1}
    dual = {p: min(mix(row, p) for row in rows) for p in ps}
    value = max(dual.values())
    cols = list(zip(*rows))
    qs = {F(0), F(1)} | {p for p in crossings(list(map(law_line, cols))) if 0 < p < 1}
    assert value == min(max(mix(col, q) for col in cols) for q in qs)
    active = [p for p in ps if dual[p] == value]
    return value, min(active), max(active)


def attribution():
    assert bounds(((1, 1), (1, 3))) == (1, 0, 1)
    assert [(3-mix((1, 3), p), mix((1, 3), p)-1)
            for p in (0, F(1, 2), 1)] == [(2, 0), (1, 1), (0, 2)]
    count = 0
    for a, b, c, d in product(range(4), repeat=4):
        rows = ((a, b), (c, d))
        v, lo, hi = bounds(rows)
        for q in (0, F(1, 3), 1):
            agent = tuple(mix(col, q) for col in zip(*rows))
            lower, upper = sorted(mix(agent, p)-v for p in (lo, hi))
            assert 0 <= lower <= upper <= max(agent)-v
            # One-sided slopes of min_policy max_law (cost + t * agent).
            # For integer payoffs 0..3, distinct vertex values differ by
            # at least 1/36 (denominators <= 6). 3/256 is smaller.
            for t, endpoint in ((F(-1, 256), lower), (F(1, 256), upper)):
                moved = tuple(tuple(x+t*y for x, y in zip(row, agent)) for row in rows)
                assert (bounds(moved)[0]-v)/t-v == endpoint
            count += 1
    return count


def representation():
    count = 0
    for lines in combinations(list(product(range(4), repeat=2)), 3):
        def val(x):
            return min(a+b*x for a, b in lines)

        knots = sorted({F(0)} | {z for z in crossings(lines) if z > 0})
        ends = knots[1:] + [knots[-1]+1]
        slopes = [(val(y)-val(x))/(y-x) for x, y in zip(knots, ends)]
        rows = [(l-r, z) for l, r, z in zip(slopes, slopes[1:], knots[1:])]
        assert all(w >= 0 for w, _ in rows)
        assert slopes[-1] == min(b for _, b in lines)
        for x in knots + [(x+y)/2 for x, y in zip(knots, ends)] + [knots[-1]+7]:
            assert val(x) == val(0)+slopes[-1]*x+sum(w*min(x, z) for w, z in rows)
        count += 1
    for x in (F(0), F(1, 7), F(1), F(5, 3), F(100)):
        # First row costs zero in world 1 and x in world 2.
        p = 1/(1+x)
        expected = (x*p, p, p) if x else (0, 0, 1)
        assert bounds(((0, x), (1, 0))) == expected
        assert bounds(((1, x), (1, x)))[0] == max(1, x)
    return count


def resource_split():
    # Three rows. The greedy fractional allocation for each budget is
    # compared with every breakpoint inequality, not just a single price.
    count = 0
    for z in product(range(4), repeat=3):
        weights = (1, 2, 1)
        for b2 in range(11):
            budget = F(b2, 2)
            left = budget
            residual = 0
            for threshold, mass in sorted(zip(z, weights), reverse=True):
                take = min(mass, left)
                residual += threshold*(mass-take)
                left -= take
            dual = max(sum(w*min(x, t) for w, t in zip(weights, z))-budget*x
                       for x in (0, *z))
            assert residual == dual
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    print("PASS attribution intervals", attribution(), "affine menus", representation(),
          "split budgets", resource_split())
