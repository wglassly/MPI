"""Exhaust finite action menus and adaptive coordinate trees by dynamic programming.

A subproblem is a bit set of histories consistent with the transcript.
Return the optimal worst depth and optimal total reads under counting measure.
Minimize these independently. There is no assumed query order.
"""
from fractions import Fraction
from functools import lru_cache


def solve(n, actions):
    """Map each feasible nonempty action menu to (depth, total path length)."""
    size = 1 << n
    full = (1 << size) - 1
    ones = [sum(1 << x for x in range(size) if (x >> j) & 1) for j in range(n)]
    supports = [sum(1 << x for x in range(size) if action(x)) for action in actions]
    outcomes = {}
    for mask in range(1, 1 << len(actions)):
        allowed = [support for i, support in enumerate(supports) if (mask >> i) & 1]
        union = 0
        for support in allowed:
            union |= support
        if union != full:
            continue

        @lru_cache(None)
        def dp(cell):
            if any(cell & allowed_set == cell for allowed_set in allowed):
                return 0, 0
            best_depth, best_sum = n + 1, (n + 1) * size
            for column in ones:
                right = cell & column
                left = cell ^ right
                if not (left and right):
                    continue
                ld, ls = dp(left)
                rd, rs = dp(right)
                best_depth = min(best_depth, 1 + max(ld, rd))
                best_sum = min(best_sum, cell.bit_count() + ls + rs)
            assert best_depth <= n
            return best_depth, best_sum

        outcomes[mask] = dp(full)
        dp.cache_clear()
    return outcomes


def best(outcomes, capacity):
    pairs = [pair for mask, pair in outcomes.items() if mask.bit_count() <= capacity]
    if not pairs:
        return None
    return min(a for a, _ in pairs), min(b for _, b in pairs)


def check(n):
    size = 1 << n
    first = [lambda x: not (x & 1), lambda x: x & 1]
    parity = [lambda x: x.bit_count() % 2 == 0, lambda x: x.bit_count() % 2 == 1]
    for test, m in [(first, 1), (parity, n)]:
        assert all(sum(bool(f(x)) for x in range(size)) == size // 2 for f in test)
        assert solve(n, test) == {3: (m, size * m)}
    if n < 3:
        return 0
    cheap = [lambda x: x & 1 == 0, lambda x: x & 3 == 1, lambda x: x & 3 == 3]
    menus = solve(n, parity + cheap)
    # Both answers in the parity pair or all three prefix labels must be present.
    assert set(menus) == {m for m in range(1, 32) if m & 3 == 3 or m & 28 == 28}
    assert best(menus, 1) is None
    assert best(menus, 2) == (n, n * size)
    assert menus[28] == (2, 3 * size // 2)
    for capacity in (3, 4, 5):
        assert best(menus, capacity) == (2, 3 * size // 2)
    for price in (Fraction(0), Fraction(2*n - 3, 2), Fraction(n)):
        cost = min(Fraction(total, size) + price * (m.bit_count() - 1).bit_length()
                   for m, (_, total) in menus.items())
        assert cost == min(n + price, Fraction(3, 2) + 2 * price)
    print(n, "two labels", best(menus, 2), "three labels", best(menus, 3))
    return 31


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this check.")
    count = sum(check(n) for n in range(1, 9))
    print("PASS  projection and XOR on 1..8 bits,", count, "tied-action menus on 3..8 bits")
