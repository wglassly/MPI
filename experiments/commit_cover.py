"""Independently compare proof-state search, set covers and signal value."""
from collections import deque
from fractions import Fraction
from itertools import product


def shortest(sets, u):
    """Breadth-first search over paid judgments, without a cover solver."""
    m = len(sets)
    all_items = (1 << u) - 1
    full = (1 << (u + m)) - 1
    seen = {0}
    queue = deque([0])
    low = None
    while queue:
        state = queue.popleft()
        if state & all_items == all_items and low is None:
            low = state.bit_count()
        if state == full:
            return low, state.bit_count()
        legal = full ^ all_items
        for i, subset in enumerate(sets):
            if state >> (u+i) & 1:
                legal |= subset
        new = legal & ~state
        while new:
            v = state | (new & -new)
            new &= new-1
            if v not in seen:
                seen.add(v)
                queue.append(v)
    raise ValueError("uncovered item")


def check(sets, u):
    full = (1 << u) - 1
    m = len(sets)
    union = [0]
    for s in sets:
        union += [mask | s for mask in union]
    if union[-1] != full:
        return 0
    tau = min(i.bit_count() for i, mask in enumerate(union) if mask == full)
    low, high = shortest(sets, u)
    assert (low, high) == (u+tau, u+m)
    assert high-low == m-tau
    # Charge each newly covered item the reciprocal of the number added.
    remaining, count = full, 0
    price = [Fraction()] * u
    while remaining:
        best = max((s & remaining for s in sets), key=int.bit_count)
        for j in range(u):
            if best >> j & 1:
                price[j] = Fraction(1, best.bit_count())
        count += 1
        remaining ^= best
    overload = max(sum(p for j, p in enumerate(price) if s >> j & 1) for s in sets)
    lower = sum(price) / overload
    assert lower <= tau <= count
    assert m-count <= high-low <= m-lower
    return 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = sum(check(sets, u) for u in range(1, 4) for m in range(1, 5)
                for sets in product(range(1 << u), repeat=m))
    cycle = tuple((1 << i) | (1 << ((i+1) % 6)) for i in range(6))
    triangles = (3, 6, 5, 24, 48, 40)
    for edges, opt in ((cycle, 9), (triangles, 10)):
        assert all(s.bit_count() == 2 for s in edges)
        assert all(sum((s >> i) & 1 for s in edges) == 2 for i in range(6))
        assert shortest(edges, 6) == (opt, 12)
        assert check(edges, 6)
    print("PASS", count, "coverable incidence tables and both regular graphs")


if __name__ == "__main__":
    main()
