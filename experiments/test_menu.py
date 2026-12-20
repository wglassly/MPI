"""Two independent finite checks on cost profiles and new wire purchases."""
from itertools import product


def extensions():
    # State 0 is the empty resource. Discarding to 0 is free. Positive
    # transitions between nonempty states need not be symmetric.
    counts = [0, 0]
    for arcs in product(range(4), repeat=2):
        # h[t][q] is cost from q to t. Take directed shortest paths.
        h = [[0, 0, 0], [2, 0, arcs[0]], [3, arcs[1], 0]]
        for j, t, q in product(range(3), repeat=3):
            h[t][q] = min(h[t][q], h[t][j]+h[j][q])
        cold = [row[0] for row in h]
        for setup in range(4):
            profiles = [f for f in product(*(range(a+1) for a in cold))
                        if all(cold[t] <= setup+f[t] for t in range(3))
                        and all(f[t] <= f[q]+h[t][q]
                                for t, q in product(range(3), repeat=2))]
            for t in (1, 2):
                q = 3-t
                for seen in {f[q] for f in profiles}:
                    actual = {f[t] for f in profiles if f[q] == seen}
                    lo = max(0, cold[t]-setup, seen-h[q][t])
                    hi = min(cold[t], seen+h[t][q])
                    assert actual == set(range(lo, hi+1))
                    counts[lo < hi] += 1
    assert min(counts) > 0
    return counts


def sparse_map(b):
    """Apply three local basis maps to the support of U_(2b+1) times I_b."""
    r = 2*b
    result = {}
    for i, t in product(range(1, r+1), range(b)):
        for x, y, z in ((0, i, i), (i, 0, i), (i, i, 0)):
            if not x:
                continue
            # Slots are numbered 1,...,2b in the sparse tensor.
            if y not in (0, b+t+1) or z not in (0, t+1):
                continue
            out = (x-1, t if not y else b+t, t if z else b+t)
            result[out] = result.get(out, 0)+1
    assert result == {(i, i, i): 1 for i in range(r)}
    # Even the largest capacity one whole bit cheaper has too few slices.
    if b > 1:
        assert 3*(b//2) < r
    return len(result)


if __name__ == "__main__":
    fixed, open_ = extensions()
    sizes = [sparse_map(2**m) for m in range(9)]
    print(f"PASS  {fixed} singleton and {open_} wider intervals, exact diagonals {sizes}")
