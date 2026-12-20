"""Independent finite checks for TransferLearning.lean. Python 3.9+, stdlib.

Training uses the 99 spokes (0,i) plus either (0,100) or (1,2).
A fresh test always uses leaves 1..99 and excludes (1,2).
We sum only over the independent bits appearing in each tested expression.
This integrates the other bits exactly and avoids Monte Carlo error.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter, defaultdict


def trials(n):
    return [p for p in combinations(range(1, n+1), 2) if p != (1, 2)]


def cost(guess, correct):
    return 20 if guess == correct else 40  # pay to resubmit the other label


def audit(n=99):
    tests = trials(n)
    assert len(tests) == n*(n-1)//2-1
    means = Counter()
    assignments = 0
    for i, j in tests:
        # S_i = z_0 xor z_i xor d. The map (z_0,z_i,d) <-> (z_0,S_i,d)
        # is invertible when applied simultaneously to all leaves.
        indices = sorted({1, 2, i, j})
        totals = Counter()
        count = 0
        # u is the additional spoke in the uncalibrated arm.
        # y2 is the independent first guess from a different episode.
        for row in product(range(2), repeat=len(indices)+3):
            s = dict(zip(indices, row))
            d, u, y2 = row[-3:]
            tag = s[1] ^ s[2] ^ d
            correct = s[i] ^ s[j] ^ d
            extracted = s[1] ^ s[2] ^ tag
            pred = s[i] ^ s[j] ^ extracted
            assert pred == correct
            totals["warm"] += cost(0, correct)
            totals["extra_spoke"] += cost(0, correct)
            totals["extra_guess_check"] += cost(s[i] ^ s[j] ^ u, correct)
            totals["aligned"] += 5 + cost(pred, correct)
            totals["decoy"] += 5 + cost(y2, correct)
            count += 1
        assignments += count
        for k, total in totals.items():
            means[k] += F(total, count)
    values = {k: v/len(tests) for k, v in means.items()}
    assert values == dict(warm=30, extra_spoke=30, extra_guess_check=30,
                          aligned=25, decoy=35)
    print(f"All {len(tests)} held-out pairs. {assignments} local assignments.")
    print("Expected costs:", {k: int(v) for k, v in values.items()})
    for m in (1, 20, 21, 100):
        print(f"{m:3d} test(s), net = {m*(values['warm']-values['aligned'])-104}")
    return values


def check_quotient(n):
    """Verify every history including its complementary history."""
    questions = trials(n)
    fibers = defaultdict(set)
    for row in product(range(2), repeat=n+1):
        s = dict(enumerate(row[:-1], 1))
        tag = row[-1]
        d = s[1] ^ s[2] ^ tag
        key = (d,) + tuple(s[i] ^ s[3] for i in s if i != 3)
        answers = tuple(s[i] ^ s[j] ^ d for i, j in questions)
        fibers[answers].add(key)
    assert len(fibers) == 2**n
    assert all(len(v) == 1 for v in fibers.values())
    assert len(set.union(*fibers.values())) == 2**n
    print(f"{n} spokes + 1 calibration: {2**(n+1)} histories, {len(fibers)} answer classes.")


def ablations():
    """Actual activation vs allowing an optimal subset of the modules."""
    total = {}
    free = {}
    for k, r, l in product(range(2), repeat=3):
        active = frozenset(name for flag,name in zip((k,r,l),"KRL") if flag)
        total[active] = 5*100*k*r*l - 99*k - 5*l
    for s in total:
        free[s] = max(v for t,v in total.items() if t <= s)
        assert free[s] == (396 if len(s) == 3 else 0)
    for name, table in (("fixed", total), ("optional", free)):
        interaction = sum((-1)**(3-len(s))*v for s,v in table.items())
        assert interaction == (500 if name == "fixed" else 396)
        print(name, "third-order difference:", interaction)
    credits = Counter()
    for order in permutations("KRL"):
        s = frozenset()
        for z in order:
            t = s | {z}
            credits[z] += F(free[t]-free[s], 6)
            s = t
    assert all(credits[z] == 132 for z in "KRL")
    print("Equal-weight order averages:", {k: int(v) for k,v in credits.items()})


if __name__ == "__main__":
    audit()
    for n in (4, 5, 8, 11):
        check_quotient(n)
    ablations()
    print("PASS")
