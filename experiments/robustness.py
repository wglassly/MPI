"""MPI v0.11. Exact arithmetic for the five-panel score curve, reuse and attribution.
Run with Python 3.10+ from any directory. Uses the archived table and the
same Peano evaluator as the original experiments. No external dependencies.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
import csv
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O.")
root = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
import krl_bench as bench

with (root / "results/krl.csv").open(encoding="utf-8", newline="") as f:
    rows = list(csv.DictReader(f))
assert len(rows) == 48
names = ("Peano", "Series", "Hidden", "Shift", "Algebra")
data = {(r["task"], int(r["flags"][1:], 2)): r for r in rows}
assert len(data) == 48


def matrix(col):
    return [[int(data[t, i][col]) for t in names] for i in range(8)]


J, B, online = map(matrix, ("J", "B", "online"))
for i, t in product(range(8), range(5)):
    assert J[i][t] == B[i][t] + online[i][t] > 0
M = list(map(sum, J))
assert M == [12956, 8775, 11204, 7709, 10748, 8544, 9484, 7532]
floors = [min(F(min(z), z[i]) for z in zip(*J)) for i in range(8)]
assert sorted(range(8), key=floors.__getitem__)[-2:] == [3, 7]
assert (floors[3], floors[7]) == (F(199, 240), F(171, 175))
assert min(floors[7], F(min(int(data["Matched", i]["J"]) for i in range(8)),
                       int(data["Matched", 7]["J"]))) == F(18, 19)
print("ID    equal-weight    unrestricted")
for i in range(8):
    print(f"{i:03b}   {min(M)/M[i]:.6%}     {float(floors[i]):.6%}")
# The smallest uniform performance deficit of any rival exceeds the
# largest possible deficit of 111. This is uniform in the whole prior set.
assert 171*min(M[:-1]) - 175*M[7] == 139


def radius(diff):
    neg = sum(-v for v in diff if v < 0)
    return F(sum(v for v in diff if v > 0), neg) if neg else float("inf")


radii = [radius([v-a for v, a in zip(r, J[7])]) for r in J]
assert (min(radii), radii.index(min(radii))) == (F(223, 46), 3)
prices = [(F(sum(online[i])-sum(online[7]), sum(B[7])-sum(B[i])), i)
          for i in range(7) if sum(B[i]) < sum(B[7])]
assert min(prices) == (F(1899, 91), 0)
print("Weight and price radii:", min(radii), min(prices))
# For rho <= 12, every competitor except 011 has nonnegative weighted gap.
# For rho >= 12, 011 at the Peano+Algebra corner beats every row except
# possibly 001, by the per-coordinate floor relative to 111.
other = [0, 2, 4, 5, 6]
assert all(radii[i] >= 12 for i in other + [1])
low = min(F(v, a) for i in other for v, a in zip(J[i], J[7]))
assert low == F(199, 201)


def branch(i, S, target=7):
    def split(row):
        x = sum(row[t] for t in S)
        return x, sum(row)-x
    return (*split(J[i]), *split(J[target]))


def at(z, rho):
    a, b, c, d = z
    return F(a*rho+b, c*rho+d)


# At a minimum < 1, upweight the panels with row/reference ratio below
# the minimizing ratio. The only relevant prefixes are checked here.
def below_one(i):
    return sorted((F(v, a), t) for t, (v, a) in enumerate(zip(J[i], J[7])) if v < a)


assert [t for _, t in below_one(3)] == [0, 4]
assert [t for _, t in below_one(1)] == [4]
p, q, s = branch(3, [0, 4]), branch(3, [0]), branch(1, [4])
assert (p, q, s) == ((2213, 5496, 2259, 5273), (1870, 5839, 1909, 5623), (342, 8433, 350, 7182))
assert at(p, 12) < low
assert all(a*d < b*c for a, b, c, d in (p, q, s))


def diff(f, g):
    a, b, c, d = f
    e, h, i, j = g
    return a*i-c*e, a*j+b*i-c*h-d*e, b*j-d*h


A, D, C = diff(p, q)
assert A > 0 and A+D+C == 0 and F(C, A) == F(16423, 41)
assert diff(q, s) == (1622, -2547673, -5483061)
assert 400 < F(C, A) < 401
# The cross product p minus s is convex and negative at both endpoints.
assert diff(p, s)[0] > 0 and at(p, 1) < at(s, 1) and at(p, 401) < at(s, 401)
assert at(q, 1572) < at(s, 1572) and at(q, 1573) > at(s, 1573)


def corner(i, a, r):
    return min(at(branch(i, indices, a), r) for indices in masks)


masks = [[i for i in range(5) if m >> i & 1] for m in range(32)]
qa = (root / "paper/QA.md").read_text(encoding="utf-8")
for r in (1, F(223, 46), 5, 10, 12, 100, 400, F(16423, 41), 401, 1000, 1572, 1573, 10000):
    z = min(corner(i, 7, r) for i in range(8))
    assert z == min(F(1), at(p, r), at(q, r), at(s, r))
    if r in (5, 10, 100, 1000, 10000):
        # Keep the Q&A in sync with the directly rounded exact fractions.
        whole, frac = divmod(round(z * 1_000_000), 10_000)
        display = f"| {r:,} | {whole}.{frac:04d}% |"
        assert display in qa, display
    print(f"rho={str(r):>9}, I_111 = {str(z):>16}   {float(z):.6%}")
assert at(p, 5) == F(16561, 16568)
v = [M[0]-m for m in M]
coeff = []
for i in range(8):
    coeff.append(v[i]-sum(coeff[j] for j in range(i) if j&i == j))
drop = [M[7^i]-M[7] for i in (4, 2, 1)]
credit = defaultdict(int)
for order in permutations((4, 2, 1)):
    x = 0
    for i in order:
        credit[i]+=M[x]-M[x|i]
        x |= i
assert [credit[t] for t in (4, 2, 1)] == [6721, 7858, 17965]
assert drop == [177, 1012, 1952]
assert [coeff[i] for i in (6, 5, 3, 7)] == [-488, -1977, -686, 434]
assert v[-1]-sum(drop) == -sum(coeff[i] for i in (6, 5, 3))-2*coeff[-1] == 2283
print("Shapley:", [F(credit[t], 6) for t in (4, 2, 1)], "leave-one-out:", drop)
# Keep the operation schedule fixed. No learned state is changed during
# Peano test execution. Only the frequency of setup changes.
assert len(bench.PA_GRID) == len(set(bench.PA_GRID)) == 90
cold = []
for pair in bench.PA_GRID:
    charges = []
    for i, z in enumerate(bench.FLAGS):
        f, _, c = bench.peano(z, [pair])
        assert f == B[i][0]
        charges.append(f+c)
    cold.append(charges)
setup = [r[0] for r in B]
run = [sum(col)-90*b for col, b in zip(zip(*cold), setup)]
assert run == [r[0] for r in online] == [4140, 2934, 2025, 1863, 3258, 2916, 1917, 1899]
assert setup == [0, 6, 1, 7, 4, 9, 5, 10]
cold_totals = list(map(sum, zip(*cold)))
assert cold_totals[7] == 2799 and min(cold_totals) == 2115
assert min((F(min(r), r[7]), p) for p, r in zip(bench.PA_GRID, cold)) == (F(7, 22), (1, 2))


def totals(m):
    return [90*b+m*c for b, c in zip(setup, run)]


for m in (1, 2, 3, 4, 90):
    bills = totals(m)
    w = 2 if m <= 3 else 3
    assert bills[w] < min(bills[:w]+bills[w+1:])
    print(f"Peano m={m}: winner {w:03b}, I_111={F(min(bills), bills[7])}")
assert run[3] < min(run[:3]+run[4:])
assert totals(90) == [90*r[0] for r in J]
# Check both sides of the deadline threshold and the geometric examples.
for h in (1, 50, 100, 101, 102, 500):
    capped = min(F(min(h, 2)), F(99 + h, 100))
    assert (capped == 2) == (h >= 101)
for h in range(1, 24):
    # The tail k >= h is capped at h, including equality.
    tail = F(h, 2**(h - 1))
    truncated = sum(F(k, 2**k) for k in range(1, h)) + tail
    assert truncated == 2 - F(1, 2**(h - 1))
print("PASS  score envelope, interventions, reuse and deadline examples")
