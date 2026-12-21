"""Reproduce the four-certificate comparison in Section 1 (standard library)."""
from fractions import Fraction
from itertools import product

# A state (k,n) means S^k(x+n). A terminal state is S^2(x).
def proofs(k=0, n=2, installed=False):
    if installed and (k, n) == (0, 2):
        yield ("call",)
    if n:
        for rest in proofs(k+1, n-1, installed):
            yield ("successor",) + rest
    elif k == 2:
        yield ("zero",)


def ledger(m, supplied):
    # Supplied state is an intervention, never a free option in a cold run.
    for build in (False, True):
        if supplied and build:
            continue
        for setup in proofs() if build else [()]:
            for runs in product(proofs(installed=supplied or build), repeat=m):
                yield len(setup), sum(map(len, runs)), len(runs)


def audit():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    for m in range(1, 10):
        cold, ready = list(ledger(m, False)), list(ledger(m, True))
        assert len(cold) == 1 + 2**m and len(ready) == 2**m
        assert min(map(sum, cold)) == m + min(3*m, 3+m)
        assert min(map(sum, ready)) == 2*m
    cold = list(ledger(4, False))
    direct = min(row for row in cold if not row[0])
    best = min(cold, key=sum)
    ready = min(ledger(4, True), key=sum)
    assert (direct, best, ready) == ((0, 12, 4), (3, 4, 4), (0, 4, 4))
    print("Policy                Build  Derive  Check  Total")
    for label, row in (("Expand", direct), ("Cold optimum", best), ("Supplied optimum", ready)):
        print(f"{label:20}", *(f"{n:6}" for n in (*row, sum(row))))
    assert sum(direct)-sum(best) == 5 and sum(best)-sum(ready) == 3
    print("Direct policy in the cold experiment:",
          Fraction(sum(best), sum(direct)), "total,",
          Fraction(sum(best[:2]), sum(direct[:2])), "above checks")


if __name__ == "__main__":
    audit()
