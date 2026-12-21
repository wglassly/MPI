"""Rebuild proofs, check dependencies and reproduce the tables from a clean run."""
import argparse
import csv
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
if sys.version_info < (3, 10) or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("Use Python 3.10+ with assertions enabled.")

def run(*cmd):
    print("+", *cmd, flush=True)
    out = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if out.returncode:
        print(out.stdout)
        out.check_returncode()
    if out.stdout.strip():
        print(out.stdout.strip().splitlines()[-1])

def exp(file, *args):
    run(sys.executable, "experiments/" + file + ".py", *args)

def review(groups, check_lean):
    """Check the Q&A against the archived bills, keeping one policy per mixture."""
    names = ["Peano", "Series", "Hidden", "Shift", "Algebra"]
    data = [[groups[t][f"b{i:03b}"] for t in names] for i in range(8)]
    costs = [[int(row["J"]) for row in rows] for rows in data]
    phases = [(sum(int(r["B"]) for r in rows), sum(int(r["online"]) for r in rows))
              for rows in data]
    totals = list(map(sum, costs))
    assert [b+o for b,o in phases] == totals
    minima = [min(column) for column in zip(*costs)]
    floors = [min(Fraction(m,j) for m,j in zip(minima, row)) for row in costs]
    assert floors[-1] == Fraction(171,175)
    assert [f"{float(floors[i])*100:.2f}" for i in (4,2,1,7)] == [
        "39.27", "13.81", "63.61", "97.71"]

    # Independently obtain the two price thresholds from linear inequalities.
    gaps = [[x-y for x,y in zip(row, costs[-1])] for row in costs[:-1]]
    signs = [(sum(max(0,x) for x in row), sum(max(0,-x) for x in row))
             for row in gaps]
    assert signs == [(5424,0),(1251,8),(3672,0),(223,46),(3218,2),(1016,4),(1953,1)]
    assert min(Fraction(p,n) for p,n in signs if n) == Fraction(223,46)
    weights = [5,1,1,1,5]
    bills = [sum(w*j for w,j in zip(weights, row)) for row in costs]
    assert (bills[3], bills[7], min(bills)) == (16561,16568,16561)
    b0, o0 = phases[-1]
    assert all(o >= o0 for _,o in phases)
    assert min(Fraction(o-o0,b0-b) for b,o in phases if b < b0) == Fraction(5697,273)

    # Marginals of forced net gains in each of the six flag orders.
    credits = dict.fromkeys([4,2,1],0)
    for order in permutations(credits):
        state = 0
        for flag in order:
            credits[flag] += totals[state]-totals[state | flag]
            state |= flag
    assert list(credits.values()) == [6721,7858,17965]
    assert sum(credits.values()) == 6*(totals[0]-totals[-1]) == 6*5424
    if check_lean:
        # Feed integer literals only. No parsing of Lean source or log messages.
        with TemporaryDirectory() as folder:
            test = Path(folder) / "ReviewInputs.lean"
            test.write_text(
                "import MPI.CredalAudit\nopen MPIRobustness MPICredalAudit\n"
                f"example : grid 0 = {[90*int(r[0]['B']) for r in data]} := by decide +kernel\n"
                f"example : grid 1 = {[90*int(r[0]['B'])+int(r[0]['online']) for r in data]} := by decide +kernel\n"
                f"example : grid 90 = {[90*r[0] for r in costs]} := by decide +kernel\n"
                f"example : integrated = {costs[-1]} := by decide +kernel\n"
                f"example : costs = {costs} := by decide +kernel\n"
                f"example : phases = {phases} := by decide +kernel\n"
                f"example : credit6 gains = {tuple(credits.values())} := by decide +kernel\n",
                encoding="utf-8")
            run("lake","env","lean","-DwarningAsError=true",str(test))
    print("PASS  review supplement, score floors, ranking thresholds and Shapley credits")

def panels(check_lean):
    with TemporaryDirectory() as folder:
        out = Path(folder) / "krl.csv"
        exp("krl_bench", "--out", str(out))
        assert out.read_bytes() == Path("results/krl.csv").read_bytes(), "table drift"
    with open("results/krl.csv", encoding="utf-8", newline="") as f:
        records = list(csv.DictReader(f))
    assert len(records) == 48
    groups = defaultdict(dict)
    for row in records:
        groups[row["task"]][row["flags"]] = row
    assert list(groups) == ["Peano","Series","Hidden","Shift","Algebra","Matched"]
    joint = defaultdict(int)
    for i, (task, grid) in enumerate(groups.items()):
        assert len(grid) == 8
        costs = {z:int(row["J"]) for z,row in grid.items()}
        best = min(costs.values())
        assert best == (1870,199,2513,2557,342,36)[i]
        for z, row in grid.items():
            k,r,l,u,b,j,fr,on = (int(row[c]) for c in ("K","R","L","U","B","J","frozen","online"))
            assert j == b+on == b+fr-u == b+int(grid["b000"]["frozen"])-k-r-l-u
            assert int(row["J_min"]) == best and float(row["I_pct"]) == round(100*best/j,4)
            assert int(row["G"]) == costs["b000"]-j
            available = [s for s in costs if int(s[1:],2) | int(z[1:],2) == int(z[1:],2)]
            assert int(row["V"]) == costs["b000"]-min(costs[s] for s in available)
            if task != "Matched":
                joint[z] += j
    assert [joint[z] for z in sorted(joint)] == [12956,8775,11204,7709,10748,8544,9484,7532]
    sys.path.insert(0, str(ROOT/"experiments"))
    import krl_bench as model
    parts = []
    for z in model.TYPES:
        bill, bank = model.pa_header(z)
        parts.append((bill,*(model.multiply(a,b,bank,z[1]) for a,b in model.PA_TIE)))
    assert parts == [(4,8,26),(1,13,24),(6,14,18),(10,9,19)]
    review(groups,check_lean)
    print("PASS  48 rows, pooled costs, equal-cost ledger", parts)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended",action="store_true",help="include supporting experiments")
    parser.add_argument("--experiments-only",action="store_true",help="skip Lean")
    args = parser.parse_args()
    if not args.experiments_only:
        run("lake","build")
        run("lake","env","lean","-DwarningAsError=true","scripts/Audit.lean")
        run("lake","env","lean","-DwarningAsError=true","scripts/KRLExamples.lean")
    panels(not args.experiments_only)
    exp("robustness")
    exp("proof_frontier")
    exp("transfer_audit")
    exp("reusable_calibration")
    exp("encoder_cost")
    exp("test_menu")
    exp("krl_necessity")
    exp("commit_cover")
    exp("price_curve")
    exp("witness_geometry")
    exp("opening_ledger")
    if args.extended:
        exp("discovery")
        exp("hidden_geometry")
        exp("pa_meter","--test")
        exp("pa_meter","--audit")
        exp("pa_geodesics","--cap","4")
        exp("proof_cost","--upto","5")
    print("All selected checks passed.")
