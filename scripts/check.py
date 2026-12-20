"""Rebuild proofs, check dependencies and reproduce the tables from a clean run."""
import argparse
import csv
from collections import defaultdict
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

def panels():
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
    print("PASS  48 rows, pooled costs, equal-cost ledger", parts)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended",action="store_true",help="include supporting experiments")
    parser.add_argument("--experiments-only",action="store_true",help="skip Lean")
    args = parser.parse_args()
    if not args.experiments_only:
        run("lake","build")
        run("lake","env","lean","-DwarningAsError=true","scripts/Audit.lean")
    panels()
    exp("proof_frontier")
    exp("transfer_audit")
    if args.extended:
        exp("discovery")
        exp("hidden_geometry")
        exp("pa_meter","--test")
        exp("pa_meter","--audit")
        exp("pa_geodesics","--cap","4")
        exp("proof_cost","--upto","5")
    print("All selected checks passed.")
