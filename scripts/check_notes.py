"""Reproduce the supplementary tables from the repository root.

Python 3.10+, NumPy and Node.js. Run python3 scripts/check_notes.py.
"""
import csv
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def read(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def match(actual, name, expected_rows):
    rows = read(ROOT/"results"/name)
    assert len(rows) == len(actual) == expected_rows
    for i, (a,b) in enumerate(zip(actual, rows), start=2):
        assert a.keys() == b.keys()
        for k in a:
            if a[k] == b[k]:
                continue
            x,y = float(a[k]),float(b[k])
            assert math.isfinite(x) and math.isfinite(y)
            assert math.isclose(x,y,rel_tol=1e-10,abs_tol=1e-12), (name,i,k,x,y)
    print("PASS",name,expected_rows,flush=True)


def run(tmp, script):
    target = tmp/(script+".csv")
    subprocess.run([sys.executable,"experiments/"+script+".py","--out",str(target)],
                   cwd=ROOT,check=True)
    return read(target)


def neural_summary(rows):
    for x in rows:
        def fmt(k, precision):
            return format(float(x[k]),precision) if x[k] else ""
        yield dict(condition=x["condition"],m=x["m"],reps=x["reps"],
                   price=fmt("price",".2f"),
                   pred_online_mflops=f"{float(x['pred_online'])/1e6:.2f}",
                   observed_online_mflops=format(
                       (float(x["online_fit"])+float(x["online_score"]))/1e6,".2f"),
                   predicted_exchange=fmt("predicted_exchange",".4f"),
                   observed_exchange=fmt("observed_exchange",".4f"),
                   paired_se=fmt("paired_se",".4f"),rmse=fmt("rmse",".3f"))


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        subprocess.run([sys.executable,"experiments/mpi_grammar.py"],cwd=ROOT,check=True)
        match(run(tmp,"paid_grammar"),"paid_grammar.csv",18)
        detail = run(tmp,"neural_exchange")
        match(detail,"neural_ledger.csv",8)
        match(list(neural_summary(detail)),"neural_exchange.csv",8)
        output = tmp/"pilot.csv"
        with output.open("w",encoding="utf-8") as f:
            subprocess.run(["node","experiments/pilot_threshold.js"],stdout=f,
                           cwd=ROOT,check=True)
        match(read(output),"pilot_threshold.csv",18)
        match(run(tmp,"shared_words"),"shared_words.csv",18)
        subprocess.run([sys.executable,"experiments/verified_dfa.py"],cwd=ROOT,check=True)
        subprocess.run([sys.executable,"experiments/dfa_prices.py"],cwd=ROOT,check=True)
        prices, figure = tmp/"shared_prices.csv", tmp/"shared_prices.svg"
        subprocess.run([sys.executable,"experiments/price_shared.py","--out",str(prices),
                        "--svg",str(figure)],cwd=ROOT,check=True)
        match(read(prices),prices.name,64)
        for path in (prices,figure):
            assert path.read_bytes() == (ROOT/"results"/path.name).read_bytes(), path
        print("PASS price boundaries and chart")
