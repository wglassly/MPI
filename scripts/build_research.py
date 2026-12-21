"""Build the integrated research edition while keeping the v0.3 release intact."""
from pathlib import Path
import os
import subprocess
import tempfile

PAPER = Path(__file__).resolve().parents[1] / "paper"


def insert_once(text, marker, replacement):
    if text.count(marker) != 1:
        raise ValueError(f"Expected one release anchor {marker!r}")
    return text.replace(marker, replacement)


def manuscript():
    base = (PAPER / "mpi-v0.3.tex").read_text()
    addition = (PAPER / "MPI-Commitment.tex").read_text()
    base = base.replace("v0.3", "research draft").replace("VERSION 0.3", "RESEARCH DRAFT")
    base = base.replace(r"Research paper\quad research draft", "Research draft")
    base = insert_once(base, "Two programs can spend the same amount on every short test and different amounts on a longer one. We ask how much the observed costs tell us about a new task when the program is fixed before the task is drawn. The answer depends on what the program can keep and what the evaluator charges.",
        r"""What a solver can retain and when it can commit to a library determine the value of feedback. On one family, removing preparation, proof sharing or online updates individually costs an unbounded factor. With overlapping proofs, even valuing a single fair bit is NP-hard. We give checkable bounds on that value.""")
    base = insert_once(base, "task mixtures and deadlines.", "task mixtures and deadlines. Sections 31--35 study commitment, feedback and shared proofs.")
    # Keep the numerical example on the same page as its proof.
    start = r"\section{What all two-site tests can miss}\label{sec:pair}"
    end = r"\section{The exact price of a shared label}\label{sec:one}"
    base = insert_once(base, start, start + "\n" + r"\begingroup\fontsize{10.6}{12.7}\selectfont\setlength{\parskip}{4pt}")
    base = insert_once(base, end, "\\endgroup\n" + end)
    anchor = r"\section{Relation to existing work and open questions}"
    base = insert_once(base, anchor, addition + "\n" + anchor)
    base = insert_once(base, "Lean 4.19.0 checks 30 modules with Std. The audit visits 2,810 theorem declarations",
                       "Lean 4.19.0 checks 60 modules with Std. The audit visits 3,875 theorem declarations")
    base = insert_once(base, r"\subsection{Reading the checks}",
        r"""\annot{Sections 31--35 use \unit{KRLNecessity}, \unit{PricedReuse}, \unit{CommitTime} and \unit{CommitCover}. The full module index is in \unit{proofs/README.md}.}
\subsection{Reading the checks}""")
    refs = r"""\bibitem{wits} H. S. Witsenhausen. On information structures, feedback and causality. \emph{SIAM Journal on Control} 9(2), 149--160, 1971. DOI 10.1137/0309013.
\bibitem{karp} R. M. Karp. Reducibility among combinatorial problems. In \emph{Complexity of Computer Computations}, 85--103, 1972. DOI 10.1007/978-1-4684-2001-2\_9.
\bibitem{smallproofs} C. Alrabbaa, F. Baader, S. Borgwardt, P. Koopmann and A. Kovtunova. Finding small proofs for description logic entailments: theory and practice. Extended technical report, 2020. \texttt{arXiv:2004.08311}.
\bibitem{chvatal} V. Chv\'atal. A greedy heuristic for the set-covering problem. \emph{Mathematics of Operations Research} 4(3), 233--235, 1979. DOI 10.1287/moor.4.3.233.
"""
    return insert_once(base, r"\end{thebibliography}", refs + r"\end{thebibliography}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        wd = Path(temp)
        src = wd / "mpi-research.tex"
        src.write_text(manuscript())
        for _ in range(2):
            result = subprocess.run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", src.name],
                                    cwd=wd, env=dict(os.environ, SOURCE_DATE_EPOCH="1797811200"),
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if result.returncode:
                raise RuntimeError(result.stdout[-2500:])
        for line in result.stdout.splitlines():
            if "undefined" in line or "Overfull" in line or "Missing character" in line:
                raise RuntimeError(line)
        out = PAPER / src.with_suffix(".pdf").name
        out.write_bytes(src.with_suffix(".pdf").read_bytes())
        print("Built", out)
