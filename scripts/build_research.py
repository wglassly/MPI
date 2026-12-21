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
    addition += "\n" + (PAPER / "MPI-Systems.tex").read_text()
    base = base.replace("v0.3", "research draft").replace("VERSION 0.3", "RESEARCH DRAFT")
    base = base.replace(r"Research paper\quad research draft", "Research draft")
    base = insert_once(base, "Two programs can spend the same amount on every short test and different amounts on a longer one. We ask how much the observed costs tell us about a new task when the program is fixed before the task is drawn. The answer depends on what the program can keep and what the evaluator charges.",
        r"""We price the work a program can share across requests. A common price curve bounds the cost of compositional queries and, through a family of digit tests, recovers the order of the cost of learning a finite automaton. Mutual constant-cost simulation preserves growth orders. It can change how much pilot data a learner needs to match an informed program.""")
    base = insert_once(base, "task mixtures and deadlines.", "task mixtures and deadlines. Sections 31--35 price commitment and sharing. Sections 36--41 connect the grammar and automaton models and give the conditions for changing primitives.")
    base = insert_once(base, "For individual scores we need corresponding implementations.",
                       r"For individual scores we need corresponding implementations. Section~\ref{sec:transferU} fixes the uniformity needed for families. Section~\ref{sec:pilottransfer} gives a counterexample for pilot thresholds.")
    # Keep the numerical example on the same page as its proof.
    start = r"\section{What all two-site tests can miss}\label{sec:pair}"
    end = r"\section{The exact price of a shared label}\label{sec:one}"
    base = insert_once(base, start, start + "\n" + r"\begingroup\fontsize{10.6}{12.7}\selectfont\setlength{\parskip}{4pt}")
    base = insert_once(base, end, "\\endgroup\n" + end)
    anchor = r"\section{Relation to existing work and open questions}"
    base = insert_once(base, anchor, addition + "\n" + anchor)
    base = insert_once(base, "Lean 4.19.0 checks 30 modules with Std. The audit visits 2,810 theorem declarations",
                       "Lean 4.19.0 checks 62 modules with Std. The audit visits 3,906 theorem declarations")
    base = insert_once(base, r"\subsection{Reading the checks}",
        r"""\annot{Sections 31--35 use \unit{KRLNecessity}, \unit{PricedReuse}, \unit{CommitTime} and \unit{CommitCover}. Sections 36--41 use \unit{PriceCurve} and \unit{SystemTransfer}. The full module index is in \unit{proofs/README.md}.}
\subsection{Reading the checks}""")
    refs = r"""\clearpage
\bibitem{raiffa} H. Raiffa and R. Schlaifer. \emph{Applied Statistical Decision Theory}. Harvard University, 1961.
\bibitem{howard} R. A. Howard. Information value theory. \emph{IEEE Transactions on Systems Science and Cybernetics} 2(1), 22--26, 1966. DOI 10.1109/TSSC.1966.300074.
\bibitem{krause} A. Krause and C. Guestrin. Optimal value of information in graphical models. \emph{Journal of Artificial Intelligence Research} 35, 557--591, 2009. DOI 10.1613/jair.2737.
\bibitem{grammar} MPI Note 01. The cost of learning a reusable rule. \unit{MPI-Grammar.tex}, Theorems 1--3.
\bibitem{compute} MPI Note 02. Arithmetic and memory. \unit{MPI-Compute.tex}, Theorems 1--2.
\bibitem{pilot} MPI Note 03. Learning the source. \unit{MPI-Unknown-Grammar.md}, Sections 1--5.
\bibitem{dfap} MPI research supplement. The price of a failed prediction. \unit{MPI-DFA-Prices.md}, threshold vote and digit packing.
\bibitem{shared} MPI research supplement. Shared words. \unit{MPI-Shared-Words.md}, label price and reuse.
\bibitem{wits} H. S. Witsenhausen. On information structures, feedback and causality. \emph{SIAM Journal on Control} 9(2), 149--160, 1971. DOI 10.1137/0309013.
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
