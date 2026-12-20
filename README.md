# Measuring Problem-Solving Intelligence

**haodi li and GPT** · Working paper · v0.1 · 21 December 2026

[Read the paper](paper/mpi-v0.1.pdf) · [LaTeX source](paper/mpi-v0.1.tex) · [Proof index](proofs/README.md) · [Experimental protocol](experiments/README.md) · [All results](results/krl.csv)

How can we tell whether a solver recalled a rule, discovered it, or spent more work applying elementary steps? We compare programs fixed before a hidden task is sampled. A declared machine prices setup, evidence, computation, verification and persistent updates. One payment can support several later uses.

## An example with the same bill

On two multiplication problems, four policies spend 38 steps each. Removing training or changing the problem exposes different responses.

| Policy | Setup | 2 × 3 | 3 × 8 | Total | Knowledge | Reasoning | Learning |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Memory | 4 | 8 | 26 | 38 | 20 | 0 | 0 |
| Computation | 1 | 13 | 24 | 38 | 0 | 17 | 0 |
| Learner | 6 | 14 | 18 | 38 | 0 | 0 | 22 |
| Integrated | 10 | 9 | 19 | 38 | 6 | 17 | 3 |

The last three columns are gross savings in a specified intervention order. We selected this example by screening all 4,005 unordered pairs in a 90-item grid. Only one tied the four named policies. A separate test recovers all eight configurations using execution counts without observing setup. See [the Lean proof](proofs/MPI/MechanismAudit.lean) and [the simulator](experiments/krl_bench.py).

## Main findings

- **Proof cost and knowledge.** A proof graph and a sequential derivation have identical attainable event counts. The largest difference between the savings profiles of two libraries equals the greater of their directed construction costs.
- **Discovery and execution.** Two task families can agree on a full query versus length frontier and disagree on worst-case joint cost. Selecting the shortest evidence-compatible certificate can itself incur an unbounded cost. Optimizing legal continuations at a fixed program interface restores a nonnegative regret decomposition.
- **Learning and transfer.** A history summary preserves ideal decision cost exactly when each fiber admits a common optimal action. Paired controls distinguish transfer from amortization and adaptation after feedback.
- **Identification.** Optional optimization can hide even the sign of a raw three-way interaction. The finite intervention profiles depend on order, prices and the strategy class. Completeness and irreducibility of knowledge, reasoning and learning remain open.

## Reproduce v0.1

Use Lean 4.19.0 with Lake and Python 3.10 or later. The Lean project has no external packages. The Python scripts use the standard library. An existing elan installation reads the pinned toolchain.

```sh
git clone https://github.com/wglassly/MPI.git
cd MPI
python3 scripts/check.py --extended
```

For the main tables and proofs alone, omit `--extended`. The script stops on a failed check, regenerates the CSV in a temporary directory, compares it byte for byte and checks the pooled costs and matched bills. To run the parts separately use

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 scripts/check.py --experiments-only
```

The [audit](scripts/Audit.lean) checks the transitive axioms of all theorem declarations imported from MPI. With the pinned toolchain it visits 15 substantive modules and 1,740 theorem declarations including generated auxiliaries. The [proof index](proofs/README.md) distinguishes mathematical claims from checks of finite implementations.

## Manuscript and citation

The 17-page [paper](paper/mpi-v0.1.pdf) is accompanied by a single editable source file. With a full TeX installation run the following commands from the repository root.

```sh
cd paper
xelatex -halt-on-error mpi-v0.1.tex
xelatex -halt-on-error mpi-v0.1.tex
```

The archived PDF was typeset with Tectonic and a reduced offline font bundle. Full TeX distributions use their standard Latin Modern fonts. Line breaks may vary. See [citation metadata](CITATION.cff).

The numerical tables describe explicit finite experiments. The benchmark optimum ranges over eight policies, and the pooled comparison uses one fixed configuration across five panels. The paper specifies which claims apply to larger classes.
