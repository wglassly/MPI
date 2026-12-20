# Measuring Problem-Solving Intelligence

**haodi li and GPT** · Working paper · v0.2 · 21 December 2026

[Read the paper](paper/mpi-v0.2.pdf) · [Questions and answers](paper/QA.md) · [LaTeX source](paper/mpi-v0.2.tex) · [Proof index](proofs/README.md) · [Experimental protocol](experiments/README.md) · [All results](results/krl.csv)

How can we tell whether a solver recalled a rule, discovered it, or spent more work applying elementary steps? We compare programs fixed before a hidden task is sampled. A declared machine prices setup, evidence, computation, verification and persistent updates. One payment can support several later uses.

## What changes in v0.2

**How much work does one bit of knowledge take?** The first coordinate and full parity each have one bit of entropy. They require 1 and $n$ reads. [Theorem 32.2](paper/mpi-v0.2.pdf#page=33) goes further. In a single decision problem, the best lossless two-state encoder must read every bit, while three states suffice with a uniform mean of $3/2$ reads. [Q&A 16–17](paper/QA.md#16-does-one-bit-of-sufficient-knowledge-cost-one-read) explains the construction and the price at which the preferred register width changes.

**At what point does a difference in knowledge show up?** Suppose two equally expensive libraries agree on every public test of up to $k$ requests. In the persistent observation model, each new independent reading costs one. Every later use of that reading is free. For build cost $B$, conversion distance $d$, and delivery fee $c$ per job, [Theorem 30.1](paper/mpi-v0.2.pdf#page=30) gives the sharp upper envelope for the larger of the two efficiency ratios at length $n$.

$$
D_n^{\rm worst}=1+\frac{\min\{d,(n-k)_+\}}{B+cn+k}.
$$

For $c,d>0$ the envelope peaks at $n=k+d$. [Two polynomial devices](paper/mpi-v0.2.pdf#page=31) attain it on every prefix of one stream. For $B=d=4$, $k=2$, $c=1$, the ratio is 1 after two jobs, 4/3 after six, and 15/13 after twenty. The online policy attains the same acquisition cost as a planner who can see every future request. [Recompute the example](experiments/reusable_calibration.py) or [inspect the proof](proofs/MPI/MPIReusableSharp.lean).

| Question | Result | Paper |
| --- | --- | --- |
| What selects a cost ratio? | Four comparison rules and one packet calibration give either a ratio or constant full credit. | [§23](paper/mpi-v0.2.pdf#page=23) |
| How far apart can complete bills be? | With equal installation fee and library targets allowed, the sharp factor is $1+d/B\le 2$. | [§24](paper/mpi-v0.2.pdf#page=24) |
| Can conversions determine prices? | In the two-resource model, pure rates determine two limiting prices. The sharp equal-cost factor is $2-2/\omega$, or $10/9$ using the cited rate. Pooling can change a particular pair's maximum. | [§§25–28](paper/mpi-v0.2.pdf#page=25) |
| Does the result depend on free copying? | Copyable knowledge has state-dependent acquisition prices. One-time simulation bounds the cumulative advantage even outside the rank model. A license example shows why the sharper formula needs more structure. | [§§29–31](paper/mpi-v0.2.pdf#page=29) |

**Verification scope.** The tensor rate inputs are external. The two new [reusable knowledge](proofs/MPI/MPIReusable.lean) modules use Lean Std and each other. No matrix multiplication exponent enters their proofs. See [Q&A 10–15](paper/QA.md#10-what-calibrates-the-cost-ratio) for assumptions and counterexamples.

This revision adds §32 to [the first v0.2 manuscript](https://github.com/wglassly/MPI/blob/c814bc7ec4eecbe49bc4d3d2b348053782622b22/paper/mpi-v0.2.pdf). Version 0.2 follows [v0.12](paper/mpi-v0.12.pdf) in this paper series and keeps §§1–22 in place. Lake records 0.2.0, which sorts below 0.12.0 under semantic version ordering. The [previous Q&A](https://github.com/wglassly/MPI/blob/6d7c8b1bdc7c0379dadf52e539e677f6b4ca1fb3/paper/QA.md) remains available.

## Results from v0.12

Can all two-site tests agree while a three-site task costs much more? **Theorem 21.1** gives two tensor supplies that realize exactly the same matrices at every budget. With $n$ copies of each supply, sharing one $15n$-bit label at three sites costs zero new bits for one supply and at least $4n+1$ for the other. The gap per copy can grow arbitrarily large as the local dimension increases.

Doubling the second supply closes the gap on that task. The copy limit matters when comparing these resources with reusable proofs. [Sections 21–22](paper/mpi-v0.2.pdf#page=21) give the exact proof and an extension using arithmetic tensor geometry. [Q&A 9](paper/QA.md#9-can-every-pair-of-outputs-miss-a-cost-gap) explains the access rule. [Lean](proofs/MPI/ATGSeparation.lean) checks the exact result and the transfer from a wire bound. The analytic two-error estimate is external.

The [v0.11 paper](paper/mpi-v0.11.pdf) and [its Q&A](https://github.com/wglassly/MPI/blob/b30187797f4d567363b0e5674ae387582feea604/paper/QA.md) remain available. Sections 1–20 retain their numbering.

## Results from v0.11

The score compares the expected cost of one fixed policy with the least expected cost under the same contract. A policy can score highly by reuse, by choosing among installed methods or by learning. Distinguishing these explanations takes additional experiments.

| Question | Result | Where to look |
| --- | --- | --- |
| Can a policy lose at one task mixture yet have the strongest guarantee? | Yes. Among eight configurations, 111 wins the worst-score comparison for every set of mixtures containing the uniform law. Its guarantee of winning at **each** mixture ends at a weight ratio of 223/46. | §§16–17 · [Score tests](proofs/MPI/CredalAudit.lean) |
| When does a library pay for itself? | At a fixed Peano question law, 010 is cheapest for one to three uses. From the fourth use 011 wins. | §18 · [Recompute the curve and reuse costs](experiments/robustness.py) |
| What does removing knowledge cost? | Disabling K in 111 costs 177 steps. Averaging its marginal over all six orders credits it with 1,120.17 steps. | §18 · [Attribution](paper/QA.md#6-would-shapley-values-make-the-decomposition-unique) |
| Does raising the deadline recover the all-correct optimum? | A sharp finite threshold gives equality. On infinite families we give a counterexample and a recovery theorem under finite setup sublevels and observable failures. | §§19–20 · [Deadline proofs](proofs/MPI/Deadline.lean) |

The [review Q&A](paper/QA.md) explains the accounting, assumptions and counterexamples. The [v0.1 PDF](paper/mpi-v0.1.pdf), [original release](https://github.com/wglassly/MPI/tree/9ff45c3af18b651e602cb254b835ddd05d2a1f2b) and [earlier Q&A](https://github.com/wglassly/MPI/blob/b284abe093ad093346e1291557d3fe72fd2f5ede/paper/QA.md) remain available. Sections 1–15 keep their numbering and the archived CSV is unchanged.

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

## Reproduce v0.2

Use Lean 4.19.0 with Lake and Python 3.10 or later. The Lean project has no external packages. The Python scripts use the standard library. An existing elan installation reads the pinned toolchain.

```sh
git clone https://github.com/wglassly/MPI.git
cd MPI
python3 scripts/check.py --extended
```

For the main tables and proofs alone, omit `--extended`. The script stops on a failed check, regenerates the CSV in a temporary directory, compares it byte for byte and checks the pooled costs, matched bills and review supplement. The [encoder check](experiments/encoder_cost.py) exhausts 186 action menus. The default suite also uses exact rational elimination on 27,993 mixed streams and 105 extremal prefixes. The full check passes the numerical inputs from the CSV to Lean for comparison with the formal constants. To run the parts separately use

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 scripts/check.py --experiments-only
```

The [audit](scripts/Audit.lean) checks the transitive axioms of all theorem declarations imported from MPI. With the pinned toolchain it visits 28 substantive modules and checks 2,774 theorem declarations, including generated auxiliaries. The [proof index](proofs/README.md) distinguishes mathematical claims from checks of finite implementations.

## Manuscript and citation

The 36-page [paper](paper/mpi-v0.2.pdf) is accompanied by a single editable source file. With a full TeX installation run the following commands from the repository root.

```sh
cd paper
xelatex -halt-on-error mpi-v0.2.tex
xelatex -halt-on-error mpi-v0.2.tex
```

The revised PDF was typeset with Tectonic and a reduced offline font bundle. Full TeX distributions use their standard Latin Modern fonts. Line breaks may vary. See [citation metadata](CITATION.cff).

The numerical tables describe explicit finite experiments. The benchmark optimum ranges over eight policies, and the pooled comparison uses one fixed configuration across five panels. The paper specifies which claims apply to larger classes.
