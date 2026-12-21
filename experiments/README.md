# Reproducing the numerical results

[Manuscript](../paper/mpi-v0.3.pdf) · [Frozen CSV](../results/krl.csv) · [Formal claims](../proofs/README.md)

Use Python 3.10 or later with assertions enabled. Run commands from the repository root. The v0.3 checks need no external data, network access or third-party Python packages. The prices are abstract event counts. Counts of Python operations and wall-clock time play no role in a bill.

## Marginal value of a supplied lemma

Run `python3 experiments/opening_ledger.py` to reproduce the [opening table](../paper/mpi-v0.4-draft.pdf#page=4). The script enumerates derivations for one through nine requests. For four requests there are 17 schedules starting empty, including all 16 combinations of calls and expansions after setup. The separate experiment with a supplied lemma has 16 schedules. The script checks the three bills and both efficiencies.

## Price curves

Run `python3 experiments/witness_geometry.py` for the [attribution interval](../paper/mpi-v0.4-draft.pdf#page=18) and [price representation](../paper/mpi-v0.4-draft.pdf#page=21). Using exact rational arithmetic, the script checks 768 policy attributions and their one-sided derivatives, 560 affine menus and 704 resource budgets. It includes the two-world examples and the fractional allocation converse. Only the standard library is required.

Run `python3 experiments/price_curve.py` with the standard library. It reconstructs the [nonconcave packing example](../paper/mpi-v0.4-draft.pdf#page=29) from the schedule with exact fractions and checks the curve and its discrete slope against enumeration of early subsets on 4,096 grammar configurations and adaptive optimization on 1,560 digit games. It also tests the lower bound for the maximum over radix choices on 224 DFA configurations. See [§§36–39](../paper/mpi-research.pdf#page=37).

## Commitments and shared proofs

Run `python3 experiments/commit_cover.py` to compare breadth-first proof search with exhaustive subset optimization and check greedy upper and dual lower bounds. The standard suite covers all 4,056 coverable incidence tables with one to three items and one to four sets, plus a six-cycle and two disjoint triangles. See [§§34–35](../paper/mpi-research.pdf#page=35).

## Grammar research notes

Run `python3 scripts/check_notes.py` for the supplement tables. This is separate from the release checker. It needs NumPy and Node.js. Keep Python assertions enabled. The frozen neural ledgers used NumPy 2.3.5. Floating-point kernels on other platforms can affect a stopping decision.

| Command from the repository root | Scope |
| --- | --- |
| `python3 experiments/mpi_grammar.py` | [Note 01](../paper/MPI-Grammar.tex). Nine small decision trees, deterministic frequency sums and streaming checks on permutations of three objects. |
| `python3 experiments/paid_grammar.py` | [Note 02](../paper/MPI-Compute.tex). Short-word enumeration, threshold sets, gate and memory bounds, and output recomputation. |
| `python3 experiments/paid_grammar.py --out paid-run.csv` | Execute 18 configurations on 12 streams each. Compare numerically with [paid_grammar.csv](../results/paid_grammar.csv). |
| `python3 experiments/neural_exchange.py --out neural-run.csv` | Fit small ReLU networks from a common initialization. Reproduce the rounded [neural table](../results/neural_exchange.csv) from a more detailed ledger. The reported run used NumPy 2.3.5. |
| `node experiments/pilot_threshold.js > pilot-run.csv` | [Note 03](../paper/MPI-Unknown-Grammar.md). Evaluate the Bayes risk at 18 horizon and pilot-count combinations. Compare numerically with [pilot_threshold.csv](../results/pilot_threshold.csv). |
| `python3 experiments/shared_words.py --out shared-run.csv` | [Shared transfer](../paper/MPI-Shared-Words.md) with and without singleton training labels. Check all [18 rows](../results/shared_words.csv) including the zero and shuffle controls. |
| `python3 experiments/price_shared.py --out prices.csv --svg prices.svg` | Reprice the frozen seed means. Verify the [64 crossings](../results/shared_prices.csv) including limits and [both plots](../results/shared_prices.svg). |
| `python3 experiments/verified_dfa.py` | [Unknown rule](../paper/MPI-Verified-Learning.md). Check the online learners, failure bounds and selector witnesses with no state count supplied to either learner. |
| `python3 experiments/dfa_prices.py` | [Price theorem](../paper/MPI-DFA-Prices.md). Check the packed digit automata, exact optimal probe schedules on small games and the guarded vote. Standard library only. |

For typeset copies of the first two notes, compile `MPI-Grammar.tex` and `MPI-Compute.tex` in `paper/` with a full XeLaTeX distribution. Only the source is included for these supplements. The third note is readable directly on GitHub.

### How to read the results

**Arithmetic.** The letter probabilities are 1/4, 1/9 and 1/36. The remaining probability 11/18 stops a word. The two sides share a law but have different data. The column `early` reports unweighted preparation gates. The policy expectation is `weighted = price * early + online`. Compare `obs_gate` to `weighted` and `obs_ram` to `ram_ub`. The lower bounds apply to population optima. A sample average can be outside the interval. The file records population predictions and a separate recount from requested sets on the same seeded streams. The recount groups words by length and letter multiplicities. The Python implementation instead groups probability exponents and checks each executed ledger against the distinct keys. Allow two units in the sixth decimal place for rounding.

**Neural.** Every key has a separate 5–8–1 ReLU network. A support set contains 16 rows, or 96 for words longer than three letters in the length condition. A calibration batch of 512 fits per size is disjoint from the 12 evaluation seeds. The four schedules within each condition must give exactly the same predictions on all requested pairs. FLOPs count the executed training steps, the held-out forward pass and one sum per materialized pair. Cache traffic, setup, comparisons and validation are outside this meter. This tests moving the same work between phases. It leaves the learning rule fixed.

The short neural CSV transcribes the rounded table from Note 02. The [full ledger](../results/neural_ledger.csv) also records the split by training and scoring. The reproduction script reports raw FLOPs, split into training and scoring. Divide `pred_online` and the sum of `online_fit` and `online_score` by a million to compare with the table. The exchange rate divides mean online work saved from the price-one baseline by mean unweighted early work. A zero denominator leaves the rate blank. The paired standard error divides the sample standard deviation of savings minus estimated rate times early work by the square root of the seed count and by mean early work. It conditions on calibration. Differences in floating-point libraries can affect stopping near a threshold.

**Unknown source.** Two laws share the conditional distribution of letters. The number of continuations in the pilot sample determines their likelihood ratio. The executable compares the binomial shortcut with direct small sums. The table gives the mean excess bill under an equal prior, including a column with pilot fees. It evaluates a fixed pilot count rather than an optimal stopping rule.

## Deletion and timing checks

Run `python3 experiments/krl_necessity.py` for the [three deletion tests](../paper/MPI-Necessity.md). The checker enumerates different preparation depths per tag and compares a backward recursion with the analytic cost. It is also part of the standard suite.

## Primary checks

| Command | What it checks |
| --- | --- |
| `python3 experiments/proof_frontier.py` | Tiny instances of the length-frontier obstruction and coordinate-query examples. The parametric proofs are in Lean. |
| `python3 experiments/transfer_audit.py` | All 4,850 held-out edges with 608,384 local assignments integrated exactly, small quotient tests and interaction identities. |
| `python3 experiments/krl_bench.py --out /tmp/mpi-krl.csv` | Five task panels and the matched workload. Also exercises the shifted formula, optional envelopes, feedback changes, tied workloads and blind probes. |
| `python3 experiments/robustness.py` | Scores for all eight policies, exact coefficients and crossings of the §27 envelope, phase prices, Shapley and removal effects, and Peano reinitialization. |
| `python3 experiments/test_menu.py` | Cost intervals from 300 partial records and one-copy diagonal constructions for nine label sizes. |
| `python3 experiments/encoder_cost.py` | Exact optimal depths and uniform read counts for one-bit tasks and 186 tied-action menus. Included in the default suite. |
| `python3 experiments/reusable_calibration.py` | Exact row elimination over rational numbers for the two polynomial devices in §§7–8. Also run by the default checker. |
| `python3 scripts/check.py --experiments-only` | Regenerates a temporary CSV, checks equality to the archive, verifies accounting and runs the primary experiments. |

The extended run includes [arithmetic rewrite paths](pa_geodesics.py), [a bit-volume machine](pa_meter.py), [logic costs](proof_cost.py), [passive and active evidence](discovery.py) and [incidence-based transfer](hidden_geometry.py). The exact invocation for each is in [check.py](../scripts/check.py). The extended rewrite audit uses cap 4. The optional larger enumeration described in the source takes longer.

## Checking a restricted test menu

[The interval check](test_menu.py) computes shortest paths on a three-state directed graph. It varies two directed costs, the setup charge, the observed state and the observed bill. It enumerates every feasible profile independently of the endpoint formula and compares the resulting set of possible hidden bills with [Theorem 5.1](../paper/mpi-v0.3.pdf#page=5). Of 300 records, 89 identify one bill and 211 leave multiple possibilities.

The same script applies the three local maps of [Theorem 12.1](../paper/mpi-v0.3.pdf#page=13) to each nonzero coefficient of the sparse tensor times one wire, for 2 through 512 labels in powers of two. It checks the entire output including multiplicities and the slice obstruction one bit below the claimed price. The [Lean proof](../proofs/MPI/OneCopy.lean) covers arbitrary admissible dimensions and routing.

## Constructing a sufficient key

The [encoder test](encoder_cost.py) first solves the projection and parity tasks for $n=1,\ldots,8$. For the five-action problem of [§10](../paper/mpi-v0.3.pdf#page=10), it enumerates all 31 nonempty action menus at each size $n=3,\ldots,8$. A menu is infeasible if some input has no permitted action.

Each adaptive subproblem is a set of histories $S$ consistent with the transcript. Stop for free if the menu contains an action optimal throughout $S$. Otherwise try every coordinate splitting $S$ into nonempty cells $L,R$. The two objectives use independent minimizations.

$$
D(S)=1+\min_j\max(D(L_j),D(R_j)),\qquad
W(S)=|S|+\min_j\big(W(L_j)+W(R_j)\big).
$$

Here $W$ is the sum of path lengths. The uniform mean divides it by $2^n$ at the root. The checker also prices the register by its fixed-width bit length and compares costs on both sides of the switch and at equality. The proof for arbitrary input size is in [EncoderCost.lean](../proofs/MPI/EncoderCost.lean).

## Persistent calibration

The two devices have independent unknown polynomials of degree below $k+d$. A reading contributes one Vandermonde row in one of two disjoint column blocks. Each library begins with $d$ historical readings at negative inputs on one device. For the mixed tests, request any of three nonnegative inputs from either device. Use every word of lengths 0 through 5 and parameter pairs $(k,d)=(1,3),(2,4),(3,2)$. This gives $3(1+6+6^2+6^3+6^4+6^5)=27{,}993$ words. The checker compares both observed costs with the bound at delivery fees 0, 1 and 3.

For each parameter pair it also checks the first 35 prefix lengths starting at zero of the increasing-input stream on device A. Each new row is reduced against the already stored pivots. Expected counts are used only in assertions. The general result and the exact truncated-rank construction are in [the proof index](../proofs/README.md#persistent-knowledge). No files or measurements are written by this test.

## Experimental contract

In [krl_bench.py](krl_bench.py), the public machine supplies each policy template. A private selector costs one per enabled flag. Its installed assets and training actions are additional. Flags are ordered knowledge, reasoning, learning. All eight combinations are forced separately. A branch may leave an enabled operation unused. The code chooses the branch using the flags and public information. Agent labels appear only in reporting and comparisons.

| Task | Workload | Main comparison |
| --- | --- | --- |
| Peano | 90 products on addends 1–10 and multipliers 2–10 | Installed add-two lemma, temporary lemma and an add-three lemma obtained after training on 3 × 1. |
| Series | 10 training samples and 32 test lengths from 16 through 47 | Load a formula, synthesize a Newton-basis circuit or sum by repeated or binary composition. |
| Hidden | 99 spokes, one calibration edge, 100 new pairs | Lookup, fresh inference or a retained polarity bit. Two polarities and a complementary pair of spoke arrays are averaged. |
| Shift | Same questions with reversals before trials 41 and 81 | Compare resetting to a snapshot with retaining feedback. Every unsuccessful submission has to be corrected. |
| Algebra | All 720 bijections on six symbols, 36 chains per bijection | Compare rule scans, a temporary index and a persistent index in a fresh signature. |
| Matched | 2 × 3 and 3 × 8 | Selected from all 4,005 unordered pairs. Exclude this extra panel when pooling. |

The calibration accounting in §21 compares three named policies without selector fees. The eight-policy experiment charges the Learner an additional one-step selector, changing its stable cost at 100 tests from 2,604 to 2,605. The aligned and unaligned arms of the transfer audit answer a different question from allowing test-time correction.

## Reading the CSV

Each row is an aggregate for one forced configuration. The `b` prefix protects leading zeros in flags and optimizer labels.

| Field | Meaning |
| --- | --- |
| task, agent, flags | Panel, reporting label and three flags in KRL order. Control names the four additional policies. |
| K, R, L | Signed gross event savings with the reasoning branch added first, then knowledge, then persistent learning. |
| U | Frozen bill less online bill. Online corrections are charged as they occur. |
| B | Setup, installed knowledge and training cost. |
| frozen, online | Alternative test runs from the same initial state. |
| J | Setup plus online cost. The frozen comparison is excluded from the bill. |
| J_min, optimizers, I_pct | Per-panel minimum across all eight policies, attaining flags and 100 times the minimum divided by the row cost. |
| G, V | Cost at 000 less the forced cost, and the maximum forced gain among available subsets. |
| D3_G, D3_V | Three-way contrasts of the raw and optional tables. Each is constant within its panel. |

The aggregate in §24 first sums each configuration over the five panels. The minimum of those sums is 7,532. Summing the panel minima instead gives 7,481, which would allow different configurations in different panels. Reordering the three attribution steps redistributes the signed savings while keeping their sum fixed.

## Sensitivity checks in v0.11

The [new check](robustness.py) reads the same 48 rows. The five reset panels determine the mixture results. The Matched pair is used only to test adding a sixth episode. For each trial weight ratio the script compares the closed formula with all 32 corner weights and eight competitor rows. It checks the branch coefficients and signs with exact fractions.

The reuse experiment first invokes the Peano simulator separately on all 90 products and each of the eight configurations. From each single-question bill it removes setup, sums the execution costs and compares the result with the panel's online column. For m uses, 90 times the expected cost equals 90 times setup plus m times that column. These affine bills require the original test-time rule that temporary lemmas expire after each question.
