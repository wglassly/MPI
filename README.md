# Measuring Problem-Solving Intelligence

**haodi li and GPT** · v0.4 review draft · 21 December 2026

[v0.4 review PDF](paper/mpi-v0.4-draft.pdf) · [Source](paper/mpi-v0.4-draft.tex) · [中文导读](paper/outline-v0.4.zh.md) · [Technical companion](paper/mpi-research.pdf) · [v0.3](paper/mpi-v0.3.pdf) · [v0.3 source](paper/mpi-v0.3.tex) · [Questions and answers](paper/QA.md) · [Proof index](proofs/README.md) · [Experiments](experiments/README.md) · [Results](results/krl.csv) · [License](LICENSE)

## Operational foundations

The evaluation protocol fixes the required output, observable histories, retention rules and prices. Task difficulty is the infimum cost over admissible policies. The marginal value of additional knowledge is the decrease in this infimum when the initial resources change. Program efficiency compares actual and optimal costs at fixed initial resources.

The [opening example](paper/mpi-v0.4-draft.pdf#page=4) distinguishes a reduction in derivation cost of eight units, net savings of five after construction and a marginal value of three for a supplied lemma. The [enumeration](experiments/opening_ledger.py) and [Lean proof](proofs/MPI/Efficiency.lean) verify the corresponding finite model.

## Main results

- [§§2–3](paper/mpi-v0.4-draft.pdf#page=6) distinguish total efficiency $I=J^*/J_A$ and excess efficiency $I_E=(J^*-c_0)/(J_A-c_0)$ on their positive domains. Aggregation by expenditure shares selects the first power among nonconstant scales when the two costs are additive.
- [§§4–6](paper/mpi-v0.4-draft.pdf#page=9) give a decomposition at a complete interface, a conversion distance for reusable knowledge and a simultaneous separation of three permissions.
- [§7](paper/mpi-v0.4-draft.pdf#page=15) derives a local certificate and an exact finite minimax loss identity under perfect recall and the stated policy closure assumptions. [Corollary 7.3](paper/mpi-v0.4-draft.pdf#page=18) identifies all attainable aggregate loss pairs across least favorable laws.
- [§§8–13](paper/mpi-v0.4-draft.pdf#page=19) distinguish representation size from acquisition cost, derive price bounds for word grammars and automata, and specify when observation costs compose.
- [§§14–20](paper/mpi-v0.4-draft.pdf#page=34) treat translation, restricted tests, consumable resources, reliability, experiments and evidentiary limits.

Build the standalone review draft by running `xelatex mpi-v0.4-draft.tex` twice in `paper/`. The older research edition remains the technical companion. The section numbers below refer to that edition or to the named release.

## Research branch · Failure prices for automata

With a compulsory check and a failure price $r$ times the price of a query, the [DFA price theorem](paper/MPI-DFA-Prices.md) gives the worst-case excess in query units for $d\ge2$, $s\ge16$ and $1\le r\le s$.

$$
V=\Theta\!\left(\min\!\left\{m,\frac{ds\,r\log_2 s}{\log_2(1+r)}\right\}\right).
$$

The long-horizon cost rises from order $ds\log s$ at equal prices to $ds^2$ at $r=s$, even with free local computation. A polynomial-work strategy attains the latter order for $cs\le r\le s$ at fixed $c>0$ under the stated word-length conditions. [Lean checks the one-digit optimum](proofs/MPI/DFAPrice.lean). The weighted asymptotic law and threshold policy have mathematical proofs in the note.

[Three deletion tests](paper/MPI-Necessity.md) hold one task law fixed and retain two permissions at a time. Each omission can cost an unbounded factor. [The timing theorem](proofs/MPI/PricedReuse.lean) couples the hidden digit to the requested proof and prices the moment at which feedback becomes usable.

## How the models fit together

For a chosen system, specify observable histories, permissible commits, reuse and event prices. Separate the compulsory charge before comparing excess costs. Under the finite protocol of [Theorem 9.1](paper/mpi-v0.4-draft.pdf#page=21), change only the nonnegative unit price of one event. For each fixed law the intercept, terminal slope, positive breakpoints and slope drops determine a unique representation.

$$
D_\nu(x)=a_\nu+b_\nu x+\sum_i w_{\nu i}\min(x,z_{\nu i}),\qquad
V_U(x)=\max_{\nu\in\operatorname{conv}(\mathcal P)}D_\nu(x).
$$

The laws attaining this maximum give the attribution interval at that price. Even two worlds and two actions can require a continuum of maximizing laws as prices vary. [Exact examples](experiments/witness_geometry.py) illustrate both effects.

To derive thresholds from operations, [Propositions 9.2–9.3](paper/mpi-v0.4-draft.pdf#page=23) separate bounds on the repriced quantity and the remaining expenditure. For finite rows, an unconstrained fractional allocation exists exactly when the corresponding scalar bound holds at every price. Grammar transcripts and digit tests supply allocations with a direct interpretation. [Corollary 10.3](paper/mpi-v0.4-draft.pdf#page=26) constrains even coded preparation in every asymptotically efficient grammar policy. The following comparisons use the threshold sum

$$
H(x)=\sum_i w_i\min(x,z_i).
$$

| Contract | Variable price and alternative | What the curve determines |
| --- | --- | --- |
| [Grammar queries](paper/MPI-Grammar.tex) | Early price versus probability of ever needing a coefficient | Upper bound and lower bound within the simultaneous first-use correction |
| [Scalar work](paper/MPI-Compute.tex) | Early price versus block or pair activation probability | Exact pair bill for one scalar per block, weighted gate bounds for larger blocks |
| [Verified DFA](paper/MPI-DFA-Prices.md) | Failure price in purchase units versus remaining candidate count | Exact Bayes cost per digit with weight $1/b$. A maximum over packed digit families recovers the minimax order. |
| [Unknown grammar](paper/MPI-Unknown-Grammar.md) | The source determines the thresholds before they can be estimated | Uniformly matching the oracle is stronger than matching its growth rate. |

[Section 39](paper/mpi-research.pdf#page=40) gives a joint stream theorem for independent hidden inputs with separate paid channels and an example of double counting with a shared hidden bit. [Sections 40–41](paper/mpi-research.pdf#page=41) prove transfer of growth orders under uniform mutual constant-cost simulation. In Note 03 with one scalar per block, repricing early work from half price to full price preserves these orders and eliminates the need for pilots. Uniform distortion tending to one in both directions up to a common change of units suffices to transfer the pilot threshold.

[Section source](paper/MPI-Systems.tex) · [Formal scope](proofs/README.md#price-curves-and-system-comparisons) · [Numerical checks](experiments/price_curve.py)

## Timing and the value of feedback

The [research draft, §§31–35](paper/mpi-research.pdf#page=32) specifies the derivation rules, observable history and lifetime of each commitment. If preparation can be replayed with unchanged continuation and a write fee at most $w$, a fixed relative price $0<\lambda\le 1$ gives $J_{RL}\le J_{KRL}/\lambda+w$. The classical [value of information](https://doi.org/10.1109/TSSC.1966.300074) vanishes for a common finite menu exactly when all positive-probability outcomes have a common optimal action. A late seal and one write with the same information, options and lifetime differ by at most the installation fee.

The [complexity of information value](https://doi.org/10.1613/jair.2737) has been studied in graphical models. Here the difficulty already occurs in optimizing a proof for one world. A depth-two system built from $m$ sets with minimum cover size $\tau$ saves exactly $(m-\tau)/2$ when the bit arrives before sealing. The draft gives checkable upper and lower bounds.

[Section source](paper/MPI-Commitment.tex) · [Lean coverage](proofs/README.md#necessity-and-feedback-timing) · [Exhaustive check](experiments/commit_cover.py). Run `python3 scripts/build_research.py` with XeLaTeX to build the integrated draft from the unchanged v0.3 source.

## Working paper v0.3

**Identifiability from short tests.** Choose a program before the hidden task is drawn. Charge setup, observations, computation, verification and updates once each. Specify what survives between requests.

In the [two-device experiment](paper/mpi-v0.3.pdf#page=8), each library starts with four measurements. Every test of up to two requests costs the same from either library. On a stream of distinct requests to device A the largest relative gap occurs at the sixth request.

| Requests | Full bill from K | Full bill from L | Ratio |
| ---: | ---: | ---: | ---: |
| 2 | 8 | 8 | 1 |
| 3 | 9 | 10 | 10/9 |
| 6 | 12 | 16 | 4/3 |
| 20 | 26 | 30 | 15/13 |

## What a test record identifies

[Theorem 5.1](paper/mpi-v0.3.pdf#page=5) gives an exact interval for an unmeasured task under the stated cost inequalities. If an observed output $Q$ costs $a_Q$ after setup and $h(Y\mid X)$ is the cost of producing $Y$ from $X$, then

$$
a_Q-h(Q\mid T)\le f(T)\le a_Q+h(T\mid Q).
$$

Intersect these intervals with the setup and cold-start bounds. Every remaining value is compatible with the inequalities. Actual programs may face further restrictions. [Lean checks the integer extension](proofs/MPI/TestMenu.lean).

**Persistent observations.** Under unit purchases and matroid rank, a causal policy attains the minimum on every prefix. For equal build costs $B>0$, one-time conversion distance $d$, delivery fee $c$ and agreement through $k$ public requests, [Theorem 7.1](paper/mpi-v0.3.pdf#page=7) gives the worst ratio at length $n$.

$$
D_n^{\rm worst}=1+\frac{\min\{d,(n-k)_+\}}{B+cn+k}.
$$

The two devices attain both endpoints on every prefix. For $c,d>0$ the envelope peaks at $k+d$. Free copying alone does not imply the bound. [§8.2](paper/mpi-v0.3.pdf#page=8) gives a counterexample.

**Producing the retained state.** In one five-action decision problem, two labels force every encoder to read all $n$ bits. Three labels attain a uniform mean of $3/2$ reads. With a fixed charge per stored bit the preferred width changes at $n-3/2$. See [Theorem 10.2](paper/mpi-v0.3.pdf#page=11) and [the encoder proof](proofs/MPI/EncoderCost.lean).

**Consumable supplies.** The diagonal and sparse tensors from [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) agree on every two-site matrix at every budget. For one copy and $2^q<d$ with integer $q\ge1$, the pair record leaves the interval $[0,q]$ for a shared $q$-bit label. The two supplies cost **0 and exactly $q-1$ extra bits**. [Theorem 12.1](paper/mpi-v0.3.pdf#page=13) combines the standard diagonal slice-rank bound with an explicit matching wire construction. [Lean checks both directions](proofs/MPI/OneCopy.lean). This experiment changes which resources can be copied. No tensor conversion rate enters the persistent observation bound.

## Prior information and the cost of reuse

Three research notes extend the setup and reuse model in §§26–30. The v0.3 manuscript stays fixed. The [finite converse guide](paper/MPI-Finite-Proofs.md) covers two new Lean proofs for the query and scalar models. The pilot equivalence has separate finite cost hypotheses.

| Note | Quantity | Result |
| --- | --- | --- |
| [01 · Compositional queries](paper/MPI-Grammar.tex) | Acquisition of coefficients | For a known family of interactions of maximum order $r$, a causal learner and a converse agree to leading order $m^\alpha(\log m)^{r-1}$ under the independent word grammar. |
| [02 · Arithmetic and memory](paper/MPI-Compute.tex) | Computation of pair sums | For two independently drawn words and one scalar per word, the exact expected arithmetic optimum is the priced number of distinct pairs. It exceeds the order of a whole-score query bill by a logarithmic factor. |
| [03 · Learning the source](paper/MPI-Unknown-Grammar.md) | Uniform matching of an informed policy | With a fixed alphabet, positive probability floor and a fixed early discount, uniform matching holds exactly when the available pilot count satisfies $N_m/(\log m)^2\to\infty$. |

In Note 02, $y_{uv}$ is the sum of the fitted means of two disjoint data blocks. Write $w_j$ for the smaller of the early price and the probability that index $j$ occurs, $D$ for the sum of $w_j$ over pairs, and $h_i$ for the sample count of block $i$. Even programs that never explicitly compute a mean obey

$$
D+\sum_i (h_i-2)_+w_i\le A^*\le D+\sum_{i:h_i>1}h_i w_i .
$$

The proof cuts the computation graph at every gate producing a score. It then counts the remaining scalar combinations without charging the score gates twice. A separate reset-machine result includes memory traffic. It gives a sharp first correction to one read per request when sample counts grow at least quadratically under the specified block design.

[Reproduction guide](experiments/README.md#grammar-research-notes) · [Arithmetic ledger](results/paid_grammar.csv) · [Neural experiment](results/neural_exchange.csv) · [Pilot cost](results/pilot_threshold.csv)

[The Lean theorem](proofs/MPI/PilotWord.lean) proves the equivalence for any experiment satisfying the finite cost interface. The [proof guide](paper/MPI-Pilot-Proof.md) identifies each hypothesis and the remaining hand proof for the real-input machine.

**Learning an unknown rule.** With a local verifier and a unit fee for a rejection or purchased value, the [unknown-size learner](paper/MPI-Verified-Learning.md) has tight worst-case excess $\Theta(\min\{m,ds\log s\})$ on binary machines with at most $s$ states and $d$ letters. The compulsory checks cost $mv$ separately. A polynomial-work alternative makes at most $s-1$ mistakes using additional paid queries. [Lean verifies both finite bounds](proofs/MPI/DFAContract.lean) and the [implementation checks](experiments/verified_dfa.py) cover both learners.

**Amortization of shared training.** Training on words of lengths 2–3 gives 79.224% first-pass exactness at lengths 7–9, versus 0.033% with labels shuffled within length. The [label-price and reuse chart](paper/MPI-Shared-Words.md#label-price-and-reuse) charges training, support and verification. Free support and checks favor direct fallback at every horizon. At 200 FLOPs per support example, five examples per training matrix and free checks, the two shared policies recover their costs at 60 and 18 streams respectively, without and with singleton labels.

## Necessity of the three permissions

The [single-judgment experiment](paper/MPI-Separation.md) proves sufficiency. Preparation, sharing within a proof and persistent learning each save an unbounded factor when added alone. Preparation and learning can substitute for each other there.

In [the deletion experiment](paper/MPI-Necessity.md) all three permissions are necessary on one family. With 16 deliveries, 256 possible proof tags and a transient parity observation, the optimal bill is 34. Deleting preparation, sharing or learning while keeping the other two costs 289, 7,953 or 273 respectively. Keeping the observation available online removes the penalty for deleting preparation. [Lean checks the three ratios and the control](proofs/MPI/KRLNecessity.lean).

For a known cap of $s$ states on $D$ letters, request all $m$ words of length at most $s-2$. Purchasing labels alone costs exactly $m$ in the worst case. With optional checks at price $v$ between zero and one and a unit failure fee, the acquisition bill is $\Theta(mv+Ds\log s)$. [The finite bounds](proofs/MPI/DFAWitness.lean) allow arbitrary paid probes. The local computation used by the upper bound is free in this model.

## What the score means

The reported efficiency is the optimal expected bill divided by the actual expected bill, with the same contract and admissible policies. [Proposition 3.1](paper/mpi-v0.3.pdf#page=3) shows that normalization, monotonicity, unit invariance and chaining allow every power $(x/y)^\alpha$ with $\alpha\ge0$. All positive powers agree on rankings. We choose the first power to report the fraction of expenditure required by the benchmark. For nonconstant scores the packet equality is equivalent to choosing this scale.

## Reading the revision

| Topic | v0.2 | v0.3 |
| --- | --- | --- |
| Score comparison and calibration | §23 | [§3](paper/mpi-v0.3.pdf#page=3) |
| Complete and restricted test menus | §24 | [§§4–5](paper/mpi-v0.3.pdf#page=4) |
| Persistent knowledge and delayed separation | §§29–31 | [§§6–8](paper/mpi-v0.3.pdf#page=6) |
| Sufficient states and acquisition | §§10, 32 | [§§9–10](paper/mpi-v0.3.pdf#page=9) |
| Pair tests, joint orders and multiple copies | §§21–23 | [§§11–12](paper/mpi-v0.3.pdf#page=12), [Appendix A](paper/mpi-v0.3.pdf#page=34) |
| Recovery, prices and pooling | §§24–28 | [§13](paper/mpi-v0.3.pdf#page=14), [Appendices B–E](paper/mpi-v0.3.pdf#page=35) |
| Proof costs, arithmetic and discovery | §§3–9 | [§§14–20](paper/mpi-v0.3.pdf#page=15) |
| Transfer, interventions and equal total bills | §§11–15 | [§§21–25](paper/mpi-v0.3.pdf#page=22) |
| Task laws, reuse, deadlines and limits | §§16–20 | [§§26–30](paper/mpi-v0.3.pdf#page=27) |

The five panels compare eight specified policies. Four programs tie at 38 steps on a selected pair of problems. Interventions separate them. Policy 111 maximizes the worst score over sets of task mixtures containing the uniform law, yet can lose at particular mixtures. The [Q&A](paper/QA.md) explains the ranking threshold and the selection of the tied pair.

## Reproduce v0.3

Use Python 3.10 or later and Lean 4.19.0 with Lake. Both projects use their standard libraries.

```sh
git clone https://github.com/wglassly/MPI.git
cd MPI
python3 scripts/check.py --extended
```

The [checker](scripts/check.py) builds the proofs and audits 3,958 theorem declarations including generated auxiliaries in 63 modules. It reproduces all 48 CSV rows byte for byte. The standard suite includes 27,993 mixed streams, 105 prefixes, 186 encoder menus, 300 partial records and nine exact tensor constructions. Use `--experiments-only` to skip Lean. The [proof index](proofs/README.md) distinguishes the discrete proofs from the real-variable arguments and external inputs.

To build the 39-page paper with a full TeX distribution, run `xelatex -halt-on-error mpi-v0.3.tex` twice in `paper/`. The checked PDF uses Tectonic with an offline font bundle. Pagination can vary with fonts.

## License and citation

The software and Lean proofs use the MIT License. The paper, documentation and accompanying tables use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

Previous manuscripts are preserved at [v0.2](paper/mpi-v0.2.pdf), [v0.12](paper/mpi-v0.12.pdf), [v0.11](paper/mpi-v0.11.pdf) and [v0.1](paper/mpi-v0.1.pdf). The [v0.2 Q&A](https://github.com/wglassly/MPI/blob/a78b7bc8522af158561a05099765d0b7da8019f1/paper/QA.md) uses the original numbering.
