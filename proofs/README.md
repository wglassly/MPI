# Proof index for MPI v0.2

[Paper](../paper/mpi-v0.2.pdf) · [Review Q&A](../paper/QA.md) · [Aggregate import](MPI.lean) · [Axiom audit](../scripts/Audit.lean)

Run `lake build` in the repository root. To recheck a single file after the build use, for example, `lake env lean -DwarningAsError=true proofs/MPI/ProofBenchmarks.lean`. Import paths are prefixed by `MPI.`. Declaration names below use their original namespaces. Dependencies include `ProofDag` → `KnowledgeCut` → `KnowledgeValue`, with `VerifiableTasks` also importing `ProofDag`. Both v0.11 modules import `Robustness`.

## Reading guide

| Paper | Module | Entry points and scope |
| --- | --- | --- |
| §2 | [BitVolume](MPI/BitVolume.lean) | `BitVolume.calibrated`, `BitVolume.unique_bill`, `BitVolume.stable_order`, `BitVolume.ratio_test`. Natural-number rates, explicit additivity and positive prices over finitely many ports. |
| §3 | [ProofDag](MPI/ProofDag.lean) | `ProofDag.exact_spectrum`, `ProofDag.optimum_iff`, `ProofDag.common_minimum`, `ProofDag.no_junk`. Finite occurrences from an empty context. See KnowledgeCut for supplied sources. |
| §3 | [ProofTransport](MPI/ProofTransport.lean) | `ProofTransport.iff_collapse`, `ProofTransport.duality`, `ProofTransport.D_triangle`. Transport bounds and collapse under unrestricted logical equivalence. |
| §§3–4 | [KnowledgeCut](MPI/KnowledgeCut.lean) | `KnowledgeCut.paste`, `KnowledgeCut.split`, `KnowledgeCut.eliminate`, `KnowledgeCut.paid_eliminate`, `LocalRules.unbounded`. Cut hypotheses, fixed call discipline and sensitivity to primitives. |
| §§3–4 | [KnowledgeValue](MPI/KnowledgeValue.lean) | `KnowledgeValue.dag_minimum`, `KnowledgeValue.bounds`, `KnowledgeValue.gain_isometry`, `KnowledgeValue.optimal_first`, `KnowledgeValue.descent`. Finite derivable target bundles and persistent judgments. |
| §4 | [KnowledgeSelection](MPI/KnowledgeSelection.lean) | `KnowledgeSelection.Cut.forced_cost`, `KnowledgeSelection.Cut.optimal_via_exact`, `KnowledgeSelection.Cut.three_losses`, `KnowledgeSelection.Cut.trichotomy`. A cut must preserve visits in both directions. Finite greatest lower bounds are distinct from attainment. |
| §§5–8 | [ProofBenchmarks](MPI/ProofBenchmarks.lean) | Exact proof costs and queries. The detailed entry points appear below. |
| §§5–6 | [PAMetric](MPI/PAMetric.lean) | `PAMetric.exact_normalization` gives minimal normalization in the module's two rewrite modes. `PAReuse.gap_ten` checks a sharing example. |
| §6 | [PAInduction](MPI/PAInduction.lean) | `PAInduction.one_iff`, `PAInduction.distance_formula`. A separate metric counting inductions on ordered sum trees with distinct variables. |
| §6 | [ConjunctionCost](MPI/ConjunctionCost.lean) | `ConjunctionCost.lower`, `ConjunctionCost.check_exact`, `ConjunctionCost.LastSwap.exact_last`. Modified valuations, replay and a family of final transpositions. |
| §7 | [DiscoveryBound](MPI/DiscoveryBound.lean) | `DiscoveryBound.uniform_half`, `DiscoveryBound.exact_iff`. Adaptive binary queries with depth-bounded fan-in-two gates, and a parity target on distinct bits. |
| §§2–3, 7–9 | [VerifiableTasks](MPI/VerifiableTasks.lean) | `ChargedRun.run_iff_dag`, `Family.invariant`, `Family.eliminate`, `Binary.reduction`, `Selection.identity`, `Selection.compatibility`, `Selection.two_losses`, `Selection.refine_cut`, `PaidSelector.gap`. Versioned traces and uniform programs, with finite mass lists and natural costs. |
| §§7, 10–11 | [DiscoveryEvidence](MPI/DiscoveryEvidence.lean) | `DiscoveryEvidence.ceiling`, `DiscoveryEvidence.attainable`, `DiscoveryEvidence.coarsest`, `RelationDiscovery.odd_cycle`. Finite evidence classes, predictive sufficiency and binary relations. |
| §§10–12 | [TransferLearning](MPI/TransferLearning.lean) | `Transfer.no_update`, `Transfer.amortization_only`, `QuotientRisk.lossless`, `QuotientRisk.menu`, `Calibration.same_key`, `Calibration.full_range`, `Calibration.economics`. The calibrated and uncalibrated star models have different key definitions. |
| §§10–12, 15 | [MechanismAudit](MPI/MechanismAudit.lean) | `Envelope.identification`, `Contrast.same_observation`, `Continuing.costs`, `Matched.tie`, `Matched.best_eight`, `Matched.components`, `Matched.heldout`, `Mechanism.two_binary_steps`, `Synthesis.reduction`. Signed gains, matched policies and a bounded verifier. |

## Robustness, reuse and deadlines

[Robustness.lean](MPI/Robustness.lean) extends the original 15 modules. It imports Std only. All names below use the namespace `MPIRobustness`.

| Q&A | Entry points | Hypotheses and scope |
| --- | --- | --- |
| 2 | `exact_invariance`, `reversal` | Corresponding programs and positive attained optima. The reversal uses two price schedules for every positive workload. |
| 3–4 | `mixture_floor`, `panel_floor`, `box_exact`, `panel_radius`, `explicit_flip` | Repeated panels represent rational mixtures. Bounds on all five weights are independent. The minimum gap is attained by choosing endpoints. |
| 4 | `price_radius`, `tie_fragility` | Reprice setup and online costs with traces fixed. This experiment keeps panel weights equal. |
| 6 | `pooled_credit` | Checks six times the Shapley credits of the forced net-gain table. |
| 7 | `deadline_identity`, `recover_optimum` | Integer times and unit-mass runs. The cap in the recovery lemma exceeds the total hard bill. |

The [check script](../scripts/check.py) builds temporary Lean examples directly from the archived CSV. These certify equality of the integrated row, all eight cost rows, the setup and online bills, and the six-order credit sums with their formal counterparts. The check also compares the Peano affine table at 0, 1 and 90 uses against the setup and online columns. Zero is an intercept check only. The minimum theorem assumes a positive integer horizon.

| Paper | Lean declarations | Exact scope |
| --- | --- | --- |
| §16 | [MPICredalAudit](MPI/CredalAudit.lean) · `score_test`, `split_panel`, `column_scale` | The threshold test for a rival uses integer weights and costs with the reference masses folded in. A split into copies preserves the threshold when their positive masses sum to the old mass. Positive column scaling preserves each endpoint comparison. |
| §17 | [MPICredalAudit](MPI/CredalAudit.lean) · `strict_separation`, `uniform_maximin` | A lower bound for 111 at all nonnegative weight vectors and a uniform witness against each other policy. Use five entries and nonzero total mass when interpreting ratios. |
| §18 | [MPICredalAudit](MPI/CredalAudit.lean) · `peano_crossing`, `signed_contrasts` | The minimum of the eight Peano lines at all positive integer horizons, scaled by 90. Removal costs and signed interaction coefficients on the forced table. |
| §19 | [MPIDeadline](MPI/Deadline.lean) · `mass_bound`, `recover_at_boundary`, `sharp` | Repeated worlds with integral masses. Equality at the threshold suffices. The sharpness witness pays strictly below the hard optimum under a smaller cap. |
| §20 | [MPIDeadline](MPI/Deadline.lean) · `common_cut`, `finite_setup_limit` | Uniform cutoff over the affordable candidates, assuming a finite list at every strict sublevel, individual eventual bounds and approximation from above. |

The [arithmetic audit](../experiments/robustness.py) checks the signs of the envelope polynomials and all 32 weight corners against every rival at selected rational radii. The paper proves why the branches cover all real radii. The probability arguments, infinite example and real-valued limits use ordinary mathematics. Lean does not import a measure theory library.

## Two-site and three-site outputs

[ATGSeparation.lean](MPI/ATGSeparation.lean) imports only Std. All declarations below are in `ATGSeparation`. The width argument of `sparse` is one less than the local dimension $d$. The number of supplied copies is fixed for each test.

| Paper | Entry points | What Lean checks |
| --- | --- | --- |
| §21 | `pair_iff`, `all_pairs`, `finite_tests` | Exact feasibility at each capacity, attained minima and equal savings for finite matrices. The characterization uses factorization through a bounded dimension. |
| §§21–22 | `diagonal_bound`, `price_bound`, `half_bound`, `unbounded` | Mixed-direction slice elimination, the integer bound $d^n \le 216^n b^2$ on added capacity $b$, and the gap above $kn$ bits at every positive batch size. |
| §22.1 | `concrete`, `int_test`, `mod_two_test`, `supply_control` | Integer and binary-field instances, the 16-bit example and the free construction using twice as many copies. |
| §22.2 | `sparse_wires`, `diagonal_certificate`, `transfer` | Expansion into wire products and a conditional bound for sums. The exact diagonal certificate is proved internally. The analytic two-error estimate from ATG is outside Lean. |

## Calibration, complete costs and conversion prices

All nine modules introduced in v0.2 are included in [the aggregate import](MPI.lean), directly or transitively. The formal threshold statements use products of integers in place of division. Read a ratio only at positive denominators.

| Paper | Module and declarations | Scope |
| --- | --- | --- |
| §23 | [MPIRepresentation](MPI/MPIRepresentation.lean) · `dichotomy`, `unique_score`, `squareFails`, `Positive.witness` | Ordered positive magnitudes, the extra calibration and a concrete rational instance. |
| §23 | [ATGScore](MPI/ATGScore.lean) · `packet`, `main`, `Experiment.fair`, `concrete_fair`, `robust` | Finite capacities, a choice before the order, a common benchmark and conditional transfer of an error certificate. |
| §24 | [MPIFullCost](MPI/MPIFullCost.lean) · `Model.directed`, `Model.tight_iff`, `proof_exact`, `sharp_two`, `score_control`, `recovery_iff` | Unequal constructions, attainment, a proof DAG instance, a score comparison and an equivalent recovery test under a financing condition. |
| §§25–27 | [MPIResourceCone](MPI/MPIResourceCone.lean) · `Technology.closed_cone`, `prices`, `radial`, `polar_complete`, `euclidean_misses`, `family` | Derives mixed conversion from two pure rates and structural rules. At $\omega=9/4$ the endpoint tests use $g+2w$ and $4g+9w$. |
| §§26–27 | [MPIWireTests](MPI/MPIWireTests.lean) · `identifies`, `combined`, `ray_bill`, `all_rays`, `both_sharp` | Equivalence at every finite two-site budget. Common-direction bills, unbounded conditional gaps and sharp full factors $9/8,10/9$. |
| §28 | [MPIPooled](MPI/MPIPooled.lean) · `split_iff`, `cost_iff`, `pooled_max`, `pooling_changes_answer` | Constructs the split, derives six inequalities, checks the attained maximum and the example $18/17$ versus $19/18$. |

The real convex separation theorem, general spectrum argument, Euclidean price formula, and optimal pure tensor rates are outside the Lean verification. `Technology` states its rate assumptions explicitly. `endpoints_are_consistent` supplies an abstract relation satisfying them. The paper treats general $\omega$ symbolically.

## Persistent knowledge

[**MPIReusable**](MPI/MPIReusable.lean) imports only Std. [**MPIReusableSharp**](MPI/MPIReusableSharp.lean) imports the first module. This pair is independent of the consumable tensor model.

| Paper | Namespace and declarations | Scope |
| --- | --- | --- |
| §29 | `MPIReusable.no_additive`, `persistent` | A price on freely duplicable inventory vanishes if additive. One-time simulation and a compulsory cost floor bound both full bills. |
| §29 | `MPIReusable.Rank.lower`, `online_exact`, `online_run`, `optimal`, `price_duality` | Arbitrary pre-purchases, causal attainment, a dual family of prices checked by local actions. |
| §30 | `MPIReusable.Rank.extract`, `delayed`, `symmetric_bound`, `dilution` and `MPIReusable.peak` | An independent subset witnesses every payment level. The larger ratio is controlled in both directions. The envelope is maximal at $k+d$. |
| §31 | `MPIReusable.Example.model`, `builds`, `distance`, `costs`, `local_tests`, `sharp`, `acquisition_unbounded` | Verifies the rank axioms for two devices, mixed short tests and an attaining stream for every horizon. |

The witness is a direct sum of truncated counts and shared observations. The paper realizes the counts by exact interpolation. The [independent elimination check](../experiments/reusable_calibration.py) works over rational numbers. Strict monotonicity of the envelope, the linear intersection interpretation and the license counterexample are proved in prose.


## Encoder cost and sufficient states

[EncoderCost.lean](MPI/EncoderCost.lean) imports [DiscoveryBound](MPI/DiscoveryBound.lean) for parity, bit flips and uniform counts, and [TransferLearning](MPI/TransferLearning.lean) for the finite decision risk. The input has zero-based addresses. Each tree carries an arbitrary key alphabet and its decoder receives only the key.

| Paper | Declarations in `EncoderCost` | Claim |
| --- | --- | --- |
| §§9–10, 32.1 | `risk_iff`, `menu_iff`, `compress` | Equality of risks for an installed decoder, action menus preserving the whole trace, and relabeling under unique optimal actions. |
| §32.2 | `need_all`, `scan_exact`, `balanced`, `separation` | Pathwise lower and upper bounds for arbitrary XOR supports. Uniform fiber counts for the two one-bit keys. The entropy statements follow in the paper. |
| §32.2 | `Either.common_task` | Both keys suffice for the same named-answer task and no constant action suffices. |
| §32.3 | `Ties.risk_cut`, `Ties.forced_bit`, `Ties.two_lower`, `Ties.any_lower`, `Ties.frontier` | The fixed five-action problem. Two labels force parity, three attain the pointwise lower bound even against an unrestricted alphabet. The mean comparison uses exact counts. |
| §32.4 | `Ties.two_priced`, `Ties.many_priced`, `Ties.switch` | Separate lower bounds by register width and the crossover for a rational storage price, with denominators cleared. |

[The independent checker](../experiments/encoder_cost.py) minimizes over all feasible action menus and splitting coordinates for small cubes. It does not supply the general lower bound.

## Exact benchmark declarations

All five groups below belong to [ProofBenchmarks.lean](MPI/ProofBenchmarks.lean).

| Topic | Declarations |
| --- | --- |
| 9 numeral targets | `AdditionExamples.exact_digits`, `AdditionExamples.exact_lemma`, `AdditionExamples.table`, `AdditionExamples.product_exact`, `AdditionExamples.divides_exact`, `AdditionExamples.products` |
| 11 logic targets | `LogicExamples.verified`, `LogicExamples.cost_K`, `LogicExamples.projection` through `LogicExamples.swap_other_pair` |
| 5 induction targets | `InductionExamples.zero_left`, `InductionExamples.succ_left`, `InductionExamples.one_left`, `InductionExamples.commutation`, `InductionExamples.association` |
| Query bounds and stopping | `Pruning.exact`, `SearchFrontier.Avoid.avoids_exact`, `SearchFrontier.Avoid.still_possible`, `SearchFrontier.ten_vs_1023` |
| Length caps and regret | `SearchFrontier.box_of_path`, `SearchFrontier.box_positive`, `SearchFrontier.identical_frontier`, `SearchFrontier.path_A`, `SearchFrontier.path_B`, `Regret.decomposition` |

## Limits of the checks

- The numerals, natural-deduction formulas and induction rows have explicit proof grammars. A larger calculus would require new lower bounds.
- Several statements in the paper extend a discrete result by elementary algebra. For example, §9 proves an epsilon criterion for infima in prose. Lean proves the attained version over natural counts. In §12 the formal envelope uses integers. The paper gives the real-valued argument.
- In §11, `Calibration.same_key` and `Calibration.full_range` give the equivalence and range used in the counting argument. `Star.hundred` separately checks a 100-spoke model without the extra polarity. The finite simulation checks the held-out label experiment.
- The verified matched workload concerns the encoded policies. Exhaustion of the 4,005 candidate workloads, the five full intervention panels and the Python simulator are computational checks.
- The audit examines theorem dependencies in the imported modules. It excludes compiler internals from the theorem count. Abstract hypotheses about a model remain explicit parameters of its theorems.
