# Proof index for MPI

[Paper](../paper/mpi.pdf) · [Review Q&A](../paper/QA.md) · [Aggregate import](MPI.lean) · [Axiom audit](../scripts/Audit.lean)

Run `lake build` in the repository root. To recheck a single file after the build use, for example, `lake env lean -DwarningAsError=true proofs/MPI/ProofBenchmarks.lean`. Import paths are prefixed by `MPI.`. Declaration names below use their original namespaces. Dependencies include `ProofDag` → `KnowledgeCut` → `KnowledgeValue`, with `VerifiableTasks` also importing `ProofDag`. The deadline and audit supplements import `Robustness`.

## Knowledge value, calibration and decision loss

- [KnowledgeSelection](MPI/KnowledgeSelection.lean) proves Theorem 5.2 over ordered additive scales. `KnowledgeSelection.Cut.value_selection` derives the acquisition identity, bounds and equality criterion from `Optima`, the forced infimum and `CanIgnore`. The complete state is encoded by `split` and `paste`. The supplied state uses the same continuation menu. `three_losses` does not require disposal.
- [Calibration](MPI/Calibration.lean) proves the uniqueness direction of Theorem 3.2. `MPI.Calibration.calibrated` uses normalization, scaling, chaining and aggregation of two comparisons. Its conclusion is the division-free equality $y s(x,y)=x$. The scale operations are explicit hypotheses. The real power classification in Proposition 3.1 is separate.
- [DecisionLoss](MPI/DecisionLoss.lean) proves `Flow.telescope` and `Flow.residual` for finite flows with nonnegative, denominator-cleared charges. A history-action pair contributes its weighted outgoing cost and successor potentials less its departure potential. Balance cancels all interior terms. Identifying the initial potential with the minimax value uses the sharp law constructed in the paper. `interpolate` mixes two certifying laws and their loss numerators at rational weights. Existence of endpoints, the real interval and the derivative characterization remain mathematical proofs.

In [Efficiency](MPI/Efficiency.lean), `MPI.Efficiency.Opening.optimum` proves attainability and minimality of $\min(3m,3+m)$ before the common delivery charge for every number of requests. The service model permits mixtures of three-step expansions and licensed one-step calls. `Opening.four` checks the four-request comparison. The [opening audit](../paper/mpi.pdf#page=4) derives these actions from two rewrite rules.

The same file checks the finite arithmetic for the two scores, including `masking` for every factor, the normalized loss numerator, and the DFA midpoint violation using `PriceCurve.digitRows`. The theorem `no_rows` excludes finite integer rows. The concavity argument for real rows, the asymptotic restart example, the general progress certificate and the reliability frontier are proved in the [paper](../paper/mpi.pdf). The deadline cutoff uses [Deadline](MPI/Deadline.lean). Earlier section numbers in component-level notes refer to the corresponding historical sources in Git.

## KRL completeness and necessity in the same additive machine

[Unified research supplement](../paper/MPI-KRL-Unified.md) · Namespace `MPI.KRLCompiler.Machine`

- [KRLMachine](MPI/KRLMachine.lean) reuses the original syntax and translators. `complete` preserves legal block meanings for every mask, with gate identities retained through aliases.
- [KRLForms](MPI/KRLForms.lean) proves `forms_iff`, `history_iff` and `mutable_history` by symbolic evaluation and synthesis of nonnegative linear forms on zero patterns.
- [KRLWork](MPI/KRLWork.lean) proves the modular growth bound and the linear bound under single use. These hold on every executed branch.
- [KRLTask](MPI/KRLTask.lean) defines the input protocol and tariff. `fast_bound` verifies a full controller and `slow_bound` a witness for every mask.
- [KRLUnified](MPI/KRLUnified.lean) proves common attainment, `deletion_bounds`, `unified` and `budget_iff`. Only elementary arithmetic inequalities are used from the older certificate construction.
- [KRLInterface](MPI/KRLInterface.lean) proves finite feature support, `fits_iff` and recovery of the Boolean semantics by erasure. [KRLExamples](../scripts/KRLExamples.lean) checks aliasing, the full budget and a single-use program.

## KRL completeness for finite controllers

[Research supplement](../paper/MPI-KRL-Completeness.md) · Namespace `MPI.KRLCompiler`

- [KRLHistory](MPI/KRLHistory.lean) proves `History.history_iff` using residuals of the external answer law. `History.capacity` bounds their number and `History.adaptive` covers feedback chosen from earlier answers. The existence construction uses classical choice.
- [KRLLocality](MPI/KRLLocality.lean) proves `finite_support_iff` and `mutable_iff` for single-block state transitions. `table_correct` and `table_size` count the work, writes and leaves of explicit tabulation.
- [KRLCompiler](MPI/KRLCompiler.lean) proves `compile_correct` and `reverse_correct` for arbitrary input and initial state. They preserve both ordered event projections, including repeated writes.
- [KRLCompleteness](MPI/KRLCompleteness.lean) proves `completeness`, `spectrum`, `optimum` and `unit_transfer` across all scenarios. The admissibility predicate and tariff can use the entire behavior.
- [KRLBoundary](MPI/KRLBoundary.lean) proves `infinite_writes` and `Order.order_gap`. Observing the physical interleaving of events can destroy equality of the optima.

## Price curves and system comparisons

In [PriceCurve](MPI/PriceCurve.lean), `discrete_representation` constructs a finite threshold sum plus an affine term for a nondecreasing natural-valued sequence with nonincreasing increments on the entire natural grid. `fixed_law` derives this form from supporting affine costs. `envelope` assumes a sharp witness at each price and allows infinitely many laws. `split_resources` proves the lower bound from the two resource inequalities after clearing denominators. `attribution` checks the two-world arithmetic with integer multiplicities.

[ResourceConverse](MPI/ResourceConverse.lean) proves `canonical` on the integer grid, including uniqueness of the affine part and the total weight at each positive threshold. For Proposition 9.3, `thresholds_suffice` constructs one allocation in descending threshold order and `resource_iff` proves both directions with integer weights and charges. Rational costs can be scaled to this grid. The real-price representation, real allocation theorem and asymptotic information condition have mathematical proofs in [§§9–10](../paper/mpi.pdf#page=21).

- [PriceCurve](MPI/PriceCurve.lean) imports the original grammar and digit proofs. `marginal` and `response` recover the discrete weighted threshold counts. `grammar` uses `MPI.Code.grammar_converse`. `work` retains wrong-decision penalties. `digit_lower` and `digit_upper` apply the adaptive tree bounds to the same function. `mixed` adds two conditional lower bounds on a product space.
- [SystemTransfer](MPI/SystemTransfer.lean) checks the finite numerical part of simulation, including event expansion, equivalence, optimal values, uniform relative error (`matching`) and a two-source `counterexample`. Admissibility and information preservation are required of the chosen policy types and translations. The file does not construct a compiler for arbitrary machines.
- [Sections 9–14](../paper/mpi.pdf#page=21) give the reductions to these interfaces. The infinite-source analysis, the mixed-controller conditioning argument, packed DFA envelope, voting algorithm and asymptotic transfers are mathematical proofs. The pilot experiment in the paper specializes Note 03 to one scalar per block.

## Necessity and feedback timing

[Experiments and exact optima](../paper/MPI-Necessity.md)

- [CommitTime](MPI/CommitTime.lean) proves the finite regret identity and common-minimizer criterion in `refinement`, the fee bound in `write_window` and the conditional replay inequality in `replay_price`. Row costs include probability weights after clearing denominators.
- [CommitCover](MPI/CommitCover.lean) proves the exact proof lengths and fair-bit identity in `cover_identity` and `one_bit` using `ProofDag`. The theorems `dual` and `bracket` verify certificates. The complexity classification, greedy guarantee and arbitrary-depth bounds are proved on paper in [§13](../paper/mpi.pdf#page=32).
- [KRLNecessity](MPI/KRLNecessity.lean) proves `MPI.Necessity.necessity` by deleting each permission while retaining the other two. `formula` optimizes all per-tag depths. `replay` checks the old substitution effect and `stable_control` removes the observation deadline.
- [PricedReuse](MPI/PricedReuse.lean) proves `MPI.Necessity.priced_reuse` and `timing` for a uniform hidden digit controlling the proof requests. `example16` checks the optimum without shared inference. The many-digit asymptotic price theorem remains a hand proof.

## Sufficiency and optional verification

[Statement, contracts and limits](../paper/MPI-Separation.md)

- [MPI.KRL.separation](MPI/KRLSeparation.lean) retains its original name and compares the exact optima for preparation, shared inference and paid installation. The same depth and horizon work for every intervention at the requested factor.
- [MPI.Optional.separation and MPI.Optional.paid_endpoint](MPI/DFAWitness.lean) bound the full acquisition bill on one list of short words. [DFASeparation](MPI/DFASeparation.lean) builds all singleton languages needed for the certification floor and uses the existing DFA table enumeration. [Feedback](MPI/Feedback.lean) proves the bound for arbitrary probes by charging each observation once and selecting one target before a finite lottery.

## Verified finite automata

[Formal game and scope](../paper/MPI-Verified-Learning.md#lean-verification) · [Price-sensitive result](../paper/MPI-DFA-Prices.md)

- [MPI.DFA.upper and MPI.DFA.lower](MPI/DFAContract.lean) use the same paid-probe and failure meter. [DFAVote](MPI/DFAVote.lean) and [DFAHalving](MPI/DFAHalving.lean) construct and bound a single size-blind policy.
- [DFADecoder](MPI/DFADecoder.lean) implements the selector with a bank of shift states. [DFAGame](MPI/DFAGame.lean) treats arbitrary adaptive purchases. [DFALower](MPI/DFALower.lean) selects a common hard table before a finite lottery is sampled.
- [MPI.DFA.Price.digit and MPI.DFA.Price.attain](MPI/DFAPrice.lean) bound the total charge across equiprobable values of a digit and attain the bound for a stream of distinct tests. The general weighted construction and the computational complexity argument are in the note.

## Finite converse supplement

[Guide to the two finite models](../paper/MPI-Finite-Proofs.md)

- [MPI.Code.grammar_converse](MPI/Residual.lean) proves the coded lower bound, including the residual symbols. [QueryTree](MPI/QueryTree.lean), [CodedConverse](MPI/CodedConverse.lean) and [CodeMass](MPI/CodeMass.lean) supply trie restriction, price aggregation and the variable-length code inequality.
- [MPI.Cut.scalar_regret](MPI/ScalarPath.lean) derives the missing and excess gate penalties from symbolic paths. [GateCut](MPI/GateCut.lean) proves the disjoint charges, and [FinitePrice](MPI/FinitePrice.lean) prices them over any finite stream list.

## Pilot threshold supplement

[Proof guide and scope](../paper/MPI-Pilot-Proof.md) · [Entry point](MPI/PilotWord.lean) · [Word model](../paper/MPI-Unknown-Grammar.md)

`Pilot.Profile.pilot_iff` proves uniform matching iff the available pilots divided by squared log horizon diverge, conditional on `Pilot.Profile.WordCosts`. The hypothesis specifies the known-source bill, the position-sampling implementation and the price of wrong gate decisions. The proof includes the moment calculation, activation comparison, two-source testing, layer construction and both asymptotic quantifier orders. [PilotComplete](MPI/PilotComplete.lean) proves the full-word variant under a charged simulation contract. The general real-machine instantiation and construction of that simulator remain hand arguments. The check targets these theorem names explicitly and audits all imported declarations.

## Cost comparisons and incomplete records

The current build checks 77 substantive modules. The audit includes generated theorem declarations. The main comparison in §§4–8 uses costs directly and the rank model has no dependency on a tensor rate.

| Paper | Module and declarations | What is checked |
| --- | --- | --- |
| §2 | [BitVolume](MPI/BitVolume.lean) | `BitVolume.calibrated`, `BitVolume.unique_bill`, `BitVolume.stable_order`, `BitVolume.ratio_test`. Natural-number rates, explicit additivity and positive prices over finitely many ports. |
| §3 | [MPIRepresentation](MPI/MPIRepresentation.lean) · `Laws.order_only`, `Laws.audit_iff_half`, `dichotomy`, `squareLaws`, `squareFails`, `Positive.witness` | Separating double cost from full credit suffices for ordinal comparisons. The packet tie is equivalent to half credit under that separation. The real power law is proved in the paper. |
| §§4, 13 | [MPIFullCost](MPI/MPIFullCost.lean) · `Model.directed`, `Model.tight_iff`, `proof_exact`, `sharp_two`, `score_control`, `recovery_iff` | Unequal constructions, attainment, a proof DAG instance, a score comparison and an equivalent recovery test under a financing condition. |
| §5 | [TestMenu](MPI/TestMenu.lean) · `actual`, `clamp_profile`, `identified_iff`, `witness` | Exact characterization of compatible integer bills at one target for any menu with a compatible completion. A measured output obtainable freely from the target gives a common floor. |

The expected-cost argument in §5.2 uses simultaneous pointwise extrema in prose. The [independent test](../experiments/test_menu.py) enumerates directed three-state examples. The integer profile proof does not require that every profile be produced by a tensor or a program.

## Persistent knowledge

[**MPIReusable**](MPI/MPIReusable.lean) imports only Std. [**MPIReusableSharp**](MPI/MPIReusableSharp.lean) imports the first module. This pair is independent of the consumable tensor model.

| Paper | Namespace and declarations | Scope |
| --- | --- | --- |
| §6 | `MPIReusable.no_additive`, `persistent` | A price on freely duplicable inventory vanishes if additive. One-time simulation and a compulsory cost floor bound both full bills. |
| §6 | `MPIReusable.Rank.lower`, `online_exact`, `online_run`, `optimal`, `price_duality` | Arbitrary pre-purchases, causal attainment, a dual family of prices checked by local actions. |
| §7 | `MPIReusable.Rank.extract`, `delayed`, `symmetric_bound`, `dilution` and `MPIReusable.peak` | An independent subset witnesses every payment level. The larger ratio is controlled in both directions. The envelope is maximal at $k+d$. |
| §8 | `MPIReusable.Example.model`, `builds`, `distance`, `costs`, `local_tests`, `sharp`, `acquisition_unbounded` | Verifies the rank axioms for two devices, mixed short tests and an attaining stream for every horizon. |

The witness is a direct sum of truncated counts and shared observations. The paper realizes the counts by exact interpolation. The [independent elimination check](../experiments/reusable_calibration.py) works over rational numbers. Strict monotonicity of the envelope, the linear intersection interpretation and the license counterexample are proved in prose.

## Encoder cost and sufficient states

[EncoderCost.lean](MPI/EncoderCost.lean) imports [DiscoveryBound](MPI/DiscoveryBound.lean) for parity, bit flips and uniform counts, and [TransferLearning](MPI/TransferLearning.lean) for the finite decision risk. The input has zero-based addresses. Each tree carries an arbitrary key alphabet and its decoder receives only the key.

| Paper | Declarations in `EncoderCost` | Claim |
| --- | --- | --- |
| §§9, 10.1 | `risk_iff`, `menu_iff`, `compress` | Equality of risks for an installed decoder, action menus preserving the whole trace, and relabeling under unique optimal actions. |
| §10.2 | `need_all`, `scan_exact`, `balanced`, `separation` | Pathwise lower and upper bounds for arbitrary XOR supports. Uniform fiber counts for the two one-bit keys. The entropy statements follow in the paper. |
| §10.2 | `Either.common_task` | Both keys suffice for the same named-answer task and no constant action suffices. |
| §10.3 | `Ties.risk_cut`, `Ties.forced_bit`, `Ties.two_lower`, `Ties.any_lower`, `Ties.frontier` | The fixed five-action problem. Two labels force parity, three attain the pointwise lower bound even against an unrestricted alphabet. The mean comparison uses exact counts. |
| §10.4 | `Ties.two_priced`, `Ties.many_priced`, `Ties.switch` | Separate lower bounds by register width and the crossover for a rational storage price, with denominators cleared. |

[The independent checker](../experiments/encoder_cost.py) minimizes over all feasible action menus and splitting coordinates for small cubes. It does not supply the general lower bound.

## Two-site and three-site outputs

[ATGSeparation.lean](MPI/ATGSeparation.lean) imports only Std. All declarations below are in `ATGSeparation`. The width argument of `sparse` is one less than the local dimension $d$. The number of supplied copies is fixed for each test.

| Paper | Entry points | What Lean checks |
| --- | --- | --- |
| §11 | `pair_iff`, `all_pairs`, `finite_tests` | Exact feasibility at each capacity, attained minima and equal savings for finite matrices. The characterization uses factorization through a bounded dimension. |
| §12, A.1 | `diagonal_bound`, `price_bound`, `half_bound`, `unbounded` | Mixed-direction slice elimination, the integer bound $d^n \le 216^n b^2$ on added capacity $b$, and the gap above $kn$ bits at every positive batch size. |
| A.1 | `concrete`, `int_test`, `mod_two_test`, `supply_control` | Integer and binary-field instances, the 16-bit example and the free construction using twice as many copies. |
| A.2 | `sparse_wires`, `diagonal_certificate`, `transfer` | Expansion into wire products and a conditional bound for sums. The exact diagonal certificate is proved internally. The analytic two-error estimate from ATG is outside Lean. |

[OneCopy.lean](MPI/OneCopy.lean) imports `ATGSeparation`. For §12, `Cover.pay` and `one_lower` transport the three-slice cover through an arbitrary paid plan. `OneCopy.one_upper` constructs the local maps with one wire of width $b$. `OneCopy.exact_bits` proves the minimum is $m$ bits for $2^{m+1}$ labels when $2^{m+1}\le d-1$. The public interval calculation in §11.1 uses the missing-site cut in prose.

## Hidden orders and conversion prices

The cost bounds use integer products with positive denominators. The numerical score statements in `ATGScore.Experiment.fair` and `MPIFullCost.score_control` take `Audit` and separation as hypotheses when converting an abstract score to the chosen linear units. For the explicitly defined ratio, `ratioAudit` and `ratioSeparates` discharge those hypotheses. Neither the underlying bill comparisons nor `Laws.order_only` requires the packet equality.

| Paper | Module and declarations | Scope |
| --- | --- | --- |
| §§3, 12 | [ATGScore](MPI/ATGScore.lean) · `packet`, `main`, `Experiment.fair`, `concrete_fair`, `robust` | Finite capacities, a choice before the order, a common benchmark and conditional transfer of an error certificate. |
| §13, B–D | [MPIResourceCone](MPI/MPIResourceCone.lean) · `Technology.closed_cone`, `prices`, `radial`, `polar_complete`, `euclidean_misses`, `family` | Derives mixed conversion from two pure rates and structural rules. At $\omega=9/4$ the endpoint tests use $g+2w$ and $4g+9w$. |
| §13, C–D | [MPIWireTests](MPI/MPIWireTests.lean) · `identifies`, `combined`, `ray_bill`, `all_rays`, `both_sharp` | Equivalence at every finite two-site budget. Common-direction bills, unbounded conditional gaps and sharp full factors $9/8,10/9$. |
| §13, E | [MPIPooled](MPI/MPIPooled.lean) · `split_iff`, `cost_iff`, `pooled_max`, `pooling_changes_answer` | Constructs the split, derives six inequalities, checks the attained maximum and the example $18/17$ versus $19/18$. |

The real convex separation theorem, general spectrum argument, Euclidean price formula, and optimal pure tensor rates are outside the Lean verification. `Technology` states its rate assumptions explicitly. `endpoints_are_consistent` supplies an abstract relation satisfying them. The paper treats general $\omega$ symbolically.

## Proof costs, discovery and interventions

| Paper | Module | Entry points and scope |
| --- | --- | --- |
| §14 | [ProofDag](MPI/ProofDag.lean) | `ProofDag.exact_spectrum`, `ProofDag.optimum_iff`, `ProofDag.common_minimum`, `ProofDag.no_junk`. Finite occurrences from an empty context. See KnowledgeCut for supplied sources. |
| §14 | [ProofTransport](MPI/ProofTransport.lean) | `ProofTransport.iff_collapse`, `ProofTransport.duality`, `ProofTransport.D_triangle`. Transport bounds and collapse under unrestricted logical equivalence. |
| §§14–15 | [KnowledgeCut](MPI/KnowledgeCut.lean) | `KnowledgeCut.paste`, `KnowledgeCut.split`, `KnowledgeCut.eliminate`, `KnowledgeCut.paid_eliminate`, `LocalRules.unbounded`. Cut hypotheses, fixed call discipline and sensitivity to primitives. |
| §§14–15 | [KnowledgeValue](MPI/KnowledgeValue.lean) | `KnowledgeValue.dag_minimum`, `KnowledgeValue.bounds`, `KnowledgeValue.gain_isometry`, `KnowledgeValue.optimal_first`, `KnowledgeValue.descent`. Finite derivable target bundles and persistent judgments. |
| §15 | [KnowledgeSelection](MPI/KnowledgeSelection.lean) | `KnowledgeSelection.Cut.forced_cost`, `KnowledgeSelection.Cut.optimal_via_exact`, `KnowledgeSelection.Cut.three_losses`, `KnowledgeSelection.Cut.trichotomy`. A cut must preserve visits in both directions. Finite greatest lower bounds are distinct from attainment. |
| §§16–19 | [ProofBenchmarks](MPI/ProofBenchmarks.lean) | Exact proof costs and queries. The detailed entry points appear below. |
| §§16–17 | [PAMetric](MPI/PAMetric.lean) | `PAMetric.exact_normalization` gives minimal normalization in the module's two rewrite modes. `PAReuse.gap_ten` checks a sharing example. |
| §17 | [PAInduction](MPI/PAInduction.lean) | `PAInduction.one_iff`, `PAInduction.distance_formula`. A separate metric counting inductions on ordered sum trees with distinct variables. |
| §17 | [ConjunctionCost](MPI/ConjunctionCost.lean) | `ConjunctionCost.lower`, `ConjunctionCost.check_exact`, `ConjunctionCost.LastSwap.exact_last`. Modified valuations, replay and a family of final transpositions. |
| §18 | [DiscoveryBound](MPI/DiscoveryBound.lean) | `DiscoveryBound.uniform_half`, `DiscoveryBound.exact_iff`. Adaptive binary queries with depth-bounded fan-in-two gates, and a parity target on distinct bits. |
| §§2, 14, 18–20 | [VerifiableTasks](MPI/VerifiableTasks.lean) | `ChargedRun.run_iff_dag`, `Family.invariant`, `Family.eliminate`, `Binary.reduction`, `Selection.identity`, `Selection.compatibility`, `Selection.two_losses`, `Selection.refine_cut`, `PaidSelector.gap`. Versioned traces and uniform programs, with finite mass lists and natural costs. |
| §§9, 18, 21 | [DiscoveryEvidence](MPI/DiscoveryEvidence.lean) | `DiscoveryEvidence.ceiling`, `DiscoveryEvidence.attainable`, `DiscoveryEvidence.coarsest`, `RelationDiscovery.odd_cycle`. Finite evidence classes, predictive sufficiency and binary relations. |
| §§9, 21–22 | [TransferLearning](MPI/TransferLearning.lean) | `Transfer.no_update`, `Transfer.amortization_only`, `QuotientRisk.lossless`, `QuotientRisk.menu`, `Calibration.same_key`, `Calibration.full_range`, `Calibration.economics`. The calibrated and uncalibrated star models have different key definitions. |
| §§9, 21–22, 25 | [MechanismAudit](MPI/MechanismAudit.lean) | `Envelope.identification`, `Contrast.same_observation`, `Continuing.costs`, `Matched.tie`, `Matched.best_eight`, `Matched.components`, `Matched.heldout`, `Mechanism.two_binary_steps`, `Synthesis.reduction`. Signed gains, matched policies and a bounded verifier. |

## Exact benchmark declarations

All five groups below belong to [ProofBenchmarks.lean](MPI/ProofBenchmarks.lean).

| Topic | Declarations |
| --- | --- |
| 9 numeral targets | `AdditionExamples.exact_digits`, `AdditionExamples.exact_lemma`, `AdditionExamples.table`, `AdditionExamples.product_exact`, `AdditionExamples.divides_exact`, `AdditionExamples.products` |
| 11 logic targets | `LogicExamples.verified`, `LogicExamples.cost_K`, `LogicExamples.projection` through `LogicExamples.swap_other_pair` |
| 5 induction targets | `InductionExamples.zero_left`, `InductionExamples.succ_left`, `InductionExamples.one_left`, `InductionExamples.commutation`, `InductionExamples.association` |
| Query bounds and stopping | `Pruning.exact`, `SearchFrontier.Avoid.avoids_exact`, `SearchFrontier.Avoid.still_possible`, `SearchFrontier.ten_vs_1023` |
| Length caps and regret | `SearchFrontier.box_of_path`, `SearchFrontier.box_positive`, `SearchFrontier.identical_frontier`, `SearchFrontier.path_A`, `SearchFrontier.path_B`, `Regret.decomposition` |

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
| §26 | [MPICredalAudit](MPI/CredalAudit.lean) · `score_test`, `split_panel`, `column_scale` | The threshold test for a rival uses integer weights and costs with the reference masses folded in. A split into copies preserves the threshold when their positive masses sum to the old mass. Positive column scaling preserves each endpoint comparison. |
| §27 | [MPICredalAudit](MPI/CredalAudit.lean) · `strict_separation`, `uniform_maximin` | A lower bound for 111 at all nonnegative weight vectors and a uniform witness against each other policy. Use five entries and nonzero total mass when interpreting ratios. |
| §28 | [MPICredalAudit](MPI/CredalAudit.lean) · `peano_crossing`, `signed_contrasts` | The minimum of the eight Peano lines at all positive integer horizons, scaled by 90. Removal costs and signed interaction coefficients on the forced table. |
| §29 | [MPIDeadline](MPI/Deadline.lean) · `mass_bound`, `recover_at_boundary`, `sharp` | Repeated worlds with integral masses. Equality at the threshold suffices. The sharpness witness pays strictly below the hard optimum under a smaller cap. |
| §30 | [MPIDeadline](MPI/Deadline.lean) · `common_cut`, `finite_setup_limit` | Uniform cutoff over the affordable candidates, assuming a finite list at every strict sublevel, individual eventual bounds and approximation from above. |

The [arithmetic audit](../experiments/robustness.py) checks the signs of the envelope polynomials and all 32 weight corners against every rival at selected rational radii. The paper proves why the branches cover all real radii. The probability arguments, infinite example and real-valued limits use ordinary mathematics. Lean does not import a measure theory library.

## Limits of the checks

- The numerals, natural-deduction formulas and induction rows have explicit proof grammars. A larger calculus would require new lower bounds.
- Several statements in the paper extend a discrete result by elementary algebra. For example, §20 proves an epsilon criterion for infima in prose. Lean proves the attained version over natural counts. In §22 the formal envelope uses integers. The paper gives the real-valued argument.
- In §21, `Calibration.same_key` and `Calibration.full_range` give the equivalence and range used in the counting argument. `Star.hundred` separately checks a 100-spoke model without the extra polarity. The finite simulation checks the held-out label experiment.
- The verified matched workload concerns the encoded policies. Exhaustion of the 4,005 candidate workloads, the five full intervention panels and the Python simulator are computational checks.
- The audit examines theorem dependencies in the imported modules. It excludes compiler internals from the theorem count. Abstract hypotheses about a model remain explicit parameters of its theorems.
