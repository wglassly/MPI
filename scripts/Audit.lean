import Lean
import MPI

/-!
Audit every theorem declaration in each imported MPI module, including generated
auxiliaries. An axiom used through a definition is still a dependency.
-/
open Lean
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [``KnowledgeSelection.Cut.value_selection, ``KnowledgeSelection.Cut.three_losses,
    ``MPI.Calibration.calibrated, ``MPI.DecisionLoss.Flow.residual,
    ``MPI.DecisionLoss.interpolate, ``MPI.PriceCurve.canonical,
    ``MPI.PriceCurve.resource_iff, ``MPI.PriceCurve.thresholds_suffice,
    ``MPI.Efficiency.Opening.optimum, ``MPI.Efficiency.Opening.four,
    ``MPI.Efficiency.masking, ``MPI.Efficiency.loss, ``MPI.Efficiency.no_rows,
    ``MPI.SystemTransfer.event, ``MPI.SystemTransfer.trans, ``MPI.SystemTransfer.optimum,
    ``MPI.SystemTransfer.matching, ``MPI.SystemTransfer.counterexample,
    ``MPI.PriceCurve.discrete_representation, ``MPI.PriceCurve.fixed_law,
    ``MPI.PriceCurve.envelope, ``MPI.PriceCurve.attribution, ``MPI.PriceCurve.split_resources,
    ``MPI.PriceCurve.grammar, ``MPI.PriceCurve.work, ``MPI.PriceCurve.response,
    ``MPI.PriceCurve.digit_lower, ``MPI.PriceCurve.digit_upper, ``MPI.PriceCurve.mixed,
    ``MPI.CommitTime.refinement, ``MPI.CommitTime.write_window,
    ``MPI.CommitTime.replay_price, ``MPI.CommitTime.timing_gap,
    ``MPI.CommitCover.one_bit, ``MPI.CommitCover.cover_identity, ``MPI.CommitCover.bracket,
    ``MPI.Necessity.timing, ``MPI.Necessity.priced_reuse, ``MPI.Necessity.example16,
    ``MPI.Necessity.necessity, ``MPI.Necessity.bills, ``MPI.Necessity.formula,
    ``MPI.Necessity.stable_control, ``MPI.Necessity.replay,
    ``MPI.KRLCompiler.compile_correct, ``MPI.KRLCompiler.reverse_correct,
    ``MPI.KRLCompiler.finite_support_iff, ``MPI.KRLCompiler.mutable_iff,
    ``MPI.KRLCompiler.table_correct, ``MPI.KRLCompiler.table_size,
    ``MPI.KRLCompiler.compile_all, ``MPI.KRLCompiler.reverse_all,
    ``MPI.KRLCompiler.completeness, ``MPI.KRLCompiler.spectrum,
    ``MPI.KRLCompiler.optimum, ``MPI.KRLCompiler.unit_transfer,
    ``MPI.KRLCompiler.History.capacity, ``MPI.KRLCompiler.History.history_iff,
    ``MPI.KRLCompiler.History.adaptive,
    ``MPI.KRLCompiler.infinite_writes, ``MPI.KRLCompiler.Order.order_gap,
    ``MPI.KRLCompiler.Machine.complete,
    ``MPI.KRLCompiler.Machine.forward,
    ``MPI.KRLCompiler.Machine.backward,
    ``MPI.KRLCompiler.Machine.original_network,
    ``MPI.KRLCompiler.Machine.original_program,
    ``MPI.KRLCompiler.Machine.forms_iff,
    ``MPI.KRLCompiler.Machine.history_iff,
    ``MPI.KRLCompiler.Machine.mutable_history,
    ``MPI.KRLCompiler.Machine.finite_features,
    ``MPI.KRLCompiler.Machine.fits_iff,
    ``MPI.KRLCompiler.Machine.linear_bound,
    ``MPI.KRLCompiler.Machine.no_share,
    ``MPI.KRLCompiler.Machine.power_bound,
    ``MPI.KRLCompiler.Machine.preparation,
    ``MPI.KRLCompiler.Machine.fast_bound,
    ``MPI.KRLCompiler.Machine.slow_bound,
    ``MPI.KRLCompiler.Machine.deletion_bounds,
    ``MPI.KRLCompiler.Machine.same_optimum,
    ``MPI.KRLCompiler.Machine.attained,
    ``MPI.KRLCompiler.Machine.unified,
    ``MPI.KRLCompiler.Machine.budget_iff,
    ``MPI.KRL.separation, ``MPI.Optional.separation, ``MPI.Optional.paid_endpoint,
    ``MPI.Feedback.probe_bound, ``MPI.Optional.lower, ``MPI.DFA.upper, ``MPI.DFA.lower, ``MPI.DFA.halving_bound,
    ``MPI.DFA.Decoder.decoder_bound, ``MPI.DFA.Decoder.one_bit,
    ``MPI.DFA.Price.digit, ``MPI.DFA.Price.digit_price, ``MPI.DFA.Price.attain,
    ``MPI.Code.grammar_converse, ``MPI.Code.query_converse,
    ``MPI.Cut.scalar_regret, ``MPI.Cut.finite_converse, ``MPI.Cut.finite_regret,
    ``Pilot.Tape.whole_iff, ``Pilot.Profile.pilot_iff, ``Pilot.Blocks.regret,
    ``Pilot.Experiment.uniform_threshold, ``Pilot.Layer.Model.word_threshold]
  for target in targets do
    unless (env.find? target).any (fun k => k matches .thmInfo _) do
      throwError "missing theorem {target}"
  let mut total := 0
  let mut modules := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless `MPI |>.isPrefixOf name do continue
    let mut count := 0
    for decl in data.constNames do
      let some (.thmInfo _) := env.find? decl | continue
      let axioms ← collectAxioms decl
      for ax in axioms do
        unless allowed.contains ax do
          throwError "unexpected axiom {ax} in {decl}"
      count := count + 1
    if count > 0 then
      modules := modules + 1
      total := total + count
      logInfo m!"{name}  {count}"
  unless modules == 77 do throwError "expected 77 modules, found {modules}"
  logInfo m!"PASS  {modules} modules, {total} theorem declarations including generated auxiliaries"
