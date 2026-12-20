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
  unless modules == 19 do throwError "expected 19 modules, found {modules}"
  logInfo m!"PASS  {modules} modules, {total} theorem declarations including generated auxiliaries"
