import MPI.KRLInterface
import MPI.KRLHistory

/-! Executable checks independent of the proof tactics. -/
open MPI.KRLCompiler
namespace KRLExamples

/-- Two output bits for each pair of input and memory bits. -/
def transition (n : Nat) (x s : Bank) : Bool × Bank :=
  let i := 2 * (2 * (x 0).toNat + (s 0).toNat)
  (n.testBit i, put s 0 (n.testBit (i+1)))

def check (n : Nat) : Bool := Id.run do
  let q := table [0] (transition n)
  let c := lower q 1
  for j in [:4] do
    let x := put zero 0 (j.testBit 0)
    let s := put (put zero 0 (j.testBit 1)) 1 true
    let (b,t) := transition n x s
    for r in [realize q x s, execute c x s, realize (compile c) x s] do
      if r.answer != b || r.state 0 != t 0 || !r.state 1 ||
         r.writes != [(0,t 0)] || r.work.length != 3 then return false
  return true

#guard (List.range 256).all check

/-- Destroy the source register before testing the stored value, then
overwrite the same cell. The older write must retain its original value. -/
def overwrite : Code :=
  .nand 7 (.tmp 0) (.tmp 0)
    (.store 3 7 (.nand 7 (.tmp 7) (.tmp 7)
      (.test (.cell 3) (.store 3 7 (.out 7)) (.out 0))))

def result := realize (compile overwrite) zero zero
#guard result.work == [.nand false false, .nand true true, .test true]
#guard result.writes == [(3,false),(3,true)]
#guard !result.state 3 && !result.answer

end KRLExamples

namespace MPI.KRLCompiler.Machine.Examples

/-- The immediate store does not create a second occurrence. -/
def alias : Code :=
  .nand 1 (.input 0) (.input 0)
    (.store 5 1 (.nand 2 (.cell 5) (.tmp 1) (.out 2)))
def trial := execute add alias (fresh (fun _ => 3)) (blank add)
#guard trial.answer.val == 12
#guard uses trial == [1,1,2,1]
#guard uses (realize add (compile alias) (fresh (fun _ => 3)) (blank add)) == [1,1,2,1]

def checkFast (n u v : Nat) : Bool := Id.run do
  let q := fast n
  let p := semantics (realize add) q
  let y := goal n u v
  let x := demand u v
  if price p n u v != 4*n+3 then return false
  let mut s := (p.prep (fresh (pilot n u)) (blank add)).state
  for _ in [:n] do
    let r := p.serve (fresh x) (reset s)
    if r.answer.val != y then return false
    s := r.state
  return true

#guard [1,2,4,8,16,32].all (fun n =>
  [1,3,7].all (fun u => [1,5,9].all (fun v => checkFast n u v)))
#guard price (semantics (realize add) (fast 16)) 16 1 1 == 67

def small := realize add (slow 2).serve (fresh (demand 3 7)) (blank add)
#guard small.answer.val == 76
#guard cost small == 20
#guard (uses small).eraseDups == uses small
#guard small.writes.isEmpty

end MPI.KRLCompiler.Machine.Examples
