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
