import MPI.KRLCompleteness

/-! Two independent limits. State change must have finite support.
A price that observes physical store order can also distinguish the machines. -/
set_option autoImplicit false
namespace MPI.KRLCompiler

def invertAll : Transition := fun _ s => (false,fun i => !(s i))

theorem infinite_writes : ¬ ∃ q, effect (realize q) = invertAll := by
  rw [← finite_support_iff]
  rintro ⟨js,h⟩
  have hn : js.sum + 1 ∉ js := by
    have le (xs : List Nat) : ∀ i ∈ xs, i ≤ xs.sum := by
      induction xs with
      | nil => simp
      | cons j xs ih =>
        intro i hi
        rw [List.sum_cons]
        rcases List.mem_cons.mp hi with e|m
        · omega
        · have := ih i m; omega
    intro hm
    have := le js _ hm
    omega
  have := h.1 zero zero _ hn
  contradiction

namespace Order

/-- Reset an initially set flag and return true on a blank input. -/
def initial := put zero 0 true
def report (c : Code) := execute c zero initial
def ok (c : Code) := (report c).answer = true ∧ (report c).state 0 = false

def startsStore : Code → Bool
  | .store .. => true
  | _ => false

/-- One unit per work event and per store. A first store after any work
incurs a delay charge. The target physically emits its writes at the leaf. -/
def cost (p : Nat) (c : Code) :=
  let r := report c
  r.work.length + r.writes.length +
    (if startsStore c || r.writes.isEmpty then 0 else p)

theorem no_work (c : Code) (s : Bank) (h : (execute c zero s).work = []) :
    (execute c zero s).answer = false := by
  induction c generalizing s with
  | out => rfl
  | store i k q ih => exact ih (put s i (zero k)) h
  | _ => simp [execute,run,record] at h

theorem no_writes (c : Code) (s t : Bank) (h : (run zero c s t).writes = []) :
    (run zero c s t).state = s := by
  induction c generalizing s t with
  | out => rfl
  | store => simp [run,logged] at h
  | nand i a b q ih => exact ih s (put t i (!(read zero s t a && read zero s t b))) h
  | test a y n iy ino =>
    simp only [run,record] at h ⊢
    split at h <;> simp_all

theorem mandatory (c : Code) (h : ok c) :
    0 < (report c).work.length ∧ 0 < (report c).writes.length := by
  constructor
  · apply List.length_pos_iff.mpr
    intro e
    have := no_work c initial e
    rw [← show report c = execute c zero initial from rfl,h.1] at this
    contradiction
  · apply List.length_pos_iff.mpr
    intro e
    have eq : (report c).state = initial := no_writes c initial zero e
    have hh := h.2
    rw [eq] at hh
    contradiction

theorem late (q : Net) (h : ok (back q)) : startsStore (back q) = false := by
  cases q with
  | gate | fork => rfl
  | «seal» k ws =>
    have e := h.1
    unfold report back at e
    rw [reverse_correct] at e
    contradiction

def Exact {P : Type} (f : P → Code) (p b : Nat) :=
  (∃ a, ok (f a) ∧ cost p (f a) = b) ∧ ∀ a, ok (f a) → b ≤ cost p (f a)

def early : Code := .store 0 0 (.nand 0 (.tmp 0) (.tmp 0) (.out 0))
def delayed : Net := .gate (.tmp 0) (.tmp 0) (.seal 1 [(0,0)])

theorem same_projections : report early = report (back delayed) := rfl

theorem order_gap (p : Nat) : Exact id p 2 ∧ Exact back p (2+p) := by
  constructor
  · refine ⟨⟨early,⟨rfl,rfl⟩,rfl⟩,?_⟩
    intro c h
    have := mandatory (id c) h
    simp only [cost]
    omega
  · refine ⟨⟨delayed,⟨rfl,rfl⟩,rfl⟩,?_⟩
    intro q h
    obtain ⟨hw,hs⟩ := mandatory _ h
    have he : (report (back q)).writes.isEmpty = false := by
      cases e : (report (back q)).writes with
      | nil => simp [e] at hs
      | cons => rfl
    simp only [cost,late q h,he,Bool.or_self,Bool.false_eq_true,if_false]
    omega

end Order
end MPI.KRLCompiler
