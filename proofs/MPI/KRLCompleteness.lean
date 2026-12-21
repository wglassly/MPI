import MPI.KRLLocality
import MPI.SystemTransfer
import MPI.KnowledgeSelection

/-!
Uniform compilation across all adaptive episodes. The protocol can inspect
past public answers but cannot interrupt a block or inspect its private stores.
-/
set_option autoImplicit false
namespace MPI.KRLCompiler

structure Controller (P : Type) where
  prep : P
  serve : P

/-- The pilot is private. Feedback sees delivered answers, newest first.
A scenario can fix the external random tape before execution. -/
structure Scenario where
  pilot : Bank
  feedback : List Bool → Bank
  horizon : Nat

abbrev Behavior := Scenario → List Result
abbrev Sem (P : Type) := P → Bank → Bank → Result

variable {P Q : Type}

def rounds (step : Bank → Bank → Result) (env : List Bool → Bank) :
    Nat → List Bool → Bank → List Result
  | 0, _, _ => []
  | n+1, past, s =>
    let r := step (env past) s
    r :: rounds step env n (r.answer::past) r.state

def episode (sem : Sem P) (p : Controller P) : Behavior := fun e =>
  let k := sem p.prep e.pilot zero
  k :: rounds (sem p.serve) e.feedback e.horizon [] k.state

def translate (f : P → Q) (p : Controller P) : Controller Q := ⟨f p.prep,f p.serve⟩

theorem transport (u : Sem P) (v : Sem Q) (f : P → Q)
    (h : ∀ p x s, v (f p) x s = u p x s) (p : Controller P) :
    episode v (translate f p) = episode u p := by
  have eq (c : P) : v (f c) = u c := funext fun x => funext (h c x)
  funext e
  simp only [episode,translate,eq]

abbrev source := episode execute
abbrev target := episode realize
def back (q : Net) := lower q 1

theorem compile_all (p : Controller Code) :
    target (translate compile p) = source p :=
  transport execute realize compile compile_correct p

theorem reverse_all (q : Controller Net) :
    source (translate back q) = target q :=
  transport realize execute back reverse_correct q

/-- One controller must satisfy the whole specification, including any
cross-world constraints. There is no choice of program after the pilot. -/
theorem completeness (spec : Behavior → Prop) :
    (∃ p, spec (source p)) ↔ ∃ q, spec (target q) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨translate compile p,by rwa [compile_all]⟩
  · rintro ⟨q,h⟩
    exact ⟨translate back q,by rwa [reverse_all]⟩

def bill {I : Type} (u : P → Behavior) (ok : Behavior → Prop)
    (J : Behavior → I) (p : {p // ok (u p)}) := J (u p.val)

theorem spectrum {I : Type} (ok : Behavior → Prop) (J : Behavior → I) (b : I) :
    (∃ p, bill source ok J p = b) ↔ ∃ q, bill target ok J q = b := by
  simpa only [bill,Subtype.exists,exists_prop] using completeness (fun z => ok z ∧ J z = b)

theorem lower_bound {I : Type} [LE I] (ok : Behavior → Prop) (J : Behavior → I) (b : I) :
    (∀ p, b ≤ bill source ok J p) ↔ ∀ q, b ≤ bill target ok J q := by
  constructor
  · intro h q
    obtain ⟨p,e⟩ := (spectrum ok J _).mpr ⟨q,rfl⟩
    exact e ▸ h p
  · intro h p
    obtain ⟨q,e⟩ := (spectrum ok J _).mp ⟨p,rfl⟩
    exact e ▸ h q

/-- No attainment assumption. -/
theorem optimum {I : Type} [LE I] (ok : Behavior → Prop) (J : Behavior → I) (b : I) :
    KnowledgeSelection.GLB (bill source ok J) b ↔ KnowledgeSelection.GLB (bill target ok J) b := by
  constructor
  · intro h
    exact ⟨(lower_bound ok J b).mp h.lower,
      fun a ha => h.greatest a ((lower_bound ok J a).mpr ha)⟩
  · intro h
    exact ⟨(lower_bound ok J b).mpr h.lower,
      fun a ha => h.greatest a ((lower_bound ok J a).mp ha)⟩

theorem unit_transfer {I : Type} (J : Behavior → I → Nat) :
    SystemTransfer.Sim (J ∘ source) (J ∘ target) 1 ∧
    SystemTransfer.Sim (J ∘ target) (J ∘ source) 1 := by
  exact ⟨⟨translate compile,by simp [Function.comp_def,compile_all]⟩,
         ⟨translate back,by simp [Function.comp_def,reverse_all]⟩⟩

end MPI.KRLCompiler
