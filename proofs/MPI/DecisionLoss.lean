import MPI.FinitePrice

/-! Bellman accounting and identified losses, after clearing denominators.
An edge is a decision (history,action) with an outgoing histogram of
successors. The incoming/outgoing constraint is local to each history.
All costs are excess costs, so no delivery floor enters the identities. -/
set_option autoImplicit false
namespace MPI.DecisionLoss
open Finite

variable {H A : Type}
structure Flow (H A : Type) where
  states : List H
  edges : List A
  source : H → Nat
  depart : A → H → Nat
  arrive : A → H → Nat
  charge : A → Nat
  balance : ∀ h ∈ states, total edges (fun a => depart a h) =
    source h + total edges (fun a => arrive a h)

namespace Flow
variable (f : Flow H A) (D : H → Nat)

def potential (mass : H → Nat) := total f.states fun h => mass h * D h
def initial := f.potential D f.source
def bill := total f.edges f.charge
def before (a : A) := f.potential D (f.depart a)
def after (a : A) := f.charge a + f.potential D (f.arrive a)
def gap (a : A) := f.after D a - f.before D a
def Legal := ∀ a ∈ f.edges, f.before D a ≤ f.after D a

private theorem sum_mul (xs : List A) (w : A → Nat) (n : Nat) :
    total xs (fun a => w a * n) = total xs w * n := by
  induction xs <;> simp_all [Nat.add_mul]

theorem telescope (h : f.Legal D) :
    f.bill = f.initial D + total f.edges (f.gap D) := by
  have bal : total f.edges (f.before D) = f.initial D +
      total f.edges (fun a => f.potential D (f.arrive a)) := by
    unfold before initial potential
    rw [swap f.edges f.states (fun a i => f.depart a i * D i),
        swap f.edges f.states (fun a i => f.arrive a i * D i),← splitSum]
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    change total f.edges (fun a => f.depart a i * D i) =
      f.source i * D i + total f.edges (fun a => f.arrive a i * D i)
    rw [sum_mul,sum_mul,f.balance i hi,Nat.add_mul]
  have loc : total f.edges (f.after D) =
      total f.edges (f.before D) + total f.edges (f.gap D) := by
    rw [← splitSum]
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun a ha => (Nat.add_sub_of_le (h a ha)).symm
  unfold after at loc
  rw [splitSum] at loc
  unfold bill
  omega

theorem residual (h : f.Legal D) {E : Nat} (worst : f.bill ≤ E) :
    E - f.initial D = (E - f.bill) + total f.edges (f.gap D) ∧
    (E = f.initial D ↔ E = f.bill ∧ ∀ a ∈ f.edges, f.before D a = f.after D a) := by
  have t := f.telescope D h
  have zz (xs : List A) : total xs (f.gap D) = 0 ↔ ∀ a ∈ xs, f.gap D a = 0 := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih]
  refine ⟨by omega,?_,?_⟩
  · intro e
    refine ⟨by omega,fun a ha => ?_⟩
    have z := (zz _).mp (by omega : total f.edges (f.gap D) = 0) a ha
    unfold gap at z
    have := h a ha
    omega
  · rintro ⟨e,r⟩
    have z := (zz f.edges).mpr (fun a ha => by simp [gap,r a ha])
    omega
end Flow

/- Every witness is expressed by a vector of costs with a common
denominator. The laws available for scaling and mixing are explicit. -/
variable {P : Type}
def Witness (laws : Nat → (P → Nat) → Prop) (v n : Nat) (c : P → Nat) :=
  laws n c ∧ ∀ p, n*v ≤ c p

theorem interpolate {laws : Nat → (P → Nat) → Prop}
    (mix : ∀ n f g a b, laws n f → laws n g → 0 < a+b →
      laws ((a+b)*n) (fun p => a*f p + b*g p))
    {v n : Nat} {f g : P → Nat} (hf : Witness laws v n f) (hg : Witness laws v n g)
    (A : P) {a b : Nat} (pos : 0 < a+b) :
    ∃ c, Witness laws v ((a+b)*n) c ∧
      c A - (a+b)*n*v = a*(f A-n*v) + b*(g A-n*v) := by
  refine ⟨_,⟨mix n f g a b hf.1 hg.1 pos,?_⟩,?_⟩
  · intro p
    rw [Nat.mul_assoc,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hf.2 p)) (Nat.mul_le_mul_left _ (hg.2 p))
  · have h1 := Nat.mul_le_mul_left a (hf.2 A)
    have h2 := Nat.mul_le_mul_left b (hg.2 A)
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_sub,Nat.mul_sub]
    omega

end MPI.DecisionLoss
