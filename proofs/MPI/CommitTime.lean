import MPI.FinitePrice

/-! A finite information cell. Its list indexes the signals revealed by a
refinement. Each row is a nonnegative conditional bill multiplied by its
mass, with denominators cleared. A state selected before the refinement
is a single action. A state selected after it may depend on the row. -/
set_option autoImplicit false
namespace MPI.CommitTime
open Finite
variable {S A : Type} {xs : List S} {c : S → A → Nat}
  {b : A} {g : S → A}

def Best (xs : List S) (c : S → A → Nat) (b : A) :=
  ∀ a, total xs (fun s => c s b) ≤ total xs (fun s => c s a)

def Local (xs : List S) (c : S → A → Nat) (g : S → A) :=
  ∀ s ∈ xs, ∀ a, c s (g s) ≤ c s a

def regret (xs : List S) (c : S → A → Nat) (g : S → A) (a : A) :=
  total xs fun s => c s a - c s (g s)

private theorem zero {f : S → Nat} :
    total xs f = 0 ↔ ∀ s ∈ xs, f s = 0 := by
  induction xs with
  | nil => simp
  | cons s xs ih => simp [ih]

theorem decompose (h : Local xs c g) (a : A) :
    total xs (fun s => c s a) = total xs (fun s => c s (g s)) + regret xs c g a := by
  unfold regret
  rw [← splitSum]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  exact (Nat.add_sub_of_le (h s hs a)).symm

/-- The value of the refinement is the smallest total regret of any
single commitment. It vanishes iff the conditional minimizers intersect. -/
theorem refinement (hb : Best xs c b) (hg : Local xs c g) :
    total xs (fun s => c s b) = total xs (fun s => c s (g s)) + regret xs c g b ∧
    (∀ a, regret xs c g b ≤ regret xs c g a) ∧
    (total xs (fun s => c s b) = total xs (fun s => c s (g s)) ↔
      ∃ a, ∀ s ∈ xs, ∀ z, c s a ≤ c s z) := by
  have d := decompose hg b
  have low (a : A) : regret xs c g b ≤ regret xs c g a := by
    have := hb a
    have := decompose hg a
    omega
  refine ⟨d,low,?_⟩
  constructor
  · intro e
    have z : regret xs c g b = 0 := by omega
    refine ⟨b,?_⟩
    intro s hs a
    have f := (zero.mp z) s hs
    exact Nat.le_trans (Nat.le_of_sub_eq_zero f) (hg s hs a)
  · rintro ⟨a,h⟩
    have z : regret xs c g a = 0 :=
      zero.mpr fun s hs => Nat.sub_eq_zero_of_le (h s hs (g s))
    have := low a
    omega

/-- The same one-shot menu with a nonnegative write charge. A late
seal can imitate every write plan. The writer can imitate the optimal
seal. W bounds the charge on that particular imitation. -/
theorem write_window {p : S → A → Nat} {l : S → A} {W : Nat}
    (hg : Local xs c g) (hl : Local xs (fun s a => c s a + p s a) l)
    (cap : total xs (fun s => p s (g s)) ≤ W) :
    let late := total xs (fun s => c s (g s))
    let learn := total xs (fun s => c s (l s) + p s (l s))
    late ≤ learn ∧ learn ≤ late + W := by
  intro late learn
  constructor
  · exact mono fun s hs => Nat.le_trans (hg s hs _) (Nat.le_add_right ..)
  · have h : learn ≤ total xs (fun s => c s (g s) + p s (g s)) :=
      mono fun s hs => hl s hs (g s)
    rw [splitSum] at h
    exact Nat.le_trans h (Nat.add_le_add_left cap _)

/-- Early price a, late price b. A replay pays b for each of the same
setup events and can use the same continuation, plus a possible write.
The inequality keeps the slack due to undiscounted service explicit. -/
theorem replay_price {a b B C w cold : Nat} (_pos : 0 < a) (h : a ≤ b)
    (can : cold ≤ b*B+C+w) :
    a*cold + (b-a)*C ≤ b*(a*B+C) + a*w := by
  have t := Nat.mul_le_mul_left a can
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm a b B] at t
  have t2 := Nat.mul_le_mul_right C h
  rw [Nat.mul_add b,Nat.sub_mul]
  omega

/-- A known chain of depth n, two deliveries, no free early work.
This bound uses positive early unit cost and a growing *relative* price.
Replaying the n steps late costs n per step and one write. -/
theorem growing_price (f : Nat) :
    ∃ n : Nat, 0 < n ∧ f*(n+2) < n*n+2+1 := by
  refine ⟨f+2,by omega,?_⟩
  simp only [Nat.add_mul,Nat.mul_add]
  omega

/-- In the fixed one-tag model the write permission and a post-signal
seal have the same bill up to one fee. Here the sealed solver can
prepare just the requested chain. -/
theorem timing_gap (n q : Nat) (hq : 2 ≤ q) (hn : 0 < n) :
    (q*n+q) - (n+q) = n*(q-1) ∧
    ((q*n+q) - (n+1+q)) + 1 = n*(q-1) := by
  have := Nat.mul_le_mul_left n hq
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q n]
  omega

end MPI.CommitTime
