import Std

/-! Finite rational pricing. Replicate scenarios with multiplicity, then divide
all totals by the common denominator. No independence between requests is needed. -/
set_option autoImplicit false
namespace MPI.Finite
variable {ι σ : Type}

def total (xs : List ι) (f : ι → Nat) := (xs.map f).sum

@[simp] theorem nil (f : ι → Nat) : total [] f = 0 := rfl
@[simp] theorem cons (x : ι) (xs : List ι) (f : ι → Nat) :
    total (x::xs) f = f x + total xs f := rfl

theorem mono {xs : List ι} {f g : ι → Nat} (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem splitSum (xs : List ι) (f g : ι → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [cons, ih]; omega

theorem scale (xs : List ι) (k : Nat) (f : ι → Nat) :
    total xs (fun i => k * f i) = k * total xs f := by
  induction xs <;> simp_all [Nat.mul_add]

theorem swap (xs : List ι) (ys : List σ) (f : ι → σ → Nat) :
    total xs (fun i => total ys (f i)) = total ys (fun s => total xs (fun i => f i s)) := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons i ys ih => simp only [cons, nil, Nat.zero_add] at *; exact ih
  | cons i xs ih => simp only [cons, ih, splitSum]

def hits (ss : List σ) (a : σ → ι → Bool) (i : ι) :=
  total ss fun s => if a s i then 1 else 0

/-- Penalty for the missing hot units or the excess cold ones. -/
def penalty (r a k b : Nat) := (a-r) * (k-b) + (r-a) * min b k

private theorem exact_cost (r a k b : Nat) :
    min r a * k + penalty r a k b = r * min b k + a * (k-b) := by
  have z : min b k + (k-b) = k := by omega
  unfold penalty
  by_cases e : r ≤ a
  · rw [Nat.min_eq_left e,Nat.sub_eq_zero_of_le e,Nat.zero_mul,Nat.add_zero]
    calc
      _ = r * (min b k + (k-b)) + (a-r)*(k-b) := by rw [z]
      _ = _ := by rw [Nat.mul_add,Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le e]
  · have h : a ≤ r := by omega
    rw [Nat.min_eq_right h,Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.zero_add]
    calc
      _ = a * (min b k + (k-b)) + (r-a)*min b k := by rw [z]
      _ = _ := by
        rw [Nat.mul_add,Nat.add_right_comm,← Nat.add_mul,Nat.add_sub_of_le h]

theorem charge (ss : List σ) (a : σ → ι → Bool) (i : ι) (r k b : Nat)
    (q : σ → Nat) (h : ∀ s ∈ ss, a s i → k ≤ b + q s) :
    min r (hits ss a i) * k + penalty r (hits ss a i) k b ≤ r * b + total ss q := by
  have hq : hits ss a i * (k-b) ≤ total ss q := by
    unfold hits
    rw [Nat.mul_comm, ← scale]
    apply mono
    intro s hs
    by_cases e : a s i
    · have := h s hs e
      simp [e]; omega
    · simp [e]
  rw [exact_cost]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.min_le_left ..)) hq

theorem ledger (xs : List ι) (ss : List σ) (a : σ → ι → Bool) (r : Nat)
    (cost b : ι → Nat) (q : σ → ι → Nat) (B : Nat) (Q : σ → Nat)
    (hb : total xs b ≤ B) (hq : ∀ s ∈ ss, total xs (q s) ≤ Q s)
    (h : ∀ i ∈ xs, ∀ s ∈ ss, a s i → cost i ≤ b i + q s i) :
    total xs (fun i => min r (hits ss a i) * cost i +
      penalty r (hits ss a i) (cost i) (b i)) ≤ r * B + total ss Q := by
  calc
    _ ≤ total xs (fun i => r * b i + total ss (fun s => q s i)) :=
      mono fun i hi => charge ss a i _ _ _ _ (h i hi)
    _ ≤ _ := by
      rw [splitSum, scale, swap xs ss (fun i s => q s i)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) (mono hq)

theorem hot (r a k : Nat) :
    r * (if r < a then k else 0) + a * (if r < a then 0 else k) = min r a * k := by
  split
  · rename_i h; simp [Nat.min_eq_left (Nat.le_of_lt h)]
  · rename_i h; simp [Nat.min_eq_right (Nat.le_of_not_lt h)]

end MPI.Finite
