import MPI.PriceCurve

/-! Proposition 9.3 on finite rows after clearing rational denominators.
A row uses k of its w units early, so k/w can be fractional. The proof
constructs a single allocation for all prices. Rows are in descending
threshold order. Repeated thresholds and zero weights are allowed. -/
set_option autoImplicit false
namespace MPI.PriceCurve

inductive Allocation : Rows → Nat → Nat → Prop
  | nil : Allocation [] 0 0
  | step {w z k b r : Nat} {xs : Rows} : k ≤ w → Allocation xs b r →
    Allocation ((w,z)::xs) (k+b) ((w-k)*z+r)

variable {xs : Rows} {B R b r : Nat}
theorem Allocation.support (h : Allocation xs b r) (p : Nat) :
    value xs p ≤ p*b+r := by
  induction h with
  | nil => simp [value]
  | @step w z k b r xs hk _ ih =>
    change w * min p z + value xs p ≤ _
    have a := Nat.mul_le_mul_left k (Nat.min_le_left p z)
    have d := Nat.mul_le_mul_left (w-k) (Nat.min_le_right p z)
    have e : w * min p z = k * min p z + (w-k) * min p z := by
      rw [← Nat.add_mul,Nat.add_sub_of_le hk]
    rw [e,Nat.mul_add p,Nat.mul_comm p k]
    omega

private theorem defer (xs : Rows) (p : Nat) (cap : ∀ y ∈ xs, y.2 ≤ p) :
    Allocation xs 0 (value xs p) := by
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    obtain ⟨w,z⟩ := y
    have hz : z ≤ p := cap (w,z) (by simp)
    have a := Allocation.step (z := z) (Nat.zero_le w)
      (ih (fun u h => cap u (List.mem_cons_of_mem _ h)))
    simpa [value,Nat.min_eq_right hz] using a

def Ordered (xs : Rows) := xs.Pairwise (fun x y => y.2 ≤ x.2)

theorem thresholds_suffice (ord : Ordered xs)
    (test : ∀ y ∈ xs, value xs y.2 ≤ y.2*B+R) :
    ∃ b r, Allocation xs b r ∧ b ≤ B ∧ r ≤ R := by
  induction xs generalizing B with
  | nil => exact ⟨0,0,.nil,by omega,by omega⟩
  | cons y ys ih =>
    obtain ⟨w,z⟩ := y
    obtain ⟨top,tail⟩ := List.pairwise_cons.mp ord
    by_cases hw : w ≤ B
    · have rest (u : Nat × Nat) (hu : u ∈ ys) :
          value ys u.2 ≤ u.2*(B-w)+R := by
        have a := test u (List.mem_cons_of_mem _ hu)
        change w*min u.2 z + value ys u.2 ≤ _ at a
        rw [Nat.min_eq_left (top u hu),Nat.mul_comm w] at a
        rw [Nat.mul_sub]
        omega
      obtain ⟨b,r,h,hb,hr⟩ := ih tail rest
      exact ⟨_,_,Allocation.step (z := z) (Nat.le_refl w) h,by omega,by simp [hr]⟩
    · have a := test (w,z) (by simp)
      change w*min z z + value ys z ≤ z*B+R at a
      rw [Nat.min_self,Nat.mul_comm z] at a
      refine ⟨_,_,Allocation.step (z := z) (show B ≤ w by omega) (defer ys z top),by omega,?_⟩
      have hz := Nat.mul_le_mul_right z (show B ≤ w by omega)
      rw [Nat.sub_mul]; omega

theorem resource_iff (ord : Ordered xs) :
    (∃ b r, Allocation xs b r ∧ b ≤ B ∧ r ≤ R) ↔ ∀ p, value xs p ≤ p*B+R := by
  constructor
  · rintro ⟨b,r,h,hb,hr⟩ p
    exact Nat.le_trans (h.support p) (Nat.add_le_add (Nat.mul_le_mul_left p hb) hr)
  · exact fun h => thresholds_suffice ord (fun y _ => h y.2)

end MPI.PriceCurve

namespace MPI.PriceCurve
open MPI.Finite
set_option autoImplicit false

private theorem cutoff (xs : Rows) : ∃ n, ∀ p ≥ n, tailMass xs p = 0 := by
  induction xs with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n + x.2,fun p hp => ?_⟩
    change (if p < x.2 then x.1 else 0) + tailMass xs p = 0
    rw [if_neg (by omega),h p (by omega)]

def weightAt (xs : Rows) (p : Nat) :=
  total xs fun x => if x.2 = p then x.1 else 0

private theorem drop_eq (xs : Rows) (p : Nat) :
    tailMass xs p = tailMass xs (p+1) + weightAt xs (p+1) := by
  unfold tailMass weightAt
  rw [← splitSum]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  split <;> split <;> split <;> omega

/-- The affine part and all positive threshold masses are unique.
Rows of threshold zero and permutations remain invisible. -/
theorem canonical {a b c d : Nat} {xs ys : Rows}
    (eq : ∀ p, a + b*p + value xs p = c + d*p + value ys p) :
    a = c ∧ b = d ∧ ∀ p, weightAt xs (p+1) = weightAt ys (p+1) := by
  have z (rs : Rows) : value rs 0 = 0 := by
    unfold value
    induction rs <;> simp_all
  have slope (p : Nat) : b + tailMass xs p = d + tailMass ys p := by
    have u := eq (p+1)
    rw [marginal,marginal,Nat.mul_succ,Nat.mul_succ] at u
    have := eq p
    omega
  obtain ⟨i,hi⟩ := cutoff xs
  obtain ⟨j,hj⟩ := cutoff ys
  have bd := slope (i+j)
  rw [hi _ (by omega),hj _ (by omega),Nat.add_zero,Nat.add_zero] at bd
  refine ⟨by simpa [z] using eq 0, bd,fun p => ?_⟩
  have h := slope p
  rw [drop_eq xs p,drop_eq ys p] at h
  have := slope (p+1)
  omega
end MPI.PriceCurve
