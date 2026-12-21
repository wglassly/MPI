import MPI.PriceCurve

/-! Cross-multiplied score certificates. Costs can share a common
denominator. Ratio interpretations require positive denominators. -/
set_option autoImplicit false
namespace MPI.Efficiency

/-- I = c/J + (E/J) I_E. Here x is optimal excess and y is actual excess. -/
theorem dilution (c x y : Nat) : (c+x)*y = c*y + y*x := by
  rw [Nat.add_mul,Nat.mul_comm x]

theorem gap (c x y : Nat) : (c+y)-(c+x) = y-x := by omega

/-- For any requested factor k one family has I > 1 - 1/k and I_E < 1/k. -/
theorem masking (k : Nat) (hk : 1 < k) :
    ∃ c x y : Nat, 0 < x ∧ x ≤ y ∧ (k-1)*(c+y) < k*(c+x) ∧ k*x < y := by
  refine ⟨k*(k+1),1,k+1,by decide,by omega,?_,by omega⟩
  rw [Nat.sub_mul,Nat.mul_add,Nat.one_mul,Nat.mul_add k (k*(k+1)) 1,Nat.mul_one]
  omega

/-- Score bounds need an actual comparison with the same benchmark. -/
theorem bracket {l u x y : Nat} (hl : l ≤ x) (hu : x ≤ u) (ha : x ≤ y) :
    l ≤ x ∧ x ≤ min u y := ⟨hl,Nat.le_min.mpr ⟨hu,ha⟩⟩

theorem loss {b c u v j base : Nat} (hb : c ≤ b) (hu : u ≤ v)
    (hj : j ≤ c+u) (hc : base ≤ j) :
    (b+v-base)-(j-base) = (b-c)+(c+u-j)+(v-u) := by omega

open MPI.PriceCurve
/-- s=64,d=2,m=64. The three radices have 48,16,16 digits,
respectively, each tested on exactly half its candidates.
The second and third totals divide exactly at these multiplicities. -/
def packed (r : Nat) : Nat × Nat × Nat :=
  (24 * value (digitRows 1 2 1) r, 4 * value (digitRows 1 4 2) r,
    2 * value (digitRows 1 8 4) r)

def envelope (r : Nat) : Nat :=
  let (a,b,c) := packed r
  max a (max b c)

theorem nonconcave :
    packed 5 = (48,28,40) ∧ packed 6 = (48,28,46) ∧ packed 7 = (48,28,50) ∧
    2 * envelope 6 < envelope 5 + envelope 7 := by decide

theorem no_rows (rs : Rows) :
    ¬ (∀ p, value rs p = envelope p) := by
  intro h
  have e := nonconcave.2.2.2
  rw [← h 6,← h 5,← h 7] at e
  have a := marginal rs 5
  have b := marginal rs 6
  change value rs 6 = value rs 5 + tailMass rs 5 at a
  change value rs 7 = value rs 6 + tailMass rs 6 at b
  have m : tailMass rs 6 ≤ tailMass rs 5 := by
    apply MPI.Finite.mono
    intro i _
    split <;> split <;> omega
  omega
end MPI.Efficiency
