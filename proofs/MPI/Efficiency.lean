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

/-! Opening example. Rule expansion has two successors and one zero step.
The application to the add-two rewrite language is explained in Section 1.
This finite ledger allows any mixture of direct proofs and licensed calls. -/
namespace MPI.Efficiency.Opening

inductive Service (licensed : Bool) : Nat → Nat → Prop where
  | done : Service licensed 0 0
  | expand {m c} : Service licensed m c → Service licensed (m+1) (c+3)
  | useRule {m c} : licensed = true → Service licensed m c → Service licensed (m+1) (c+1)

theorem bounds {l : Bool} {m c : Nat} (s : Service l m c) :
    m ≤ c ∧ (l = false → c = 3*m) := by
  induction s with
  | done => simp
  | expand _ ih =>
    refine ⟨by omega,fun h => ?_⟩
    rw [ih.2 h, Nat.mul_succ]
  | useRule h _ ih => exact ⟨by omega,by simp [h]⟩

theorem direct (m : Nat) : Service false m (3*m) := by
  induction m with
  | zero => exact .done
  | succ m ih => rw [Nat.mul_succ]; exact .expand ih

theorem calls (m : Nat) : Service true m m := by
  induction m with
  | zero => exact .done
  | succ m ih => exact .useRule rfl ih

/-- Only the direct plan or one paid setup followed by licensed service.
The common acceptance fee is added outside this excess ledger. -/
def Cold (m e : Nat) :=
  Service false m e ∨ ∃ c, Service true m c ∧ e = 3+c

theorem optimum (m : Nat) :
    Cold m (min (3*m) (3+m)) ∧ ∀ e, Cold m e → min (3*m) (3+m) ≤ e := by
  constructor
  · by_cases h : 3*m ≤ 3+m
    · rw [Nat.min_eq_left h]; exact Or.inl (direct m)
    · rw [Nat.min_eq_right (by omega)]; exact Or.inr ⟨m,calls m,rfl⟩
  · intro e run
    rcases run with s | ⟨c,s,rfl⟩
    · have := (bounds s).2 rfl
      omega
    · exact Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add_left (bounds s).1 _)

theorem four :
    Cold 4 7 ∧ (∀ e, Cold 4 e → 7 ≤ e) ∧
    Service true 4 4 ∧ (∀ e, Service true 4 e → 4 ≤ e) ∧ Service false 4 12 :=
  ⟨(optimum 4).1,(optimum 4).2,calls 4,fun _ s => (bounds s).1,direct 4⟩
end MPI.Efficiency.Opening
