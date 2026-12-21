import MPI.PilotThreshold

/-!
# An explicit pair of word sources on the preparation boundary

d letters, base probability 1/(d+1) for each letter and for stop.
Move a tickets from each letter to stop. The denominator is
(d+1)*width m. A word with j letters can have one or two stop factors.
-/
set_option autoImplicit false
namespace Pilot.Band
open Pilot Pilot.Experiment

theorem choose_level (m Q J : Nat) (hQ : 1 < Q) (h₀ : Q^J ≤ m) :
    ∃ j, J ≤ j ∧ Q^j ≤ m ∧ m < Q^(j+1) := by
  have aux (u : Nat) (hu : m < Q^(u+1)) :
      ∃ j, J ≤ j ∧ Q^j ≤ m ∧ m < Q^(j+1) := by
    induction u with
    | zero =>
      have z : Q^J < Q^(0+1) := Nat.lt_of_le_of_lt h₀ hu
      have a := (Nat.pow_lt_pow_iff_right hQ).mp z
      exact ⟨0,by omega,Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.zero_le J)) h₀,hu⟩
    | succ u ih =>
      rcases Nat.lt_or_ge m (Q^(u+1)) with l | r
      · exact ih l
      · have z := (Nat.pow_lt_pow_iff_right hQ).mp (Nat.lt_of_le_of_lt h₀ hu)
        exact ⟨u+1,by omega,r,hu⟩
  exact aux m (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=m))
    (Nat.le_trans (Nat.pow_le_pow_left hQ m) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))))

/-- Choose the same layer for all algorithms. It sits R+2 positions
below the source's integer log. -/
theorem layer {m Q R J : Nat} (hQ : 1 < Q) (h₀ : Q^(J+R+2) ≤ m) :
    ∃ j, J ≤ j ∧ Q^(j+R+2) ≤ m ∧ m < Q^(j+R+3) ∧
      width m ≤ Q*(j+R+3) := by
  obtain ⟨u,hu,l,r⟩ := choose_level m Q _ hQ h₀
  let j := u-(R+2)
  have e : u=j+R+2 := by unfold j; omega
  have p : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) l
  have h := Nat.lt_of_le_of_lt (Nat.log2_self_le (Nat.ne_of_gt p)) r
  have v := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=Q))) (u+1)
  rw [← Nat.pow_mul] at v
  have z := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_lt_of_le h v)
  refine ⟨j, by omega, by rw [← e]; exact l, ?_, ?_⟩
  · rw [show j+R+3=u+1 by omega]; exact r
  · rw [show j+R+3=u+1 by omega]; exact z

theorem fail_bound {D x : Nat} (_hx : x ≤ D) (m : Nat) :
    (D+m*x)*(D-x)^m ≤ D*D^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (D+(m+1)*x)*(D-x) ≤ (D+m*x)*D := by
      have e : x*D ≤ (D+(m+1)*x)*x := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
      rw [Nat.mul_sub,Nat.succ_mul,← Nat.add_assoc,Nat.add_mul (D+m*x)]
      rw [Nat.succ_mul,← Nat.add_assoc] at e
      omega
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl) (Nat.le_trans
      (Nat.mul_le_mul_right ((D-x)^m) h) (Nat.le_trans
        (by apply Nat.le_of_eq; ac_rfl)
          (Nat.le_trans (Nat.mul_le_mul_right D ih) (by apply Nat.le_of_eq; ac_rfl))))

theorem high {D x m e d : Nat} (hD : 0 < D) (hx : x ≤ D)
    (price : e < d) (h : 2*d*D ≤ m*x) :
    2*(e*D^m) + D^m ≤ 2*(d*Blocks.hit D x m) := by
  have hf := fail_bound hx m
  have g : 2*d*(D-x)^m ≤ D^m := by
    apply Nat.le_of_mul_le_mul_right _ hD
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans h (Nat.le_add_left (m*x) D)))
        (Nat.le_trans hf (by rw [Nat.mul_comm]; exact Nat.le_refl _)))
  have r := Nat.mul_le_mul_right (D^m) price
  change (e+1)*D^m ≤ _ at r
  rw [Nat.add_mul,Nat.one_mul] at r
  unfold Blocks.hit
  rw [Nat.mul_sub, Nat.mul_assoc 2 d] at *
  omega

theorem union_bound {D x : Nat} (hx : x ≤ D) (m : Nat) :
    D*Blocks.hit D x m ≤ m*x*D^m := by
  induction m with
  | zero => simp [Blocks.hit]
  | succ m ih =>
    rw [Blocks.hit_next hx,Nat.mul_add,Nat.succ_mul,Nat.add_mul,Nat.pow_succ,
      Nat.add_comm (m*x*_)]
    apply Nat.add_le_add
    · apply Nat.le_of_eq; ac_rfl
    · refine Nat.le_trans (Nat.mul_le_mul_left D
        (Nat.mul_le_mul_right _ (Nat.sub_le D x))) ?_
      exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (by apply Nat.le_of_eq; ac_rfl)

theorem low {D x m e d : Nat} (hD : 0 < D) (hx : x ≤ D)
    (price : 0 < e) (h : 2*d*(m*x) ≤ D) :
    2*(d*Blocks.hit D x m) + D^m ≤ 2*(e*D^m) := by
  have a : 2*(d*Blocks.hit D x m) ≤ D^m := by
    apply Nat.le_of_mul_le_mul_left _ hD
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl) (Nat.le_trans
      (Nat.mul_le_mul_left (2*d) (union_bound hx m))
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h))
  have b := Nat.le_mul_of_pos_left (D^m) price
  omega

/-- Quantitative separation of activation probabilities for the whole
layer. The two pointwise inequalities give margins of 1/(2d) around e/d.
Here Q is the alphabet size including stop. -/
theorem separation {m Q t j a R e d : Nat}
    (hq : 1 < Q) (ht : 0 < t) (ha : a ≤ t)
    (hlo : Q^(j+R+2) ≤ m) (hhi : m < Q^(j+R+3))
    (hr : 2*d ≤ Q^R) (size : t ≤ (2*Q)*j)
    (shift : (2*d*Q^(R+3))*(2*Q) ≤ a) (price : 0 < e) (less : e < d)
    {x₀ D₀ x₁ D₁ : Nat}
    (l₀ : x₀ ≤ D₀) (l₁ : x₁ ≤ D₁) (p₀ : 0 < D₀) (p₁ : 0 < D₁)
    (base : D₀ ≤ Q^(j+2)*x₀)
    (alt : x₁*(Q*t)^j ≤ D₁*(t-a)^j) :
    2*(e*D₀^m)+D₀^m ≤ 2*(d*Blocks.hit D₀ x₀ m) ∧
    2*(d*Blocks.hit D₁ x₁ m)+D₁^m ≤ 2*(e*D₁^m) := by
  constructor
  · apply high p₀ l₀ less
    refine Nat.le_trans (Nat.mul_le_mul hr base) ?_
    rw [← Nat.mul_assoc,← Nat.pow_add, show R+(j+2)=j+R+2 by omega]
    exact Nat.mul_le_mul_right _ hlo
  · apply low p₁ l₁ price
    let K := 2*d*Q^(R+3)
    have shrink : K*(t-a)^j ≤ t^j := by
      apply Nat.le_of_mul_le_mul_left _ ht
      have small : t*K ≤ t+j*a := by
        calc
          _ ≤ 2*Q*j*K := Nat.mul_le_mul_right K size
          _ = j*(K*(2*Q)) := by ac_rfl
          _ ≤ j*a := Nat.mul_le_mul_left j shift
          _ ≤ _ := Nat.le_add_left ..
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ small) (fail_bound ha j)
    have h : 2*d*m ≤ K*Q^j := by
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hhi)) ?_
      rw [show j+R+3 = R+3+j by omega,Nat.pow_add Q (R+3),← Nat.mul_assoc]
      exact Nat.le_refl _
    apply Nat.le_of_mul_le_mul_right (c:=(Q*t)^j) _
      (Nat.pow_pos (Nat.mul_pos (by omega) ht))
    calc
      _ = (2*d*m)*(x₁*(Q*t)^j) := by ac_rfl
      _ ≤ (K*Q^j)*(D₁*(t-a)^j) := Nat.mul_le_mul h alt
      _ = D₁*Q^j*(K*(t-a)^j) := by ac_rfl
      _ ≤ D₁*Q^j*t^j := Nat.mul_le_mul_left _ shrink
      _ = _ := by rw [Nat.mul_assoc,← Nat.mul_pow]

/-- All sufficiently large horizons have such a layer. In particular,
the cutoff is independent of the solver. -/
theorem layers {Q d : Nat} (hq : 1 < Q) :
    ∃ R a, 2*d ≤ Q^R ∧ (2*d*Q^(R+3))*(2*Q) ≤ a ∧
      ∀ J, ∃ m₀, ∀ m ≥ m₀, 2*a ≤ width m ∧ ∃ j, J ≤ j ∧
        Q^(j+R+2) ≤ m ∧ m < Q^(j+R+3) ∧ width m ≤ (2*Q)*j := by
  let R := 2*d
  let a := (2*d*Q^(R+3))*(2*Q)
  have hr : 2*d ≤ Q^R := Nat.le_trans
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=R))) (Nat.pow_le_pow_left hq R)
  refine ⟨R,a,hr,Nat.le_refl _, fun J =>
    ⟨max (2^(2*a)) (Q^(max J (R+3)+R+2)), fun m hm => ?_⟩⟩
  obtain ⟨l,r⟩ := Nat.max_le.mp hm
  obtain ⟨j,hj,lo,hi,z⟩ := layer hq r
  obtain ⟨u,v⟩ := Nat.max_le.mp hj
  refine ⟨width_large l,j,u,lo,hi,Nat.le_trans z ?_⟩
  rw [show 2*Q*j=Q*(2*j) by ac_rfl]
  exact Nat.mul_le_mul_left Q (by omega)

#print axioms layers
#print axioms separation

end Pilot.Band
