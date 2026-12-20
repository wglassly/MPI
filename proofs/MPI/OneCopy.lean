import MPI.ATGSeparation

/-!
# Exact bit cost of a diagonal from one sparse supply
For 2b labels below the local dimension and b a power of two, one width-b wire is sufficient.
A smaller whole-bit budget is impossible even with arbitrary routing.
-/
set_option autoImplicit false
namespace ATGSeparation
open Scalars
variable {R A B : Type} [Scalars R] {n m q b r : Nat} {P : Form A R}

theorem Cover.maps (h : Cover P n) (u v w : B → A) : Cover (pull P u v w) n := by
  induction h with
  | nil => exact .nil
  | x f g _ ih => exact .x (fun i => f (u i)) (fun j k => g (v j) (w k)) ih
  | y f g _ ih => exact .y (fun j => f (v j)) (fun k i => g (w k) (u i)) ih
  | z f g _ ih => exact .z (fun k => f (w k)) (fun i j => g (u i) (v j)) ih

theorem Cover.sum (F : Fin m → Form A R) (h : ∀ i, Cover (F i) n) :
    Cover (fun x y z => total m (fun i => F i x y z)) (m*n) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact Cover.nil
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m*n)]
    exact (h 0).add (ih (fun i => F i.succ) (fun i => h i.succ))

theorem Cover.pay {T : Form B R} (h : Cover P n) (p : Paid P T b) :
    Cover T (b*n) := by
  induction p with
  | start => rw [Nat.one_mul]; exact h
  | cycle _ ih => exact ih.cycle
  | maps u v w _ ih => exact ih.maps u v w
  | @wire C Q a k _ _ ih =>
    rw [Nat.mul_assoc]
    exact Cover.sum (fun i : Fin k => pull Q (fun x : Fin (k+1) → C => x 0)
      (fun y => y i.succ) (fun z => z i.succ)) (fun _ => ih.maps _ _ _)

theorem one_lower (p : Paid (sparse R q 1) (target R r) b) : r ≤ b*3 := by
  have e : Cover (edge q (unitForm R)) 1 := (unit_ranks.wire q).x.cover
  have h : Cover (sparse R q 1) 3 := by
    change Cover (U q (unitForm R)) 3
    rw [U,unit_sym,unit_sym]
    exact e.add (e.cycle.add e.cycle.cycle)
  exact diagonal_bound (h.pay p) (target_diag _)

namespace OneCopy
def slot (j : Fin (b+b)) : Fin b :=
  if h : j.val < b then ⟨j.val,h⟩ else ⟨j.val-b,by omega⟩

theorem slot_inj (j k : Fin (b+b)) (e : slot j = slot k)
    (h : j.val < b ↔ k.val < b) : j = k := by
  apply Fin.ext
  have s := congrArg Fin.val e
  unfold slot at s
  split at s <;> split at s <;> simp only at s <;> omega

/-- The site off the new wire selects a nonzero coordinate.
The other two sites exchange the role of slot zero between the two halves. -/
theorem two_arms (i : Fin q) (y z : Fin (q+1) → R) :
    U q (unitForm R) (cons 0 (delta R i)) y z =
      y 0 * z i.succ + z 0 * y i.succ := by
  rw [U,unit_sym,unit_sym]
  simp only [plus,edge,rot,unitForm,cons_z,cons_s,zm,total_zero,za]
  rw [total_scale,total_scale]
  rw [ac, pick]
  have e : total q (fun j => z j.succ * delta R i j) = z i.succ := by
    rw [← pick i (fun j => z j.succ)]
    exact sumEq (fun j => mc _ _)
  rw [e]

theorem one_upper (hb : 0 < b) (le : b+b ≤ q) :
    Paid (sparse R q 1) (target R (b+b)) b := by
  let ix := Fin.castLE le
  let O := fun _ : Fin (q+1) => (0 : R)
  let E := cons (1 : R) (fun _ : Fin q => 0)
  let V := fun j => cons (0 : R) (delta R (ix j))
  let Y := fun j => if j.val < b then E else V j
  let Z := fun j => if j.val < b then V j else E
  let u := fun i (_ : Fin (b+1)) => V i
  let v := fun j => cons O (fun t : Fin b => if slot j = t then Y j else O)
  let w := fun k => cons O (fun t : Fin b => if slot k = t then Z k else O)
  have paid : Paid (sparse R q 1) (edge b (U q (unitForm R))) b := by
    simpa only [Nat.mul_one] using
      (Paid.wire (r:=b) hb (.start : Paid (sparse R q 1) _ 1))
  have eq : pull (edge b (U q (unitForm R))) u v w = target R (b+b) := by
    funext i j k
    simp only [pull,edge,u,v,w,V,cons_s,two_arms]
    rw [single_entry (slot j)]
    · simp only [if_true]
      by_cases e : slot k = slot j
      · have inj (a c : Fin (b+b)) : ix a = ix c ↔ a = c :=
          ⟨fun h => Fin.ext (congrArg (@Fin.val q) h),fun h => by rw [h]⟩
        by_cases a : j.val < b <;> by_cases c : k.val < b
        · obtain rfl := slot_inj k j e (by omega)
          simp [Y,Z,a,E,V,cons_z,cons_s,om,zm,az,delta,inj,target,eq_comm]
        · have h : j ≠ k := by intro h; subst k; omega
          simp [e,Y,Z,a,c,E,V,cons_z,cons_s,mz,az,target,h]
        · have h : j ≠ k := by intro h; subst k; omega
          simp [e,Y,Z,a,c,E,V,cons_z,cons_s,zm,az,target,h]
        · obtain rfl := slot_inj k j e (by omega)
          simp [Y,Z,c,E,V,cons_z,cons_s,om,zm,za,delta,inj,target,eq_comm]
      · have h : j ≠ k := by intro h; subst k; exact e rfl
        simp [e,O,zm,mz,az,target,h]
    · intro t ht
      simp [Ne.symm ht,O,zm,mz,az]
  rw [← eq]
  exact .maps u v w paid

theorem exact_bits (R : Type) [Scalars R] (m : Nat) (le : 2^m+2^m ≤ q) :
    Minimum (ThreeAt (sparse R q 1) (2^m+2^m)) m := by
  refine ⟨⟨_,one_upper (Nat.pow_pos (by decide)) le,Nat.le_refl _⟩,?_⟩
  rintro k ⟨a,p,h⟩
  have := one_lower p
  by_cases e : m ≤ k
  · exact e
  have g : 2^(k+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at g
  have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

end OneCopy
end ATGSeparation
