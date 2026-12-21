import Std

/-!
# From pilot moments and conflicting decisions to a uniform sample threshold

All prices and probabilities in finite certificates have common denominators.
No real or floating-point arithmetic is used. The proof index specifies how the word-source model enters.
-/

set_option autoImplicit false
namespace Pilot

/-! A change in second moment by a factor (1+c/a) per independent
observation costs at most 4^(c*b) over any block of length at most b*a. -/

theorem sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  have aux (u d : Nat) : 2 * u * (u+d) ≤ u*u + (u+d)*(u+d) := by
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_comm d u]
    omega
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
    exact aux _ _
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Nat.mul_assoc, Nat.mul_comm (b + d) b, ← Nat.mul_assoc, Nat.add_comm _ (b*b)]
    exact aux _ _

private theorem bernoulli (a c : Nat) :
    (a+c)*a^c ≤ a*(a+1)^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc a]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    calc
      _ = ((a+c+1)*a)*a^c := by rw [← Nat.add_assoc]; ac_rfl
      _ ≤ ((a+c)*(a+1))*a^c := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      _ = _ := by ac_rfl

theorem reserve (x i : Nat) (hi : i ≤ x) :
    (x-i)*(x+1)^i ≤ x*x^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (x-(i+1))*(x+1) ≤ (x-i)*x := by
      have e : x-i = x-(i+1)+1 := by omega
      rw [e, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (x-(i+1))*(x+1)*(x+1)^i := by ac_rfl
      _ ≤ (x-i)*x*(x+1)^i := Nat.mul_le_mul_right _ h
      _ = (x-i)*(x+1)^i*x := by ac_rfl
      _ ≤ x*x^i*x := Nat.mul_le_mul_right x (ih (by omega))
      _ = _ := by ac_rfl

private theorem block (a : Nat) (ha : 0 < a) :
    (a+1)^a ≤ 4*a^a := by
  have h : (2*a+1)^a ≤ 2*(2*a)^a := by
    have e := reserve (2*a) a (by omega)
    rw [show 2*a-a=a by omega, Nat.mul_comm 2 a, Nat.mul_assoc] at e
    rw [Nat.mul_comm a 2] at e
    exact Nat.le_of_mul_le_mul_left e ha
  have hh := Nat.mul_le_mul h h
  have step : (a+1)*(4*a) ≤ (2*a+1)*(2*a+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    rw [show a*(4*a)=2*a*(2*a) by rw [show 4=2*2 by decide]; ac_rfl]
    omega
  apply Nat.le_of_mul_le_mul_right (c := (4*a)^a) _ (Nat.pow_pos (by omega))
  calc
    _ = ((a+1)*(4*a))^a := (Nat.mul_pow ..).symm
    _ ≤ ((2*a+1)*(2*a+1))^a := Nat.pow_le_pow_left step _
    _ = _ := Nat.mul_pow ..
    _ ≤ _ := hh
    _ = 4*((2*a)*(2*a))^a := by rw [Nat.mul_pow (2*a) (2*a), show 4=2*2 by decide]; ac_rfl
    _ = _ := by
      rw [show 2*a*(2*a)=a*(4*a) by rw [show 4=2*2 by decide]; ac_rfl,
          Nat.mul_pow, Nat.mul_assoc]

private theorem shorten {u v n k r : Nat} (hu : 0 < u) (h : u ≤ v)
    (hn : n ≤ k) (hfull : v^k ≤ r*u^k) : v^n ≤ r*u^n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc] at hfull
  apply Nat.le_of_mul_le_mul_right (c:=u^s) _ (Nat.pow_pos hu)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h s)) hfull

theorem moment_growth {a n b : Nat} (c : Nat) (ha : 0 < a) (hn : n ≤ b*a) :
    (a+c)^n ≤ 4^(c*b)*a^n := by
  apply Nat.le_of_mul_le_mul_right (c:=(a^c)^n) _ (Nat.pow_pos (Nat.pow_pos ha))
  have h := Nat.pow_le_pow_left (bernoulli a c) n
  rw [Nat.mul_pow, Nat.mul_pow] at h
  refine Nat.le_trans h ?_
  have e : (a+1)^(c*n) ≤ 4^(c*b)*a^(c*n) := by
    apply shorten ha (by omega) (k:=c*b*a)
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hn
    · rw [Nat.mul_comm (c*b) a, Nat.pow_mul (a+1) a, Nat.pow_mul a a, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (block a ha) _
  rw [Nat.pow_mul (a+1) c n, Nat.pow_mul a c n] at e
  exact Nat.le_trans (Nat.mul_le_mul_left _ e) (by apply Nat.le_of_eq; ac_rfl)

/-- Each step bounds a mixed or tensorized moment by the preceding one.
`start` and `finish` live on the same cleared denominator. -/
inductive ProductBound (a c : Nat) : Nat → Nat → Nat → Prop
  | zero (u v : Nat) (h : v ≤ u) : ProductBound a c 0 u v
  | next {n u v w : Nat} (prev : ProductBound a c n u v)
      (step : a*w ≤ (a+c)*v) : ProductBound a c (n+1) u w

theorem ProductBound.power {a c n u v : Nat} (h : ProductBound a c n u v) :
    a^n * v ≤ (a+c)^n * u := by
  induction h with
  | zero _ _ e => simpa using e
  | @next n u v w _ step ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ step) ?_
    rw [← Nat.mul_assoc, Nat.mul_comm (a^n), Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (by apply Nat.le_of_eq; ac_rfl)

theorem ProductBound.cap {a c n u v b : Nat} (h : ProductBound a c n u v)
    (ha : 0 < a) (hn : n ≤ b*a) : v ≤ 4^(c*b)*u := by
  apply Nat.le_of_mul_le_mul_left (c:=a^n) _ (Nat.pow_pos ha)
  exact Nat.le_trans h.power (Nat.le_trans (Nat.mul_le_mul_right _ (moment_growth c ha hn))
    (by apply Nat.le_of_eq; ac_rfl))

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

/-- An atom of a pilot transcript with a common denominator. Left and
right are its masses under the two laws. The witness bounds left²/right.
Early is the action for one particular gate unit, not the final answer. -/
structure Atom where
  left : Nat
  right : Nat
  witness : Nat
  early : Bool

def mass (xs : List Atom) := total xs Atom.left
def moment (xs : List Atom) := total xs Atom.witness
def miss (xs : List Atom) := total xs (fun x => if x.early then 0 else x.left)
def waste (xs : List Atom) := total xs (fun x => if x.early then x.right else 0)

theorem atom_bound (p : Atom) (r : Nat) (h : p.left*p.left ≤ p.witness*p.right) :
    2*r*p.left ≤ p.witness + r*r*p.right := by
  by_cases eq : p.right = 0
  · rw [eq, Nat.mul_zero] at h
    have z : p.left = 0 := by
      apply Classical.byContradiction
      intro nz
      have a : 0 < p.left := Nat.pos_of_ne_zero nz
      exact Nat.not_lt_of_le h (Nat.mul_pos a a)
    simp [z]
  apply Nat.le_of_mul_le_mul_right (c:=p.right) _ (Nat.pos_of_ne_zero eq)
  rw [Nat.add_mul]
  calc
    _ = 2*p.left*(r*p.right) := by ac_rfl
    _ ≤ _ := sq _ _
    _ ≤ _ := Nat.add_le_add h (by apply Nat.le_of_eq; ac_rfl)

theorem testing_sum (xs : List Atom) (r : Nat)
    (dom : ∀ x ∈ xs, x.left*x.left ≤ x.witness*x.right) :
    2*r*mass xs ≤ moment xs + (2*r+r*r)*(miss xs + waste xs) := by
  induction xs with
  | nil => simp [mass,moment,miss,waste,total]
  | cons p ps ih =>
    have rest := ih fun x hx => dom x (List.mem_cons_of_mem p hx)
    have a := atom_bound p r (dom p (by simp))
    simp only [mass, moment, miss, waste, total, List.map_cons, List.sum_cons] at rest ⊢
    cases hp : p.early <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_mul, Nat.mul_add] at rest ⊢ <;>
      omega

def factor (b c : Nat) := 4^(c*b)
def testing (b c : Nat) := 2 * factor b c + factor b c * factor b c

/-- Testing remains imperfect with n ≤ b*t² samples even if all randomness
is part of the transcript. Rows may include an independent choice of the
gate unit. With that choice the error counts sum over the conflicting band. -/
theorem two_point (xs : List Atom) (b c t n : Nat) (ht : 0 < t)
    (hn : n ≤ b*(t*t))
    (dom : ∀ x ∈ xs, x.left*x.left ≤ x.witness*x.right)
    (prod : ProductBound (t*t) c n (mass xs) (moment xs)) :
    mass xs ≤ testing b c * (miss xs + waste xs) := by
  have hc : moment xs ≤ factor b c * mass xs := prod.cap (Nat.mul_pos ht ht) hn
  have h := testing_sum xs (factor b c) dom
  have hpos : 0 < factor b c := Nat.pow_pos (by decide)
  have hs := Nat.le_mul_of_pos_left (mass xs) hpos
  rw [Nat.mul_assoc 2] at h
  unfold testing
  omega

end Pilot
