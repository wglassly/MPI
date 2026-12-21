import MPI.CodeMass

/-! Note 01. Finite coded converse over a uniform table. Multiplicative
conditional ratios replace logarithms. The main inequality allows different
prefix trees on every preparatory fibre and every stream. -/
set_option autoImplicit false
namespace MPI.Code
open MPI.Finite
variable {α ι σ : Type}

/-- Local certificate for a transcript fibre in one prefix trie of assignments.
The integer size is the size of the whole current node before restricting
to the transcript. At a revealed position the fibre chooses one child.
At an omitted position its pieces may occupy many children. -/
inductive Slice (D : Nat) (g : ι → α → Nat) (a : ι → Bool) :
    List ι → List α → Nat → Prop where
  | reorder {is xs ys n} (p : xs.Perm ys) (t : Slice D g a is ys n) : Slice D g a is xs n
  | stop {xs n} (h : xs.length ≤ n) : Slice D g a [] xs n
  | split {is xs ys zs n k} (p : zs.Perm (xs++ys))
      (l : Slice D g a is xs n) (r : Slice D g a is ys k) :
      Slice D g a is zs (n+k)
  | skip {i is xs n} (off : a i = false) (l : Slice D g a is xs n) :
      Slice D g a (i::is) xs n
  | take {i is xs n k} (on : a i = true) (pos : 0 < k)
      (ratio : ∀ x ∈ xs, g i x * k ≤ D * n) (l : Slice D g a is xs k) :
      Slice D g a (i::is) xs n

def weight (D : Nat) (g : ι → α → Nat) (is : List ι) (a : ι → Bool) (x : α) :=
  muls is fun i => if a i then g i x else D

theorem slice_bound {D n : Nat} {g : ι → α → Nat} {a : ι → Bool}
    {is : List ι} {xs : List α} (t : Slice D g a is xs n) :
    total xs (weight D g is a) ≤ n * D ^ is.length := by
  induction t with
  | reorder p _ ih => rw [(perm p _).1]; exact ih
  | @stop xs n h =>
    have z : total xs (fun _ => 1) = xs.length := by
      clear h
      induction xs <;> simp_all [Nat.add_comm]
    change total xs (fun _ => 1) ≤ n * D ^ 0
    simpa [z] using h
  | split p _ _ l r =>
    rw [(perm p _).1, add,Nat.add_mul]
    exact Nat.add_le_add l r
  | @skip i is xs n off _ ih =>
    have e : weight D g (i::is) a = fun x => D * weight D g is a x := by
      funext x; simp [weight,off]
    rw [e,scale,List.length_cons,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left D ih) (Nat.le_of_eq (by ac_rfl))
  | @take i is xs n k on pos ratio _ ih =>
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← scale,List.length_cons,Nat.pow_succ]
    calc
      _ ≤ total xs (fun x => (D*n) * weight D g is a x) := by
        apply mono
        intro x hx
        simp only [weight,mc,on,if_true]
        rw [← Nat.mul_assoc,Nat.mul_comm k]
        exact Nat.mul_le_mul_right _ (ratio x hx)
      _ ≤ _ := by
        rw [scale]
        exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_of_eq (by ac_rfl))

/-- Build an online leaf by revealing a projection, including residual symbols. -/
theorem online_leaf {q H D n d : Nat} {g : ι → α → Nat} {a : ι → Bool}
    {is : List ι} {xs : List α} {b : α → Nat} (t : Slice D g a is xs n)
    (e : ∀ x ∈ xs, b x = d) :
    Forest q H (weight D g is a) b xs (n * D ^ is.length) d 1 :=
  .leaf (slice_bound t) e

def selected (P : Nat) (R : ι → Nat) (a : ι → Bool) (i : ι) :=
  if a i then R i else P

theorem project {q H D : Nat} {g : ι → α → Nat} {a : ι → Bool}
    {is : List ι} {xs : List α} {b : α → Nat} (hq : q > 0)
    (t : Forest q H (weight D g is a) b xs (xs.length * D ^ is.length) 0 1) :
    muls is (selected (D^xs.length) (fun i => muls xs (g i)) a) ≤
      (D^xs.length)^is.length * q ^ total xs b := by
  have k := compressed hq _ t
  unfold weight at k
  rw [transpose xs is (fun x i => if a i then g i x else D),
      ← Nat.pow_mul, Nat.mul_comm is.length, Nat.pow_mul] at k
  have e : (fun i => muls xs (fun x => if a i then g i x else D)) =
      selected (D^xs.length) (fun i => muls xs (g i)) a := by
    funext i
    cases z : a i <;> simp [selected,z,const]
  rw [e] at k
  exact k

private theorem rows (ss : List σ) (a : σ → ι → Bool) (i : ι) (P : Nat) (R : ι → Nat) :
    muls ss (fun s => selected P R (a s) i) * P ^ hits ss a i =
      R i ^ hits ss a i * P ^ ss.length := by
  unfold hits
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [mc,cons,List.length_cons,Nat.pow_succ,Nat.pow_add,Nat.pow_add (R i)]
    unfold selected at ih
    cases h : a s i <;> simp only [selected,h,if_true,Bool.false_eq_true,if_false,
      Nat.pow_zero,Nat.pow_one,Nat.one_mul]
    · rw [Nat.mul_assoc,ih]; ac_rfl
    · rw [show ∀ A B C D : Nat, A*B*(C*D) = A*C*(B*D) from fun _ _ _ _ => by ac_rfl,ih]
      ac_rfl

private theorem interpolate (P U R r a : Nat) (lo : P ≤ R) (hi : R ≤ P*U) :
    U ^ min r a * R ^ r * P ^ a ≤ (P*U)^r * R^a := by
  by_cases e : r ≤ a
  · rw [Nat.min_eq_left e, Nat.mul_pow,show a = r+(a-r) by omega,Nat.pow_add,Nat.pow_add R]
    have h := Nat.pow_le_pow_left lo (a-r)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
      (Nat.le_of_eq (by ac_rfl))
  · rw [Nat.min_eq_right (by omega),show r = a+(r-a) by omega,Nat.pow_add R,Nat.pow_add (P*U)]
    have h := Nat.pow_le_pow_left hi (r-a)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))
      (Nat.le_of_eq (by rw [Nat.mul_pow P U a]; ac_rfl))

theorem one (ss : List σ) (a : σ → ι → Bool) (i : ι) (r P U : Nat)
    (R : ι → Nat) (p : 0 < P) (lo : P ≤ R i) (hi : R i ≤ P*U) :
    U ^ min r (hits ss a i) * R i ^ r * P ^ ss.length ≤
      (P*U)^r * muls ss (fun s => selected P R (a s) i) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos p (n:=hits ss a i))
  rw [Nat.mul_assoc ((P*U)^r), rows,← Nat.mul_assoc ((P*U)^r),
      Nat.mul_assoc _ (P^ss.length), Nat.mul_comm (P^ss.length),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (interpolate _ _ _ _ _ lo hi)


private theorem aggregate (is : List ι) (ss : List σ) (a : σ → ι → Bool)
    (q r M P B : Nat) (R : ι → Nat) (bill : σ → Nat) (p : 0 < P) (hq : 1 < q)
    (lo : ∀ i ∈ is, P ≤ R i) (hi : ∀ i ∈ is, R i ≤ P*q^M)
    (prep : (P*q^M)^is.length ≤ q^B * muls is R)
    (later : ∀ s ∈ ss, muls is (selected P R (a s)) ≤ P^is.length * q^(bill s)) :
    M * total is (fun i => min r (hits ss a i)) ≤ r*B + total ss bill := by
  have point := mul_mono (xs:=is) (fun i hi' =>
    one ss a i r P (q^M) R p (lo i hi') (hi i hi'))
  rw [times,times,expo,pows,const,times,const,
      transpose is ss (fun i s => selected P R (a s) i)] at point
  have post := mul_mono later
  rw [times,const,expo] at post
  have pre := Nat.pow_le_pow_left prep r
  rw [Nat.mul_pow (q^B)] at pre
  have hq0 : q > 0 := by omega
  apply (Nat.pow_le_pow_iff_right hq).mp
  rw [Nat.pow_mul,Nat.pow_add,Nat.mul_comm r B,Nat.pow_mul]
  let A := P*q^M
  have pos : 0 < (A^is.length)^r * (P^is.length)^ss.length :=
    Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos p (Nat.pow_pos hq0))))
      (Nat.pow_pos (Nat.pow_pos p))
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pre)
    _ = (q^B)^r * ((q^M)^total is (fun i => min r (hits ss a i)) *
        (muls is R)^r * (P^ss.length)^is.length) := by
      rw [← Nat.pow_mul P, Nat.mul_comm is.length, Nat.pow_mul P]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ point
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ post)
    _ = _ := by
      unfold A
      rw [← Nat.pow_mul (P*q^M),Nat.mul_comm r is.length,Nat.pow_mul (P*q^M)]
      ac_rfl

/-- The preparation factors telescope pointwise along each assignment path.
The one-coordinate mass bound follows from the branching degree of the trie. -/
theorem finite_converse (xs : List α) (is : List ι) (ss : List σ)
    (a : σ → ι → Bool) (q r D H : Nat) (b u : α → Nat)
    (g : ι → α → Nat) (v : σ → α → Nat) (delta : σ → Nat)
    (hq : 1 < q) (hd : 0 < D)
    (floor : ∀ i ∈ is, ∀ x ∈ xs, D ≤ g i x)
    (chain : ∀ x ∈ xs, D * (D*q)^is.length ≤ u x * muls is (fun i => g i x))
    (early : Forest q H u b xs (xs.length * D) 0 1)
    (single : ∀ i ∈ is, total xs (g i) ≤ xs.length * (D*q))
    (late : ∀ s ∈ ss, Forest q H (weight D g is (a s)) (fun x => v s x + delta s)
       xs (xs.length * D ^ is.length) 0 1) :
    xs.length * total is (fun i => min r (hits ss a i)) ≤
      r * total xs b + total ss (fun s => total xs (v s)) + xs.length * total ss delta := by
  have q0 : q > 0 := by omega
  have copies (n : Nat) : total xs (fun _ => n) = xs.length * n := by
    clear floor chain early single late
    induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]
  let target := fun s => total xs (fun x => v s x + delta s)
  have cost : total ss target =
      total ss (fun s => total xs (v s)) + xs.length * total ss delta := by
    simp only [target,splitSum,copies,scale]
  rw [Nat.add_assoc,← cost]
  refine aggregate is ss a q r xs.length (D^xs.length) (total xs b)
    (fun i => muls xs (g i)) target (Nat.pow_pos hd) hq ?_ ?_ ?_
    (fun s hs => project q0 (late s hs))
  · intro i hi
    rw [← const xs]
    exact mul_mono (floor i hi)
  · intro i hi
    rw [← Nat.mul_pow]
    exact mapped _ _ _ (single i hi)
  · have z := mul_mono chain
    rw [const,Nat.mul_pow,← Nat.pow_mul (D*q),Nat.mul_comm is.length,
      Nat.pow_mul (D*q),Nat.mul_pow D q,times,transpose xs is (fun x i => g i x)] at z
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hd (n:=xs.length))
    exact Nat.le_trans z (Nat.le_trans (Nat.mul_le_mul_right _ (compressed q0 _ early))
      (Nat.le_of_eq (by ac_rfl)))

end MPI.Code
