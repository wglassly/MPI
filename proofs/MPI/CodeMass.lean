import MPI.FinitePrice

/-! A finite, log-free coding bound. Lengths can vary between leaves.
All probabilities are cleared by a common denominator. -/
set_option autoImplicit false
namespace MPI.Code
open MPI.Finite
variable {α β : Type}

def muls (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x y => f x * y) 1
@[simp] theorem mn (f : α → Nat) : muls [] f = 1 := rfl
@[simp] theorem mc (x : α) (xs : List α) (f : α → Nat) :
    muls (x::xs) f = f x * muls xs f := rfl

theorem mul_mono {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    muls xs f ≤ muls xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem const (xs : List α) (k : Nat) : muls xs (fun _ => k) = k ^ xs.length := by
  induction xs <;> simp_all [Nat.pow_succ, Nat.mul_comm]

theorem times (xs : List α) (f g : α → Nat) :
    muls xs (fun x => f x * g x) = muls xs f * muls xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mc,ih]; ac_rfl

theorem pows (xs : List α) (f : α → Nat) (k : Nat) :
    muls xs (fun x => f x ^ k) = (muls xs f) ^ k := by
  induction xs <;> simp_all [Nat.mul_pow]

theorem expo (xs : List α) (q : Nat) (f : α → Nat) :
    muls xs (fun x => q ^ f x) = q ^ total xs f := by
  induction xs <;> simp_all [Nat.pow_add]

theorem transpose (xs : List α) (ys : List β) (f : α → β → Nat) :
    muls xs (fun x => muls ys (f x)) = muls ys (fun y => muls xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [const]
  | cons x xs ih => simp only [mc,ih,times]

theorem perm {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f ∧ muls xs f = muls ys f := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [ih.1,ih.2]
  | swap => simp only [cons,mc]; constructor <;> ac_rfl
  | trans _ _ ih j => exact ⟨ih.1.trans j.1,ih.2.trans j.2⟩

private theorem balance (x y c : Nat) (h : x ≤ c) (g : c ≤ y) :
    x * y ≤ c * (x + (y-c)) := by
  calc
    _ = x * c + x * (y-c) := by rw [← Nat.mul_add, Nat.add_sub_of_le g]
    _ ≤ _ := by rw [Nat.mul_add c, Nat.mul_comm c x]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem small (xs : List Nat) (c : Nat) (h : total xs id < xs.length * c) :
    ∃ x ∈ xs, x < c := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x < c
    · exact ⟨x,by simp,hx⟩
    · simp only [List.length_cons,Nat.succ_mul,cons,id] at h
      obtain ⟨y,hy,z⟩ := ih (by omega)
      exact ⟨y,by simp [hy],z⟩

theorem amgm (xs : List Nat) (c : Nat) (h : total xs id ≤ xs.length * c) :
    muls xs id ≤ c ^ xs.length := by
  generalize len : xs.length = n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    rw [← len]
    by_cases hi : ∃ x ∈ xs, c < x
    · obtain ⟨y,hy,gy⟩ := hi
      have a := List.perm_cons_erase hy
      rw [(perm a id).1,a.length_eq,cons,List.length_cons,Nat.succ_mul] at h
      obtain ⟨x,hx,gx⟩ := small (xs.erase y) c (by simp only [id] at h; omega)
      have b := List.perm_cons_erase hx
      let z := (xs.erase y).erase x
      have p : xs.Perm (y::x::z) := a.trans (.cons _ b)
      have u := p.length_eq
      rw [(perm b id).1,b.length_eq,cons,List.length_cons,Nat.succ_mul] at h
      simp only [id] at h
      let l := (x+(y-c))::z
      have lower := ih l.length (by rw [← len,u]; simp [l]) l (by
        simp only [l, z, cons, id, List.length_cons, Nat.succ_mul]; omega) rfl
      rw [(perm p id).2,u,mc,mc,List.length_cons,Nat.pow_succ,Nat.mul_comm _ c]
      change y * (x * muls z id) ≤ c * c ^ l.length
      rw [← Nat.mul_assoc, Nat.mul_comm y x]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (balance x y c (by omega) (by omega)))
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c lower)
    · rw [← const xs]
      apply mul_mono
      intro x hx
      exact Nat.le_of_not_lt fun h' => hi ⟨x,hx,h'⟩


theorem mapped (xs : List α) (f : α → Nat) (c : Nat)
    (h : total xs f ≤ xs.length * c) : muls xs f ≤ c ^ xs.length := by
  have a : total (xs.map f) id = total xs f ∧ muls (xs.map f) id = muls xs f := by
    clear h
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ _ ih => simp [ih.1,ih.2]
  have b := amgm (xs.map f) c (by simpa [a.1] using h)
  simpa [a.2] using b

/-- A forest of q-ary transcripts. The slots argument counts available roots.
Each terminal fibre satisfies a local mass limit. Independent subcodes can
also be pooled with the sum of their capacities (e.g. at fixed preparation). -/
inductive Forest (q H : Nat) (w b : α → Nat) : List α → Nat → Nat → Nat → Prop where
  | leaf {xs c d} (h : total xs w ≤ c) (e : ∀ x ∈ xs, b x = d) :
      Forest q H w b xs c d 1
  | query {xs c d} (h : d < H) (sub : Forest q H w b xs c (d+1) q) :
      Forest q H w b xs c d 1
  | join {xs ys zs c d i j} (e : zs.Perm (xs++ys))
      (l : Forest q H w b xs c d i) (r : Forest q H w b ys c d j) :
      Forest q H w b zs c d (i+j)
  | pool {xs ys zs c k d i} (e : zs.Perm (xs++ys))
      (l : Forest q H w b xs c d i) (r : Forest q H w b ys k d i) :
      Forest q H w b zs (c+k) d i
  | pad {xs c d i j} (h : i ≤ j) (sub : Forest q H w b xs c d i) :
      Forest q H w b xs c d j

theorem add (xs ys : List α) (f : α → Nat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs <;> simp_all [Nat.add_assoc]

variable {xs : List α} {q H c d slots : Nat} {w b : α → Nat}

theorem kraft (t : Forest q H w b xs c d slots) :
    total xs (fun x => w x * q ^ (H-b x)) ≤ slots * c * q ^ (H-d) := by
  induction t with
  | @leaf xs c d h e =>
    rw [Nat.one_mul]
    calc
      _ ≤ total xs (fun x => q^(H-d) * w x) := mono fun x hx => by rw [e _ hx,Nat.mul_comm]; exact Nat.le_refl _
      _ ≤ _ := by rw [scale,Nat.mul_comm c]; exact Nat.mul_le_mul_left _ h
  | @query xs c d h _ ih =>
    rw [Nat.one_mul,show H-d = H-(d+1)+1 by omega, Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_of_eq (by ac_rfl))
  | join e _ _ l r =>
    rw [(perm e _).1,add,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add l r
  | pool e _ _ l r =>
    rw [(perm e _).1,add,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add l r
  | pad h _ ih => exact Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

/-- Variable-length product bound, without assuming an entropy inequality. -/
theorem compressed (hq : q > 0) (K : Nat)
    (t : Forest q H w b xs (xs.length * K) 0 1) :
    muls xs w ≤ K ^ xs.length * q ^ total xs b := by
  have km := kraft t
  rw [Nat.one_mul,Nat.sub_zero,Nat.mul_assoc] at km
  have a := mapped _ _ _ km
  rw [times, Nat.mul_pow] at a
  have y : (q^H)^xs.length ≤ muls xs (fun x => q^(H-b x)) * q ^ total xs b := by
    rw [← const xs,← expo,← times]
    apply mul_mono
    intro x _
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right hq (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pow_pos hq) (n:=xs.length) (a:=q^H))
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ y
    _ = _ := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ a
    _ = _ := by ac_rfl

end MPI.Code
