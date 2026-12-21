import MPI.CodedConverse

/-! Note 01. From q-ary query trees to the finite converse.
The assignment trie is local to each preparation leaf. No independence of
coordinates conditional on that leaf is assumed. -/
set_option autoImplicit false
namespace MPI.Code
open Classical
noncomputable section
open MPI.Finite
variable {α ι σ : Type}

/-- Group the assignments at each depth by the next coefficient. A branch
of size k under a parent of size n stores D*n/k, clearing denominators.
Fork combines sibling branches with disjoint values. -/
inductive Trie (q D : Nat) (val g : ι → α → Nat) :
    List ι → List α → Nat → Nat → Prop where
  | stop (x : α) : Trie q D val g [] [x] 1 q
  | child {i is xs n} (pos : 0 < xs.length) (le : xs.length ≤ n)
      (ratio : ∀ x ∈ xs, xs.length * g i x = D * n)
      (rest : Trie q D val g is xs xs.length q) :
      Trie q D val g (i::is) xs n 1
  | fork {i is xs ys zs n j k} (p : zs.Perm (xs++ys))
      (apart : ∀ x ∈ xs, ∀ y ∈ ys, val i x ≠ val i y)
      (l : Trie q D val g (i::is) xs n j) (r : Trie q D val g (i::is) ys n k) :
      Trie q D val g (i::is) zs n (j+k)
  | pad {is xs n j} (h : j ≤ q) (t : Trie q D val g is xs n j) :
      Trie q D val g is xs n q

variable {xs : List α} {is : List ι} {n j q D H : Nat} {val g : ι → α → Nat}

theorem path (t : Trie q D val g is xs n j) (x : α) (hx : x ∈ xs) :
    (∀ i ∈ is, D ≤ g i x) ∧ muls is (fun i => g i x) = D^is.length * n := by
  induction t with
  | stop => simp
  | @child i is xs n pos le ratio _ ih =>
    obtain ⟨flo,eq⟩ := ih hx
    constructor
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · apply Nat.le_of_mul_le_mul_left _ pos
        rw [ratio x hx,Nat.mul_comm xs.length]
        exact Nat.mul_le_mul_left _ le
      · exact flo _ hk
    · rw [mc,eq,List.length_cons,Nat.pow_succ,Nat.mul_assoc _ D n,← ratio x hx]
      ac_rfl
  | fork p _ _ _ l r => exact (List.mem_append.mp (p.mem_iff.mp hx)).elim l r
  | pad _ _ ih => exact ih hx

def capacity (q D : Nat) (i : ι) (is : List ι) (len n j : Nat) : Nat :=
  match is with
  | [] => 0
  | h::_ => if i = h then n*(D*j) else len*(D*q)

theorem root_cap (q D : Nat) (i : ι) (is : List ι) (n : Nat) :
    capacity q D i is n n q ≤ n*(D*q) := by
  cases is <;> simp [capacity]

private theorem constant (xs : List α) (v : Nat) : total xs (fun _ => v) = xs.length*v := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem cap (t : Trie q D val g is xs n j) (i : ι) (hi : i ∈ is) :
    total xs (g i) ≤ capacity q D i is xs.length n j := by
  induction t with
  | stop => simp at hi
  | @child k is xs n pos _ ratio _ ih =>
    by_cases e : i = k
    · subst k
      simp only [capacity,if_true,Nat.mul_one]
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [← scale,Nat.mul_comm n D]
      rw [← constant xs (D*n)]
      exact mono fun x hx => Nat.le_of_eq (ratio x hx)
    · simp only [capacity, if_neg e]
      exact Nat.le_trans (ih ((List.mem_cons.mp hi).resolve_left e)) (root_cap ..)
  | @fork k is xs ys zs n j l p _ _ _ ih il =>
    rw [(perm p _).1,add,p.length_eq,List.length_append]
    apply Nat.le_trans (Nat.add_le_add (ih hi) (il hi))
    by_cases e : i = k <;> simp [capacity,e,Nat.mul_add,Nat.add_mul]
  | @pad is xs n j h _ ih =>
    apply Nat.le_trans (ih hi)
    cases is with
    | nil => simp at hi
    | cons k is =>
      simp only [capacity]
      split
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      · exact Nat.le_refl _

def agrees (val : ι → α → Nat) (a : ι → Bool) (xs : List α) :=
  ∀ i, a i → ∀ x ∈ xs, ∀ y ∈ xs, val i x = val i y

def width (a : ι → Bool) (is : List ι) (len n : Nat) :=
  match is with
  | [] => len
  | i::_ => if a i then n else len

private theorem equal (a : ι → Bool) (is : List ι) (n : Nat) :
    width a is n n = n := by cases is <;> simp [width]

theorem restrict (t : Trie q D val g is xs n j) (a : ι → Bool) (f : α → Bool)
    (h : agrees val a (xs.filter f)) :
    Slice D g a is (xs.filter f) (width a is xs.length n) := by
  induction t with
  | stop => exact .stop (List.length_filter_le ..)
  | @child i is xs n pos _ ratio _ ih =>
    have s := ih h
    rw [equal] at s
    cases e : a i
    · simp only [width,e,Bool.false_eq_true,if_false]; exact .skip e s
    · simp only [width,e,if_true]
      exact .take e pos (fun x hx => by rw [Nat.mul_comm,ratio x (List.mem_filter.mp hx).1]; exact Nat.le_refl _) s
  | @fork i is xs ys zs n j k p apart _ _ l r =>
    have pf := p.filter f
    rw [List.filter_append] at pf
    have sub (x : α) (hx : x ∈ xs.filter f) :=
      pf.mem_iff.mpr (List.mem_append.mpr (.inl hx))
    have sub' (x : α) (hx : x ∈ ys.filter f) :=
      pf.mem_iff.mpr (List.mem_append.mpr (.inr hx))
    have s := l (fun b hb x hx y hy => h b hb x (sub x hx) y (sub y hy))
    have t' := r (fun b hb x hx y hy => h b hb x (sub' x hx) y (sub' y hy))
    cases e : a i
    · simp only [width,e,Bool.false_eq_true,if_false] at s t' ⊢
      rw [p.length_eq,List.length_append]
      exact .split pf s t'
    · simp only [width,e,if_true] at s t' ⊢
      by_cases ex : ∃ x, x ∈ xs.filter f
      · obtain ⟨x,hx⟩ := ex
        have z : ys.filter f = [] := List.filter_eq_nil_iff.mpr fun y hy fy =>
          apart x (List.mem_filter.mp hx).1 y hy
            (h i e x (sub x hx) y (sub' y (List.mem_filter.mpr ⟨hy,fy⟩)))
        rw [z,List.append_nil] at pf
        exact .reorder pf s
      · have z : xs.filter f = [] := List.filter_eq_nil_iff.mpr fun x hx fx =>
          ex ⟨x,List.mem_filter.mpr ⟨hx,fx⟩⟩
        rw [z,List.nil_append] at pf
        exact .reorder pf t'
  | pad _ _ ih => exact ih h


/-- A q-ary reply tree. A terminal has one fixed length and a semantic
postcondition on all assignments reaching it. The reply may encode any
function of the assignment. There is no extra signal through termination. -/
inductive Replies (q H : Nat) (b : α → Nat) (post : List α → Prop) :
    List α → Nat → Nat → Prop where
  | done {xs d} (same : ∀ x ∈ xs, b x = d) (h : post xs) : Replies q H b post xs d 1
  | ask {xs d} (h : d < H) (sub : Replies q H b post xs (d+1) q) :
      Replies q H b post xs d 1
  | join {xs ys zs d j k} (p : zs.Perm (xs++ys))
      (l : Replies q H b post xs d j) (r : Replies q H b post ys d k) :
      Replies q H b post zs d (j+k)
  | pad {xs d j k} (h : j ≤ k) (sub : Replies q H b post xs d j) :
      Replies q H b post xs d k

variable {b : α → Nat} {post : List α → Prop} {d : Nat}

theorem certificate (t : Replies q H b post xs d j) (w : α → Nat) (c : Nat)
    (leaf : ∀ ys, post ys → total ys w ≤ c) : Forest q H w b xs c d j := by
  induction t with
  | done same h => exact .leaf (leaf _ h) same
  | ask h _ ih => exact .query h ih
  | join p _ _ l r => exact .join p l r
  | pad h _ ih => exact .pad h ih

theorem pool (t : Replies q H b post xs d j) (w len : α → Nat) (k : Nat)
    (leaf : ∀ ys, post ys → Forest q H w len ys (ys.length*k) 0 1) :
    Forest q H w len xs (xs.length*k) 0 1 := by
  induction t with
  | done _ h => exact leaf _ h
  | ask _ _ ih | pad _ _ ih => exact ih
  | join p _ _ l r =>
    rw [p.length_eq,List.length_append,Nat.add_mul]
    exact .pool p l r

theorem inside (t : Replies q H b post xs d j) (x : α) (hx : x ∈ xs) :
    ∃ ys, post ys ∧ x ∈ ys := by
  induction t with
  | done _ h => exact ⟨_,h,hx⟩
  | ask _ _ ih | pad _ _ ih => exact ih hx
  | join p _ _ l r => exact (List.mem_append.mp (p.mem_iff.mp hx)).elim l r

theorem sum_bound (t : Replies q H b post xs d j) (w : α → Nat) (k : Nat)
    (leaf : ∀ ys, post ys → total ys w ≤ ys.length*k) :
    total xs w ≤ xs.length*k := by
  induction t with
  | done _ h => exact leaf _ h
  | ask _ _ ih | pad _ _ ih => exact ih
  | join p _ _ l r =>
    rw [(perm p _).1,add,p.length_eq,List.length_append,Nat.add_mul]
    exact Nat.add_le_add l r

def Projected (val : ι → α → Nat) (a : ι → Bool) (ys zs : List α) :=
  (∃ f, zs.Perm (ys.filter f)) ∧ agrees val a zs

structure Prepared (N q D H : Nat) (is : List ι) (ss : List σ) (val g : ι → α → Nat)
    (u : α → Nat) (a : σ → ι → Bool) (v : σ → α → Nat) (delta : σ → Nat)
    (ys : List α) : Prop where
  trie : Trie q D val g is ys ys.length q
  ratio : ∀ x ∈ ys, ys.length * u x = N * D
  replies : ∀ s ∈ ss, Replies q H (fun x => v s x + delta s)
    (Projected val (a s) ys) ys 0 1

/-- One preparation tree for all scenarios. Given its leaf, each stream has
a possibly different code for its active coordinates. No term in the
premises bounds the mean cost of either code. -/
theorem query_converse (xs : List α) (is : List ι) (ss : List σ) (a : σ → ι → Bool)
    (r : Nat) (u : α → Nat) (v : σ → α → Nat) (delta : σ → Nat)
    (hq : 1 < q) (hd : 0 < D) (full : xs.length = q^is.length)
    (t : Replies q H b (Prepared xs.length q D H is ss val g u a v delta) xs 0 1) :
    xs.length * total is (fun i => min r (hits ss a i)) ≤
      r * total xs b + total ss (fun s => total xs (v s)) + xs.length * total ss delta := by
  refine finite_converse xs is ss a q r D H b u g v delta hq hd ?_ ?_ ?_ ?_ ?_
  · intro i hi x hx
    obtain ⟨ys,h,hy⟩ := inside t x hx
    exact (path h.trie x hy).1 i hi
  · intro x hx
    obtain ⟨ys,h,hy⟩ := inside t x hx
    rw [(path h.trie x hy).2, Nat.mul_pow, ← full]
    have e := h.ratio x hy
    exact Nat.le_of_eq (by
      calc
        _ = D^is.length * (xs.length * D) := by ac_rfl
        _ = _ := by rw [← e]; ac_rfl)
  · apply certificate t
    intro ys h
    by_cases pos : 0 < ys.length
    · apply Nat.le_of_mul_le_mul_left _ pos
      rw [← scale,← constant ys (xs.length * D)]
      exact mono fun x hx => Nat.le_of_eq (h.ratio x hx)
    · have z : ys = [] := List.length_eq_zero_iff.mp (by omega)
      simp [z]
  · intro i hi
    exact sum_bound t _ _ fun ys h => Nat.le_trans (cap h.trie i hi) (root_cap ..)
  · intro s hs
    apply pool t
    intro ys h
    apply certificate (h.replies s hs)
    rintro zs ⟨⟨f,p⟩,agree⟩
    have z := restrict h.trie (a s) f (fun i hi x hx y hy =>
      agree i hi x (p.mem_iff.mpr hx) y (p.mem_iff.mpr hy))
    rw [equal] at z
    exact slice_bound (.reorder p z)

end
end MPI.Code
