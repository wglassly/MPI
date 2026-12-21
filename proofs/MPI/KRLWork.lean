import MPI.KRLMachine

/-! Work bounds for arbitrary branching networks, with all input and
state coordinates available. Modulus zero recovers ordinary magnitude. -/
set_option autoImplicit false
namespace MPI.KRLCompiler.Machine

def add : Algebra Nat := ⟨0,Nat.add,fun v => decide (v ≠ 0)⟩
abbrev cost (r : Report Nat) := r.work.length + r.writes.length
def Small (m b : Nat) (s : Mem Nat) := ∀ i, (s i).val % m ≤ b

theorem residue (u v m : Nat) : (u+v) % m ≤ u % m + v % m := by
  rw [Nat.add_mod]
  apply Nat.mod_le

theorem read_small {x s t : Mem Nat} {m b : Nat}
    (hx : Small m b x) (hs : Small m b s) (ht : Small m b t) (a : Pin) :
    (read x s t a).val % m ≤ b := by
  cases a with
  | input => apply hx
  | tmp => apply ht
  | cell => apply hs

theorem magnify (q : Net) (x s t : Mem Nat) (d m b : Nat)
    (hx : Small m b x) (hs : Small m b s) (ht : Small m b t) :
    let r := eval add x s q d t
    r.answer.val % m ≤ b * 2^r.work.length := by
  induction q generalizing d b t with
  | «seal» k ws => simpa [eval] using ht k
  | gate a z q ih =>
    let u := read x s t a
    let v := read x s t z
    let t' := put t d (combine add d u v)
    have hh : Small m (b*2) t' := by
      intro i
      by_cases e : i = d
      · subst i
        have hu : u.val % m ≤ b := read_small hx hs ht a
        have hv : v.val % m ≤ b := read_small hx hs ht z
        simp only [t',put,if_true]
        change (u.val + v.val) % m ≤ b * 2
        have := residue u.val v.val m
        omega
      · simp only [t',put,if_neg e]; have := ht i; omega
    have hz := ih t' (d+1) (b*2) (fun i => by have := hx i; omega)
      (fun i => by have := hs i; omega) hh
    simp only [eval,record,List.length_cons,Nat.pow_succ',← Nat.mul_assoc]
    exact hz
  | fork a y n iy ino =>
    simp only [eval,record,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    split
    · have he := iy t d b hx hs ht; dsimp only at he; omega
    · have he := ino t d b hx hs ht; dsimp only at he; omega

theorem power_bound (q : Net) (x s : Mem Nat) (m n : Nat)
    (hx : Small m 1 x) (hs : Small m 1 s)
    (h : 2^n ≤ (realize add q x s).answer.val % m) :
    n ≤ cost (realize add q x s) := by
  have e := magnify q x s (blank add) 1 m 1 hx hs (by simp [Small,blank,fresh,add])
  dsimp only at e
  rw [Nat.one_mul] at e
  have le := Nat.le_trans h e
  have lo := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  exact Nat.le_trans lo (Nat.le_add_right _ _)

theorem frozen (q : Net) (x s : Mem Nat)
    (h : (realize add q x s).writes = []) : (realize add q x s).state = s := by
  suffices ∀ d t, (eval add x s q d t).writes = [] → (eval add x s q d t).state = s from
    this 1 (blank add) h
  clear h
  induction q with
  | «seal» k ws => cases ws <;> simp [eval,values,flush]
  | gate a b q ih => intro d t; exact ih _ _
  | fork a y n iy ino =>
    intro d t
    simp only [eval,record]
    split
    · exact iy d t
    · exact ino d t

theorem preparation (q : Net) (x : Mem Nat) (m : Nat) (hx : Small m 0 x) :
    Small m 0 (reset (realize add q x (blank add)).state) := by
  have hz : Small m 0 (blank add) := by simp [Small,blank,fresh,add]
  suffices ∀ d t, Small m 0 t → Small m 0 (eval add x (blank add) q d t).state from
    this 1 _ hz
  induction q with
  | «seal» k ws =>
    intro d t ht
    change Small m 0 (flush (blank add) t ws)
    induction ws with
    | nil => exact hz
    | cons w ws ih =>
      cases w
      intro i
      simp only [flush,put]
      split
      · apply ht
      · apply ih
  | gate a b q ih =>
    intro d t ht
    apply ih (d+1) (put t d (combine add d (read x (blank add) t a) (read x (blank add) t b)))
    intro i
    unfold put
    split
    · apply Nat.le_trans (residue _ _ m)
      exact Nat.add_le_add (read_small hx hz ht a) (read_small hx hz ht b)
    · apply ht
  | fork a y n iy ino =>
    intro d t ht
    simp only [eval,record]
    split
    · exact iy d t ht
    · exact ino d t ht

/-- Charge only incoming wires that the continuation actually consumes.
A fresh wire can contribute at most one copy of its residue. -/
def credit (m : Nat) (t : Mem Nat) (ids : List Nat) :=
  (ids.map fun i => (t i).val % m).sum

theorem credit_add (m : Nat) (t : Mem Nat) (xs ys : List Nat) :
    credit m t (xs ++ ys) = credit m t xs + credit m t ys := by
  induction xs with
  | nil => simp [credit]
  | cons i xs ih => simp [credit,Nat.add_assoc] at ih ⊢; exact ih

theorem tail_unique {xs ys : List Nat} (h : (xs ++ ys).Nodup) : ys.Nodup := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact ih (List.nodup_cons.mp h).2

theorem once (m : Nat) (t : Mem Nat) (d : Nat) (w : Word Nat) (ids : List Nat)
    (hd : ids.Nodup) :
    credit m (put t d w) ids ≤ credit m t ids + w.val % m := by
  induction ids with
  | nil => simp [credit]
  | cons i ids ih =>
    obtain ⟨hn,h⟩ := List.nodup_cons.mp hd
    simp only [credit,List.map_cons,List.sum_cons] at *
    by_cases e : i = d
    · subst i
      have eq : ids.map (fun j => (put t d w j).val % m) =
          ids.map (fun j => (t j).val % m) := by
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ d := by rintro rfl; contradiction
        simp [put,ne]
      rw [eq]
      simp only [put,if_true]
      omega
    · have := ih h
      simp only [put,if_neg e] at *
      omega

def Marked (t : Mem Nat) : Prop := ∀ i, (t i).tag = i ∨ (t i) = ⟨0,0⟩
def Raw (m : Nat) (s : Mem Nat) := Small m 1 s ∧ ∀ i, (s i).tag = 0

theorem input_credit {x s t : Mem Nat} {m : Nat} (hx : Raw m x) (hs : Raw m s)
    (ht : Marked t) (h0 : t 0 = ⟨0,0⟩) (a : Pin) :
    (read x s t a).val % m ≤ credit m t (use (read x s t a)) + 1 := by
  cases a with
  | input i => exact Nat.le_trans (hx.1 i) (Nat.le_add_left ..)
  | cell i => exact Nat.le_trans (hs.1 i) (Nat.le_add_left ..)
  | tmp i =>
    by_cases e : i = 0
    · simp [read,e,h0]
    rcases ht i with eq|eq
    · simp [read,credit,use,eq,e]
    · simp [read,eq]

theorem linear_bound (q : Net) (m d : Nat) (x s t : Mem Nat) (hx : Raw m x)
    (hs : Raw m s) (ht : Marked t) (h0 : t 0 = ⟨0,0⟩) (hd : 0 < d) :
    let r := eval add x s q d t
    (uses r).Nodup → r.answer.val % m ≤ credit m t (uses r) + 2 * r.work.length := by
  induction q generalizing d t with
  | «seal» k ws =>
    intro r _
    simp only [r,eval,uses,List.flatMap_nil,List.nil_append,credit_add]
    by_cases e : k = 0
    · simp [e,h0]
    rcases ht k with eq|eq
    · simp [credit,use,eq,e]
    · simp [eq]
  | gate a b q ih =>
    let u := read x s t a
    let v := read x s t b
    let w := combine add d u v
    let t' := put t d w
    let r := eval add x s q (d+1) t'
    change (uses (record (.gate u v) r)).Nodup →
      r.answer.val % m ≤ credit m t (uses (record (.gate u v) r)) + 2 * (r.work.length+1)
    rw [uses_gate,credit_add,credit_add]
    intro hn
    have nod : (uses r).Nodup := (tail_unique hn)
    have good : Marked t' := by
      intro i
      by_cases e : i = d
      · subst i; left; simp [t',put,w,combine]
      · simpa only [t',put,if_neg e] using ht i
    have empty : t' 0 = ⟨0,0⟩ := by simp [t',put,Nat.ne_of_lt hd,h0]
    have h1 : r.answer.val % m ≤ credit m t' (uses r) + 2 * r.work.length :=
      ih (d+1) t' good empty (by omega) nod
    have h2 : credit m t' (uses r) ≤ credit m t (uses r) + w.val % m :=
      once m t d w _ nod
    have hu : u.val % m ≤ credit m t (use u) + 1 := input_credit hx hs ht h0 a
    have hv : v.val % m ≤ credit m t (use v) + 1 := input_credit hx hs ht h0 b
    have hw : w.val % m ≤ u.val % m + v.val % m := residue _ _ _
    omega
  | fork a y n iy ino =>
    simp only [eval,uses_test,credit_add]
    simp only [record,List.length_cons]
    split <;> intro h
    · have := iy d t ht h0 hd (tail_unique h); omega
    · have := ino d t ht h0 hd (tail_unique h); omega

theorem no_share (q : Net) (m : Nat) (x s : Mem Nat) (hx : Raw m x) (hs : Raw m s)
    (h : (uses (realize add q x s)).Nodup) :
    (realize add q x s).answer.val % m ≤ 2 * cost (realize add q x s) := by
  have e := linear_bound q m 1 x s (blank add) hx hs (fun _ => .inr rfl) rfl (by decide) h
  have z (ids : List Nat) : credit m (blank add) ids = 0 := by
    induction ids with
    | nil => rfl
    | cons i is ih => simp [credit,blank,add,fresh] at ih ⊢; exact ih
  rw [z,Nat.zero_add] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end MPI.KRLCompiler.Machine
