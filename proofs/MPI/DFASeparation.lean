import MPI.Feedback
import MPI.DFAVote

/-! Finite DFA separation on one common stream. No bound on computation
or storage. State 0 is initial. Only states below s can be reached. -/
namespace MPI.Optional
open MPI.Feedback MPI.Finite
set_option autoImplicit false
variable {A B : Type} {s d k u v : Nat}

def cross (xs : List A) (ys : List B) := xs.flatMap fun x => ys.map (Prod.mk x)

@[simp] theorem mem_cross {xs : List A} {ys : List B} {a : A} {b : B} :
    (a,b) ∈ cross xs ys ↔ a ∈ xs ∧ b ∈ ys := by simp [cross]

@[simp] theorem len_cross (xs : List A) (ys : List B) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih => simp [cross] at *; rw [ih,Nat.succ_mul,Nat.add_comm]

theorem map_nd {xs : List A} (h : xs.Nodup) (f : A → B)
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun ne e => ne (inj _ _ e))

theorem cross_nd {xs : List A} {ys : List B} (h : xs.Nodup) (g : ys.Nodup) :
    (cross xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun _ _ => map_nd g _ (by simp)
  · apply h.imp
    intro a b ne x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj e).1

theorem fin_nd (d : Nat) : (List.finRange d).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt e
  have := congrArg Fin.val e
  simp at this
  omega

abbrev Word := MPI.DFA.Word

def stream (d : Nat) : Nat → List (Word d)
  | 0 => [[]]
  | n+1 => [] :: (cross (List.finRange d) (stream d n)).map (fun p => p.1 :: p.2)

theorem stream_nd (d n : Nat) : (stream d n).Nodup := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    rw [stream,List.nodup_cons]
    exact ⟨by simp, map_nd (cross_nd (fin_nd d) ih) _ (by simp [Prod.ext_iff])⟩

theorem member (w : Word d) (n : Nat) : w ∈ stream d n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [stream]
  | succ n ih =>
    cases w with
    | nil => simp [stream]
    | cons a w =>
      have ha : a ∈ List.finRange d := List.mem_ofFn.mpr ⟨a,rfl⟩
      simp [stream, ha, ih]

theorem volume (d n : Nat) : d^n ≤ (stream d n).length := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    simp only [stream,List.length_cons,List.length_map,len_cross,List.length_finRange]
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le.step (Nat.mul_le_mul_left _ ih)

def Class (s : Nat) (f : Word d → Bool) :=
  0 < s ∧ ∃ (step : Nat → Fin d → Nat) (emit : Nat → Bool),
    (∀ i, i < s → ∀ a, step i a < s) ∧ ∀ w, f w = emit (w.foldl step 0)

def follow (w : Word d) (i : Nat) (a : Fin d) :=
  if w[i]? = some a then i+1 else w.length+1

theorem follow_ok (w y : Word d) (i : Nat) :
    y.foldl (follow w) i = w.length ↔ i ≤ w.length ∧ y = w.drop i := by
  induction y generalizing i with
  | nil =>
    simp only [List.foldl_nil,eq_comm (a := ([] : Word d)), List.drop_eq_nil_iff]
    omega
  | cons a y ih =>
    rw [List.foldl_cons,ih,follow]
    have hh := List.head?_drop (l := w) (i := i)
    have ht := List.tail_drop (l := w) (i := i)
    have len := List.length_drop (l := w) (i := i)
    cases e : w.drop i with
    | nil => rw [e] at hh; simp [← hh, Nat.not_succ_le_self]
    | cons b z =>
      rw [e] at hh ht len
      simp only [List.head?_cons,List.tail_cons] at hh ht
      simp only [List.length_cons] at len
      by_cases h : b = a
      · subst b; simp [← hh,← ht, show i+1 ≤ w.length by omega,show i ≤ w.length by omega]
      · simp [← hh,h,Ne.symm h,Nat.not_succ_le_self]

theorem singleton (w : Word d) (h : w.length+2 ≤ s) :
    Class s (fun y => decide (y = w)) := by
  refine ⟨by omega,follow w,fun j => decide (j = w.length),?_,?_⟩
  · intro i _ a
    unfold follow
    split
    · next e =>
        have : i < w.length := by
          apply Nat.lt_of_not_le
          intro he
          rw [List.getElem?_eq_none he] at e
          contradiction
        omega
    · omega
  · intro y
    simp [follow_ok]

theorem star_floor (hs : 2 ≤ s) (hv : v ≤ u) {t : Tree (Word d)}
    (ok : Exact (Class s) (stream d (s-2)) t) :
    (stream d (s-2)).length * v ≤ cost u v (fun _ => false) t := by
  apply star (stream_nd _ _) ok _ _ hv
  · exact ⟨by omega,fun _ _ => 0,fun _ => false,by intros; exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hs,by simp⟩
  · intro x hx
    have := (member x _).mp hx
    exact singleton x (by omega)

/-- Reuse the machine enumeration of the compulsory-check contract. -/
def menu (s d : Nat) : List (Word d → Bool) :=
  if h : 0 < s then MPI.DFA.candidates d s h else []

theorem contains {f : Word d → Bool} (h : Class s f) : f ∈ menu s d := by
  obtain ⟨hs,step,emit,bound,eq⟩ := h
  let M : MPI.DFA.Machine d s :=
    ⟨fun a i => ⟨step i.val a,bound i.val i.isLt a⟩,fun i => emit i.val⟩
  have run (w : Word d) (i : Fin s) : M.run i w = emit (w.foldl step i.val) := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih => exact ih (M.step a i)
  have same : f = MPI.DFA.language hs M :=
    funext fun w => (eq w).trans (run w ⟨0,hs⟩).symm
  rw [same,menu,dif_pos hs]
  exact MPI.DFA.member hs M

theorem upper {f : Word d → Bool} (h : Class s f) (xs : List (Word d))
    (cap : s ≤ 2^k) :
    (∀ x ∈ xs, out f (vote xs (menu s d)) x = f x) ∧
    cost u v f (vote xs (menu s d)) ≤ xs.length * v + (k*(s*d)+s)*u := by
  obtain ⟨_,ok,pow,bill⟩ := vote_ok (u := u) (v := v) (contains h) xs
  rw [menu,dif_pos h.1,MPI.DFA.count,Nat.mul_comm d s] at pow
  have p := Nat.mul_le_mul_right (2^s) (Nat.pow_le_pow_left cap (s*d))
  rw [← Nat.pow_mul,← Nat.pow_add] at p
  rw [menu,dif_pos h.1] at ok
  rw [bill,menu,dif_pos h.1]
  exact ⟨ok,Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_iff_right
    (by decide : 1 < 2)).mp (Nat.le_trans pow p))) _⟩

end MPI.Optional
