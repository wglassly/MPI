import MPI.DFASeparation

/-! A unary selector and a binary shift register. Every query, including an
off-stream probe, observes at most one bit. All coordinates fit in the
same short-word stream used for the singleton lower bound. -/
namespace MPI.Optional
open MPI.Feedback MPI.Finite
set_option autoImplicit false
variable {s d k u v : Nat}

abbrev Index (d : Nat) := Nat × Fin (d+1) × Nat
abbrev Bits (d : Nat) := Index d → Bool

def indices (d k : Nat) := cross (List.range (2^k))
  (cross ((List.finRange d).map Fin.succ) (List.range k))

theorem indices_nd (d k : Nat) : (indices d k).Nodup :=
  cross_nd List.nodup_range (cross_nd (map_nd (fin_nd d) Fin.succ
    (fun _ _ e => Fin.succ_inj.mp e)) List.nodup_range)

def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k+1, f => (if f 0 then 1 else 0) + 2 * pack k (fun t => f (t+1))

theorem fits (k : Nat) (f : Nat → Bool) : pack k f < 2^k := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    have := ih (fun t => f (t+1))
    rw [pack,Nat.pow_succ]
    split <;> omega

def delta (k : Nat) (b : Bits d) (j : Nat) (a : Fin (d+1)) :=
  if j < 2^k then
    if a = 0 then min (j+1) (2^k-1)
    else 2^k + pack k (fun t => b (j,a,t))
  else 2^k + (j-2^k)/2

def emit (k j : Nat) : Bool := decide ((j-2^k)%2 = 1)
def machine (k : Nat) (b : Bits d) (w : Word (d+1)) :=
  emit k (w.foldl (delta k b) 0)

theorem valid (hs : 2*2^k ≤ s) (b : Bits d) : Class s (machine k b) := by
  have hn := Nat.two_pow_pos k
  refine ⟨by omega,delta k b,emit k,?_,fun _ => rfl⟩
  intro j hj a
  have := fits k (fun t => b (j,a,t))
  unfold delta
  split <;> first | omega | (split <;> omega)

theorem shift (k : Nat) (b : Bits d) (w : Word (d+1)) (r : Nat) (f : Nat → Bool) :
    emit k (w.foldl (delta k b) (2^k + pack r f)) =
      if w.length < r then f w.length else false := by
  induction w generalizing r f with
  | nil =>
    cases r with
    | zero => simp [emit,pack]
    | succ r =>
      simp only [List.foldl_nil,emit,Nat.add_sub_cancel_left,pack,List.length_nil]
      cases e : f 0 <;> simp [Nat.add_sub_cancel_left,Nat.add_mod]
  | cons a w ih =>
    have step (x : Nat) : delta k b (2^k + x) a = 2^k + x/2 := by
      simp [Nat.add_sub_cancel_left,delta,Nat.not_lt.mpr (Nat.le_add_right (2^k) x)]
    rw [List.foldl_cons,step]
    cases r with
    | zero =>
      have z := ih 0 f
      simpa [pack] using z
    | succ r =>
      have q : pack (r+1) f / 2 = pack r (fun i => f (i+1)) := by
        rw [pack]; split <;> omega
      rw [q,ih]
      simp

def address (k : Nat) (j : Nat) : Word (d+1) → Option (Index d)
  | [] => none
  | a::w => if a = 0 then address k (min (j+1) (2^k-1)) w else some (j,a,w.length)

theorem local_read (b : Bits d) (w : Word (d+1)) (j : Nat) (hj : j < 2^k) :
    emit k (w.foldl (delta k b) j) =
      match address k j w with
      | none => false
      | some i => if i.2.2 < k then b i else false := by
  induction w generalizing j with
  | nil => simp [emit,address,Nat.sub_eq_zero_of_le (Nat.le_of_lt hj)]
  | cons a w ih =>
    rw [List.foldl_cons,address,delta,if_pos hj]
    by_cases ha : a = 0
    · rw [if_pos ha,if_pos ha]
      exact ih _ (by omega)
    · rw [if_neg ha,if_neg ha,shift]

theorem locality (i : Index d) (b : Bits d) (w : Word (d+1))
    (diff : machine k b w ≠ machine k (flip i b) w) : address k 0 w = some i := by
  unfold machine at diff
  rw [local_read b w 0 (Nat.two_pow_pos k),local_read _ w 0 (Nat.two_pow_pos k)] at diff
  cases e : address k 0 w with
  | none => simp [e] at diff
  | some j =>
    by_cases h : j = i
    · rw [h]
    · simp [e,Feedback.flip,h] at diff

theorem select (b : Bits d) (i : Nat) (hi : i < 2^k) :
    (List.replicate i 0).foldl (delta k b) 0 = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ',List.foldl_append,ih (by omega)]
    simp [delta,show i < 2^k by omega,Nat.min_eq_left (show i+1 ≤ 2^k-1 by omega)]

theorem witness (hs : 2*2^k ≤ s) (x : Index d) (hx : x ∈ indices d k) :
    ∃ w ∈ stream (d+1) (s-2), ∀ b, machine k b w = b x := by
  rcases x with ⟨i,a,t⟩
  simp only [indices,mem_cross,List.mem_range,List.mem_map] at hx
  obtain ⟨hi,⟨z,_,rfl⟩,ht⟩ := hx
  let w := List.replicate i (0 : Fin (d+1)) ++ z.succ :: List.replicate t 0
  refine ⟨w,(member w _).mpr ?_,?_⟩
  · have := Nat.lt_two_pow_self (n := k)
    simp [w]; omega
  · intro b
    unfold machine w
    rw [List.foldl_append,select b i hi,List.foldl_cons,delta,if_pos hi,
        if_neg (Fin.succ_ne_zero z),shift]
    simp [ht]

/-- A single target, before the random seed, forces a large bill. The
max has two witnesses, so this does not add the two lower bounds. -/
theorem lower (hs : 2*2^k ≤ s) (hv : v ≤ u)
    (ts : List (Tree (Word (d+1))))
    (ok : ∀ t ∈ ts, Exact (Class s) (stream (d+1) (s-2)) t) :
    ∃ f, Class s f ∧
      ts.length * max (2 * ((stream (d+1) (s-2)).length * v)) ((2^k * (d*k))*u) ≤
        2 * total ts (fun t => cost u v f t) := by
  have hn := Nat.two_pow_pos k
  have h2 : 2 ≤ s := by omega
  rcases Nat.le_total ((2^k * (d*k))*u) (2 * ((stream (d+1) (s-2)).length * v)) with e|e
  · rw [Nat.max_eq_left e, Nat.mul_left_comm]
    refine ⟨fun _ => false, ⟨by omega,fun _ _ => 0,fun _ => false,
      fun _ _ _ => Nat.lt_of_lt_of_le (by decide : 0 < 2) h2,fun _ => rfl⟩,?_⟩
    rw [← constant ts]
    exact Nat.mul_le_mul_left _ (mono fun t ht => star_floor h2 hv (ok t ht))
  · rw [Nat.max_eq_right e]
    have aux (t) (ht : t ∈ ts) :=
      probe_bound (indices_nd d k) (ok t ht) (machine k) (valid hs)
        (address k 0) locality (witness hs) hv
    have len : (indices d k).length = 2^k * (d*k) := by simp [indices]
    obtain ⟨b,_,hb⟩ := hard_target (cube_pos (indices d k)) ts (machine k)
      ((2^k * (d*k))*u) u v (by
        intro t ht
        have := aux t ht
        rw [len,Nat.mul_left_comm] at this
        exact this)
    exact ⟨machine k b,valid hs b,hb⟩

/-- The lower and upper envelopes hold on the very same list. Pick
2^k ≤ s/2 < 2^(k+1). The actual alphabet size is d+1. -/
theorem separation (hs : 2*2^k ≤ s) (cap : s ≤ 2^(k+2)) (hv : v ≤ u) (d : Nat) :
    let xs := stream (d+1) (s-2)
    let m := xs.length
    (d+1)^(s-2) ≤ m ∧
    (∀ ts : List (Tree (Word (d+1))), (∀ t ∈ ts, Exact (Class s) xs t) →
      ∃ f, Class s f ∧ ts.length * max (2*(m*v)) ((2^k*(d*k))*u) ≤
        2 * total ts (fun t => cost u v f t)) ∧
    (∃ t, Exact (Class s) xs t ∧ ∀ f, Class s f →
      cost u v f t ≤ min (m*u) (m*v+((k+2)*(s*(d+1))+s)*u)) := by
  intro xs m
  refine ⟨volume _ _,lower hs hv,?_⟩
  rcases Nat.le_total (m*u) (m*v+((k+2)*(s*(d+1))+s)*u) with e|e
  · refine ⟨buy xs,fun f _ => (buy_ok (u := u) (v := v) xs f).2,?_⟩
    intro f _
    rw [Nat.min_eq_left e]
    exact Nat.le_of_eq (buy_ok xs f).1
  · refine ⟨vote xs (menu s (d+1)),fun f h => (upper (u := u) (v := v) h xs cap).1,?_⟩
    intro f h
    rw [Nat.min_eq_right e]
    exact (upper h xs cap).2

/-- With checks priced as purchases even the relaxed game has exact
minimax value m*u. The attaining policy uses purchases alone. -/
theorem paid_endpoint (hs : 2 ≤ s) (d u : Nat) :
    let xs := stream d (s-2)
    (∀ t, Exact (Class s) xs t → xs.length * u ≤ cost u u (fun _ => false) t) ∧
    Exact (Class s) xs (buy xs) ∧ ∀ f, cost u u f (buy xs) = xs.length * u := by
  intro xs
  exact ⟨fun _ h => star_floor hs (Nat.le_refl _) h,
    fun f _ => (buy_ok (u := u) (v := u) xs f).2, fun f => (buy_ok xs f).1⟩

end MPI.Optional
