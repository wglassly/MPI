import MPI.DFAVote

/-! Halving with unknown target size. The running policy only receives the
current word and its checked label. K enters the proof, never the policy. -/
set_option autoImplicit false
namespace MPI.DFA
variable {s d : Nat}

def fresh (d k : Nat) := candidates d (2^k) (Nat.pow_pos (by decide))
def allowance (d k : Nat) := 1 + 2^k + d * 2^k * k

theorem phase_size (d k : Nat) :
    2 * (fresh d k).length = 2 ^ allowance d k := by
  unfold fresh allowance
  rw [count,← Nat.pow_mul, Nat.pow_add,Nat.pow_add,Nat.pow_one,
      Nat.mul_comm k (d * 2^k)]
  ac_rfl

theorem phase_start (d k : Nat) :
    0 < (fresh d k).length ∧ (fresh d k).length < 2 ^ allowance d k := by
  have e := phase_size d k
  have p := Nat.pow_pos (n:=allowance d k) (show 0 < 2 by decide)
  omega

/-- Number of misses up through all phases strictly below k. -/
def budget (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => budget d k + allowance d k

theorem increasing (d : Nat) {i j : Nat} (h : i ≤ j) : budget d i ≤ budget d j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)

/-- Reset after exhausting a phase, starting on the next word. Updating on a successful check is free in this meter. -/
def run (target : Rule d) (k : Nat) (pool : List (Rule d)) : List (Word d) → Nat
  | [] => 0
  | w::ws =>
    let survivors := keep pool w (target w)
    loss (vote pool w) (target w) +
      if survivors.isEmpty then run target (k+1) (fresh d (k+1)) ws
      else run target k survivors ws

def halving (target : Rule d) (ws : List (Word d)) := run target 0 (fresh d 0) ws

theorem per_word (f : Rule d) (ws : List (Word d)) (k : Nat) (pool : List (Rule d)) :
    run f k pool ws ≤ ws.length := by
  induction ws generalizing k pool with
  | nil => simp [run]
  | cons w ws ih =>
    rw [run,List.length_cons]
    split
    · exact Nat.le_trans (Nat.add_le_add (by unfold loss; split <;> decide : loss _ _ ≤ 1)
        (ih _ _)) (by omega)
    · exact Nat.le_trans (Nat.add_le_add (by unfold loss; split <;> decide : loss _ _ ≤ 1)
        (ih _ _)) (by omega)

theorem shrink (pool : List (Rule d)) (w : Word d) (b : Bool) (left : Nat)
    (nonempty : 0 < pool.length) (small : pool.length < 2^left) :
    let m := loss (vote pool w) b
    m ≤ left ∧ (keep pool w b).length < 2^(left-m) := by
  by_cases e : vote pool w = b
  · simp only [loss,e,if_true,Nat.sub_zero]
    exact ⟨Nat.zero_le _, Nat.lt_of_le_of_lt (List.length_filter_le ..) small⟩
  · have h := half e
    simp only [loss,if_neg e]
    cases left with
    | zero => rw [Nat.pow_zero] at small; omega
    | succ j =>
      rw [Nat.pow_succ] at small
      simp only [Nat.succ_sub_one]
      omega

theorem account (f : Rule d) (ws : List (Word d)) (K k left : Nat)
    (pool : List (Rule d)) (le : k ≤ K)
    (nonempty : 0 < pool.length) (small : pool.length < 2^left)
    (final : k = K → f ∈ pool) (cover : f ∈ fresh d K) :
    run f k pool ws + budget d (k+1) ≤ left + budget d (K+1) := by
  induction ws generalizing k left pool with
  | nil =>
    rw [run]; have := increasing d (i:=k+1) (j:=K+1) (by omega); omega
  | cons w ws ih =>
    let m := loss (vote pool w) (f w)
    let p := keep pool w (f w)
    obtain ⟨room,less⟩ := shrink pool w (f w) left nonempty small
    have safe (e : k = K) : f ∈ p := survives (final e) w
    rw [run]
    change (m + if p.isEmpty then _ else _) + _ ≤ _
    split
    · rename_i empty
      have lt : k < K := by
        have z : k ≠ K := by
          intro e
          have u := safe e
          simp [List.isEmpty_iff.mp empty] at u
        omega
      obtain ⟨h,j⟩ := phase_start d (k+1)
      have next := ih (k+1) (allowance d (k+1)) (fresh d (k+1)) lt h j
        (fun e => e.symm ▸ cover)
      rw [budget] at next
      change m ≤ left at room
      omega
    · rename_i active
      have hp : 0 < p.length := by
        cases h : p with
        | nil => simp [h] at active
        | cons => simp
      have next := ih k (left-m) p le hp less safe
      unfold p at next
      change m ≤ left at room
      omega

/-- The complete finite upper bound, uniform over all request orders. -/
theorem halving_bound (h : 0 < s) (M : Machine d s) (ws : List (Word d))
    (K : Nat) (le : s ≤ 2^K) :
    halving (language h M) ws ≤ min ws.length (budget d (K+1)) := by
  have z : language h M ∈ fresh d K := pad h le M
  obtain ⟨p,q⟩ := phase_start d 0
  have a := account _ ws K 0 (allowance d 0) _ (Nat.zero_le _) p q
    (fun e => e.symm ▸ z) z
  rw [budget,budget] at a
  exact Nat.le_min.mpr ⟨per_word ..,by unfold halving; omega⟩

theorem geometric (d K k : Nat) (h : k ≤ K+1) :
    budget d k + (2+d*K) ≤ 2^k * (2+d*K) := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    have prev := ih (by omega)
    have mul := Nat.mul_le_mul_left (d*2^k) (show k ≤ K by omega)
    have pos := Nat.pow_pos (n:=k) (show 0 < 2 by decide)
    have step : allowance d k ≤ 2^k * (2+d*K) := by
      unfold allowance
      rw [Nat.mul_add,← Nat.mul_assoc (2^k) d, Nat.mul_comm (2^k) d]
      omega
    rw [budget,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    omega

theorem logarithmic (h : 0 < s) (M : Machine d s) (ws : List (Word d)) :
    halving (language h M) ws ≤ min ws.length (4*s * (2+d*(s.log2+1))) := by
  have z := halving_bound h M ws (s.log2+1) (Nat.le_of_lt Nat.lt_log2_self)
  have p := Nat.log2_self_le (n:=s) (by omega)
  have q := geometric d (s.log2+1) (s.log2+1+1) (by omega)
  have a : 2^(s.log2+1+1) ≤ 4*s := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  have b := Nat.mul_le_mul_right (2+d*(s.log2+1)) a
  omega

end MPI.DFA
