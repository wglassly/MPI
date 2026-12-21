import MPI.DFAHalving
import MPI.DFALower

/-! Both bounds in one game. The algorithm is uniform in the unknown
target size, the lower-bound stream even has logarithmic word lengths. -/
set_option autoImplicit false
namespace MPI.DFA
open MPI.Finite Decoder
variable {d s k : Nat}

def compileVote (k : Nat) (pool : List (Rule d)) : (ws : List (Word d)) → Play d ws
  | [] => .done
  | w::ws => .predict (vote pool w) fun b =>
    let p := keep pool w b
    if p.isEmpty then compileVote (k+1) (fresh d (k+1)) ws else compileVote k p ws

def policy (ws : List (Word d)) := compileVote 0 (fresh d 0) ws

theorem implements (f : Rule d) (ws : List (Word d)) (k : Nat) (pool : List (Rule d)) :
    cost 1 1 f (compileVote k pool ws) = run f k pool ws := by
  induction ws generalizing k pool with
  | nil => rfl
  | cons w ws ih =>
    rw [compileVote,cost,run,Nat.one_mul]
    dsimp only
    split <;> rw [ih]

theorem upper (h : 0 < s) (M : Machine d s) (ws : List (Word d)) :
    cost 1 1 (language h M) (policy ws) ≤ min ws.length (4*s * (2+d*(s.log2+1))) := by
  rw [policy,implements]; exact logarithmic h M ws

private theorem enlarge (hs : 0 < s) (hk : states k ≤ s) (M : Machine d (states k)) :
    ∃ N : Machine d s, language hs N = language (pos k) M := by
  have h := pad (pos k) hk M
  obtain ⟨step,_,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨out,_,eq⟩ := List.mem_map.mp hm
  exact ⟨⟨step,out⟩,eq⟩

def depth (s : Nat) := ((s+1)/3).log2

theorem fitting (hs : 5 ≤ s) :
    0 < depth s ∧ states (depth s) ≤ s ∧ s ≤ 6 * 2^depth s ∧ s.log2 ≤ 4 * depth s := by
  have a := Nat.log2_self_le (n:=(s+1)/3) (by omega)
  have b := Nat.lt_log2_self (n:=(s+1)/3)
  rw [Nat.pow_succ] at b
  change 2 ^ depth s ≤ (s+1)/3 at a
  change (s+1)/3 < 2 ^ depth s * 2 at b
  have p : 0 < depth s := by
    by_cases z : depth s = 0
    · rw [z,Nat.pow_zero] at b; omega
    · omega
  have h : s.log2 < depth s + 3 := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp
    have le := Nat.log2_self_le (n:=s) (by omega)
    rw [Nat.pow_add,show 2^3 = 8 by decide]
    omega
  unfold states; omega

theorem enough (hs : 5 ≤ s) (d m : Nat) :
    min m (d*s*s.log2) ≤ 24 * min m (bits d (depth s)) := by
  obtain ⟨_,_,u,v⟩ := fitting hs
  have h : d*s*s.log2 ≤ 24 * bits d (depth s) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left d u) v)
    unfold bits
    rw [show 24 = 6*4 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  omega

/-- At each state budget at least five, a public stream independent of the
learner forces the same order as the upper bound for every finite lottery.
The maximizing machine is fixed before the learner's coins are drawn. -/
theorem lower (hd : 2 ≤ d) (hs : 5 ≤ s) (m : Nat) :
    ∃ ws : List (Word d), ws.length = m ∧ (∀ w ∈ ws, w.length ≤ 2 * depth s) ∧
    ∀ lottery : List (Play d ws), ∃ M : Machine d s,
      lottery.length * min m (d*s*s.log2) ≤
      48 * total lottery (fun p => cost 1 1 (language (by omega) M) p) := by
  obtain ⟨p,fit,_,_⟩ := fitting hs
  refine ⟨stream hd (depth s) m,stream_length ..,stream_short hd p m,?_⟩
  intro lottery
  obtain ⟨M,h⟩ := decoder_bound hd p m 1 1 lottery
  obtain ⟨N,eq⟩ := enlarge (by omega) fit M
  refine ⟨N,?_⟩
  rw [eq]
  rw [show min (2*1) 1 = 1 by decide,Nat.mul_one] at h
  have a := Nat.mul_le_mul_left lottery.length (enough hs d m)
  rw [Nat.mul_left_comm lottery.length 24] at a
  omega

end MPI.DFA
