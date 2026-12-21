import MPI.DFAGame

/-! The target is fixed before the learner's coins. Clearing a finite
distribution's denominators gives a list with repeated plays. -/
set_option autoImplicit false
namespace MPI.DFA.Decoder
open MPI.Finite
variable {α : Type} {d k : Nat} {ws : List (Word d)}

theorem constant (xs : List α) (n : Nat) : total xs (fun _ => n) = xs.length*n := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem append (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem mapped (xs : List Tape) (f : Tape → Nat) (i : Nat) :
    total (xs.map (flip i)) f = total xs (fun t => f (flip i t)) := by
  induction xs <;> simp_all

def cube : List Nat → List Tape
  | [] => [fun _ => false]
  | i::ids => cube ids ++ (cube ids).map (flip i)

theorem many (ids : List Nat) : (cube ids).length = 2^ids.length := by
  induction ids <;> simp_all [cube,Nat.pow_succ,Nat.mul_two]

theorem invariant (ids : List Nat) {z : Nat} (hz : z ∈ ids) (f : Tape → Nat) :
    total (cube ids) (fun t => f (flip z t)) = total (cube ids) f := by
  induction ids generalizing f with
  | nil => simp at hz
  | cons i ids ih =>
    rw [cube,append,append,mapped,mapped]
    rcases List.mem_cons.mp hz with rfl|h
    · have inv (t : Tape) : flip z (flip z t) = t := by
        funext a; by_cases e : a = z <;> simp [flip,e]
      simp only [inv,Nat.add_comm]
    · have eq : (fun t => f (flip z (flip i t))) = fun t => f (flip i (flip z t)) :=
        funext fun t => congrArg f (commute i z t)
      rw [eq,ih h f,ih h (fun t => f (flip i t))]

/-- Averaging over hidden bits bounds the cost of any fixed interaction tree. -/
theorem distribution (k P F : Nat) (ids : List Nat) (nodup : ids.Nodup)
    (hit : ∀ z ∈ ids, seen k z ws) (p : Play d ws) :
    (cube ids).length * (ids.length * min (2*P) F) ≤
      2 * total (cube ids) (fun t => cost P F (target d k t) p) := by
  have localBound (z : Nat) (hz : z ∈ ids) :
      (cube ids).length * min (2*P) F ≤
        2 * total (cube ids) (fun t => share k z P F t p) := by
    have h := mono (xs:=cube ids) (fun t _ => pair k z P F t p (hit z hz))
    rw [constant,splitSum,invariant ids hz (fun t => share k z P F t p)] at h
    omega
  have all := mono localBound
  rw [constant,scale,swap ids (cube ids) (fun z t => share k z P F t p)] at all
  rw [Nat.mul_left_comm]
  exact Nat.le_trans all (Nat.mul_le_mul_left 2 (mono fun t _ => ledger k P F ids nodup t p))

private theorem high (xs : List α) (pos : 0 < xs.length) (g : α → Nat) (b : Nat)
    (h : xs.length * b ≤ total xs g) : ∃ x, b ≤ g x := by
  by_cases z : ∃ x, b ≤ g x
  · exact z
  · have bad (x : α) : g x < b := Nat.lt_of_not_le fun e => z ⟨x,e⟩
    have lower := mono (xs:=xs) (fun x _ => (show g x + 1 ≤ b from bad x))
    rw [splitSum,constant,constant] at lower
    omega

/-- One common table for the entire lottery. The stream is independent of
both the hidden table and the learner's random tape. -/
theorem minimax (k P F : Nat) (ids : List Nat) (nodup : ids.Nodup)
    (hit : ∀ z ∈ ids, seen k z ws) (lottery : List (Play d ws)) :
    ∃ t, lottery.length * (ids.length * min (2*P) F) ≤
      2 * total lottery (fun p => cost P F (target d k t) p) := by
  have h := mono (xs:=lottery) (fun p _ => distribution k P F ids nodup hit p)
  rw [constant,scale,swap lottery (cube ids)
    (fun p t => cost P F (target d k t) p),Nat.mul_left_comm lottery.length,← scale] at h
  exact high (cube ids) (by rw [many]; exact Nat.pow_pos (by decide)) _ _ h

/-- All witnesses first, then empty-word padding to the requested length. -/
def stream (hd : 2 ≤ d) (k m : Nat) : List (Word d) :=
  (List.range (min m (bits d k))).map (witness hd k) ++ List.replicate (m-bits d k) []

theorem stream_length (hd : 2 ≤ d) (k m : Nat) : (stream hd k m).length = m := by
  simp only [stream,List.length_append,List.length_map,List.length_range,List.length_replicate]
  omega

theorem stream_short (hd : 2 ≤ d) (hk : 0 < k) (m : Nat) :
    ∀ w ∈ stream hd k m, w.length ≤ 2*k := by
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact witness_length hd hk z
  · have := List.eq_of_mem_replicate h
    simp [this]

/-- Finite decoder bound for arbitrary prices, including arbitrary adaptive
membership probes before or between predictions. -/
theorem decoder_bound (hd : 2 ≤ d) (hk : 0 < k) (m P F : Nat)
    (lottery : List (Play d (stream hd k m))) :
    ∃ M : Machine d (states k),
      lottery.length * (min m (bits d k) * min (2*P) F) ≤
        2 * total lottery (fun p => cost P F (language (pos k) M) p) := by
  let ids := List.range (min m (bits d k))
  have hit (z : Nat) (hz : z ∈ ids) : seen k z (stream hd k m) := by
    have h : z < min m (bits d k) := List.mem_range.mp hz
    exact ⟨witness hd k z,List.mem_append_left _ (List.mem_map_of_mem hz),
      witness_reads hd hk (by omega)⟩
  obtain ⟨t,h⟩ := minimax k P F ids List.nodup_range hit lottery
  rw [show ids.length = min m (bits d k) by simp [ids]] at h
  exact ⟨machine d k t,h⟩

end MPI.DFA.Decoder
