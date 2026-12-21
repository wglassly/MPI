import MPI.PilotWord

/-!
# Giving the learner entire pilot words

A fixed tape of k independent symbol draws supplies N whole words
whenever it contains at least N stops. We prove a uniform bound on the
shortfall event by counting the tickets of the stop symbol. The cost of
the unfinished branch is kept separately from that of completed runs.
-/

set_option autoImplicit false
namespace Pilot.Tape
open Pilot Pilot.Blocks Pilot.Experiment

/-- Failure means fewer than n stops. -/
def failed (n : Nat) (x : Nat) := if x < n then 1 else 0
def bad (n k : Nat) (s : Letter) := add (count s k) (failed n)
def paths (k : Nat) (s : Letter) := (count s k).length

theorem path_pos (k : Nat) (s : Letter) : 0 < paths k s := by
  unfold paths
  rw [length_count]
  exact Nat.pow_pos (Nat.lt_of_lt_of_le s.live (Nat.le_add_right ..))

theorem spread (k : Nat) (s : Letter) :
    add (count s k) (fun x => sqr (diff ((s.a+s.b)*x) (k*s.a))) =
      k*s.a*s.b*paths k s := by
  let v := k*s.a
  let xs := values s k
  have len : xs.length = paths k s := List.length_map _
  have lin : add xs id = v*xs.length := by
    unfold xs values v
    rw [map_add,List.length_map]
    change add (count s k) (fun x => (s.a+s.b)*id x) = _
    rw [times,linear]
  have e : add xs (fun x => sqr (diff x v) + 2*v*id x) =
      add xs (fun x => sqr x + sqr v) := by
    apply congrArg (add xs)
    funext x
    exact diff_eq x v
  have z : add xs sqr = v*(v+s.b)*xs.length := second s k
  rw [plus,plus,times,same,lin,z,
    show 2*v*(v*xs.length) = 2*(xs.length*sqr v) by unfold sqr; ac_rfl,
    show v*(v+s.b)*xs.length = xs.length*sqr v+v*s.b*xs.length by
      unfold sqr; rw [Nat.mul_add,Nat.add_mul]; ac_rfl] at e
  have r : add xs (fun x => sqr (diff x v)) = v*s.b*xs.length := by omega
  unfold xs values at r
  rw [map_add] at r
  rw [← len]
  exact r

/-- At least twice the expected required tape length makes the
failure probability at most 4*r/k if the stop probability is ≥ 1/r. -/
theorem shortfall (n k r : Nat) (s : Letter) (h : s.a+s.b ≤ r*s.a)
    (hk : 0 < k) (enough : 2*n*r ≤ k) :
    k*bad n k s ≤ 4*r*paths k s := by
  let v := k*s.a
  have pos : 0 < v := Nat.mul_pos hk s.live
  have one : add (count s k) (fun x => (v*v)*failed n x) ≤
      add (count s k) (fun x => 4*sqr (diff ((s.a+s.b)*x) v)) := by
    apply add_mono
    intro x _
    by_cases e : x < n
    · have a : 2*((s.a+s.b)*x) ≤ v := by
        refine Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h (Nat.le_of_lt e))) ?_
        exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl) (Nat.mul_le_mul_right _ enough)
      have j : v ≤ 2 * diff ((s.a+s.b)*x) v := by unfold diff; omega
      rw [failed,if_pos e,Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul j j)
        (by apply Nat.le_of_eq; unfold sqr; rw [show 4=2*2 by decide]; ac_rfl)
    · simp [failed,e]
  rw [times,times,show v = k*s.a from rfl,spread] at one
  have sb : s.b ≤ r*s.a := by omega
  apply Nat.le_of_mul_le_mul_left (c:=(k*s.a)*s.a) _ (Nat.mul_pos pos s.live)
  unfold bad
  exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
    (Nat.le_trans one (Nat.le_trans
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (k*s.a) sb)))
      (by apply Nat.le_of_eq; ac_rfl)))

variable (E : Experiment)

/-- Full-word policies use the same sources, known-law optimum and
baseline. Their excess can even exclude the price of the pilot words.
On a completed tape the simulator serves the same answers. On a short
tape it uses the charged all-late fallback. -/
structure Whole where
  Policy : Nat → Type
  used : {m : Nat} → Policy m → Nat
  excess : {m : Nat} → Policy m → E.Source → Nat
  first : ∀ (m : Nat) (p : E.Policy m),
    ∃ w : Policy m, used w ≤ E.used p ∧ ∀ s, excess w s ≤ E.excess p s
  r : Nat
  pos : 0 < r
  stop : E.Source → Letter
  floor : ∀ s, (stop s).a+(stop s).b ≤ r*(stop s).a
  simulate : ∀ (m k : Nat) (w : Policy m), ∃ p : E.Policy m, E.used p ≤ k ∧
    ∀ s, paths k (stop s) * E.excess p s ≤
      paths k (stop s) * (excess w s + (E.gap m s + k*E.fee m s)) +
      bad (used w) k (stop s) * (r*E.scale m s)

variable (W : Whole E)

def Uniform (N : Nat → Nat) : Prop :=
  ∃ p : (m : Nat) → W.Policy m, (∀ m, W.used (p m) ≤ N m) ∧
    ∀ q : Nat, ∃ m₀, ∀ m ≥ m₀, ∀ s, q * W.excess (p m) s ≤ E.scale m s

theorem first_symbol {N : Nat → Nat} (h : E.Matches N) : Uniform E W N := by
  obtain ⟨p,cap,hp⟩ := h
  let w := fun m => Classical.choose (W.first m (p m))
  have hw := fun m => Classical.choose_spec (W.first m (p m))
  refine ⟨w,fun m => Nat.le_trans (hw m).1 (cap m),fun q => ?_⟩
  obtain ⟨i,hi⟩ := hp q
  exact ⟨i,fun m hm s => Nat.le_trans (Nat.mul_le_mul_left _ ((hw m).2 s)) (hi m hm s)⟩

private theorem combine {p b x y z r q S k : Nat} (pos : 0 < p) (pk : 0 < k)
    (raw : p*x ≤ p*(y+z)+b*(r*S)) (tail : k*b ≤ 4*r*p)
    (enough : 3*q*4*r*r ≤ k)
    (cheap : 3*q*z ≤ S) (good : 3*q*y ≤ S) : q*x ≤ S := by
  have h : 3*q*(b*(r*S)) ≤ p*S := by
    apply Nat.le_of_mul_le_mul_left _ pk
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
      (Nat.le_trans (Nat.mul_le_mul_left (3*q*r*S) tail)
        (Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
          (Nat.mul_le_mul_right (p*S) enough)))
  have a : 3*q*(p*(y+z)) ≤ p*(S+S) := by
    rw [show 3*q*(p*(y+z)) = p*(3*q*(y+z)) by ac_rfl, Nat.mul_add (3*q)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add good cheap)
  have u := Nat.mul_le_mul_left (3*q) raw
  rw [Nat.mul_add (3*q) (p*(y+z)),show 3*q*(p*x)=p*(3*(q*x)) by ac_rfl] at u
  have final := Nat.le_trans u (Nat.add_le_add a h)
  rw [← Nat.mul_add] at final
  have g := Nat.le_of_mul_le_mul_left final pos
  omega

theorem necessary {N : Nat → Nat} {c : Nat} (reg : E.Regular c)
    (test : E.Conflict c) (h : Uniform E W N) : SuperSquare N := by
  obtain ⟨w,cap,hw⟩ := h
  obtain ⟨i,hi⟩ := reg.eventually
  obtain ⟨j,hj⟩ := test
  intro b
  let B := 2*(b+1)*W.r
  let q := precision B c
  obtain ⟨l,hl⟩ := hw (3*q)
  let H := max B (max (3*q*(c+1)) (3*q*4*W.r*W.r))
  refine ⟨max (max i j) (max l (2^H)), fun m hm => ?_⟩
  simp only [Nat.max_le] at hm
  have wide := width_large hm.2.2
  unfold H at wide
  simp only [Nat.max_le] at wide
  have ht := width_pos m
  let t := width m
  let k := B*(t*t)
  have bpos : 0 < B := Nat.mul_pos (by omega) W.pos
  have kt : t ≤ k := Nat.le_trans (Nat.le_mul_of_pos_left _ ht) (Nat.le_mul_of_pos_left _ bpos)
  have k3 : k ≤ width m ^ 3 := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ wide.1) ?_
    simp [t,Nat.pow_succ,Nat.mul_assoc]
  apply Nat.lt_of_not_ge
  intro small
  have length : 2*W.used (w m)*W.r ≤ k := by
    have a := Nat.le_trans (cap m) small
    have v := Nat.le_trans a (Nat.mul_le_mul_right (t*t) (Nat.le_succ b))
    rw [Nat.succ_eq_add_one] at v
    exact Nat.le_trans (Nat.mul_le_mul_right W.r (Nat.mul_le_mul_left 2 v))
      (by apply Nat.le_of_eq; unfold k B; ac_rfl)
  obtain ⟨s₀,s₁,ch,hard⟩ := hj m hm.1.2
  obtain ⟨p,limit,raw⟩ := W.simulate m k (w m)
  have cheap (s : E.Source) :
      3*q*(E.gap m s+k*E.fee m s) ≤ E.scale m s :=
    Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ k3) _))
      (E.overhead s (hi m hm.1.1 s).2 wide.2.1)
  apply E.impossible (b:=B) s₀ s₁ p (hard p) limit
  · intro s
    exact ⟨(hi m hm.1.1 s).1,Nat.le_trans (Nat.mul_le_mul
      (Nat.le_mul_of_pos_left q (by decide : 0 < 3)) (Nat.le_add_right ..)) (cheap s)⟩
  · intro s
    have pk := Nat.lt_of_lt_of_le ht kt
    exact combine (path_pos k (W.stop s)) pk (raw s)
      (shortfall _ k W.r _ (W.floor s) pk length)
      (Nat.le_trans wide.2.2 kt) (cheap s) (hl m hm.2.1 s)

theorem whole_iff {P : Layer.Model} (bills : Profile.WordCosts E P)
    (N : Nat → Nat) : Uniform E W N ↔ SuperSquare N := by
  constructor
  · intro h
    obtain ⟨r,l,rows⟩ := bills.profiles
    obtain ⟨v,hv⟩ := P.conflict E bills.gates
    let c := max v (Profile.constant r)
    apply necessary E W (c:=c) _ (hv c (Nat.le_max_left ..)) h
    refine ⟨bills.ordered,l,fun m hm s => ?_⟩
    obtain ⟨z⟩ := rows m hm s
    exact ⟨(Profile.occupied z P.many).1, Nat.le_trans (Profile.bound z P.many)
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))⟩
  · intro h
    exact first_symbol E W ((Profile.pilot_iff bills N).mpr h)

#print axioms whole_iff

end Pilot.Tape
