import MPI.PilotTesting
import MPI.PilotForecast

/-!
# The log-squared threshold for priced pilot experiments

The quantifiers over the horizon, all laws and one source-blind plan
are explicit. The two laws in a testing experiment can depend on the
horizon, but are fixed before the plan is chosen. See the proof index
for the separate, analytic instantiation of the moment and cost bounds.
-/

set_option autoImplicit false
namespace Pilot

/-- Integer log length, positive even at m = 0. -/
def width (m : Nat) := m.log2 + 1

theorem width_pos (m : Nat) : 0 < width m := Nat.succ_pos _

theorem width_large {m a : Nat} (h : 2^a ≤ m) : a ≤ width m := by
  have pos : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h
  exact Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt pos)).mpr h) (Nat.le_succ _)

/-- A policy is selected without the source argument. The pilot cap
counts the maximum number used, including any adaptive stopping. -/
structure Experiment where
  Source : Type
  Policy : Nat → Type
  used : {m : Nat} → Policy m → Nat
  cost : {m : Nat} → Policy m → Source → Nat
  optimum : Nat → Source → Nat
  baseline : Nat → Source → Nat
  gap : Nat → Source → Nat
  fee : Nat → Source → Nat

namespace Experiment
variable (E : Experiment)

def excess {m : Nat} (p : E.Policy m) (s : E.Source) :=
  E.cost p s - E.optimum m s

def scale (m : Nat) (s : E.Source) :=
  E.optimum m s - E.baseline m s

/-- The upper and lower known-source bounds may differ by gap.
Scale and fee may include an arbitrary common multiplier per source.
The cap on paid pilots is included in the vanishing overhead. -/
structure Regular (c : Nat) : Prop where
  ordered : ∀ (m : Nat) (p : E.Policy m) (s : E.Source), E.optimum m s ≤ E.cost p s
  eventually : ∃ m₀, ∀ m ≥ m₀, ∀ s,
    0 < E.scale m s ∧
    width m * (E.gap m s + width m ^ 3 * E.fee m s) ≤ c * E.scale m s

/-- A job asks for one binary preparation decision. The word includes
both stops if the job concerns a pair. The weight clears denominators,
including the cost of all gates with this decision. -/
structure Job where
  word : List Blocks.Letter
  copies : Nat

namespace Job

def allowed (j : Job) (r t : Nat) : Prop :=
  j.word.length ≤ r*t ∧ ∀ s ∈ j.word, s.b ≤ r*s.a

def oracle (k e d m : Nat) (j : Job) :=
  j.copies * ((Blocks.samples k j.word).length *
    Blocks.best e d (Blocks.den k j.word) m (Blocks.target k j.word))

def loss (k e d m : Nat) (j : Job) :=
  j.copies * Blocks.add (Blocks.samples k j.word) (Blocks.excess k e d m j.word)

theorem sum_bound {k e d r q m t : Nat} (js : List Job)
    (hk : 0 < k) (hr : 0 < r) (factor : d ≤ r*e)
    (large : (1+q*q)*(r*t)*r ≤ k)
    (ok : ∀ j ∈ js, allowed j r t) :
    q * total js (loss k e d m) ≤ r * total js (oracle k e d m) := by
  induction js with
  | nil => simp [total]
  | cons j js ih =>
    obtain ⟨length, letters⟩ := ok j (by simp)
    let A := (1+q*q)*(r*t)
    have hf : ∀ s ∈ j.word, A * s.b ≤ k*s.a := by
      intro s hs
      refine Nat.le_trans (Nat.mul_le_mul_left _ (letters s hs)) ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ large
    have a := Blocks.regret m j.word hk hr factor hf (Nat.mul_le_mul_left _ length)
    have h : q * loss k e d m j ≤ r * oracle k e d m j := by
      unfold loss oracle
      exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
        (Nat.le_trans (Nat.mul_le_mul_left j.copies a) (by apply Nat.le_of_eq; ac_rfl))
    have tail := ih fun i hi => ok i (List.mem_cons_of_mem _ hi)
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at tail ⊢
    exact Nat.add_le_add h tail

end Job

def blockSize (c m n : Nat) := n / ((c+1)*width m)

/-- Finite job decomposition. No precision or regret-rate assumption
occurs here. Jobs outside the list are always late under both rules.
Only the two accounting inequalities must be supplied by the machine. -/
def Ledger (c m n : Nat) (p : E.Policy m) (s : E.Source) : Prop :=
  let k := blockSize c m n
  ∃ (e d : Nat) (js : List Job), 0 < e ∧ e < d ∧ d ≤ (c+1)*e ∧
    (∀ j ∈ js, Job.allowed j (c+1) (width m)) ∧
    total js (Job.oracle k e d m) ≤ (c+1) * E.scale m s ∧
    E.excess p s ≤ E.gap m s + n * E.fee m s + total js (Job.loss k e d m)

/-- plug may use the sample count and horizon, never the source. -/
structure BlockPolicy (c : Nat) where
  plug : (m n : Nat) → E.Policy m
  cap : ∀ m n, E.used (plug m n) ≤ n
  fit : ∃ m₀, ∀ m ≥ m₀, ∀ n, (c+1)*width m ≤ n → n ≤ width m ^ 3 →
    ∀ s, E.Ledger c m n (plug m n) s

/-- Coupling to gate costs for a band of conflicting
decisions. Only the charge for a wrong action is supplied. The transcript
law itself is fixed before the policy, and includes no testing estimate. -/
def Charge (c m : Nat) (s₀ s₁ : E.Source)
    (ch : Test.Channel (width m) c) (p : E.Policy m) : Prop :=
  ∃ (d : Nat) (xs : List Atom), 0 < d ∧
    Test.Decide d (Test.product (Test.letters ch) (E.used p)) xs ∧
    miss xs * E.scale m s₀ ≤ (c+1) * mass xs * (E.excess p s₀ + E.gap m s₀) ∧
    waste xs * E.scale m s₁ ≤ (c+1) * mass xs * (E.excess p s₁ + E.gap m s₁)

def Conflict (c : Nat) : Prop :=
  ∃ m₀, ∀ m ≥ m₀, ∃ (s₀ s₁ : E.Source) (ch : Test.Channel (width m) c),
    ∀ p : E.Policy m, E.Charge c m s₀ s₁ ch p

/-- Convergence of the worst relative excess to zero. A single sequence
of programs works at all precisions. The horizon cutoff is uniform in s. -/
def Matches (N : Nat → Nat) : Prop :=
  ∃ p : (m : Nat) → E.Policy m, (∀ m, E.used (p m) ≤ N m) ∧
    ∀ q : Nat, ∃ m₀, ∀ m ≥ m₀, ∀ s, q * E.excess (p m) s ≤ E.scale m s

/-- N / (1 + floor(log₂ m))² tends to infinity. -/
def SuperSquare (N : Nat → Nat) : Prop :=
  ∀ b : Nat, ∃ m₀, ∀ m ≥ m₀, b * (width m * width m) < N m

def takePilots (N : Nat → Nat) (m : Nat) := min (N m) (width m ^ 3)

theorem enough_pilots {N : Nat → Nat} (h : SuperSquare N) (k : Nat) :
    ∃ m₀, ∀ m ≥ m₀, (k+1)*(width m * width m) ≤ takePilots N m := by
  obtain ⟨l,hl⟩ := h (k+1)
  refine ⟨max l (2^(k+1)), fun m hm => ?_⟩
  obtain ⟨h₀,h₁⟩ := Nat.max_le.mp hm
  apply Nat.le_min.mpr
  constructor
  · exact Nat.le_of_lt (hl m h₀)
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (width_large h₁))
      (by simp [Nat.pow_succ, Nat.mul_assoc])

theorem overhead {m c q : Nat} (s : E.Source)
    (small : width m * (E.gap m s + width m ^ 3 * E.fee m s) ≤ c * E.scale m s)
    (late : q * (c+1) ≤ width m) :
    q * (E.gap m s + width m ^ 3 * E.fee m s) ≤ E.scale m s := by
  apply Nat.le_of_mul_le_mul_left (c:=c+1) _ (by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm (c+1) q]
  exact Nat.le_trans (Nat.mul_le_mul_right _ late)
    (Nat.le_trans small (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem achieve {N : Nat → Nat} {c : Nat} (reg : E.Regular c)
    (est : E.BlockPolicy c) (h : SuperSquare N) : E.Matches N := by
  refine ⟨fun m => est.plug m (takePilots N m), fun m =>
    Nat.le_trans (est.cap m _) (Nat.min_le_left ..), fun q => ?_⟩
  obtain ⟨i,hi⟩ := reg.eventually
  obtain ⟨j,hj⟩ := est.fit
  let r := c+1
  let Q := (r*r)*(2*q)
  let F := (1+Q*Q)*r*r*r
  obtain ⟨l,hl⟩ := enough_pilots h F
  refine ⟨max (max i j) (max l (2^(2*q*(c+1)))), fun m hm s => ?_⟩
  simp only [Nat.max_le] at hm
  let n := takePilots N m
  let t := width m
  let k := blockSize c m n
  have hr : 0 < r := Nat.succ_pos _
  have ht : 0 < t := width_pos m
  have hu : n ≤ width m ^ 3 := Nat.min_le_right ..
  have hn := hl m hm.2.1
  have hb : (1+Q*Q)*(r*t)*r ≤ k := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hr ht)).mpr
    exact Nat.le_trans (by apply Nat.le_of_eq; unfold F t; ac_rfl)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ F)) hn)
  have hk : 0 < k := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos hr ht)) hr) hb
  have hd : r*t ≤ n := by
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.div_mul_le_self ..)
  obtain ⟨e,d,js,_,_,hle,ok,oracle,raw⟩ := hj m hm.1.2 n hd hu s
  have err : 2*q*total js (Job.loss k e d m) ≤ E.scale m s := by
    have z := Job.sum_bound (m:=m) js hk hr hle hb ok
    apply Nat.le_of_mul_le_mul_left (c:=r*r) _ (Nat.mul_pos hr hr)
    rw [← Nat.mul_assoc,Nat.mul_assoc r r (E.scale m s)]
    exact Nat.le_trans z (Nat.mul_le_mul_left r oracle)
  have small := E.overhead s (hi m hm.1.1 s).2 (width_large hm.2.2)
  have a : 2*q*(E.gap m s + n * E.fee m s) ≤ E.scale m s :=
    Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)) small
  have u := Nat.mul_le_mul_left (2*q) raw
  rw [Nat.mul_add (2*q) (E.gap m s + _), Nat.mul_assoc 2 q, Nat.mul_assoc 2 q,
    Nat.mul_assoc 2 q] at u
  change q * E.excess (est.plug m n) s ≤ E.scale m s
  rw [Nat.mul_assoc 2 q] at err a
  change 2*(q*E.excess (est.plug m n) s) ≤
    2*(q*(E.gap m s + n*E.fee m s)) + 2*(q*total js (Job.loss k e d m)) at u
  omega

private theorem error_mass {M D x g a S c q : Nat} (pos : 0 < S)
    (charge : a*S ≤ (c+1)*M*(x+g))
    (best : q*x ≤ S) (slack : q*g ≤ S) (req : D = 2*(c+1)) :
    q*a ≤ D*M := by
  apply Nat.le_of_mul_le_mul_right _ pos
  have h : q*(x+g) ≤ 2*S := by rw [Nat.mul_add]; omega
  calc
    _ = q*(a*S) := Nat.mul_assoc ..
    _ ≤ q*((c+1)*M*(x+g)) := Nat.mul_le_mul_left _ charge
    _ = (c+1)*M*(q*(x+g)) := by ac_rfl
    _ ≤ (c+1)*M*(2*S) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [req]; ac_rfl

def precision (b c : Nat) := testing b (c*c) * (2*(c+1) + 2*(c+1)) + 1

/-- A finite obstruction at every horizon with too few pilots.
No limit or choice of a favorable subsequence is used here. -/
theorem impossible {m c b : Nat} (s₀ s₁ : E.Source) (p : E.Policy m)
    {ch : Test.Channel (width m) c} (h : E.Charge c m s₀ s₁ ch p)
    (cap : E.used p ≤ b*(width m * width m))
    (ok : ∀ s, 0 < E.scale m s ∧ precision b c * E.gap m s ≤ E.scale m s)
    (matchAll : ∀ s, precision b c * E.excess p s ≤ E.scale m s) : False := by
  obtain ⟨d,xs,pd,rule,h₀,h₁⟩ := h
  have eq := Test.decide_sums rule
  have pos : 0 < mass xs := by
    rw [eq.1]
    exact Nat.mul_pos pd (Test.product_pos _ _ (width_pos m))
  have prod : ProductBound (width m * width m) (c*c) (E.used p) (mass xs) (moment xs) := by
    rw [eq.1,eq.2]
    exact Test.scaled (Test.product_moment ch _) _
  have dom := Test.decide_ok rule (Test.product_ok ch _)
  have ht := two_point xs b (c*c) (width m) (E.used p) (width_pos m) cap dom prod
  have a := error_mass (ok s₀).1 h₀ (matchAll s₀) (ok s₀).2 rfl
  have d := error_mass (ok s₁).1 h₁ (matchAll s₁) (ok s₁).2 rfl
  have bound : precision b c * mass xs ≤ testing b (c*c) * (2*(c+1)+2*(c+1)) * mass xs := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ ht) ?_
    rw [← Nat.mul_assoc, Nat.mul_comm (precision b c), Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_add (precision b c), Nat.add_mul _ _ (mass xs)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add a d)
  unfold precision at bound
  rw [Nat.add_mul, Nat.one_mul] at bound
  omega

theorem necessary {N : Nat → Nat} {c : Nat} (reg : E.Regular c)
    (test : E.Conflict c) (h : E.Matches N) : SuperSquare N := by
  obtain ⟨p,cap,hp⟩ := h
  obtain ⟨i,hi⟩ := reg.eventually
  obtain ⟨j,hj⟩ := test
  intro b
  obtain ⟨l,hl⟩ := hp (precision b c)
  refine ⟨max (max i j) (max l (2^(precision b c*(c+1)))), fun m hm => ?_⟩
  simp only [Nat.max_le] at hm
  obtain ⟨s₀,s₁,_,hard⟩ := hj m hm.1.2
  apply Nat.lt_of_not_ge
  intro low
  apply E.impossible s₀ s₁ (p m) (hard (p m)) (Nat.le_trans (cap m) low) _ (hl m hm.2.1)
  intro s
  obtain ⟨pos,small⟩ := hi m hm.1.1 s
  exact ⟨pos, Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    (E.overhead s small (width_large hm.2.2))⟩

/-- The uniform pilot threshold. This is a theorem of the moment and
cost model. All its hypotheses are exposed, including the two
source-specific inputs `est` and `test`. -/
theorem uniform_threshold {c : Nat} (reg : E.Regular c)
    (est : E.BlockPolicy c) (test : E.Conflict c) (N : Nat → Nat) :
    E.Matches N ↔ SuperSquare N :=
  ⟨E.necessary reg test, E.achieve reg est⟩

#print axioms uniform_threshold

end Experiment
end Pilot
