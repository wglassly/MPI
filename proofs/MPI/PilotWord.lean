import MPI.PilotLayer

/-!
# The uniform overhead estimate without a renewal theorem

A depth profile bounds the known-source gap by a sum of weights.
The bill above its mandatory baseline pays an extra factor (i+1) at
depth i. A single fully occupied layer absorbs the short words and
the price of a cubic number of pilots. All constants are uniform.
-/
set_option autoImplicit false
namespace Pilot.Profile
open Pilot Pilot.Experiment Pilot.Layer

def depth (x : Nat → Nat) (i : Nat) := (i+1)*x i

theorem part_mono {x y : Nat → Nat} (n : Nat) (h : ∀ i < n, x i ≤ y i) :
    part x n ≤ part y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [part,part]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem step_mono (x : Nat → Nat) {n k : Nat} (h : n ≤ k) :
    part x n ≤ part x k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [part]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem split (x : Nat → Nat) (j n : Nat) (h : j ≤ n) :
    (j+1)*part x n ≤ (j+1)*part x j + part (depth x) n := by
  induction h with
  | refl => exact Nat.le_add_right ..
  | @step k hk ih =>
    rw [part,part,Nat.mul_add,← Nat.add_assoc]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk))

/-- All charges are on one integer scale for this horizon and source.
x is the lower-order profile. At a saturated depth the normalized
block mass in x is bounded below. The upper bound permits both the
constant and the linear weights used by the two meters. -/
structure Receipt (d r t S G fee : Nat) where
  j : Nat
  n : Nat
  x : Nat → Nat
  unit : Nat
  live : 0 < unit
  charge : fee ≤ unit
  widthBound : t ≤ r*(j+1)
  length : 4*j < n
  saturated : d^(4*j)*unit ≤ x (4*j)
  early : ∀ i < j, x i ≤ r*(i+1)*d^i*unit
  lower : part (depth x) n ≤ r*S
  upper : G ≤ r*part x n

variable {d r t S G fee : Nat}

theorem occupied (z : Receipt d r t S G fee) (hd : 2 ≤ d) :
    0 < S ∧ d^(4*z.j)*z.unit ≤ r*S := by
  have u := step_mono (depth z.x) z.length
  change part (depth z.x) (4*z.j+1) ≤ _ at u
  rw [part] at u
  have g : d^(4*z.j)*z.unit ≤ r*S := by
    refine Nat.le_trans z.saturated (Nat.le_trans (Nat.le_mul_of_pos_left _
      (Nat.succ_pos (4*z.j))) ?_)
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans u z.lower)
  have p := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by omega)) z.live) g
  exact ⟨(Nat.pos_of_mul_pos_left p),g⟩

theorem cheap_front (z : Receipt d r t S G fee) (hd : 2 ≤ d) :
    (z.j+1)*part z.x z.j ≤ r*(r*S) := by
  have huge : z.j+1 ≤ d^z.j := Nat.le_trans (Nat.lt_two_pow_self (n:=z.j))
    (Nat.pow_le_pow_left hd _)
  let y := fun i => r*(z.j+1)*d^i*z.unit
  have grow (i : Nat) : 2*y i ≤ y (i+1) := by
    unfold y
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hd) (by apply Nat.le_of_eq; ac_rfl)
  have e : part z.x z.j ≤ y z.j := by
    refine Nat.le_trans (part_mono z.j ?_) (front y grow z.j)
    intro i hi
    exact Nat.le_trans (z.early i hi) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  have g : (z.j+1)*(z.j+1)*d^z.j ≤ d^(4*z.j) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul huge huge)) ?_
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
  exact Nat.le_trans (by apply Nat.le_of_eq; unfold y; ac_rfl)
    (Nat.le_trans (Nat.mul_le_mul_left r (Nat.mul_le_mul_right z.unit g))
      (Nat.mul_le_mul_left r (occupied z hd).2))

def constant (r : Nat) := r*r*(r*r+r) + r^4*r

theorem bound (z : Receipt d r t S G fee) (hd : 2 ≤ d) :
    t*(G + t^3*fee) ≤ constant r*S := by
  have jn : z.j ≤ z.n := by have := z.length; omega
  have a : (z.j+1)*part z.x z.n ≤ (r*r+r)*S := by
    rw [Nat.add_mul (r*r) r,Nat.mul_assoc]
    exact Nat.le_trans (split z.x _ _ jn) (Nat.add_le_add (cheap_front z hd) z.lower)
  have b : t*G ≤ r*r*(r*r+r)*S := by
    refine Nat.le_trans (Nat.mul_le_mul z.widthBound z.upper) ?_
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
      (Nat.le_trans (Nat.mul_le_mul_left (r*r) a) (by apply Nat.le_of_eq; ac_rfl))
  have huge : z.j+1 ≤ d^z.j := Nat.le_trans (Nat.lt_two_pow_self (n:=z.j))
    (Nat.pow_le_pow_left hd _)
  have c := Nat.pow_le_pow_left (Nat.le_trans z.widthBound (Nat.mul_le_mul_left r huge)) 4
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm z.j 4] at c
  have f : t*(t^3*fee) ≤ r^4*r*S := by
    rw [← Nat.mul_assoc,Nat.mul_comm t (t^3), ← Nat.pow_succ]
    refine Nat.le_trans (Nat.mul_le_mul c z.charge) ?_
    rw [Nat.mul_assoc,Nat.mul_assoc (r^4) r]
    exact Nat.mul_le_mul_left _ (occupied z hd).2
  unfold constant
  rw [Nat.mul_add,Nat.add_mul _ (r^4*r)]
  exact Nat.add_le_add b f

/-- The machine interface. It involves no asymptotic lower bound,
convergence statement, hypothesis on the pilot growth rate, or prior
knowledge of which sample counts will match the optimum. The three
fields concern the layer sums, the constructive ledger, and the
per-gate charges of Note 02. -/
structure WordCosts (E : Experiment) (P : Layer.Model) where
  ordered : ∀ (m : Nat) (p : E.Policy m) (s : E.Source), E.optimum m s ≤ E.cost p s
  profiles : ∃ r m₀, ∀ m ≥ m₀, ∀ s, Nonempty
    (Receipt P.alphabet r (width m) (E.scale m s) (E.gap m s) (E.fee m s))
  implement : ∃ c₀, ∀ c ≥ c₀, Nonempty (E.BlockPolicy c)
  gates : P.Costs E

/-- Uniform matching iff the pilot allowance divided by squared log
horizon diverges. The known-law cost interface is explicit. -/
theorem pilot_iff {E : Experiment} {P : Layer.Model} (w : WordCosts E P)
    (N : Nat → Nat) : E.Matches N ↔ SuperSquare N := by
  obtain ⟨r,l,rows⟩ := w.profiles
  obtain ⟨u,algo⟩ := w.implement
  apply P.word_threshold E w.gates _ N
  refine ⟨max u (constant r), fun c hc => ?_⟩
  obtain ⟨ha,hr⟩ := Nat.max_le.mp hc
  refine ⟨⟨w.ordered, l, fun m hm s => ?_⟩, algo c ha⟩
  obtain ⟨z⟩ := rows m hm s
  exact ⟨(occupied z P.many).1, Nat.le_trans (bound z P.many)
    (Nat.mul_le_mul_right _ hr)⟩

#print axioms pilot_iff

end Pilot.Profile
