import Std

/-!
MPI v0.1 — robustness and deadline supplement
Run with Lean 4.19.0 and Std only:
    lake env lean -DwarningAsError=true proofs/MPI/Robustness.lean

The positive scores are represented by cross products. A mixture is a finite
list of panels with repetitions (uniform mass on the list). This represents
every finite rational law. The same candidate is used throughout a mixture.
No claim is made about arbitrary implementation changes or all computable tasks.
-/
namespace MPIRobustness

section Machine
variable {A : Type}

def Minimum (J : A → Nat) (v : Nat) : Prop :=
  (∃ a, J a = v) ∧ ∀ a, v ≤ J a

/-- For positive attained optima, equality of every normalized score is
equivalent to a common scale on all bills of corresponding implementations. -/
theorem exact_invariance (x y : A → Nat) (u v : Nat)
    (hx : Minimum x u) (hy : Minimum y v) (hu : 0 < u) (hv : 0 < v) :
    (∀ a, u * y a = v * x a) ↔
    ∃ s t : Nat, 0 < s ∧ 0 < t ∧ ∀ a, s * x a = t * y a := by
  constructor
  · intro h
    exact ⟨v,u,hv,hu,fun a => (h a).symm⟩
  · rintro ⟨s,t,hs,_,h⟩ a
    obtain ⟨i,hi⟩ := hx.1
    obtain ⟨j,hj⟩ := hy.1
    have e : s*u = t*v := by
      apply Nat.le_antisymm
      · calc
          s*u ≤ s*x j := Nat.mul_le_mul_left _ (hx.2 j)
          _ = t*v := by rw [h j,hj]
      · calc
          t*v ≤ t*y i := Nat.mul_le_mul_left _ (hy.2 i)
          _ = s*u := by rw [← h i,hi]
    apply Nat.eq_of_mul_eq_mul_left hs
    calc
      s*(u*y a) = s*u*y a := by ac_rfl
      _ = t*v*y a := by rw [e]
      _ = v*(t*y a) := by ac_rfl
      _ = v*(s*x a) := by rw [← h a]
      _ = s*(v*x a) := by ac_rfl

/-- Two policies with disjoint resource demands. Both prices stay fixed
as the workload grows. The optimal implementation reverses for all n>0. -/
theorem reversal (n c : Nat) (hn : 0 < n) (hc : 1 < c) :
    let x : Bool → Nat := fun k => if k then n else n*c
    let y : Bool → Nat := fun k => if k then n*c else n
    Minimum x n ∧ Minimum y n ∧ x true < x false ∧ y false < y true ∧
      (∀ a, x a ≤ c*y a ∧ y a ≤ c*x a) := by
  have lt : n < n*c := by simpa using Nat.mul_lt_mul_of_pos_left hc hn
  have le : n*c ≤ c*(n*c) := by
    simpa using Nat.mul_le_mul_right (n*c) (show 1 ≤ c by omega)
  have eq := Nat.mul_comm n c
  simp only [Minimum]
  refine ⟨⟨⟨true,rfl⟩,?_⟩,⟨⟨false,rfl⟩,?_⟩,lt,lt,?_⟩
  all_goals intro a; cases a <;> simp <;> omega
end Machine

section Mixture
variable {A T : Type}
def bill (J : A → T → Nat) (a : A) (xs : List T) :=
  (xs.map (J a)).sum

/-- A uniform lower bound p/q for an agent's efficiency on all mixtures
is equivalent to that lower bound on each individual panel. The optimum
is represented by comparison against every fixed rival, with no oracle. -/
theorem mixture_floor (J : A → T → Nat) (a : A) (p q : Nat) :
    (∀ xs b, p * bill J a xs ≤ q * bill J b xs) ↔
    (∀ t b, p * J a t ≤ q * J b t) := by
  constructor
  · intro h t b
    simpa [bill] using h [t] b
  · intro h xs b
    unfold bill
    induction xs with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (h t b) ih
end Mixture

section Box
/- Each coordinate is the cost of the rival minus that of the reference.
Weighted difference ≥ 0 means the reference is at least as cheap. -/
inductive Reach (l h : Int) : List Int → Int → Prop where
  | nil : Reach l h [] 0
  | cons {x w z : Int} {xs : List Int} :
      l ≤ w → w ≤ h → Reach l h xs z → Reach l h (x::xs) (w*x + z)

def worst (l h : Int) : List Int → Int
  | [] => 0
  | x::xs => (if x < 0 then h else l) * x + worst l h xs

theorem attained (l h : Int) (lh : l ≤ h) (xs : List Int) :
    Reach l h xs (worst l h xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    unfold worst
    exact .cons (by split <;> omega) (by split <;> omega) ih

theorem lower {l h z : Int} {xs : List Int} (t : Reach l h xs z) :
    worst l h xs ≤ z := by
  induction t with
  | nil => simp [worst]
  | @cons x w z xs lw wh _ ih =>
    rw [worst]
    apply Int.add_le_add _ ih
    split
    · exact Int.mul_le_mul_of_nonpos_right wh (by omega)
    · exact Int.mul_le_mul_of_nonneg_right lw (by omega)

theorem box_exact (l h : Int) (lh : l ≤ h) (xs : List Int) :
    (∀ z, Reach l h xs z → 0 ≤ z) ↔ 0 ≤ worst l h xs := by
  exact ⟨fun f => f _ (attained l h lh xs),fun b _ t => Int.le_trans b (lower t)⟩
end Box

section Data
/- Total costs from MPI v0.1 results/krl.csv. Panel order is Peano,
Series, Hidden, Shift, Algebra. Policies are in increasing binary order. -/
def integrated : List Int := [1909,201,2514,2558,350]
def costs : List (List Int) := [
  [4140,1952,3000,3000,864],
  [2940,239,2605,2649,342],
  [2026,1441,3000,3800,937],
  [1870,240,2606,2650,343],
  [3262,199,2808,3608,871],
  [2925,200,2513,2557,349],
  [1922,200,2809,3609,944],
  integrated]

def diffs (r : List Int) := List.zipWith (· - ·) r integrated

theorem widths : integrated.length = 5 ∧ ∀ r ∈ costs, r.length = 5 := by decide

/-- Weights in [l,h] keep 111 weakly optimal for the whole box exactly
when h/l ≤ 223/46. Positive rational weights can be scaled to integers. -/
theorem panel_radius (l h : Int) (pos : 0 < l) (lh : l ≤ h) :
    (∀ r ∈ costs, ∀ z, Reach l h (diffs r) z → 0 ≤ z) ↔ 46*h ≤ 223*l := by
  simp only [box_exact l h lh, costs,List.forall_mem_cons]
  simp [diffs,integrated,List.zipWith,worst]
  omega

/-- Exact lower score 171/175 for 111. Repetition of tasks in a mixture
preserves all the inequalities, and the Algebra-only panel attains equality. -/
theorem panel_floor (p q : Int) (hq : 0 < q) :
    (∀ r ∈ costs, ∀ v ∈ List.zip integrated r, p*v.1 ≤ q*v.2) ↔
    175*p ≤ 171*q := by
  simp only [List.forall_mem_cons,costs,integrated,List.zip,List.zipWith]
  simp only [List.not_mem_nil, false_implies, implies_true, and_true]
  omega

theorem explicit_flip :
    Reach 1 5 (diffs [1870,240,2606,2650,343]) (-7) := by
  have e := attained 1 5 (by decide) (diffs [1870,240,2606,2650,343])
  exact e
/-- Summed setup and online bills for the same five panels, as (B,O).
This changes the phase prices while keeping the measured traces fixed. -/
def phases : List (Int × Int) := [
  (0,12956), (281,8494), (203,11001), (286,7423),
  (234,10514), (268,8276), (239,9245), (273,7259)]

theorem price_radius (b o : Int) (hb : 0 < b) (ho : 0 < o) :
    (∀ x ∈ phases, b*273 + o*7259 ≤ b*x.1 + o*x.2) ↔ 273*b ≤ 5697*o := by
  simp only [phases,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  omega

/-- At the calibrated tie, separate prices immediately distinguish all four
named agents. The order reverses when setup becomes cheaper than execution. -/
theorem tie_fragility (b o : Int) :
    let c := b + 37*o
    let m := 4*b + 34*o
    let l := 6*b + 32*o
    let i := 10*b + 28*o
    (o < b → c < m ∧ m < l ∧ l < i) ∧
    (b < o → i < l ∧ l < m ∧ m < c) := by
  dsimp
  omega

/-- Six times the three-player Shapley credit, in K, R, L order.
Player indices in the input table are the KRL bits 100, 010 and 001.
Use forced net savings relative to 000, including setup and online feedback. -/
def credit6 (g : List Int) : Int × Int × Int :=
  match g with
  | [e,l,r,rl,k,kl,kr,krl] =>
    (2*(k-e)+(kl-l)+(kr-r)+2*(krl-rl),
     2*(r-e)+(rl-l)+(kr-k)+2*(krl-kl),
     2*(l-e)+(rl-r)+(kl-k)+2*(krl-kr))
  | _ => (0,0,0)

def gains := costs.map (fun row => 12956-row.sum)
theorem pooled_credit :
    credit6 gains = (6721,7858,17965) ∧
    (6721 + 7858 + 17965 : Int) = 6*(12956-integrated.sum) := by decide +kernel
end Data

section Deadline
/-- none means there is no verified success. A successful time includes
setup and the cost of every failed submission before the first success. -/
def capped (B : Nat) (t : Option Nat) :=
  match t with | none => B | some n => min n B

def missed (b : Nat) (t : Option Nat) : Nat :=
  match t with | none => 1 | some n => if b < n then 1 else 0

private theorem add_end (xs : List Nat) (n : Nat) : (xs ++ [n]).sum = xs.sum + n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

/-- Discrete area under the probability of no success, per realization.
Taking finite expectations gives the corresponding survival identity. -/
theorem deadline_identity (B : Nat) (t : Option Nat) :
    ((List.range B).map (fun b => missed b t)).sum = capped B t := by
  induction B with
  | zero => cases t <;> simp [capped]
  | succ b ih =>
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,add_end,ih]
    cases t with
    | none => simp [capped,missed]
    | some n =>
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,capped,missed]
      split <;> omega

/- A finite history table. Each cell represents one positive unit of
probability mass. Rational weights are represented by replication.
The hard bill is undefined on any failure, as in MPI v0.1. -/
def hard : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: xs => (hard xs).map (n + ·)

def soft (B : Nat) (xs : List (Option Nat)) : Nat :=
  (xs.map (capped B)).sum

/-- A bill strictly below the cap incurs neither failure nor clipping. -/
theorem below_cap (B : Nat) (xs : List (Option Nat)) (lt : soft B xs < B) :
    hard xs = some (soft B xs) := by
  induction xs with
  | nil => simp [hard,soft]
  | cons a xs ih =>
    have e : soft B (a :: xs) = capped B a + soft B xs := by simp [soft]
    rw [e] at lt ⊢
    cases a with
    | none => simp [capped] at lt; omega
    | some n =>
      have hs : soft B xs < B := by omega
      simp only [capped] at lt
      have hn : n ≤ B := by omega
      simp [hard,capped,ih hs,Nat.min_eq_left hn]

theorem clipping (B : Nat) (xs : List (Option Nat)) (c : Nat)
    (ok : hard xs = some c) : soft B xs ≤ c := by
  induction xs generalizing c with
  | nil => simp [soft]
  | cons a xs ih =>
    cases a with
    | none => simp [hard] at ok
    | some n =>
      cases h : hard xs with
      | none => simp [hard,h] at ok
      | some u =>
        have r := ih u h
        simp [hard,h] at ok
        have e : soft B (some n :: xs) = min n B + soft B xs := by simp [soft,capped]
        rw [e]
        omega

/-- For unit-mass totals, B above the hard optimum preserves that optimum,
even when failing candidates are allowed into the capped competition. -/
theorem recover_optimum {A : Type} (runs : A → List (Option Nat)) (j B : Nat)
    (win : ∃ a, hard (runs a) = some j)
    (opt : ∀ a c, hard (runs a) = some c → j ≤ c)
    (large : j < B) : Minimum (fun a => soft B (runs a)) j := by
  have lower : ∀ a, j ≤ soft B (runs a) := by
    intro a
    by_cases lt : soft B (runs a) < B
    · exact opt a _ (below_cap B _ lt)
    · omega
  obtain ⟨a,ha⟩ := win
  exact ⟨⟨a,Nat.le_antisymm (clipping B _ _ ha) (lower a)⟩,lower⟩
end Deadline

#print axioms exact_invariance
#print axioms reversal
#print axioms mixture_floor
#print axioms box_exact
#print axioms panel_radius
#print axioms panel_floor
#print axioms explicit_flip
#print axioms price_radius
#print axioms tie_fragility
#print axioms pooled_credit
#print axioms deadline_identity
#print axioms recover_optimum
end MPIRobustness
