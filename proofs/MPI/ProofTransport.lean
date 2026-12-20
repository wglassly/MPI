import Std

/-!
# Proof cost before quotienting by logical equivalence

A judgment may be a formula, or a sequent with explicit local assumptions.
R ps t c authorizes one inference with premises ps, conclusion t and cost
c+1. An empty ps encodes an axiom. Each line persists and may be cited many
times. Γ lists reusable facts, with no implicit discharge of assumptions.
All results count certificates in this model. In particular, there is no
claim that the optimum or its dual potential is computable in general.
-/

namespace ProofTransport

abbrev Rules (F : Type) := List F → F → Nat → Prop

variable {F : Type} {R : Rules F} {Γ Δ : List F} {a b : F} {n m : Nat}

inductive Derive (R : Rules F) : List F → F → Nat → Prop where
  | cite {Γ b} : b ∈ Γ → Derive R Γ b 0
  | line {Γ ps t b c m} :
      ps ⊆ Γ → R ps t c → Derive R (t :: Γ) b m → Derive R Γ b (c+1+m)

def Within (R : Rules F) (Γ : List F) (b : F) (n : Nat) : Prop :=
  ∃ k, Derive R Γ b k ∧ k ≤ n

def Provable (R : Rules F) (Γ : List F) (b : F) : Prop := ∃ k, Derive R Γ b k

theorem Derive.weaken (p : Derive R Γ b n) (sub : Γ ⊆ Δ) : Derive R Δ b n := by
  induction p generalizing Δ with
  | cite mem => exact .cite (sub mem)
  | line h r _ ih => exact .line (List.Subset.trans h sub) r (ih (List.cons_subset_cons _ sub))

/-- A proof of a is paid once, even if the continuation cites a repeatedly. -/
theorem Derive.paste (p : Derive R Γ a n) (q : Derive R (a :: Γ) b m) :
    Derive R Γ b (n+m) := by
  induction p with
  | cite mem =>
    rw [Nat.zero_add]
    exact q.weaken (List.cons_subset.mpr ⟨mem,List.Subset.refl _⟩)
  | line h r _ ih =>
    rw [Nat.add_assoc]
    exact .line h r (ih (q.weaken
      (List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _)))))

theorem Derive.compose (p : Derive R Γ a n) (q : Derive R [a] b m) :
    Derive R Γ b (n+m) :=
  p.paste (q.weaken (List.cons_subset_cons _ (by simp)))

theorem Derive.zero_iff : Derive R Γ b 0 ↔ b ∈ Γ := by
  constructor
  · intro h
    generalize e : 0 = k at h
    cases h with
    | cite h => exact h
    | line => omega
  · exact .cite

theorem Within.triangle (p : Within R Γ a n) (q : Within R [a] b m) :
    Within R Γ b (n+m) := by
  obtain ⟨_,p,hp⟩ := p
  obtain ⟨_,q,hq⟩ := q
  exact ⟨_,p.compose q,Nat.add_le_add hp hq⟩

/-- Cost transfer with no reachability hypothesis on the two judgments. -/
theorem transfer_iff (R : Rules F) (a b : F) (n : Nat) :
    Within R [a] b n ↔ ∀ Γ k, Within R Γ a k → Within R Γ b (k+n) := by
  constructor
  · exact fun q _ _ p => p.triangle q
  · intro h
    simpa using h [a] 0 ⟨0,.cite (by simp),Nat.le_refl _⟩

theorem Provable.weaken (p : Provable R Γ b) (sub : Γ ⊆ Δ) : Provable R Δ b :=
  let ⟨n,h⟩ := p
  ⟨n,h.weaken sub⟩

theorem Provable.compose (p : Provable R Γ a) (q : Provable R [a] b) :
    Provable R Γ b :=
  let ⟨_,u⟩ := p
  let ⟨_,v⟩ := q
  ⟨_,u.compose v⟩

private theorem leastWitness {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨k,hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases smaller : ∃ j, j < k ∧ P j
    · obtain ⟨j,lt,hj⟩ := smaller
      exact ih j lt hj
    · exact ⟨k,hk,fun j hj => Nat.le_of_not_gt fun lt => smaller ⟨j,lt,hj⟩⟩

/-- The exact finite cost. An unreachable target has no proof argument. -/
noncomputable def cost (p : Provable R Γ b) := (leastWitness p).choose

theorem optimal (p : Provable R Γ b) : Derive R Γ b (cost p) :=
  (leastWitness p).choose_spec.1

theorem minimal (p : Provable R Γ b) (u : Derive R Γ b n) : cost p ≤ n :=
  (leastWitness p).choose_spec.2 n u

theorem bounded_iff (p : Provable R Γ b) : Within R Γ b n ↔ cost p ≤ n := by
  constructor
  · rintro ⟨_,u,le⟩
    exact Nat.le_trans (minimal p u) le
  · exact fun h => ⟨_,optimal p,h⟩

/-! ## A dual description of optimal proof cost on every instance -/

/-- A lower bound certificate is a potential on entire libraries of facts. -/
structure Potential (R : Rules F) (b : F) (v : List F → Nat) : Prop where
  terminal : ∀ Γ, b ∈ Γ → v Γ = 0
  step : ∀ {Γ ps t c}, ps ⊆ Γ → R ps t c → v Γ ≤ c+1+v (t::Γ)

theorem Potential.lower {v : List F → Nat} (hv : Potential R b v)
    (p : Derive R Γ b n) : v Γ ≤ n := by
  induction p with
  | cite h => exact Nat.le_of_eq (hv.terminal _ h)
  | line h r _ ih => exact Nat.le_trans (hv.step h r) (Nat.add_le_add_left (ih hv) _)

/-- The cap keeps all values finite, including on unreachable states. -/
noncomputable def capped (R : Rules F) (b : F) (T : Nat) (Γ : List F) : Nat :=
  (leastWitness (P := fun k => Derive R Γ b k ∨ k = T) ⟨T,Or.inr rfl⟩).choose

theorem capped_spec (R : Rules F) (b : F) (T : Nat) (Γ : List F) :
    (Derive R Γ b (capped R b T Γ) ∨ capped R b T Γ = T) ∧
    ∀ n, Derive R Γ b n ∨ n = T → capped R b T Γ ≤ n :=
  (leastWitness (P := fun k => Derive R Γ b k ∨ k = T) ⟨T,Or.inr rfl⟩).choose_spec

theorem capped_le (R : Rules F) (b : F) (T : Nat) (Γ : List F) :
    capped R b T Γ ≤ T :=
  (capped_spec R b T Γ).2 _ (.inr rfl)

/-- More facts cannot raise the cost. In particular the witness potential
is insensitive to the order of stored facts and to duplicates. -/
theorem capped_antitone (R : Rules F) (b : F) (T : Nat) (sub : Γ ⊆ Δ) :
    capped R b T Δ ≤ capped R b T Γ := by
  rcases (capped_spec R b T Γ).1 with h|e
  · exact (capped_spec R b T Δ).2 _ (.inl (h.weaken sub))
  · rw [e]
    exact capped_le _ _ _ _

theorem capped_potential (R : Rules F) (b : F) (T : Nat) :
    Potential R b (capped R b T) where
  terminal Γ h := Nat.eq_zero_of_le_zero ((capped_spec R b T Γ).2 _ (.inl (.cite h)))
  step := by
    intro Γ ps t c h r
    rcases (capped_spec R b T (t :: Γ)).1 with u|e
    · exact (capped_spec R b T Γ).2 _ (.inl (.line h r u))
    · rw [e]
      exact Nat.le_trans (capped_le _ _ _ _) (Nat.le_add_left _ _)

/-- Complete lower bound principle, valid even for impossible targets.
The potential need not be effective or finitely describable. -/
theorem duality (R : Rules F) (Γ : List F) (b : F) (n : Nat) :
    (∀ k, Derive R Γ b k → n ≤ k) ↔
    ∃ v, Potential R b v ∧ v Γ = n := by
  constructor
  · intro lower
    refine ⟨capped R b n, capped_potential _ _ _,?_⟩
    rcases (capped_spec R b n Γ).1 with h|e
    · exact Nat.le_antisymm (capped_le _ _ _ _) (lower _ h)
    · exact e
  · rintro ⟨v,h,rfl⟩ k p
    exact h.lower p

theorem tight (p : Provable R Γ b) :
    (∃ v, Potential R b v ∧ v Γ = cost p) ∧
    (∀ v, Potential R b v → v Γ ≤ cost p) :=
  ⟨(duality R Γ b (cost p)).mp (fun _ u => minimal p u),fun _ h => h.lower (optimal p)⟩

/-! ## The collapse caused by identifying logically equivalent judgments -/

def Mutual (R : Rules F) (a b : F) := Provable R [a] b ∧ Provable R [b] a

theorem mutual_closed (p : Provable R [] a) (q : Provable R [] b) : Mutual R a b :=
  ⟨q.weaken (by simp),p.weaken (by simp)⟩

theorem collapse {S : Type} (w : F → S)
    (extensional : ∀ u v, Mutual R u v → w u = w v)
    (p : Provable R [] a) (q : Provable R [] b) : w a = w b :=
  extensional _ _ (mutual_closed p q)

/-- Object-language formulation for logics admitting biconditional introduction. -/
theorem iff_collapse {S : Type} (iffForm : F → F → F)
    (introIff : ∀ u v, Mutual R u v → Provable R [] (iffForm u v))
    (w : F → S)
    (extensional : ∀ u v, Provable R [] (iffForm u v) → w u = w v)
    (p : Provable R [] a) (q : Provable R [] b) : w a = w b :=
  extensional _ _ (introIff _ _ (mutual_closed p q))

/-! ## Numeric distances on closed theorems, where all costs are finite -/

abbrev Claim (R : Rules F) := {x : F // Provable R [] x}

variable (A B C : Claim R)

theorem available (Γ : List F) : Provable R Γ A.val := A.property.weaken (by simp)

noncomputable def Hfrom (Γ : List F) (A : Claim R) := cost (available A Γ)
noncomputable def H (A : Claim R) := Hfrom [] A
noncomputable def d (A B : Claim R) := Hfrom [A.val] B
noncomputable def D (A B : Claim R) := max (d A B) (d B A)

theorem height_zero (Γ : List F) : Hfrom Γ A = 0 ↔ A.val ∈ Γ := by
  constructor
  · intro e
    have h : Derive R Γ A.val (Hfrom Γ A) := optimal _
    rw [e] at h
    exact Derive.zero_iff.mp h
  · intro h
    exact Nat.eq_zero_of_le_zero (minimal _ (.cite h))

theorem d_zero : d A B = 0 ↔ A = B := by
  rw [d,height_zero,List.mem_singleton]
  exact ⟨fun e => Subtype.ext e.symm,fun e => by rw [e]⟩

theorem height_antitone (sub : Γ ⊆ Δ) : Hfrom Δ A ≤ Hfrom Γ A :=
  minimal (available A Δ) ((optimal (available A Γ)).weaken sub)

theorem transfer (Γ : List F) : Hfrom Γ B ≤ Hfrom Γ A + d A B :=
  minimal _ ((optimal (available A Γ)).compose (optimal (available B [A.val])))

theorem triangle : d A C ≤ d A B + d B C := transfer B C [A.val]

theorem from_empty : H B ≤ H A + d A B := transfer A B []

theorem ignore_source : d A B ≤ H B :=
  minimal (available B [A.val]) ((optimal (available B [])).weaken (by simp))

theorem D_symm : D A B = D B A := Nat.max_comm _ _

theorem D_zero : D A B = 0 ↔ A = B := by
  have h := d_zero A B
  have k := d_zero B A
  unfold D
  constructor
  · intro e
    apply h.mp
    omega
  · intro e
    rw [h.mpr e,k.mpr e.symm]
    rfl

theorem D_triangle : D A C ≤ D A B + D B C := by
  have h := triangle A B C
  have k := triangle C B A
  unfold D
  omega

theorem stable (h : Within R [A.val] B.val n) (k : Within R [B.val] A.val n) :
    H B ≤ H A + n ∧ H A ≤ H B + n := by
  have hb : d A B ≤ n := (bounded_iff (available B _)).mp h
  have ha : d B A ≤ n := (bounded_iff (available A _)).mp k
  have u := from_empty A B
  have v := from_empty B A
  omega

/-- Directed distance is exactly the maximum positive increase of proof
cost as one varies the common background. A singleton attains this bound. -/
theorem d_characterization (n : Nat) :
    d A B ≤ n ↔ ∀ Γ, Hfrom Γ B ≤ Hfrom Γ A + n := by
  constructor
  · intro e Γ
    exact Nat.le_trans (transfer A B Γ) (Nat.add_le_add_left e _)
  · intro e
    have h := e [A.val]
    rw [(height_zero A [A.val]).mpr (by simp),Nat.zero_add] at h
    exact h

theorem D_characterization (n : Nat) :
    D A B ≤ n ↔
      ∀ Γ, Hfrom Γ B ≤ Hfrom Γ A + n ∧ Hfrom Γ A ≤ Hfrom Γ B + n := by
  rw [D,Nat.max_le,d_characterization,d_characterization]
  exact ⟨fun h Γ => ⟨h.1 Γ,h.2 Γ⟩,fun h => ⟨fun Γ => (h Γ).1,fun Γ => (h Γ).2⟩⟩

/-! ## An unbounded family with unit-cost mutual conversions

P 0 is an axiom. P i and P (i+1) imply each other in one step.
These are formal judgments, not a proposed encoding of all arithmetic.
-/
namespace Chain

inductive Rule : Rules Nat where
  | start : Rule [] 0 0
  | up (i : Nat) : Rule [i] (i+1) 0
  | down (i : Nat) : Rule [i+1] i 0

def peak : List Nat → Nat
  | [] => 0
  | i::is => max (i+1) (peak is)

theorem max_mem {Γ : List Nat} {i : Nat} (h : i ∈ Γ) : i+1 ≤ peak Γ := by
  induction Γ with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem gap (i : Nat) : Potential Rule i (fun Γ => i+1-peak Γ) where
  terminal _ mem := Nat.sub_eq_zero_of_le (max_mem mem)
  step := by
    intro Γ ps t c sub r
    cases r with
    | start => simp only [peak]; omega
    | up j =>
      have : j+1 ≤ peak Γ := max_mem (sub (by simp))
      simp only [peak]
      omega
    | down =>
      have : t+1+1 ≤ peak Γ := max_mem (sub (by simp))
      simp only [peak]
      omega

theorem up (i : Nat) : Derive Rule [i] (i+1) 1 :=
  .line (List.Subset.refl _) (.up i) (.cite (by simp))

theorem down (i : Nat) : Derive Rule [i+1] i 1 :=
  .line (List.Subset.refl _) (.down i) (.cite (by simp))

theorem closed (i : Nat) : Derive Rule [] i (i+1) := by
  induction i with
  | zero => exact .line (List.Subset.refl _) .start (.cite (by simp))
  | succ i ih => exact ih.compose (up i)

def P (i : Nat) : Claim Rule := ⟨i,_,closed i⟩

theorem height (i : Nat) : H (P i) = i+1 := by
  have h := (gap i).lower (optimal (available (P i) []))
  exact Nat.le_antisymm (minimal (available (P i) []) (closed i)) (by simpa [peak] using h)

theorem adjacent (i : Nat) : D (P i) (P (i+1)) ≤ 1 :=
  Nat.max_le.mpr
    ⟨minimal (available (P (i+1)) [i]) (up i),
     minimal (available (P i) [i+1]) (down i)⟩

theorem distance (i k : Nat) : D (P i) (P (i+k)) = k := by
  apply Nat.le_antisymm
  · induction k with
    | zero => exact Nat.le_of_eq ((D_zero _ _).mpr rfl)
    | succ k ih =>
      exact Nat.le_trans (D_triangle (P i) (P (i+k)) (P (i+k+1)))
        (Nat.add_le_add ih (adjacent _))
  · have bound := from_empty (P i) (P (i+k))
    rw [height,height] at bound
    exact Nat.le_trans (show k ≤ d (P i) (P (i+k)) by omega) (Nat.le_max_left _ _)

/-- Requiring equality after *even one* unit-cost equivalence also collapses
the score on this entire unbounded family by transitivity of equality. -/
theorem unit_collapse {S : Type} (w : Claim Rule → S)
    (invariant : ∀ A B, D A B ≤ 1 → w A = w B) (n : Nat) :
    w (P 0) = w (P n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (invariant _ _ (adjacent n))

end Chain

#print axioms Derive.paste
#print axioms Within.triangle
#print axioms transfer_iff
#print axioms capped_antitone
#print axioms duality
#print axioms tight
#print axioms collapse
#print axioms iff_collapse
#print axioms from_empty
#print axioms stable
#print axioms d_zero
#print axioms triangle
#print axioms D_zero
#print axioms D_symm
#print axioms D_triangle
#print axioms d_characterization
#print axioms D_characterization
#print axioms Chain.height
#print axioms Chain.distance
#print axioms Chain.unit_collapse
end ProofTransport
