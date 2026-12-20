import MPI.KnowledgeCut

/-!
# Value of a reusable knowledge portfolio
The same unit-cost inference rules govern all contexts. Pointers to available
judgments are free. Every paid invocation must already be an explicit rule.
A Bundle is a finite, jointly derivable target list. Thus all differences
below are finite, and no comparison subtracts two infinite costs.
-/

namespace KnowledgeValue
open KnowledgeCut ProofDag

variable {J : Type} {R : Rules J}

abbrev Bundle (R : Rules J) :=
  {T : List J // ∃ n, ProofDag.Seq R [] T n}

private theorem has_opt (T : Bundle R) (B : List J) : ∃ n, Opt R B T.val n := by
  have ex : ∃ n, ProofDag.Seq R B T.val n := by
    obtain ⟨n,h⟩ := T.property
    exact ⟨n, weaken h (by simp)⟩
  obtain ⟨n,h⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases s : ∃ m, m < n ∧ ProofDag.Seq R B T.val m
    · obtain ⟨m,lt,p⟩ := s
      exact ih m lt p
    · exact ⟨n,h,fun m p => Nat.le_of_not_gt fun lt => s ⟨m,lt,p⟩⟩

noncomputable def H (T : Bundle R) (B : List J) := (has_opt T B).choose
noncomputable def price (T : Bundle R) := H T []
noncomputable def marginal (T : Bundle R) (K B : List J) := H T B - H T (K ++ B)
noncomputable def gain (K T : Bundle R) := price T - H T K.val

variable (T K L : Bundle R) (B : List J)

theorem minimum : Opt R B T.val (H T B) := (has_opt T B).choose_spec

theorem dag_minimum : DagOpt R T.val (price T) :=
  (optimum_iff _ _ _).mp (minimum T [])

theorem available : H T (T.val ++ B) = 0 :=
  Nat.eq_zero_of_le_zero ((minimum T _).2 0 (.done (by simp)))

theorem self : H T T.val = 0 := by simpa using available T []

theorem no_more {A D : List J} (sub : A ⊆ D) : H T D ≤ H T A :=
  (minimum T D).2 _ (weaken (minimum T A).1 sub)

theorem triangle : H T B ≤ H K B + H T K.val :=
  (minimum T B).2 _ (paste (minimum K B).1 (minimum T _).1)

theorem conditional_triangle : H T B ≤ H K B + H T (K.val ++ B) :=
  (minimum T B).2 _ (paste (retain (minimum K B).1 (List.Subset.refl B)) (minimum T _).1)

/-- The following two equalities ensure that no natural-number subtraction
truncates a negative result. -/
theorem marginal_exact (D : List J) :
    H T (D ++ B) + marginal T D B = H T B :=
  Nat.add_sub_of_le (no_more T (by simp))

theorem gain_exact : H T K.val + gain K T = price T :=
  Nat.add_sub_of_le (no_more T (by simp))

theorem bounds : 0 ≤ gain K T ∧ gain K T ≤ price K ∧ gain K T ≤ price T := by
  have a : price T ≤ price K + H T K.val := triangle T K []
  have b := gain_exact T K
  omega

/-- The size of a portable library bounds even its marginal value in any
pre-existing context, with the tighter context-dependent construction cost. -/
theorem conditional_bounds : marginal T K.val B ≤ H K B := by
  have a := conditional_triangle T K B
  have b := marginal_exact T B K.val
  omega

theorem chain (D E : List J) :
    marginal T (E ++ D) B = marginal T D B + marginal T E (D ++ B) := by
  have u := marginal_exact T B D
  have v := marginal_exact T (D ++ B) E
  have w := marginal_exact T B (E ++ D)
  rw [List.append_assoc] at w
  omega

theorem full_value_iff :
    gain K T = price K ↔ price T = price K + H T K.val := by
  have := gain_exact T K
  omega

theorem self_gain : gain K K = price K := by simp [gain,self]

theorem max_drop :
    (∀ Q : Bundle R, gain K Q ≤ price K) ∧ gain K K = price K :=
  ⟨fun Q => (bounds Q K).2.1,self_gain K⟩

theorem conditional_max_drop :
    (∀ Q : Bundle R, marginal Q K.val B ≤ H K B) ∧ marginal K K.val B = H K B :=
  ⟨fun Q => conditional_bounds Q K B,by simp [marginal,available]⟩

/-! ## An exact isometry for profiles of costs and gains -/

noncomputable def dist (K L : Bundle R) := max (H K L.val) (H L K.val)

def gap (a b : Nat) := max (a-b) (b-a)

theorem gap_bound : gap (H T K.val) (H T L.val) ≤ dist K L := by
  have a := triangle T L K.val
  have b := triangle T K L.val
  unfold gap dist
  omega

theorem gap_gain : gap (gain K T) (gain L T) = gap (H T K.val) (H T L.val) := by
  have a := gain_exact T K
  have b := gain_exact T L
  unfold gap
  omega

theorem isometry :
    (∀ Q : Bundle R, gap (H Q K.val) (H Q L.val) ≤ dist K L) ∧
    (∃ Q : Bundle R, gap (H Q K.val) (H Q L.val) = dist K L) := by
  refine ⟨fun Q => gap_bound Q K L,?_⟩
  by_cases e : H K L.val ≤ H L K.val
  · exact ⟨L,by rw [self]; unfold gap dist; omega⟩
  · exact ⟨K,by rw [self]; unfold gap dist; omega⟩

theorem gain_isometry :
    (∀ Q : Bundle R, gap (gain K Q) (gain L Q) ≤ dist K L) ∧
    (∃ Q : Bundle R, gap (gain K Q) (gain L Q) = dist K L) := by
  obtain ⟨h, Q, hQ⟩ := isometry K L
  exact ⟨fun Q => by rw [gap_gain]; exact h Q, Q, by rw [gap_gain]; exact hQ⟩

/-- Equality is an equivalence of available sets of judgments. -/
theorem zero_iff : H T B = 0 ↔ T.val ⊆ B := by
  constructor
  · intro e
    have w := (minimum T B).1
    rw [e] at w
    cases w with
    | done sub => exact sub
  · exact fun h => Nat.eq_zero_of_le_zero ((minimum T B).2 0 (.done h))

theorem same_profile :
    (∀ Q : Bundle R, gain K Q = gain L Q) ↔ K.val ⊆ L.val ∧ L.val ⊆ K.val := by
  constructor
  · intro all
    have a := gain_exact K L
    have b := gain_exact L K
    rw [← all K,self_gain] at a
    rw [all L,self_gain] at b
    exact ⟨(zero_iff K _).mp (by omega),(zero_iff L _).mp (by omega)⟩
  · rintro ⟨kl,lk⟩ Q
    have a := no_more Q kl
    have b := no_more Q lk
    simp [gain,Nat.le_antisymm a b]

#print axioms dag_minimum
#print axioms gain_exact
#print axioms bounds
#print axioms conditional_bounds
#print axioms chain
#print axioms full_value_iff
#print axioms max_drop
#print axioms conditional_max_drop
#print axioms isometry
#print axioms gain_isometry
#print axioms same_profile
end KnowledgeValue

/-! ## Exact remaining cost as a potential along legal unit-cost steps
The log below counts only lines actually added to the working state.
Candidate generation, trials outside the state, and computation of H are
separate resources. No computable procedure for evaluating H is assumed.
-/
namespace KnowledgeValue
open KnowledgeCut ProofDag
variable {J : Type} {R : Rules J} {B ps : List J} {x : J} {n w : Nat}
variable (T : Bundle R)

/-- The exact remaining proof cost either stays flat or drops by one. -/
theorem unit_drop (havePs : ps ⊆ B) (rule : R ps x) :
    H T B = H T (x::B) ∨ H T B = H T (x::B) + 1 := by
  have a : H T (x::B) ≤ H T B := no_more T (by simp)
  have b : H T B ≤ H T (x::B) + 1 :=
    (minimum T B).2 _ (.line havePs rule (minimum T _).1)
  omega

/-- A specified legal first step begins a shortest proof precisely when
the exact potential drops by one. -/
theorem optimal_first (havePs : ps ⊆ B) (rule : R ps x) :
    H T B = H T (x::B) + 1 ↔
      ∃ m, ProofDag.Seq R (x::B) T.val m ∧ m+1 = H T B := by
  constructor
  · intro e
    exact ⟨_,(minimum T _).1,e.symm⟩
  · rintro ⟨m,h,e⟩
    have a := (minimum T _).2 _ h
    have b := unit_drop T havePs rule
    omega

/-- When there is still work to do, an improving legal action exists. -/
theorem descent (pos : 0 < H T B) :
    ∃ ps x, ps ⊆ B ∧ R ps x ∧ H T B = H T (x::B)+1 := by
  have u := (minimum T B).1
  generalize e : H T B = n at u
  cases u with
  | done => omega
  | line sub rule tail =>
    exact ⟨_,_,sub,rule,e.symm.trans ((optimal_first T sub rule).mpr ⟨_,tail,e.symm⟩)⟩

/-- 'flat' is the number of accepted proof lines that fail to decrease H. -/
inductive Trace (T : Bundle R) : List J → Nat → Nat → Prop where
  | done {G} : T.val ⊆ G → Trace T G 0 0
  | line {G ps x m flat} : ps ⊆ G → R ps x → Trace T (x::G) m flat →
      Trace T G (m+1) (flat + if H T G = H T (x::G) then 1 else 0)

theorem count_trace (p : ProofDag.Seq R B T.val n) :
    ∃ flat, Trace T B n flat := by
  generalize e : T.val = goals at p
  induction p with
  | done sub => exact ⟨_,.done (by rwa [e])⟩
  | line sub rule _ ih =>
    obtain ⟨_,t⟩ := ih e
    exact ⟨_,.line sub rule t⟩

theorem trace_exact (p : Trace T B n w) :
    ProofDag.Seq R B T.val n ∧ n = H T B + w := by
  induction p with
  | done h => exact ⟨.done h,by rw [(zero_iff T _).mpr h]⟩
  | line sub rule _ ih =>
    refine ⟨.line sub rule ih.1,?_⟩
    have := unit_drop T sub rule
    split <;> omega

theorem all_decreasing (p : Trace T B n w) :
    Opt R B T.val n ↔ w = 0 := by
  obtain ⟨_,e⟩ := trace_exact T p
  constructor
  · intro opt
    have := opt.2 _ (minimum T B).1
    omega
  · intro z
    rw [e,z,Nat.add_zero]
    exact minimum T B

#print axioms unit_drop
#print axioms optimal_first
#print axioms descent
#print axioms count_trace
#print axioms trace_exact
#print axioms all_decreasing
end KnowledgeValue

/-! A finite family of tasks. A common library can be charged once, then
each task solved separately. The best net saving is exactly the cost
difference between isolated certificates and a joint proof DAG. -/
namespace KnowledgeValue
open ProofDag KnowledgeCut
variable {J : Type} {R : Rules J}

def targets (ts : List (Bundle R)) := ts.flatMap (fun t => t.val)
noncomputable def separate (ts : List (Bundle R)) (B : List J) :=
  (ts.map (fun t => H t B)).sum
noncomputable def gains (ts : List (Bundle R)) (K : Bundle R) :=
  (ts.map (gain K)).sum

theorem run_separately (ts : List (Bundle R)) (B : List J) :
    ProofDag.Seq R B (targets ts) (separate ts B) := by
  induction ts with
  | nil => exact .done (by simp [targets])
  | cons t ts ih =>
    have a := retain (minimum t B).1 (List.Subset.refl B)
    have b : ProofDag.Seq R (t.val ++ B) (targets ts) (separate ts B) :=
      weaken ih (by simp)
    have c := retain b (K:=t.val) (by simp)
    have swap : t.val ++ targets ts ⊆ targets ts ++ t.val := by
      intro x hx
      exact List.mem_append.mpr (List.mem_append.mp hx).symm
    have move : ∀ {G U V : List J} {n}, ProofDag.Seq R G U n → V ⊆ U →
        ProofDag.Seq R G V n := by
      intro G U V n p
      induction p with
      | done H => exact fun sub => .done (List.Subset.trans sub H)
      | line h s _ rec => exact fun sub => .line h s (rec sub)
    simpa [targets,separate] using paste a (move c swap)

noncomputable def joint (ts : List (Bundle R)) : Bundle R :=
  ⟨targets ts,_,run_separately ts []⟩

theorem ledger (ts : List (Bundle R)) (K : Bundle R) :
    separate ts K.val + gains ts K = separate ts [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have e := gain_exact t K
    unfold price at e
    simp only [separate,gains,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem joint_upper (ts : List (Bundle R)) (K : Bundle R) :
    price (joint ts) ≤ price K + separate ts K.val :=
  (minimum (joint ts) []).2 _ (paste (minimum K []).1 (run_separately ts K.val))

theorem shared_savings (ts : List (Bundle R)) :
    (∀ K : Bundle R,
      gains ts K + price (joint ts) ≤ separate ts [] + price K) ∧
    (∃ K : Bundle R,
      gains ts K + price (joint ts) = separate ts [] + price K) := by
  constructor
  · intro K
    have := ledger ts K
    have := joint_upper ts K
    omega
  · refine ⟨joint ts,?_⟩
    have all : ∀ us : List (Bundle R), targets us ⊆ (joint ts).val →
        separate us (joint ts).val = 0 := by
      intro us
      induction us with
      | nil => exact fun _ => rfl
      | cons t us ih =>
        intro h
        have h1 : t.val ⊆ (joint ts).val := fun {_} hx =>
          h (List.mem_append.mpr (.inl hx) : _ ∈ t.val ++ targets us)
        have h2 : targets us ⊆ (joint ts).val := fun {_} hx =>
          h (List.mem_append.mpr (.inr hx) : _ ∈ t.val ++ targets us)
        change H t (joint ts).val + separate us (joint ts).val = 0
        rw [(zero_iff t _).mpr h1,ih h2]
    have e := ledger ts (joint ts)
    rw [all ts (List.Subset.refl _),Nat.zero_add] at e
    rw [e]

#print axioms run_separately
#print axioms ledger
#print axioms shared_savings
end KnowledgeValue

/-! Toy verification protocol. Every board example is an independently
certified witness. At a fresh input, old witnesses do not shorten the
shortest certificate. What can be inferred about a witness by the searcher
is a different question, outside this certificate theorem. -/
namespace Board
open KnowledgeCut ProofDag
inductive Judgment (X Y : Type) where
  | witnessed : X → Y → Judgment X Y
  | solved : X → Judgment X Y
open Judgment
variable {X Y : Type}

inductive Verify (f : X → Y) : Rules (Judgment X Y) where
  | accept (x : X) : Verify f [] (witnessed x (f x))
  | close (x : X) (y : Y) : Verify f [witnessed x y] (solved x)

theorem fresh (f : X → Y) (x : X) (K : List (Judgment X Y))
    (noAnswer : solved x ∉ K) (noCert : ∀ y, witnessed x y ∉ K) :
    Opt (Verify f) K [solved x] 2 := by
  constructor
  · exact .line (by simp) (.accept x)
      (.line (by simp) (.close x (f x)) (.done (by simp)))
  · intro m p
    cases p with
    | done h => exact (noAnswer (h (by simp))).elim
    | @line _ _ ps z n h r q =>
      cases n with
      | succ n => omega
      | zero =>
        cases q with
        | done u =>
          have eq : solved x = z := (List.mem_cons.mp (u (by simp))).resolve_right noAnswer
          subst z
          cases r with
          | close x y => exact (noCert y (h (by simp))).elim

#print axioms fresh
end Board

/-! ## When does a learned score select an optimal step?
The predicted scores are integers in scale m. Only two one-sided errors
are needed. A descending competitor must occur in the candidate set. -/
namespace KnowledgeValue
open ProofDag KnowledgeCut
variable {J : Type} {R : Rules J} {B ps qs : List J} {x y : J}

theorem approx_choice (T : Bundle R) (px : ps ⊆ B) (rx : R ps x)
    (_py : qs ⊆ B) (_ry : R qs y)
    (competitor : H T B = H T (y::B)+1)
    (m e sx sy : Nat) (accurate : 2*e < m)
    (chosen : sx ≤ sy)
    (low : m*H T (x::B) ≤ sx+e) (high : sy ≤ m*H T (y::B)+e) :
    H T B = H T (x::B)+1 := by
  rcases unit_drop T px rx with flat|down
  · have eq : H T (x::B) = H T (y::B)+1 := by omega
    rw [eq,Nat.mul_succ] at low
    omega
  · exact down

#print axioms approx_choice
end KnowledgeValue
