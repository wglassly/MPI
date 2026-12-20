import MPI.ProofDag

/-!
Knowledge portfolios are simultaneous targets. An interface retains all
judgments named by K. A reference to an already constructed judgment costs
zero; invoking an inference or instantiating a theorem costs one rule.
We also check the variant where importing a known fact costs one more node.
-/
namespace KnowledgeCut
open ProofDag

variable {J : Type} {R S : Rules J} {G K T : List J} {n m i k : Nat}

def Opt (R : Rules J) (G T : List J) (n : Nat) :=
  ProofDag.Seq R G T n ∧ ∀ m, ProofDag.Seq R G T m → n ≤ m

def Fits (R : Rules J) (G T : List J) (n : Nat) :=
  ∃ m, ProofDag.Seq R G T m ∧ m ≤ n

theorem weaken (p : ProofDag.Seq R G T n) (sub : G ⊆ K) : ProofDag.Seq R K T n := by
  induction p generalizing K with
  | done h => exact .done (List.Subset.trans h sub)
  | line h r _ ih =>
    exact .line (List.Subset.trans h sub) r (ih (List.cons_subset_cons _ sub))

theorem paste (p : ProofDag.Seq R G K n) (q : ProofDag.Seq R K T m) :
    ProofDag.Seq R G T (n+m) := by
  induction p with
  | done h => rw [Nat.zero_add]; exact weaken q h
  | line h r _ ih => rw [Nat.succ_add]; exact .line h r (ih q)

/-- For any given run and arbitrary split point, retain the actual state.
Both sides have exactly the indicated costs. -/
theorem split (p : ProofDag.Seq R G T n) (le : i ≤ n) :
    ∃ K, ProofDag.Seq R G K i ∧ ProofDag.Seq R K T (n-i) := by
  induction p generalizing i with
  | @done G T h =>
    have : i = 0 := by omega
    subst i
    exact ⟨G,.done (List.Subset.refl _),.done h⟩
  | @line G T ps x n h r q ih =>
    cases i with
    | zero => exact ⟨G,.done (List.Subset.refl _),.line h r q⟩
    | succ i =>
      obtain ⟨K,a,b⟩ := ih (i:=i) (by omega)
      exact ⟨K,.line h r a,by simpa using b⟩

/-- Strengthening of elimination of a paid initial library. Even when i is
prescribed, a minimum proof factors through a jointly optimal interface. -/
theorem optimal_cut (p : Opt R G T n) (le : i ≤ n) :
    ∃ K, Opt R G K i ∧ Opt R K T (n-i) := by
  obtain ⟨K,a,b⟩ := split p.1 le
  refine ⟨K,⟨a,?_⟩,⟨b,?_⟩⟩
  · intro j u
    have := p.2 _ (paste u b)
    omega
  · intro j u
    have := p.2 _ (paste a u)
    omega

theorem cut_lower (p : Opt R G T n)
    (a : ProofDag.Seq R G K i) (b : ProofDag.Seq R K T m) : n ≤ i+m :=
  p.2 _ (paste a b)

theorem eliminate (R : Rules J) (T : List J) (n : Nat) :
    Fits R [] T n ↔ ∃ K a b, ProofDag.Seq R [] K a ∧ ProofDag.Seq R K T b ∧ a+b ≤ n := by
  constructor
  · rintro ⟨m,q,h⟩
    exact ⟨[],0,m,.done (by simp),q,by omega⟩
  · rintro ⟨_,_,_,p,q,h⟩
    exact ⟨_,paste p q,h⟩

/-- Allow an explicitly charged nullary import of a fact in K.
This does not grant new schematic instantiation or a stronger verifier. -/
def Import (R : Rules J) (K : List J) : Rules J :=
  fun ps x => R ps x ∨ (ps = [] ∧ x ∈ K)

theorem remove_import (p : ProofDag.Seq (Import R K) G T n) :
    Fits R (G++K) T n := by
  induction p with
  | done h => exact ⟨0,.done (List.Subset.trans h (by simp)),Nat.le_refl _⟩
  | @line G T ps x n h s _ ih =>
    obtain ⟨j,p,le⟩ := ih
    rcases s with orig | ⟨_,hx⟩
    · have sub : ps ⊆ G++K := List.Subset.trans h (by simp)
      exact ⟨_,.line sub orig p,by omega⟩
    · have sub : (x::G)++K ⊆ G++K := by
        rw [List.cons_append]
        exact List.cons_subset.mpr ⟨List.mem_append.mpr (.inr hx),List.Subset.refl _⟩
      exact ⟨_,weaken p sub,by omega⟩

theorem add_import (p : ProofDag.Seq R G T n) :
    ProofDag.Seq (Import R K) G T n := by
  induction p with
  | done h => exact .done h
  | line h s _ ih => exact .line h (Or.inl s) ih

theorem paid_eliminate (R : Rules J) (T : List J) (n : Nat) :
    Fits R [] T n ↔
    ∃ K a b, ProofDag.Seq R [] K a ∧ ProofDag.Seq (Import R K) [] T b ∧ a+b ≤ n := by
  constructor
  · rintro ⟨m,q,h⟩
    exact ⟨[],0,m,.done (by simp),add_import q,by omega⟩
  · rintro ⟨K,a,b,p,q,h⟩
    obtain ⟨j,w,le⟩ := remove_import q
    exact ⟨_,paste p w,by omega⟩

/-- Every one-step inference of R can be compiled in S for at most k. -/
def Local (R S : Rules J) (k : Nat) :=
  ∀ ps x, R ps x → Fits S ps [x] k

theorem retain (p : ProofDag.Seq R G T n) (sub : K ⊆ G) :
    ProofDag.Seq R G (T ++ K) n := by
  induction p with
  | done h =>
    apply ProofDag.Seq.done
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h' => h h') (fun h' => sub h')
  | line h r _ ih => exact .line h r (ih (List.subset_cons_of_subset _ sub))

theorem simulate (sim : Local R S k) (p : ProofDag.Seq R G T n) :
    Fits S G T (k*n) := by
  induction p with
  | done h => exact ⟨0,.done h,by simp⟩
  | @line G T ps x n h s _ ih =>
    obtain ⟨a,u,ha⟩ := sim ps x s
    obtain ⟨b,v,hb⟩ := ih
    have build : ProofDag.Seq S G (x::G) a := retain (weaken u h) (List.Subset.refl _)
    exact ⟨_,paste build v,by rw [Nat.mul_succ]; omega⟩

/-- The worst uniform multiplicative overhead on arbitrary libraries and
target sets is pinned down by individual rule instances, including axioms. -/
theorem sharp (R S : Rules J) (k : Nat) :
    Local R S k ↔ ∀ G T n, ProofDag.Seq R G T n → Fits S G T (k*n) := by
  constructor
  · exact fun sim _ _ _ p => simulate sim p
  · intro all ps x r
    have p : ProofDag.Seq R ps [x] 1 :=
      .line (List.Subset.refl _) r (.done (by simp))
    simpa using all ps [x] 1 p

#print axioms paste
#print axioms split
#print axioms optimal_cut
#print axioms cut_lower
#print axioms eliminate
#print axioms paid_eliminate
#print axioms sharp
end KnowledgeCut

/-!
Two systems with one common axiom and four local rules each. Only the name
of the premise predicate of the last rule changes. Each counter is unary.
All judgments are provable. Their exact proof costs have an unbounded ratio.
-/
namespace LocalRules
open KnowledgeCut ProofDag

inductive Fact where
  | A (x y : Nat)
  | B (x y : Nat)
  deriving DecidableEq
open Fact

def gate (fast : Bool) (n : Nat) := if fast then A n 0 else B n 0

inductive Step (fast : Bool) : Rules Fact where
  | initial : Step fast [] (A 0 0)
  | sweep (x y : Nat) : Step fast [A (x+1) y] (A x (y+1))
  | turn (y : Nat) : Step fast [A 0 y] (B 0 y)
  | back (x y : Nat) : Step fast [B x (y+1)] (B (x+1) y)
  | advance (n : Nat) : Step fast [gate fast n] (A (n+1) 0)

def cost (fast : Bool) (n : Nat) :=
  if fast then n+1 else n*(n+1)+1

def rank (fast : Bool) : Fact → Nat
  | A x y => cost fast (x+y)+y
  | B x y => cost fast (x+y)+(x+y)+1+x

variable {f : Bool} {p q : Fact} {G T ps : List Fact} {k n : Nat}

theorem advance_cost (f : Bool) (n : Nat) :
    cost f (n+1) = rank f (gate f n)+1 := by
  cases f
  · simp only [gate, Bool.false_eq_true,if_false,rank,cost,Nat.add_zero,
      Nat.succ_mul,Nat.mul_succ]
    omega
  · simp [gate,rank,cost]

theorem step_bound (h : Step f ps q) (seen : ∀ x ∈ ps, rank f x ≤ k) :
    rank f q ≤ k+1 := by
  cases h with
  | initial => cases f <;> simp [rank,cost]
  | sweep x y =>
    have z := seen _ List.mem_cons_self
    simp only [rank,show x+1+y=x+(y+1) by omega] at z ⊢
    omega
  | turn y =>
    have z := seen _ List.mem_cons_self
    simp only [rank] at z ⊢
    omega
  | back x y =>
    have z := seen _ List.mem_cons_self
    simp only [rank,show x+1+y=x+(y+1) by omega] at z ⊢
    omega
  | advance i =>
    have z := seen _ List.mem_cons_self
    rw [rank,Nat.add_zero,Nat.add_zero,advance_cost]
    exact Nat.succ_le_succ z

theorem bound (h : ProofDag.Seq (Step f) G T n) (old : ∀ x ∈ G, rank f x ≤ k) :
    ∀ x ∈ T, rank f x ≤ k+n := by
  induction h generalizing k with
  | done sub => exact fun x hx => old x (sub hx)
  | line sub r _ ih =>
    have add := step_bound r (k:=k) (fun x hx => old x (sub hx))
    intro x hx
    rw [← Nat.add_assoc, Nat.add_right_comm k _ 1]
    apply ih _ x hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact add
    · exact Nat.le.step (old y hy)

def Reached (f : Bool) (p : Fact) := ProofDag.Seq (Step f) [] [p] (rank f p)

theorem one_more (u : Reached f p) (s : Step f [p] q)
    (e : rank f q = rank f p + 1) : Reached f q := by
  have v : ProofDag.Seq (Step f) [p] [q] 1 :=
    .line (List.Subset.refl _) s (.done (by simp))
  unfold Reached
  rw [e]
  exact paste u v

theorem across (x y : Nat) (h : Reached f (A (x+y) 0)) : Reached f (A x y) := by
  induction y generalizing x with
  | zero => exact h
  | succ y ih =>
    have eq : x+(y+1) = (x+1)+y := by omega
    rw [eq] at h
    exact one_more (ih (x+1) h) (.sweep x y) (by simp only [rank,eq];omega)

theorem return_row (x y : Nat) (h : Reached f (A (x+y) 0)) : Reached f (B x y) := by
  induction x generalizing y with
  | zero => exact one_more (across _ _ h) (.turn y) (by simp [rank])
  | succ x ih =>
    have eq : (x+1)+y = x+(y+1) := by omega
    rw [eq] at h
    exact one_more (ih (y+1) h) (.back x y) (by simp only [rank,eq];omega)

theorem row_start (f : Bool) (n : Nat) : Reached f (A n 0) := by
  induction n with
  | zero =>
    unfold Reached
    rw [show rank f (A 0 0) = 1 by cases f <;> rfl]
    exact .line (by simp) .initial (.done (by simp))
  | succ n ih =>
    have old : Reached f (gate f n) := by
      cases f with
      | false => exact return_row n 0 ih
      | true => exact ih
    exact one_more old (.advance n) (by simp only [rank,Nat.add_zero,advance_cost])

theorem precise (f : Bool) (p : Fact) : Opt (Step f) [] [p] (rank f p) := by
  constructor
  · cases p with
    | A x y => exact across _ _ (row_start f _)
    | B x y => exact return_row _ _ (row_start f _)
  · intro m h
    simpa using bound h (k:=0) (by simp) p (by simp)

theorem same_theorems (p : Fact) :
    (∃ n, DagCost (Step true) [p] n) ↔ (∃ n, DagCost (Step false) [p] n) :=
  ⟨fun _ => ⟨_,toDag (precise false p).1⟩,fun _ => ⟨_,toDag (precise true p).1⟩⟩

theorem cheap (n : Nat) : Opt (Step true) [] [A n 0] (n+1) := by
  simpa [rank,cost] using precise true (A n 0)

theorem expensive (n : Nat) : Opt (Step false) [] [A n 0] (n*(n+1)+1) := by
  simpa [rank,cost] using precise false (A n 0)

theorem unbounded (k c : Nat) :
    ∃ n, ¬ Fits (Step false) [] [A n 0] (k*(n+1)+c) := by
  let n := k+(c+1)
  refine ⟨n,?_⟩
  rintro ⟨m,h,le⟩
  have low := (expensive n).2 m h
  have e : n*(n+1) = k*(n+1)+(c+1)*(n+1) := Nat.add_mul k (c+1) (n+1)
  have pos : c+1 ≤ (c+1)*(n+1) := by rw [Nat.mul_succ]; omega
  omega

theorem no_constant_compiler (k : Nat) : ¬ Local (Step true) (Step false) k := by
  intro sim
  obtain ⟨n,hn⟩ := unbounded k 0
  exact hn (simulate sim (cheap n).1)

#print axioms precise
#print axioms same_theorems
#print axioms cheap
#print axioms expensive
#print axioms unbounded
#print axioms no_constant_compiler
end LocalRules

/-!
Two levels of unit operations. Lower-level construction lines build
the reusable resources (rules, axiom schemata, verified code). An object
inference has an explicit list of required resources and object premises.
Preparation never depends on object deductions. Every interleaved proof
can be separated into two phases with EXACTLY the same total cost.
-/
namespace PaidBasis
open ProofDag KnowledgeCut

abbrev Interface (M J : Type) := List M → List J → J → Prop

variable {M J : Type} {B : Rules M} {I : Interface M J}

inductive System (B : Rules M) (I : Interface M J) : Rules (M ⊕ J) where
  | prepare {ps x} : B ps x →
      System B I (ps.map Sum.inl) (.inl x)
  | invoke {need ps x} : I need ps x →
      System B I (need.map Sum.inl ++ ps.map Sum.inr) (.inr x)

def Active (I : Interface M J) (K : List M) : Rules J :=
  fun ps x => ∃ need, need ⊆ K ∧ I need ps x

variable {K U : List M} {G T : List J} {W : List (M ⊕ J)} {n a b : Nat}

def Supports (W : List (M ⊕ J)) (U : List M) (G : List J) : Prop :=
  (∀ x, Sum.inl x ∈ W → x ∈ U) ∧ (∀ y, Sum.inr y ∈ W → y ∈ G)

private theorem separateAux (p : ProofDag.Seq (System B I) W (T.map Sum.inr) n)
    (w : Supports W U G) :
    ∃ K a b, U ⊆ K ∧ ProofDag.Seq B U K a ∧
      ProofDag.Seq (Active I K) G T b ∧ a+b=n := by
  generalize eq : T.map (@Sum.inr M J) = Z at p
  induction p generalizing U G with
  | @done W Z out =>
    refine ⟨U,0,0,List.Subset.refl _,.done (List.Subset.refl _),.done ?_,rfl⟩
    subst Z
    intro y hy
    exact w.2 y (out (List.mem_map.mpr ⟨_,hy,rfl⟩))
  | @line W Z ps x n used step _ ih =>
    cases step with
    | @prepare req m h =>
      have ok : req ⊆ U := fun {_} hx =>
        w.1 _ (used (List.mem_map.mpr ⟨_,hx,rfl⟩))
      have ext : Supports (.inl m::W) (m::U) G := by
        constructor
        · intro z hz
          rcases List.mem_cons.mp hz with e|old
          · exact List.mem_cons.mpr (.inl (Sum.inl.inj e))
          · exact List.mem_cons_of_mem _ (w.1 _ old)
        · intro z hz
          exact w.2 z (List.mem_cons.mp hz |>.resolve_left (by simp))
      obtain ⟨K,a,b,sub,u,v,e⟩ := ih ext eq
      exact ⟨K,_,_,fun {_} hx => sub (List.mem_cons_of_mem _ hx),.line ok h u,v,by omega⟩
    | @invoke req ins z h =>
      have need : req ⊆ U := fun {_} hx =>
        w.1 _ (used (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hx,rfl⟩))))
      have ok : ins ⊆ G := fun {_} hx =>
        w.2 _ (used (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hx,rfl⟩))))
      have ext : Supports (.inr z::W) U (z::G) := by
        constructor
        · intro x hx
          exact w.1 x (List.mem_cons.mp hx |>.resolve_left (by simp))
        · intro x hx
          rcases List.mem_cons.mp hx with e|old
          · exact List.mem_cons.mpr (.inl (Sum.inr.inj e))
          · exact List.mem_cons_of_mem _ (w.2 _ old)
      obtain ⟨K,a,b,sub,u,v,e⟩ := ih ext eq
      exact ⟨K,_,_,sub,u,.line ok ⟨req,List.Subset.trans need sub,h⟩ v,by omega⟩

private theorem assemble (h : ProofDag.Seq B U K a) :
    ProofDag.Seq (System B I) (U.map Sum.inl) (K.map Sum.inl) a := by
  induction h with
  | done sub => exact .done (List.map_subset _ sub)
  | line sub app _ ih => exact .line (List.map_subset _ sub) (.prepare app) ih

private theorem execute (h : ProofDag.Seq (Active I K) G T b)
    (u : K.map Sum.inl ⊆ W) (v : G.map Sum.inr ⊆ W) :
    ProofDag.Seq (System B I) W (T.map Sum.inr) b := by
  induction h generalizing W with
  | done sub => exact .done (List.Subset.trans (List.map_subset _ sub) v)
  | line sub app _ ih =>
    obtain ⟨req,inc,ok⟩ := app
    apply ProofDag.Seq.line _ (.invoke ok)
    · exact ih (List.subset_cons_of_subset _ u) (List.cons_subset_cons _ v)
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact u (List.map_subset _ inc h)
      · exact v (List.map_subset _ sub h)

theorem two_phase (B : Rules M) (I : Interface M J) (T : List J) (n : Nat) :
    ProofDag.Seq (System B I) [] (T.map Sum.inr) n ↔
    ∃ K a b, ProofDag.Seq B [] K a ∧ ProofDag.Seq (Active I K) [] T b ∧ a+b=n := by
  constructor
  · intro p
    obtain ⟨K,a,b,_,u,v,e⟩ := separateAux p (U:=[]) (G:=[]) (by simp [Supports])
    exact ⟨K,a,b,u,v,e⟩
  · rintro ⟨K,a,b,u,v,rfl⟩
    exact paste (assemble u) (execute v (List.Subset.refl _) (by simp))

theorem two_phase_DAG (B : Rules M) (I : Interface M J) (T : List J) (n : Nat) :
    DagCost (System B I) (T.map Sum.inr) n ↔
    ∃ K a b, DagCost B K a ∧ DagCost (Active I K) T b ∧ a+b=n := by
  simp only [← exact_spectrum, two_phase]

#print axioms two_phase
#print axioms two_phase_DAG
end PaidBasis

/-!
Canonical ground hyperedges for the profile of costs over ALL contexts.
Lists are compared extensionally as available inputs. A repeated use of
one fact in several slots needs only one producer. No new judgment symbols
are added when reducing a ground rule presentation.
-/
namespace Canonical
open ProofDag KnowledgeCut
variable {J : Type} {R S : Rules J} {G U T : List J} {x : J} {n : Nat}

def One (R : Rules J) (G : List J) (x : J) :=
  x ∈ G ∨ ∃ ps, ps ⊆ G ∧ R ps x

def Prime (R : Rules J) : Rules J := fun G x =>
  x ∉ G ∧ One R G x ∧ ∀ U, U ⊆ G → One R U x → G ⊆ U

theorem one_mono (h : One R G x) (sub : G ⊆ U) : One R U x := by
  rcases h with mem|⟨ps,w,z⟩
  · exact .inl (sub mem)
  · exact .inr ⟨_,List.Subset.trans w sub,z⟩

theorem one_iff (R : Rules J) (G : List J) (x : J) :
    One R G x ↔ Fits R G [x] 1 := by
  constructor
  · rintro (mem|⟨ps,w,z⟩)
    · exact ⟨0,.done (by simpa),by decide⟩
    · exact ⟨1,.line w z (.done (by simp)),Nat.le_refl _⟩
  · rintro ⟨a,p,le⟩
    cases p with
    | done sub => exact .inl (sub (by simp))
    | @line _ _ ps y k use r rest =>
      have e : k = 0 := by omega
      subst k
      cases rest with
      | done hz =>
        have u : x ∈ y::G := hz (by simp)
        rcases List.mem_cons.mp u with eq | old
        · exact .inr ⟨_,use,eq.symm ▸ r⟩
        · exact .inl old

/-- Every minimal support is literally present, modulo permutations
and repetitions, in every ground rule list with this one-step profile. -/
theorem necessary (h : Prime R G x) :
    ∃ ps, R ps x ∧ ps ⊆ G ∧ G ⊆ ps := by
  obtain ⟨ps,sub,r⟩ := h.2.1.resolve_left h.1
  exact ⟨ps,r,sub,h.2.2 _ sub (.inr ⟨ps,List.Subset.refl _,r⟩)⟩

theorem exists_prime (absent : x ∉ G) (h : One R G x) :
    ∃ U, U ⊆ G ∧ Prime R U x := by
  classical
  generalize he : G.length = k
  induction k using Nat.strongRecOn generalizing G with
  | ind k ih =>
    by_cases shrink : ∃ D, D ⊆ G ∧ One R D x ∧ ¬ G ⊆ D
    · obtain ⟨D,incl,v,small⟩ := shrink
      let L := G.filter (fun a => decide (a ∈ D))
      have lg : L ⊆ G := (List.filter_sublist).subset
      have dl : D ⊆ L := by
        intro a ha
        exact List.mem_filter.mpr ⟨incl ha,decide_eq_true ha⟩
      have lt : L.length < k := by
        have l : L.length ≤ G.length := List.length_filter_le _ _
        have ne : L.length ≠ G.length := by
          intro eq
          have same := List.length_filter_eq_length_iff.mp eq
          exact small (fun {_} hg => of_decide_eq_true (same _ hg))
        omega
      obtain ⟨U,sub,z⟩ := ih _ lt (G:=L) (fun m => absent (lg m)) (one_mono v dl) rfl
      exact ⟨U,List.Subset.trans sub lg,z⟩
    · refine ⟨G,List.Subset.refl _,absent,h,?_⟩
      intro D sub v
      apply Classical.byContradiction
      exact fun ne => shrink ⟨D,sub,v,ne⟩

theorem reduced (R : Rules J) (G : List J) (x : J) :
    One (Prime R) G x ↔ One R G x := by
  constructor
  · rintro (mem|⟨ps,sub,p⟩)
    · exact .inl mem
    · exact one_mono p.2.1 sub
  · intro h
    by_cases mem : x ∈ G
    · exact .inl mem
    · exact .inr (exists_prime mem h)

def Same (R S : Rules J) :=
  ∀ G T n, Fits R G T n ↔ Fits S G T n

theorem preserve (h : ∀ U x, One R U x → One S U x) (p : Fits R G T n) :
    Fits S G T n := by
  have sim : Local R S 1 := fun ps x r =>
    (one_iff _ _ _).mp (h _ _ (.inr ⟨ps,List.Subset.refl _,r⟩))
  obtain ⟨m,u,le⟩ := p
  obtain ⟨a,v,l⟩ := simulate sim u
  exact ⟨a,v,by omega⟩

theorem all_iff_one (R S : Rules J) :
    Same R S ↔ ∀ G x, One R G x ↔ One S G x := by
  constructor
  · intro h G x
    rw [one_iff,one_iff,h]
  · intro h G T n
    exact ⟨preserve (fun U x => (h U x).mp),preserve (fun U x => (h U x).mpr)⟩

theorem reduction_exact (R : Rules J) : Same (Prime R) R :=
  (all_iff_one _ _).mpr (reduced R)

theorem canonical (R S : Rules J) :
    Same R S ↔ ∀ G x, Prime R G x ↔ Prime S G x := by
  constructor
  · intro h G x
    have e := (all_iff_one R S).mp h
    simp only [Prime,e]
  · intro h
    have eq : Prime R = Prime S := funext (fun G => funext (fun x => propext (h G x)))
    apply (all_iff_one _ _).mpr
    intro G x
    rw [← reduced R, ← reduced S, eq]

theorem unavoidable (h : Same R S) (edge : Prime R G x) :
    ∃ ps, S ps x ∧ ps ⊆ G ∧ G ⊆ ps :=
  necessary (((canonical R S).mp h G x).mp edge)

#print axioms one_iff
#print axioms exists_prime
#print axioms reduction_exact
#print axioms canonical
#print axioms unavoidable
end Canonical
