import Std

/-!
# Exact certificate cost: sequential derivations and proof DAGs

J is a judgment, e.g. a sequent with scoped assumptions and an explicit
instantiation. R ps x validates one *paid* inference, including a nullary
axiom instance or a call to a previously certified theorem. Reusing the
result of a line as an input pointer is free. Any action that is meant to
cost one must be represented by a line, not an implicit side condition.
Results of lines persist. The order and multiplicity of premise slots matter.

G is a finite, *unordered* list of vertices with unique natural-number IDs.
The acyclicity criterion is the existence of an internal source in every
nonempty vertex subset. Neither the list order nor the IDs need to be
topological. A premise names both its producer ID and its judgment.
The goal list permits the empty family, one claim, or a shared portfolio.
Both models allow unused lines; a final section removes them at minimum cost.
-/

namespace ProofDag

abbrev Rules (J : Type) := List J → J → Prop
variable {J : Type} {R : Rules J} {Γ goals ps : List J} {x : J} {n m : Nat}

inductive Seq (R : Rules J) : List J → List J → Nat → Prop where
  | done {Γ goals} : goals ⊆ Γ → Seq R Γ goals 0
  | line {Γ goals ps x n} :
      ps ⊆ Γ → R ps x → Seq R (x::Γ) goals n → Seq R Γ goals (n+1)

structure Node (J : Type) where
  id : Nat
  refs : List (Nat × J)
  out : J

abbrev Graph (J : Type) := List (Node J)

def Node.signature (u : Node J) := (u.id,u.out)
def ids (G : Graph J) := G.map Node.id
def facts (G : Graph J) := G.map Node.out

def Acyclic (G : Graph J) : Prop :=
  ∀ s : List Nat, s ⊆ ids G → s ≠ [] →
    ∃ u ∈ G, u.id ∈ s ∧ ∀ p ∈ u.refs, p.1 ∉ s

structure Dag (R : Rules J) (G : Graph J) : Prop where
  unique : (ids G).Nodup
  valid : ∀ u ∈ G, R (u.refs.map Prod.snd) u.out
  links : ∀ u ∈ G, u.refs ⊆ G.map Node.signature
  acyclic : Acyclic G

def DagCost (R : Rules J) (goals : List J) (n : Nat) : Prop :=
  ∃ G : Graph J, Dag R G ∧ goals ⊆ facts G ∧ G.length = n

variable {G : Graph J}

/-! ## Topological scheduling by deleting a source of the remaining graph -/

private theorem uniqueNodes (l : Graph J) : (ids l).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, b.id = a.id → b = a := by
  induction l with
  | nil => simp
  | cons z zs rec =>
    intro nd a ha b hb eq
    obtain ⟨new,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (new (List.mem_map.mpr ⟨_,hb',eq⟩)).elim
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (new (List.mem_map.mpr ⟨_,ha',eq.symm⟩)).elim
      · exact rec tail _ ha' _ hb' eq

/-- The judgments at nodes already processed must be present in Γ. -/
private theorem schedule (d : Dag R G) (target : goals ⊆ facts G)
    (s : List Nat) (sub : s ⊆ ids G)
    (ready : ∀ u ∈ G, u.id ∉ s → u.out ∈ Γ) :
    Seq R Γ goals s.length := by
  generalize hsize : s.length = k
  induction k generalizing s Γ with
  | zero =>
    have hs : s = [] := List.length_eq_zero_iff.mp hsize
    apply Seq.done
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (target ha)
    exact ready u hu (by simp [hs])
  | succ k ih =>
    obtain ⟨u,hu,inside,source⟩ := d.acyclic s sub (by intro h; simp [h] at hsize)
    have known : u.refs.map Prod.snd ⊆ Γ := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (d.links u hu hp)
      exact ready v hv (source _ hp)
    apply Seq.line known (d.valid u hu)
    have same := uniqueNodes G d.unique u hu
    apply ih (s.erase u.id) (List.Subset.trans List.erase_subset sub)
    · intro v hv outside
      by_cases eq : v.id = u.id
      · rw [same v hv eq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ready v hv
          (fun mem => outside ((List.mem_erase_of_ne eq).mpr mem)))
    · rw [List.length_erase_of_mem inside,hsize]
      rfl

theorem toSeq (d : Dag R G) (target : goals ⊆ facts G) :
    Seq R [] goals G.length := by
  have h := schedule (Γ:=[]) d target (ids G) (List.Subset.refl _)
    (fun u hu contra => (contra (List.mem_map.mpr ⟨_,hu,rfl⟩)).elim)
  simpa [ids] using h

/-! ## Constructing a DAG from an ordered derivation -/

private theorem least_id (s : List Nat) (ne : s ≠ []) :
    ∃ i ∈ s, ∀ j ∈ s, i ≤ j := by
  induction s with
  | nil => contradiction
  | cons i is ih =>
    by_cases h : is = []
    · exact ⟨i,by simp,by simp [h]⟩
    obtain ⟨k,hk,lower⟩ := ih h
    by_cases c : i ≤ k
    · refine ⟨i,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Nat.le_refl _
      · exact Nat.le_trans c (lower _ hj)
    · refine ⟨k,List.mem_cons_of_mem _ hk,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · omega
      · exact lower _ hj

/-- Only used for graphs constructed in this direction. -/
private structure Numbered (R : Rules J) (G : Graph J) : Prop where
  unique : (ids G).Nodup
  valid : ∀ u ∈ G, R (u.refs.map Prod.snd) u.out
  links : ∀ u ∈ G, u.refs ⊆ G.map Node.signature
  below : ∀ u ∈ G, u.id < G.length
  earlier : ∀ u ∈ G, ∀ p ∈ u.refs, p.1 < u.id

private theorem Numbered.dag (d : Numbered R G) : Dag R G := by
  refine ⟨d.unique,d.valid,d.links,?_⟩
  intro s sub ne
  obtain ⟨i,hi,lower⟩ := least_id s ne
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (sub hi)
  exact ⟨u,hu,hi,fun p hp h => Nat.not_le_of_lt (d.earlier _ hu p hp) (lower _ h)⟩

private theorem pointers (h : ps ⊆ facts G) :
    ∃ slots : List (Nat × J), slots ⊆ G.map Node.signature ∧ slots.map Prod.snd = ps := by
  induction ps with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.cons_subset.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp first
    obtain ⟨rs,sub,rfl⟩ := ih rest
    exact ⟨u.signature::rs,List.cons_subset.mpr ⟨List.mem_map.mpr ⟨_,hu,rfl⟩,sub⟩,rfl⟩

private theorem Numbered.extend (d : Numbered R G) (known : ps ⊆ facts G)
    (ok : R ps x) : ∃ u : Node J, u.out = x ∧ Numbered R (u::G) := by
  obtain ⟨rs,sub,rfl⟩ := pointers known
  let u : Node J := ⟨G.length,rs,x⟩
  refine ⟨u,rfl,?_,?_,?_,?_,?_⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_,d.unique⟩
    intro h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    exact Nat.ne_of_lt (d.below z hz) eq
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ok
    · exact d.valid _ hv
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.subset_cons_of_subset _ sub
    · exact List.subset_cons_of_subset _ (d.links _ hv)
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (d.below _ hv)
  · intro v hv p hp
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (sub hp)
      exact d.below _ hw
    · exact d.earlier _ hv _ hp

private theorem compileAux (p : Seq R Γ goals n) (d : Numbered R G)
    (h : Γ ⊆ facts G) :
    ∃ E : Graph J, Numbered R E ∧ goals ⊆ facts E ∧ E.length = n + G.length := by
  induction p generalizing G with
  | done mem => exact ⟨G,d,List.Subset.trans mem h,by simp⟩
  | line known ok _ ih =>
    obtain ⟨u,eq,du⟩ := d.extend (List.Subset.trans known h) ok
    obtain ⟨e,de,goal,len⟩ := ih du (List.cons_subset.mpr
      ⟨List.mem_cons.mpr (.inl eq.symm),List.subset_cons_of_subset _ h⟩)
    exact ⟨e,de,goal,by rw [len,List.length_cons]; omega⟩

theorem toDag (p : Seq R [] goals n) : DagCost R goals n := by
  have d : Numbered R [] := by
    constructor <;> simp [ids]
  obtain ⟨g,dg,out,len⟩ := compileAux p d (List.Subset.refl _)
  exact ⟨g,dg.dag,out,by simpa using len⟩

theorem exact_spectrum (R : Rules J) (goals : List J) (n : Nat) :
    Seq R [] goals n ↔ DagCost R goals n := by
  constructor
  · exact toDag
  · rintro ⟨g,d,out,rfl⟩
    exact toSeq d out

/-! ## Minima and failure of derivability -/

def Minimizes (P : Nat → Prop) (n : Nat) := P n ∧ ∀ m, P m → n ≤ m

def SeqOpt (R : Rules J) (goals : List J) (n : Nat) :=
  Minimizes (Seq R [] goals) n

def DagOpt (R : Rules J) (goals : List J) (n : Nat) :=
  Minimizes (DagCost R goals) n

theorem optimum_iff (R : Rules J) (goals : List J) (n : Nat) :
    SeqOpt R goals n ↔ DagOpt R goals n := by
  simp only [SeqOpt,DagOpt,Minimizes,exact_spectrum]

theorem no_proof_iff (R : Rules J) (goals : List J) :
    (¬ ∃ n, Seq R [] goals n) ↔ (¬ ∃ n, DagCost R goals n) := by
  simp only [exact_spectrum]

theorem zero_iff (R : Rules J) (goals : List J) :
    DagCost R goals 0 ↔ goals = [] := by
  rw [← exact_spectrum]
  constructor
  · intro p
    cases p with
    | done sub => exact List.subset_nil.mp sub
  · rintro rfl
    exact .done (List.Subset.refl _)

private theorem least_witness {P : Nat → Prop} (p : ∃ n, P n) :
    ∃ n, Minimizes P n := by
  obtain ⟨k,hk⟩ := p
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases less : ∃ j, j < k ∧ P j
    · obtain ⟨j,lt,hj⟩ := less
      exact ih j lt hj
    · exact ⟨k,hk,fun j hj => Nat.le_of_not_gt (fun lt => less ⟨j,lt,hj⟩)⟩

theorem common_minimum (p : ∃ n, Seq R [] goals n) :
    ∃ n, SeqOpt R goals n ∧ DagOpt R goals n ∧
      ∀ m, (SeqOpt R goals m ∨ DagOpt R goals m) → m = n := by
  obtain ⟨n,h⟩ := least_witness p
  refine ⟨n,h,(optimum_iff _ _ _).mp h,?_⟩
  intro m hm
  have opt : SeqOpt R goals m := hm.elim id (optimum_iff _ _ _).mpr
  exact Nat.le_antisymm (opt.2 _ h.1) (h.2 _ opt.1)

/-! ## Every node in an optimal certificate feeds an output -/

/-- A path of zero or more edges from a node to a selected producer. -/
inductive Feeds (G roots : Graph J) : Node J → Prop where
  | out {u} : u ∈ roots → Feeds G roots u
  | use {u v} : v ∈ G → u.signature ∈ v.refs → Feeds G roots v → Feeds G roots u

private theorem Dag.keep (d : Dag R G) (keep : Node J → Bool)
    (closed : ∀ v ∈ G, keep v = true → ∀ u ∈ G, u.signature ∈ v.refs → keep u = true) :
    Dag R (G.filter keep) := by
  have sub : (G.filter keep).Sublist G := List.filter_sublist
  refine ⟨d.unique.sublist (sub.map _),fun v hv => d.valid _ (sub.subset hv),?_,?_⟩
  · intro v hv p hp
    obtain ⟨h,sel⟩ := List.mem_filter.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (d.links v h hp)
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,closed v h sel u hu hp⟩,rfl⟩
  · intro s ss ne
    obtain ⟨u,hu,inside,source⟩ :=
      d.acyclic s (List.Subset.trans ss (sub.map Node.id).subset) ne
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp (ss inside)
    have ev : v = u := uniqueNodes G d.unique u hu v (sub.subset hv) eq
    exact ⟨u, ev ▸ hv, inside, source⟩

/-- No unused vertices remain at the minimum, even if one freely chooses
among different producers of each demanded output. -/
theorem no_junk (d : Dag R G) (opt : DagOpt R goals G.length)
    {roots : Graph J} (sub : roots ⊆ G) (covers : goals ⊆ facts roots) :
    ∀ u ∈ G, Feeds G roots u := by
  classical
  let keep := fun u => decide (Feeds G roots u)
  have trimmed : Dag R (G.filter keep) := d.keep keep (by
    intro v hv sel u _ ref
    exact decide_eq_true (Feeds.use hv ref (of_decide_eq_true sel)))
  have allGoals : goals ⊆ facts (G.filter keep) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (covers ha)
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr
      ⟨sub hu,decide_eq_true (Feeds.out hu)⟩,rfl⟩
  have le := opt.2 _ ⟨_,trimmed,allGoals,rfl⟩
  have same := Nat.le_antisymm (List.length_filter_le keep G) le
  exact fun u hu => of_decide_eq_true (List.length_filter_eq_length_iff.mp same u hu)

/-- A one-goal optimum can be required to be a rooted DAG. -/
theorem single_rooted (h : SeqOpt R [x] n) :
    ∃ (g : Graph J) (r : Node J), Dag R g ∧ g.length = n ∧
      r ∈ g ∧ r.out = x ∧ ∀ u ∈ g, Feeds g [r] u := by
  have opt := (optimum_iff _ _ _).mp h
  obtain ⟨g,d,goal,rfl⟩ := opt.1
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp (goal (List.mem_singleton_self _))
  exact ⟨g,r,d,rfl,hr,eq,no_junk d opt
    (List.cons_subset.mpr ⟨hr,by simp⟩) (by simp [facts,eq])⟩

#print axioms toSeq
#print axioms toDag
#print axioms exact_spectrum
#print axioms optimum_iff
#print axioms no_proof_iff
#print axioms zero_iff
#print axioms common_minimum
#print axioms no_junk
#print axioms single_rooted

end ProofDag
