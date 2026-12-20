import Std

/-!
# Identifiability and discovery are separate quantities
Only the finite noiseless, uniform case. H indexes distinct target
functions (not syntactic descriptions). An observation D may include
an entire trace of examples. The learner is fixed before the target.
A timeout, abstention, or out-of-class result can be encoded as none.
-/
namespace DiscoveryEvidence
variable {H D : Type} [DecidableEq H] [DecidableEq D]

private def uniq : List D → List D
  | [] => []
  | d :: ds => if d ∈ uniq ds then uniq ds else d :: uniq ds

private theorem mem_uniq (z : D) (ds : List D) : z ∈ uniq ds ↔ z ∈ ds := by
  induction ds with
  | nil => simp [uniq]
  | cons d ds ih =>
    rw [uniq]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (by intro hz; subst z; exact (ih.mp h)) id⟩
    · simp [ih]

private theorem nd_uniq (ds : List D) : (uniq ds).Nodup := by
  induction ds with
  | nil => simp [uniq]
  | cons d ds ih =>
    rw [uniq]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

private theorem length_le {a b : List D} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp nd
    have hx : x ∈ b := sub (by simp)
    have rest : xs ⊆ b.erase x := by
      intro z hz
      have ne : z ≠ x := by intro e; subst z; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hz))
    have cut := ih hn rest
    rw [List.length_erase_of_mem hx] at cut
    have pos : b.length > 0 := by cases b <;> simp_all
    rw [List.length_cons]
    omega

def observations (hs : List H) (obs : H → D) := uniq (hs.map obs)

def hits (hs : List H) (obs : H → D) (a : D → Option H) :=
  hs.filter fun h => decide (a (obs h) = some h)

def solves (hs : List H) (obs : H → D) (a : D → Option H) (d : D) : Bool :=
  match a d with
  | none => false
  | some h => decide (h ∈ hs ∧ obs h = d)

def covered (hs : List H) (obs : H → D) (a : D → Option H) :=
  (observations hs obs).filter (solves hs obs a)

omit [DecidableEq H] in
theorem mem_observations (d : D) (hs : List H) (obs : H → D) :
    d ∈ observations hs obs ↔ ∃ h ∈ hs, obs h = d := by
  rw [observations, mem_uniq,List.mem_map]

omit [DecidableEq D] in
theorem mem_hits (h : H) (hs : List H) (obs : H → D) (a : D → Option H) :
    h ∈ hits hs obs a ↔ h ∈ hs ∧ a (obs h) = some h := by
  simp [hits]

theorem equal_images (hs : List H) (obs : H → D) (a : D → Option H) (d : D) :
    d ∈ (hits hs obs a).map obs ↔ d ∈ covered hs obs a := by
  rw [List.mem_map, covered, List.mem_filter]
  constructor
  · rintro ⟨h,hh,rfl⟩
    obtain ⟨hm,ha⟩ := (mem_hits _ _ _ _).mp hh
    exact ⟨(mem_observations _ _ _).mpr ⟨h,hm,rfl⟩,by simp [solves,ha,hm]⟩
  · rintro ⟨_,ha⟩
    unfold solves at ha
    cases e : a d with
    | none => simp [e] at ha
    | some h =>
      simp only [e,decide_eq_true_eq] at ha
      exact ⟨h,(mem_hits _ _ _ _).mpr ⟨ha.1, by rw [ha.2,e]⟩,ha.2⟩

omit [DecidableEq D] in
private theorem distinct_success {hs : List H} (nd : hs.Nodup)
    (obs : H → D) (a : D → Option H) : ((hits hs obs a).map obs).Nodup := by
  have h : (hits hs obs a).Nodup := nd.sublist List.filter_sublist
  have unique : ∀ x ∈ hits hs obs a, a (obs x) = some x :=
    fun x hx => ((mem_hits _ _ _ _).mp hx).2
  generalize hits hs obs a = l at *
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun y hy => unique y (List.mem_cons_of_mem _ hy))⟩
    intro z
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp z
    have u := unique y (List.mem_cons_of_mem _ hy)
    rw [eq,unique x (by simp)] at u
    exact notin ((Option.some.inj u).symm ▸ hy)

/-- Number of correctly recovered targets equals the number of
distinct observations on which a consistent index was returned. -/
theorem factor_count {hs : List H} (nd : hs.Nodup) (obs : H → D)
    (a : D → Option H) :
    (hits hs obs a).length = (covered hs obs a).length := by
  have hc : (covered hs obs a).Nodup :=
    (nd_uniq (hs.map obs)).sublist List.filter_sublist
  rw [← List.length_map (f := obs)]
  exact Nat.le_antisymm
    (length_le (distinct_success nd obs a) (fun {_} h => (equal_images _ _ _ _).mp h))
    (length_le hc (fun {_} h => (equal_images _ _ _ _).mpr h))

theorem ceiling {hs : List H} (nd : hs.Nodup) (obs : H → D)
    (a : D → Option H) :
    (hits hs obs a).length ≤ (observations hs obs).length := by
  rw [factor_count nd]
  exact List.length_filter_le _ _

theorem consistent_saturates {hs : List H} (nd : hs.Nodup) (obs : H → D)
    (a : D → Option H) (ok : ∀ d ∈ observations hs obs, solves hs obs a d) :
    (hits hs obs a).length = (observations hs obs).length := by
  rw [factor_count nd,covered,List.filter_eq_self.mpr ok]

def search (hs : List H) (obs : H → D) (d : D) :=
  hs.find? fun h => decide (obs h = d)

theorem attainable {hs : List H} (nd : hs.Nodup) (obs : H → D) :
    (hits hs obs (search hs obs)).length = (observations hs obs).length := by
  apply consistent_saturates nd
  intro d hd
  obtain ⟨h,hm,e⟩ := (mem_observations _ _ _).mp hd
  let f : H → Bool := fun x => decide (obs x = d)
  have ex : (hs.find? f).isSome :=
    List.find?_isSome.mpr ⟨h,hm,by simp [f,e]⟩
  unfold solves search
  cases eq : hs.find? f with
  | none => simp [eq] at ex
  | some y =>
    have hy := List.mem_of_find?_eq_some eq
    have he := List.find?_some eq
    simp [f] at he
    simp [hy,he]

#print axioms factor_count
#print axioms ceiling
#print axioms consistent_saturates
#print axioms attainable
end DiscoveryEvidence

/-! Second model: splitting two latent mechanisms by observing relations.
    Edge labels are indexed by the observed edges. The two colorings in the
    confounding lemma range over all vertices, not just chosen examples. -/
namespace RelationDiscovery
abbrev Coloring := Nat → Bool
abbrev Edges := List (Nat × Nat)

def label (b : Bool) (s : Coloring) (i j : Nat) := (s i ^^ s j) ^^ b

def bipartite (es : Edges) := ∃ t : Coloring, ∀ e ∈ es, t e.1 ≠ t e.2

def agree (es : Edges) (b : Bool) (s t : Coloring) :=
  ∀ e ∈ es, label b s e.1 e.2 = label (!b) t e.1 e.2

def switch (s c : Coloring) : Coloring := fun i => s i ^^ c i

theorem involution (s c : Coloring) : switch (switch s c) c = s := by
  funext i
  simp [switch]

private theorem bit_eq (x y u v b : Bool) :
    ((x ^^ y) ^^ b) = ((u ^^ v) ^^ (!b)) → (x ^^ u) ≠ (y ^^ v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> cases b <;> decide

private theorem bit_sw (x y u v b : Bool) (ne : u ≠ v) :
    ((x ^^ y) ^^ b) = (((x ^^ u) ^^ (y ^^ v)) ^^ (!b)) := by
  cases x <;> cases y <;> cases u <;> cases v <;> cases b <;> simp_all

theorem preserves_labels {es : Edges} {c : Coloring}
    (h : ∀ e ∈ es, c e.1 ≠ c e.2) (b : Bool) (s : Coloring) :
    agree es b s (switch s c) := by
  intro e he
  exact bit_sw _ _ _ _ _ (h e he)

theorem confounded_iff (es : Edges) (b : Bool) :
    (∃ s t, agree es b s t) ↔ bipartite es := by
  constructor
  · rintro ⟨s,t,h⟩
    exact ⟨switch s t,fun e he => bit_eq _ _ _ _ _ (h e he)⟩
  · rintro ⟨c,h⟩
    let s : Coloring := fun _ => false
    exact ⟨s, switch s c, preserves_labels h b s⟩

/-- The XOR of the edge labels on a walk, headed at i. -/
def walk (b : Bool) (s : Coloring) (i : Nat) : List Nat → Bool
  | [] => false
  | j::js => label b s i j ^^ walk b s j js

def lastV (i : Nat) : List Nat → Nat
  | [] => i
  | j::js => lastV j js

def odd : List Nat → Bool
  | [] => false
  | _::xs => !(odd xs)

private theorem link (a b c d r : Bool) :
    (((a ^^ b) ^^ d) ^^ ((b ^^ c) ^^ (r && d))) =
      ((a ^^ c) ^^ ((!r) && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> decide

theorem telescope (b : Bool) (s : Coloring) (i : Nat) (xs : List Nat) :
    walk b s i xs = ((s i ^^ s (lastV i xs)) ^^ (odd xs && b)) := by
  induction xs generalizing i with
  | nil => simp [walk, lastV, odd]
  | cons j js ih =>
    rw [walk,ih,lastV,odd]
    exact link _ _ _ _ _

theorem odd_cycle (b : Bool) (s : Coloring) (i : Nat) (xs : List Nat)
    (closed : lastV i xs = i) (oddLen : odd xs = true) :
    walk b s i xs = b := by
  simp [telescope, closed, oddLen]

theorem transfer (b : Bool) (s : Coloring) (i j k : Nat) :
    label b s i k = ((label b s i j ^^ label b s j k) ^^ b) := by
  unfold label
  cases s i <;> cases s j <;> cases s k <;> cases b <;> decide

#print axioms confounded_iff
#print axioms involution
#print axioms preserves_labels
#print axioms odd_cycle
#print axioms transfer
end RelationDiscovery

/-! Predictive equivalence of datasets. Law can for instance be a
probability vector. For a statistical interpretation use possible
datasets and a common full-support set of future inputs. This section
checks the minimal factorization property, not an entropy identity. -/
namespace DiscoveryEvidence
section Future
variable {Data X Law State : Type}

def sufficient (post : Data → X → Law) (encode : Data → State) :=
  ∃ readout : State → X → Law, ∀ d x, readout (encode d) x = post d x

theorem coarsest [Nonempty Law] (post : Data → X → Law) (encode : Data → State) :
    sufficient post encode ↔
      ∀ d e, encode d = encode e → post d = post e := by
  classical
  constructor
  · rintro ⟨r,hr⟩ d e he
    funext x
    rw [← hr d x,← hr e x,he]
  · intro refine
    let readout : State → X → Law := fun s =>
      if h : ∃ d, encode d = s then post h.choose
      else fun _ => Classical.choice (inferInstance : Nonempty Law)
    refine ⟨readout, fun d x => ?_⟩
    have h : ∃ e, encode e = encode d := ⟨d,rfl⟩
    simp only [readout, dif_pos h]
    exact congrFun (refine _ d h.choose_spec) x

theorem quotient_attains (post : Data → X → Law) : sufficient post post :=
  ⟨id, fun _ _ => rfl⟩

/-- The number of different future prediction kernels is a lower
bound on the number of distinct messages produced on any finite list. -/
theorem required_states [DecidableEq (X → Law)] [DecidableEq State]
    (ds : List Data) {post : Data → X → Law} {encode : Data → State}
    (h : sufficient post encode) :
    (observations ds post).length ≤ (observations ds encode).length := by
  obtain ⟨r,hr⟩ := h
  have sub : observations ds post ⊆ (observations ds encode).map r := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := (mem_observations _ _ _).mp hz
    exact List.mem_map.mpr ⟨encode d,
      (mem_observations _ _ _).mpr ⟨d,hd,rfl⟩,funext (hr d)⟩
  simpa using length_le (nd_uniq (ds.map post)) sub

#print axioms coarsest
#print axioms quotient_attains
#print axioms required_states
end Future
end DiscoveryEvidence
