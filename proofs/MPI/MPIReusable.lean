import Std

/-!
# Persistent learning, as opposed to an inventory of consumable copies

A list denotes a set of reusable observations. One may buy ANY observation
for one unit and keep every observation and every consequence. An observation
is available at no charge exactly when it is in the current closure.
All prices in the proofs below are acquisition counts. Each service can
also require c units for delivery, independently of the learning algorithm.
This module is standalone and uses only Std in Lean 4.19.0.
-/
set_option autoImplicit false
namespace MPIReusable
variable {X : Type}

/-- Integer rank presentation. Once a consequence, always a consequence.
The step condition matters: one fresh observation adds at most one unit.
We assume no cost formula for streams, no greedy optimality and no gap bound. -/
structure Rank (X : Type) where
  r : List X → Nat
  zero : r [] = 0
  mono : ∀ {S T}, S ⊆ T → r S ≤ r T
  unit : ∀ (q : X) S, r (q::S) ≤ r S + 1
  keep : ∀ {q : X} {S T}, S ⊆ T → r (q::S) = r S → r (q::T) = r T

namespace Rank
variable (R : Rank X) {K L S T : List X} {q : X}

def need (K S : List X) : Nat := R.r (S ++ K) - R.r K
def dist (K L : List X) := max (R.need K L) (R.need L K)

theorem extensional (a : S ⊆ T) (b : T ⊆ S) : R.r S = R.r T :=
  Nat.le_antisymm (R.mono a) (R.mono b)

theorem copied (K : List X) : R.r (K ++ K) = R.r K :=
  R.extensional (by simp) (by simp)

theorem exchangeOrder (S K : List X) : R.r (S ++ K) = R.r (K ++ S) :=
  R.extensional (by simp) (by simp)

theorem cons (q : X) (K : List X) : R.r K ≤ R.r (q::K) :=
  R.mono (by simp)

theorem exact_add (K S : List X) : R.r K + R.need K S = R.r (S ++ K) :=
  Nat.add_sub_of_le (R.mono (List.subset_append_right ..))

theorem atMost (K S : List X) : R.r (S ++ K) ≤ R.r K + S.length := by
  induction S with
  | nil => simp
  | cons q S ih =>
    rw [List.cons_append,List.length_cons]
    have := R.unit q (S ++ K)
    omega

theorem need_le (K S : List X) : R.need K S ≤ S.length := by
  have := R.atMost K S
  unfold need; omega

theorem incl {U V W : List X} (h : U ⊆ V) : W ++ U ⊆ W ++ V :=
  List.append_subset.mpr ⟨List.subset_append_left ..,List.Subset.trans h (List.subset_append_right ..)⟩

theorem diminish (h : K ⊆ L) (S : List X) : R.need L S ≤ R.need K S := by
  induction S with
  | nil => simp [need]
  | cons q S ih =>
    have a := R.cons q (S++K)
    have b := R.unit q (S++L)
    have i := R.mono (List.subset_append_right S K)
    have j := R.mono (List.subset_append_right S L)
    have e : R.r (q::(S++K)) = R.r (S++K) →
        R.r (q::(S++L)) = R.r (S++L) := R.keep (incl h)
    simp only [need,List.cons_append] at ih ⊢
    omega

theorem cold (K S : List X) : R.need K S ≤ R.r S := by
  simpa [need,R.zero] using R.diminish (K:=[]) (L:=K) (by simp) S

theorem triangle (K L S : List X) :
    R.need L S ≤ R.need L K + R.need K S := by
  have a := R.mono (incl (List.subset_append_right K L) (W:=S))
  have b := R.diminish (List.subset_append_left K L) S
  have d := R.mono (List.subset_append_right K L)
  have e := R.mono (List.subset_append_right S (K++L))
  unfold need at *
  omega

/-- Context-dependent potentials form an exact family of prices on reusable states. -/
theorem dual (K L : List X) :
    (∀ Z, R.need Z K ≤ R.need Z L + R.need L K) ∧
    R.need L L = 0 := by
  exact ⟨fun Z => R.triangle L Z K,by simp [need,R.copied]⟩

/-- Bellman certificate: each new purchase can increase the potential
measured from the initial state by at most one. -/
theorem paid_step (Z S : List X) (q : X) : R.need Z (q::S) ≤ R.need Z S+1 := by
  have := R.unit q (S++Z)
  simp only [need,List.cons_append]
  omega

theorem free_step (Z : List X) (e : R.r (q::S) = R.r S) :
    R.need Z (q::S) = R.need Z S := by
  simp only [need,List.cons_append,R.keep (List.subset_append_left S Z) e]

/-- Arbitrary legal runs. Before service one may buy a speculative batch P.
The newly served fact also remains in memory. Runs can be clairvoyant. -/
inductive Run : List X → List X → Nat → Prop
  | done (K) : Run K [] 0
  | serve {K S q P n} : R.r (q::(P++K)) = R.r (P++K) →
       Run (q::(P++K)) S n → Run K (q::S) (P.length + n)

theorem lower {n : Nat} (h : R.Run K S n) : R.need K S ≤ n := by
  induction h with
  | done => simp [need]
  | @serve K S q P n e _ ih =>
    have a := R.atMost K P
    have b : (q::S)++K ⊆ S++(q::(P++K)) := by
      intro x h
      simp only [List.mem_append,List.mem_cons] at *
      rcases h with (h|h)|h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
    have f := R.mono b
    unfold need at ih ⊢
    omega

/-- The action at q reads only K and q. The suffix S is never inspected
to decide whether to buy. -/
def online (K : List X) : List X → Nat
  | [] => 0
  | q::S => (if R.r (q::K)=R.r K then 0 else 1) + online (q::K) S

theorem online_exact (K S : List X) : R.online K S = R.need K S := by
  induction S generalizing K with
  | nil => simp [online,need]
  | cons q S ih =>
    have f : R.r ((q::S)++K) = R.r (S++(q::K)) := by
      rw [List.cons_append]
      have p := List.perm_cons_append_cons (l₁:=S) (l₂:=K) q (List.Perm.refl _)
      exact R.extensional p.subset p.symm.subset
    have i := R.cons q K
    have j := R.unit q K
    have t := R.mono (List.subset_append_right S (q::K))
    rw [online,ih,need,need,f]
    split <;> omega

theorem online_run (K S : List X) : R.Run K S (R.online K S) := by
  induction S generalizing K with
  | nil => exact .done _
  | cons q S ih =>
    rw [online]
    split
    · rename_i e
      exact .serve (P:=[]) e (ih (q::K))
    · have f : R.r (q::([q]++K)) = R.r ([q]++K) := R.extensional (by simp) (by simp)
      have w := Run.serve (R:=R) (S:=S) f (ih (q::([q]++K)))
      have e : R.need (q::([q]++K)) S = R.need (q::K) S := by
        rw [need,need,f,show R.r (S++(q::([q]++K))) = R.r (S++(q::K)) by
          apply R.extensional <;> simp]
        rfl
      rw [R.online_exact,e,← R.online_exact] at w
      exact w

theorem optimal (K S : List X) :
    R.Run K S (R.need K S) ∧ ∀ n, R.Run K S n → R.need K S ≤ n :=
  ⟨R.online_exact K S ▸ R.online_run K S,fun _ => R.lower⟩

end Rank
end MPIReusable

namespace MPIReusable.Rank
variable {X : Type} (R : Rank X) {K L S : List X} {a b k n : Nat}

/-- Every acquisition rank a can be witnessed by a subset of a requests. -/
theorem extract (h : a ≤ R.need K S) :
    ∃ V, V ⊆ S ∧ V.length = a ∧ R.need K V = a := by
  induction S generalizing a with
  | nil =>
    have := R.need_le K []
    simp only [List.length_nil] at this
    exact ⟨[],by simp,by simp; omega,by omega⟩
  | cons q S ih =>
    by_cases e : a ≤ R.need K S
    · obtain ⟨V,v,l,r⟩ := ih e
      exact ⟨V,List.subset_cons_of_subset _ v,l,r⟩
    obtain ⟨V,v,l,r⟩ := ih (Nat.le_refl (R.need K S))
    have sub : V ++ K ⊆ S ++ K :=
      List.append_subset.mpr ⟨List.Subset.trans v (List.subset_append_left ..),
        List.subset_append_right ..⟩
    have keep : R.r (q::(V++K)) = R.r (V++K) →
        R.r (q::(S++K)) = R.r (S++K) := R.keep sub
    have i := R.unit q (S++K)
    have j := R.unit q (V++K)
    have u := R.cons q (V++K)
    have p := R.mono (List.subset_append_right V K)
    refine ⟨q::V,List.cons_subset.mpr ⟨by simp,List.subset_cons_of_subset _ v⟩,?_,?_⟩
    · simp only [List.length_cons,need,List.cons_append] at l h e ⊢
      omega
    · simp only [need,List.cons_append] at r h e ⊢
      omega

/-- Local agreement is relative to an external interface. K and L need
not be accessible as requests. For one stream it suffices to test its subsets. -/
def Agree (K L S : List X) (k : Nat) :=
  ∀ V : List X, V ⊆ S → V.length ≤ k → R.need K V = R.need L V

theorem Agree.swap {R : Rank X} (h : R.Agree K L S k) :
    R.Agree L K S k := fun V v l => (h V v l).symm

theorem floor (h : R.Agree K L S k) :
    min k (R.need L S) ≤ R.need K S := by
  obtain ⟨V,v,l,r⟩ := R.extract (K:=L) (Nat.min_le_right k (R.need L S))
  have e := h V v (by omega)
  have sub : V ++ K ⊆ S ++ K := List.append_subset.mpr
    ⟨List.Subset.trans v (List.subset_append_left ..),List.subset_append_right ..⟩
  have w := R.mono sub
  unfold need at *
  omega

theorem copy_price (e : R.r L = R.r K) :
    R.need K L = R.dist K L ∧ R.need L K = R.dist K L ∧
    R.dist K L ≤ R.r K ∧ R.r (K++L) = R.r K + R.dist K L := by
  have q : R.need K L = R.need L K := by rw [need,need,e,R.exchangeOrder]
  have b := R.cold L K
  have z := R.exact_add L K
  unfold dist; omega

/-- This is the key estimate. A nonzero difference requires a common
cost of at least k. Every excess unit needs one further independent request. -/
theorem delayed (h : R.Agree K L S k) :
    R.need L S ≤ R.need K S ∨
    (k ≤ R.need K S ∧ R.need L S ≤ R.need K S +
      min (R.dist K L) (S.length-k)) := by
  have f := R.floor h
  have t := R.triangle K L S
  have n := R.need_le L S
  unfold dist; omega

def bill (K S : List X) (c : Nat) := R.r K + c*S.length + R.need K S

theorem amortized (e : R.r L = R.r K) (S : List X) (c : Nat) :
    R.bill L S c ≤ R.bill K S c + R.dist K L := by
  have t := R.triangle K L S
  unfold bill dist; omega

/-- The bound is a cross product, hence also valid at degenerate zero fees.
Read as a ratio only when the denominators are positive. -/
theorem limited (e : R.r L = R.r K) (h : R.Agree K L S k) (c : Nat) :
    let base := R.r K + c*S.length + k
    let gap := min (R.dist K L) (S.length-k)
    base * R.bill L S c ≤ (base+gap) * R.bill K S c := by
  intro base gap
  rw [Nat.add_mul base gap]
  rcases R.delayed h with v | ⟨u,v⟩
  · have g : R.bill L S c ≤ R.bill K S c := by unfold bill; omega
    exact Nat.le_trans (Nat.mul_le_mul_left base g) (Nat.le_add_right ..)
  · have g : R.bill L S c ≤ R.bill K S c + gap := by unfold bill gap; omega
    have i : base ≤ R.bill K S c := by unfold base bill; omega
    have p := Nat.mul_le_mul_left base g
    rw [Nat.mul_add,Nat.mul_comm base gap] at p
    exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul_left gap i) _)

theorem symmetric_bound (e : R.r L = R.r K) (h : R.Agree K L S k) (c : Nat) :
    let base := R.r K + c*S.length + k
    let gap := min (R.dist K L) (S.length-k)
    base * max (R.bill L S c) (R.bill K S c) ≤
      (base+gap) * min (R.bill L S c) (R.bill K S c) := by
  intro base gap
  rcases Nat.le_total (R.bill K S c) (R.bill L S c) with t|t
  · rw [Nat.max_eq_left t,Nat.min_eq_right t]
    exact R.limited e h c
  · rw [Nat.max_eq_right t,Nat.min_eq_left t]
    have g := R.limited e.symm h.swap c
    rw [e,show R.dist L K = R.dist K L by unfold dist; omega] at g
    exact g

/-- At a positive delivery fee, no fixed two libraries can have a
persistent relative gap as the service horizon diverges. -/
theorem dilution (e : R.r L = R.r K) (S : List X) (c m : Nat)
    (long : m * R.dist K L ≤ R.r K + c*S.length) :
    m * R.bill L S c ≤ (m+1)*R.bill K S c := by
  have a := Nat.mul_le_mul_left m (R.amortized e S c)
  rw [Nat.mul_add] at a
  rw [Nat.add_mul,Nat.one_mul]
  unfold bill at *
  omega

end MPIReusable.Rank

namespace MPIReusable
variable {X : Type}

/-- Any ordinary additive finite nonnegative valuation that permits
duplication for free gives every duplicable object zero value. -/
theorem no_additive (p : List X → Nat)
    (add : ∀ A B, p (A++B) = p A+p B)
    (copy : ∀ A, p (A++A) ≤ p A) (K : List X) : p K = 0 := by
  have e := copy K
  rw [add] at e
  omega

namespace Rank
variable (R : Rank X)

/-- Operational prices are prices of states. Only local tests for a
purchase, an inference and free disposal enter the definition. -/
structure Price (f : List X → Nat) : Prop where
  empty : f [] = 0
  mono : ∀ {S T}, S ⊆ T → f S ≤ f T
  paid : ∀ (q : X) S, f (q::S) ≤ f S + 1
  free : ∀ {q : X} {S}, R.r (q::S) = R.r S → f (q::S) ≤ f S

theorem context_price (Z : List X) : R.Price (R.need Z) where
  empty := by simp [need]
  mono := by
    intro S T e
    have a : S++Z ⊆ T++Z := List.append_subset.mpr
      ⟨List.Subset.trans e (List.subset_append_left ..),List.subset_append_right ..⟩
    exact Nat.sub_le_sub_right (R.mono a) _
  paid := fun q S => R.paid_step Z S q
  free := fun e => Nat.le_of_eq (R.free_step Z e)

theorem price_le {f : List X → Nat} (p : R.Price f) (L K : List X) :
    f (K++L) ≤ f L + R.need L K := by
  induction K with
  | nil => simp [need]
  | cons q S ih =>
    rw [List.cons_append]
    by_cases e : R.r (q::(S++L)) = R.r (S++L)
    · have := p.free e
      simp only [need,List.cons_append,e] at ih ⊢
      omega
    · have := p.paid q (S++L)
      have i := R.cons q (S++L)
      have t := R.mono (List.subset_append_right S L)
      simp only [need,List.cons_append] at ih ⊢
      omega

theorem price_duality (K L : List X) :
    (∀ f, R.Price f → f K ≤ f L + R.need L K) ∧
    (∃ f, R.Price f ∧ f K = f L + R.need L K) := by
  constructor
  · intro f p
    exact Nat.le_trans (p.mono (List.subset_append_left K L)) (R.price_le p L K)
  · exact ⟨R.need L,R.context_price L,by rw [(R.dual K L).2,Nat.zero_add]⟩

end Rank

/-- Across all horizons, the largest envelope is attained at n=k+d.
This arithmetic statement uses no divisibility assumptions. -/
theorem peak (B k d c n : Nat) :
    (B+c*(k+d)+k)*min d (n-k) ≤ (B+c*n+k)*d := by
  by_cases h : n < k
  · rw [show n-k=0 by omega,Nat.min_zero,Nat.mul_zero]
    omega
  let g := min d (n-k)
  have u : g ≤ d := Nat.min_le_left ..
  have v : g ≤ n-k := Nat.min_le_right ..
  have f : (k+d)*g ≤ n*d := by
    rw [Nat.add_mul]
    have i := Nat.mul_le_mul_left k u
    have j := Nat.mul_le_mul_right d v
    rw [Nat.mul_comm d g]
    exact Nat.le_trans (Nat.add_le_add i j) (by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]; exact Nat.le_refl _)
  have w := Nat.mul_le_mul_left c f
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at w
  rw [Nat.add_mul,Nat.add_mul B,Nat.add_mul (B+c*n),Nat.add_mul B]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left B u) w) (Nat.mul_le_mul_left k u)

/-- Beyond rank. A portable library may be installed once before a
whole policy. A compulsory service floor is independent of knowledge.
No additivity in the number of requests and no foresight are assumed. -/
structure Service (Library Job : Type) where
  rebuild : Library → Library → Nat
  warm : Library → List Job → Nat
  floor : List Job → Nat
  simulate : ∀ K L S, warm L S ≤ rebuild K L + warm K S
  compulsory : ∀ K S, floor S ≤ warm K S

theorem persistent {A J : Type} (P : Service A J) (B : Nat) (K L : A) (S : List J) :
    let x := B + P.warm K S
    let y := B + P.warm L S
    let d := max (P.rebuild K L) (P.rebuild L K)
    let b := B + P.floor S
    max x y ≤ min x y + d ∧ b * max x y ≤ (b+d) * min x y := by
  intro x y d b
  have u := P.simulate K L S
  have v := P.simulate L K S
  have i := P.compulsory K S
  have j := P.compulsory L S
  have a : max x y ≤ min x y + d := by unfold x y d; omega
  have e : b ≤ min x y := by unfold b x y; omega
  have w := Nat.mul_le_mul_left b a
  rw [Nat.mul_add,Nat.mul_comm b d] at w
  rw [Nat.add_mul b d]
  exact ⟨a,Nat.le_trans w (Nat.add_le_add_left (Nat.mul_le_mul_left d e) _)⟩

end MPIReusable
