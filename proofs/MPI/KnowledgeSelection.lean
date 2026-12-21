import Std

/-!
# Knowledge selection and optimal paths

Fix one task batch, a cost convention and a complete interface K.
P is the type of legal whole plans, B builds K, U finishes from K.
For a family of tasks each plan is ONE correct program across the family.
Cutting a single observed trace does not give a uniform-program cut.

Notation: j = J*, c = C*(K), u = J*(T | K), q = J*_K, a = J*_{avoid K}.
1. General finite infima. No attainment or discreteness is built into GLB.
2. Attainment, approximate optimality, three losses, and necessity.
3. Nonnegative, weighted runs. Cut and paste are proved by induction.
4. Executable examples and dependency checks.

The signed price scale avoids truncated subtraction. Integer prices include
finite rational averages after clearing one common positive denominator.
-/

set_option autoImplicit false

namespace KnowledgeSelection

/-- Only elementary ordered additive group laws. In particular no completeness,
density, division or existence of a least plan is assumed. -/
class Scale (R : Type) [LE R] [LT R] [Add R] [Sub R] [OfNat R 0] : Prop where
  refl (x : R) : x ≤ x
  trans {x y z : R} : x ≤ y → y ≤ z → x ≤ z
  anti {x y : R} : x ≤ y → y ≤ x → x = y
  total (x y : R) : x ≤ y ∨ y ≤ x
  strict {x y : R} : x < y ↔ ¬ y ≤ x
  assoc (x y z : R) : x + y + z = x + (y + z)
  comm (x y : R) : x + y = y + x
  zero (x : R) : x + 0 = x
  cancel (x y : R) : x - y + y = x
  shift (x y z : R) : x + z ≤ y + z ↔ x ≤ y

instance : Scale Int where
  refl := by intros; omega
  trans := by intros; omega
  anti := by intros; omega
  total := by intros; omega
  strict := by intros; omega
  assoc := Int.add_assoc
  comm := Int.add_comm
  zero := Int.add_zero
  cancel := Int.sub_add_cancel
  shift := by intros; omega

section General
variable {R : Type} [LE R] [LT R] [Add R] [Sub R] [OfNat R 0] [Scale R]
variable {P B U : Type} {j c u q a : R}

namespace Scale
variable {x y z w : R}

theorem addLE (h : x ≤ y) (k : z ≤ w) : x + z ≤ y + w := by
  apply trans ((shift x y z).mpr h)
  rw [comm y z, comm y w]
  exact (shift z w y).mpr k

theorem subLE : x - y ≤ z ↔ x ≤ z + y := by
  rw [← shift (x - y) z y, cancel]

theorem leSub : x ≤ y - z ↔ x + z ≤ y := by
  rw [← shift x (y - z) z, cancel]

theorem leZero : 0 ≤ x - y ↔ y ≤ x := by
  rw [leSub, comm 0 y, zero]

theorem subEq : x - y = z ↔ x = z + y := by
  constructor
  · rintro rfl
    exact (cancel x y).symm
  · intro h
    apply anti
    · exact subLE.mpr (h ▸ refl _)
    · exact leSub.mpr (h ▸ refl _)

theorem subZero : x - y = 0 ↔ x = y := by
  rw [subEq, comm 0 y, zero]

theorem strictOfNe (h : x ≤ y) (n : x ≠ y) : x < y :=
  strict.mpr (fun k => n (anti h k))

theorem chain (x y z : R) : (x - y) + (y - z) = x - z := by
  symm
  rw [subEq, assoc, cancel, cancel]

end Scale

/-- Greatest lower bound of the prices of legal objects. -/
structure GLB {X : Type} (price : X → R) (v : R) : Prop where
  lower : ∀ x, v ≤ price x
  greatest : ∀ b, (∀ x, b ≤ price x) → b ≤ v

def AtPrice {X : Type} (price : X → R) (v : R) : Prop := ∃ x, price x = v

theorem GLB.unique {X : Type} {f : X → R} {v w : R}
    (h : GLB f v) (k : GLB f w) : v = w :=
  Scale.anti (k.greatest _ h.lower) (h.greatest _ k.lower)

omit [LT R] [Add R] [Sub R] [OfNat R 0] [Scale R] in
theorem GLB.of_min {X : Type} {f : X → R} {v : R}
    (lower : ∀ x, v ≤ f x) (atV : AtPrice f v) : GLB f v := by
  obtain ⟨x, hx⟩ := atV
  exact ⟨lower, fun _ h => hx ▸ h x⟩

/-- Arbitrarily tight strict budgets are achievable even without a minimizer. -/
theorem GLB.below {X : Type} {f : X → R} {v b : R}
    (h : GLB f v) (lt : v < b) : ∃ x, f x < b := by
  apply Classical.byContradiction
  intro no
  apply Scale.strict.mp lt
  apply h.greatest
  intro x
  exact Classical.byContradiction (fun k => no ⟨x, Scale.strict.mpr k⟩)

/-- One full intermediate state. A pasted plan must actually visit K.
Whether free K can be ignored is a separate property. -/
structure Cut (P B U : Type) (R : Type) [Add R] where
  price : P → R
  build : B → R
  finish : U → R
  hits : P → Prop
  split : ∀ p, hits p → ∃ b z, price p = build b + finish z
  paste : ∀ b z, ∃ p, hits p ∧ price p = build b + finish z

namespace Cut
variable (m : Cut P B U R)

def via (p : {p // m.hits p}) := m.price p.val
def avoid (p : {p // ¬ m.hits p}) := m.price p.val
def CanIgnore := ∀ p, ∃ z, m.finish z ≤ m.price p
def OptimalVia (j : R) := ∃ p, m.hits p ∧ m.price p = j
def OptimalAvoid (j : R) := ∃ p, ¬ m.hits p ∧ m.price p = j

structure Optima (j c u : R) : Prop where
  whole : GLB m.price j
  before : GLB m.build c
  after : GLB m.finish u

end Cut

def value (j u : R) := j - u
def selectLoss (j c u : R) := c - value j u
def necessity (j a : R) := a - j

namespace Cut
open Scale
variable {m : Cut P B U R}

/-- Infimum over all plans visiting K. The greatest-lower-bound proof
successively fixes one of the two freely composable stages. -/
theorem forced_cost (hc : GLB m.build c) (hu : GLB m.finish u) :
    GLB m.via (c + u) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨b, z, eq⟩ := m.split p hp
    change c + u ≤ m.price p
    rw [eq]
    exact addLE (hc.lower b) (hu.lower z)
  · intro t bound
    apply subLE.mp
    apply hc.greatest
    intro b
    rw [subLE, comm (m.build b) u, ← subLE]
    apply hu.greatest
    intro z
    obtain ⟨p, hp, eq⟩ := m.paste b z
    have k : t ≤ m.price p := bound ⟨p,hp⟩
    rw [subLE, comm (m.finish z) (m.build b), ← eq]
    exact k

theorem forced_eq (h : m.Optima j c u) (hq : GLB m.via q) : q = c + u :=
  hq.unique (forced_cost h.before h.after)

theorem selection_gap (j c u : R) : selectLoss j c u = (c + u) - j := by
  unfold selectLoss value
  symm
  rw [subEq]
  calc
    c + u = (c - (j - u) + (j - u)) + u := by rw [cancel]
    _ = c - (j - u) + j := by rw [assoc, cancel]

theorem loss_identity (h : m.Optima j c u) (hq : GLB m.via q) :
    selectLoss j c u = q - j := by
  rw [forced_eq h hq, selection_gap]

theorem through_lower (h : m.Optima j c u) : j ≤ c + u :=
  (forced_cost h.before h.after).greatest j (fun p => h.whole.lower p.val)

theorem select_nonneg (h : m.Optima j c u) : 0 ≤ selectLoss j c u := by
  rw [selection_gap, leZero]
  exact through_lower h

theorem value_bounds (h : m.Optima j c u) (free : m.CanIgnore) :
    0 ≤ value j u ∧ value j u ≤ c := by
  refine ⟨leZero.mpr ?_, subLE.mpr (through_lower h)⟩
  apply h.whole.greatest
  intro p
  obtain ⟨z,hz⟩ := free p
  exact trans (h.after.lower z) hz

/-- The selection loss itself is the infimum of all actual excess costs
of programs constrained to visit K. -/
theorem minimum_regret (h : m.Optima j c u) :
    GLB (fun p => m.via p - j) (selectLoss j c u) := by
  rw [selection_gap]
  have f := forced_cost h.before h.after
  constructor
  · intro p
    rw [leSub, cancel]
    exact f.lower p
  · intro b hb
    exact leSub.mpr (f.greatest _ (fun p => leSub.mp (hb p)))

/-- An actual optimum through K forces both pieces to be optimal.
This direction uses no attainment hypothesis. -/
theorem optimal_pieces (h : m.Optima j c u) {b : B} {z : U}
    (e : m.build b + m.finish z = j) :
    m.build b = c ∧ m.finish z = u := by
  have l := h.before.lower b
  have r := h.after.lower z
  have t : m.build b + m.finish z ≤ c + u := e.symm ▸ through_lower h
  constructor
  · apply anti _ l
    exact (shift _ _ u).mp (trans (addLE (refl _) r) t)
  · apply anti _ r
    rw [← shift _ _ c, comm (m.finish z) c, comm u c]
    exact trans (addLE l (refl _)) t

theorem optimal_via_exact (h : m.Optima j c u) :
    m.OptimalVia j ↔ value j u = c ∧ AtPrice m.build c ∧ AtPrice m.finish u := by
  constructor
  · rintro ⟨p,hp,ep⟩
    obtain ⟨b,z,eq⟩ := m.split p hp
    obtain ⟨eb,ez⟩ := optimal_pieces h (eq.symm.trans ep)
    refine ⟨subEq.mpr ?_, ⟨b,eb⟩, ⟨z,ez⟩⟩
    rw [← ep,eq,eb,ez]
  · rintro ⟨eq,⟨b,eb⟩,⟨z,ez⟩⟩
    obtain ⟨p,hp,e⟩ := m.paste b z
    exact ⟨p,hp,by rw [e,eb,ez,← subEq.mp eq]⟩

/-- The original biconditional with exactly the two attainment assumptions. -/
theorem value_eq_iff (h : m.Optima j c u)
    (bc : AtPrice m.build c) (zu : AtPrice m.finish u) :
    value j u = c ↔ ∃ p, m.hits p ∧ m.price p = j :=
  ⟨fun eq => (optimal_via_exact h).mpr ⟨eq,bc,zu⟩,
   fun w => ((optimal_via_exact h).mp w).1⟩

theorem zero_iff (h : m.Optima j c u)
    (bc : AtPrice m.build c) (zu : AtPrice m.finish u) :
    selectLoss j c u = 0 ↔ m.OptimalVia j := by
  rw [selectLoss, subZero, eq_comm, value_eq_iff h bc zu]
  rfl

/-- A closed budget test, including equality at ε = 0. -/
theorem near_optimal_iff (h : m.Optima j c u)
    (bc : AtPrice m.build c) (zu : AtPrice m.finish u) (ε : R) :
    selectLoss j c u ≤ ε ↔ ∃ p, m.hits p ∧ m.price p ≤ j + ε := by
  rw [selection_gap, subLE, comm ε j]
  constructor
  · intro bound
    obtain ⟨b,eb⟩ := bc
    obtain ⟨z,ez⟩ := zu
    obtain ⟨p,hp,e⟩ := m.paste b z
    exact ⟨p,hp,by rw [e,eb,ez]; exact bound⟩
  · rintro ⟨p,hp,t⟩
    exact trans ((forced_cost h.before h.after).lower ⟨p,hp⟩) t

/-- Without attainment: every strictly larger excess budget works.
The inner inequality is strict as well, so no density assumption is needed. -/
theorem open_budget_iff (h : m.Optima j c u) (ε : R) :
    selectLoss j c u ≤ ε ↔
      ∀ δ, ε < δ → ∃ p, m.hits p ∧ m.price p - j < δ := by
  have g := minimum_regret h
  constructor
  · intro he δ hd
    have lt : selectLoss j c u < δ :=
      strict.mpr (fun t => strict.mp hd (trans t he))
    obtain ⟨p,hp⟩ := g.below lt
    exact ⟨p.val,p.property,hp⟩
  · intro budget
    apply Classical.byContradiction
    intro bad
    obtain ⟨p,hp,lt⟩ := budget _ (strict.mpr bad)
    exact strict.mp lt (g.lower ⟨p,hp⟩)

/-- The complete regret identity. b and z name the actual parts of this
specific agent. No assumption that either part is individually optimal. -/
theorem three_losses (h : m.Optima j c u) (p : P) (b : B) (z : U)
    (bill : m.price p = m.build b + m.finish z) :
    0 ≤ m.build b - c ∧ 0 ≤ selectLoss j c u ∧ 0 ≤ m.finish z - u ∧
    m.price p - j = (m.build b - c) + selectLoss j c u + (m.finish z - u) := by
  refine ⟨leZero.mpr (h.before.lower b), select_nonneg h,
    leZero.mpr (h.after.lower z), ?_⟩
  rw [selectLoss, value, chain, bill]
  apply subEq.mpr
  symm
  calc
    (m.build b - (j - u)) + (m.finish z - u) + j =
        (m.build b - (j - u)) + ((m.finish z - u) + j) := assoc _ _ _
    _ = (m.build b - (j - u)) + ((j - u) + m.finish z) := by
      congr 1
      calc
        (m.finish z - u) + j = (m.finish z - u) + (u + (j - u)) := by
          rw [comm u (j - u), cancel]
        _ = (j - u) + m.finish z := by rw [← assoc, cancel, comm]
    _ = m.build b + m.finish z := by rw [← assoc, cancel]


/-! ### Avoidance, necessity, and alternative optimal routes -/

theorem necessity_nonneg (hj : GLB m.price j) (ha : GLB m.avoid a) :
    0 ≤ necessity j a :=
  leZero.mpr (ha.greatest _ (fun p => hj.lower p.val))

/-- A partition result at the infimum level. Neither class needs to
contain a minimizer for at least one of the two gaps to vanish. -/
theorem one_gap_zero (h : m.Optima j c u) (ha : GLB m.avoid a) :
    selectLoss j c u = 0 ∨ necessity j a = 0 := by
  have hv := forced_cost h.before h.after
  have lower : ∀ t, t ≤ c + u → t ≤ a → t ≤ j := by
    intro t tv ta
    apply h.whole.greatest
    intro p
    by_cases hit : m.hits p
    · exact trans tv (hv.lower ⟨p,hit⟩)
    · exact trans ta (ha.lower ⟨p,hit⟩)
  rcases total (c + u) a with le | le
  · left
    rw [selection_gap, subZero]
    exact anti (lower _ (refl _) le) (through_lower h)
  · right
    rw [necessity, subZero]
    exact anti (lower _ le (refl _)) (leZero.mp (necessity_nonneg h.whole ha))

theorem zero_avoid_iff (hj : GLB m.price j) (ha : GLB m.avoid a)
    (aa : AtPrice m.avoid a) : necessity j a = 0 ↔ m.OptimalAvoid j := by
  rw [necessity, subZero]
  constructor
  · intro e
    obtain ⟨p,hp⟩ := aa
    exact ⟨p.val,p.property,hp.trans e⟩
  · rintro ⟨p,hp,eq⟩
    apply anti _ (leZero.mp (necessity_nonneg hj ha))
    rw [← eq]
    exact ha.lower ⟨p,hp⟩

/-- With an attainable best bypass, positive necessity means that every
globally optimal program visits K. -/
theorem mandatory_iff (hj : GLB m.price j) (ha : GLB m.avoid a)
    (aa : AtPrice m.avoid a) :
    0 < necessity j a ↔ ∀ p, m.price p = j → m.hits p := by
  have iff0 := zero_avoid_iff hj ha aa
  have nn := necessity_nonneg hj ha
  constructor
  · intro pos p opt
    apply Classical.byContradiction
    intro bypass
    have eq := iff0.mpr ⟨p,bypass,opt⟩
    exact strict.mp pos (by rw [eq]; exact refl _)
  · intro all
    exact strictOfNe nn (by
      intro eq
      obtain ⟨p,np,ep⟩ := iff0.mp eq.symm
      exact np (all p ep))

omit [LE R] [LT R] [Sub R] [OfNat R 0] [Scale R] in
/-- If no bypass exists there is no finite a to subtract from. -/
theorem no_bypass (empty : ¬ Nonempty {p // ¬ m.hits p}) (p : P) : m.hits p :=
  Classical.byContradiction (fun hp => empty ⟨⟨p,hp⟩⟩)

/-- The three disjoint cases, including witnesses of the optimal routes.
Only the constrained optima need explicit attainment assumptions. -/
theorem trichotomy (h : m.Optima j c u) (ha : GLB m.avoid a)
    (bc : AtPrice m.build c) (zu : AtPrice m.finish u) (aa : AtPrice m.avoid a) :
    (selectLoss j c u = 0 ∧ 0 < necessity j a ∧ m.OptimalVia j ∧
      ∀ p, m.price p = j → m.hits p) ∨
    (selectLoss j c u = 0 ∧ necessity j a = 0 ∧ m.OptimalVia j ∧ m.OptimalAvoid j) ∨
    (0 < selectLoss j c u ∧ necessity j a = 0 ∧ m.OptimalAvoid j ∧
      ∀ p, m.price p = j → ¬ m.hits p) := by
  have v := zero_iff h bc zu
  have n := zero_avoid_iff h.whole ha aa
  by_cases sv : selectLoss j c u = 0
  · by_cases na : necessity j a = 0
    · exact .inr (.inl ⟨sv,na,v.mp sv,n.mp na⟩)
    · have pos := strictOfNe (necessity_nonneg h.whole ha) (Ne.symm na)
      exact .inl ⟨sv,pos,v.mp sv,(mandatory_iff h.whole ha aa).mp pos⟩
  · have na := (one_gap_zero h ha).resolve_left sv
    exact .inr (.inr ⟨strictOfNe (select_nonneg h) (Ne.symm sv), na, n.mp na,
      fun p eq hp => sv (v.mpr ⟨p,hp,eq⟩)⟩)

end Cut
end General


/-! ### A concrete realization by paths in a weighted transition system

Each vertex is a full state, including any reusable data, program counter
and resource state. An edge costs a natural number. Visits are defined by
inspecting vertices, independently of the algebraic cost decomposition.
Both endpoints count. No finite-graph or acyclicity hypothesis is needed.
-/
namespace Paths
variable {S : Type} {E : S → S → Nat → Prop} {s t k : S}

inductive Walk (E : S → S → Nat → Prop) : S → S → Type where
  | stop (s : S) : Walk E s s
  | step {x y z : S} (w : Nat) (edge : E x y w) (rest : Walk E y z) : Walk E x z

namespace Walk

def cost : {x y : S} → Walk E x y → Nat
  | _, _, .stop _ => 0
  | _, _, .step w _ r => w + cost r

def visits (k : S) : {x y : S} → Walk E x y → Prop
  | x, _, .stop _ => x = k
  | x, _, .step _ _ r => x = k ∨ visits k r

def append : {x y : S} → Walk E x y → Walk E y t → Walk E x t
  | _, _, .stop _, b => b
  | _, _, .step w e r, b => .step w e (append r b)

theorem start_visit (r : Walk E s t) : r.visits s := by
  cases r with
  | stop => exact rfl
  | step => exact .inl rfl

theorem append_visit (a : Walk E s k) (b : Walk E k t) :
    (a.append b).visits k := by
  induction a with
  | stop => exact b.start_visit
  | step _ _ _ ih => exact .inr (ih b)

theorem append_cost (a : Walk E s k) (b : Walk E k t) :
    (a.append b).cost = a.cost + b.cost := by
  induction a with
  | stop => simp [append,cost]
  | step _ _ _ ih => simp [append,cost,ih,Nat.add_assoc]

/-- The two pieces reconstruct the original walk, not just its bill. -/
theorem split_visit (p : Walk E s t) (hp : p.visits k) :
    ∃ (a : Walk E s k) (b : Walk E k t), p = a.append b := by
  induction p with
  | stop x =>
    change x = k at hp
    subst x
    exact ⟨.stop _,.stop _,rfl⟩
  | @step x y z w e r ih =>
    change x = k ∨ r.visits k at hp
    rcases hp with eq | hr
    · subst x
      exact ⟨.stop _,.step w e r,rfl⟩
    · obtain ⟨a,b,eq⟩ := ih hr
      exact ⟨.step w e a,b,by rw [eq]; rfl⟩

def price (p : Walk E s t) : Int := p.cost

theorem price_add (a : Walk E s k) (b : Walk E k t) :
    (a.append b).price = a.price + b.price := by
  simp only [price,append_cost,Int.ofNat_add]

end Walk

def model (E : S → S → Nat → Prop) (s k t : S) :
    Cut (Walk E s t) (Walk E s k) (Walk E k t) Int where
  price := Walk.price
  build := Walk.price
  finish := Walk.price
  hits := Walk.visits k
  split := by
    intro p hp
    obtain ⟨a,b,e⟩ := p.split_visit hp
    exact ⟨a,b,by rw [e,Walk.price_add]⟩
  paste := fun a b => ⟨a.append b, a.append_visit b, a.price_add b⟩

/-- Well-ordering of the integer event count proves attainment even
over infinitely many candidate plans. -/
theorem discrete_minimum {X : Type} (f : X → Nat) (witness : X) :
    ∃ v : Int, GLB (fun x => (f x : Int)) v ∧ AtPrice (fun x => (f x : Int)) v := by
  suffices aux : ∀ n : Nat, (∃ x, f x = n) → ∃ x, ∀ y, f x ≤ f y by
    obtain ⟨x,hx⟩ := aux _ ⟨witness,rfl⟩
    refine ⟨f x, GLB.of_min ?_ ⟨x,rfl⟩, x, rfl⟩
    exact fun y => Int.ofNat_le.mpr (hx y)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨x,rfl⟩
    by_cases e : ∃ y, f y < f x
    · obtain ⟨y,lt⟩ := e
      exact ih _ lt ⟨y,rfl⟩
    · exact ⟨x,fun y => Nat.le_of_not_gt (fun lt => e ⟨y,lt⟩)⟩

theorem available (a : Walk E s k) (b : Walk E k t) :
    ∃ j c u, (model E s k t).Optima j c u ∧
      AtPrice (model E s k t).build c ∧ AtPrice (model E s k t).finish u := by
  obtain ⟨j,hj,_⟩ := discrete_minimum Walk.cost (a.append b)
  obtain ⟨c,hc,ac⟩ := discrete_minimum Walk.cost a
  obtain ⟨u,hu,au⟩ := discrete_minimum Walk.cost b
  exact ⟨j,c,u,⟨hj,hc,hu⟩,ac,au⟩

/-- Concrete optimal-state theorem. The three infima are supplied as
specifications; the witnesses needed for the reverse direction are derived. -/
theorem optimal_state (a : Walk E s k) (b : Walk E k t) {j c u : Int}
    (h : (model E s k t).Optima j c u) :
    j - u = c ↔ ∃ p : Walk E s t, p.visits k ∧ p.price = j := by
  obtain ⟨_,_,_,opt,ac,au⟩ := available a b
  rw [opt.before.unique h.before] at ac
  rw [opt.after.unique h.after] at au
  exact Cut.value_eq_iff h ac au

/-- Even the existence of the optimum values follows from reachability. -/
theorem reachable_state (a : Walk E s k) (b : Walk E k t) :
    ∃ j c u, (model E s k t).Optima j c u ∧
      (j - u = c ↔ ∃ p : Walk E s t, p.visits k ∧ p.price = j) := by
  obtain ⟨j,c,u,h,_,_⟩ := available a b
  exact ⟨j,c,u,h,optimal_state a b h⟩

end Paths


/-! ### Regression cases

The bypass costs d. The via-K programs choose a builder (40 or 80)
and a continuation (70, 75, or 100). A visits K at (80,100), B at (40,75).
-/
namespace Examples

abbrev Plan := Option (Bool × Fin 3)
def learn (slow : Bool) : Int := if slow then 80 else 40
def solve (z : Fin 3) : Int := if z.val = 0 then 70 else if z.val = 1 then 75 else 100
def charge (d : Int) : Plan → Int
  | none => d
  | some (b,z) => learn b + solve z

def batch (d : Int) : Cut Plan Bool (Fin 3) Int where
  price := charge d
  build := learn
  finish := solve
  hits := fun p => p ≠ none
  split := by
    rintro (_ | ⟨b,z⟩) hp
    · exact False.elim (hp rfl)
    · exact ⟨b,z,rfl⟩
  paste := fun b z => ⟨some (b,z),by simp,rfl⟩

theorem batch_optima (d : Int) : (batch d).Optima (min d 110) 40 70 := by
  have lb (b : Bool) : 40 ≤ learn b := by cases b <;> decide
  have lz (z : Fin 3) : 70 ≤ solve z := by unfold solve; split <;> omega
  refine ⟨GLB.of_min ?_ ?_, GLB.of_min lb ⟨false,rfl⟩, GLB.of_min lz ⟨0,rfl⟩⟩
  · rintro (_ | ⟨b,z⟩)
    · change min d 110 ≤ d
      omega
    · change min d 110 ≤ learn b + solve z
      have h := lb b
      have k := lz z
      omega
  · by_cases h : d ≤ 110
    · exact ⟨none,show d = min d 110 by omega⟩
    · exact ⟨some (false,0),show (110 : Int) = min d 110 by omega⟩

theorem bypass (d : Int) : GLB (batch d).avoid d ∧ AtPrice (batch d).avoid d := by
  have atD : AtPrice (batch d).avoid d := ⟨⟨none,fun no => no rfl⟩,rfl⟩
  refine ⟨GLB.of_min ?_ atD, atD⟩
  rintro ⟨(_ | ⟨b,z⟩),hp⟩
  · exact Int.le_refl d
  · exact False.elim (hp (by change some (b,z) ≠ none; simp))

theorem user_example :
    GLB (batch 100).price 100 ∧ GLB (batch 100).via 110 ∧
    value (100 : Int) 70 = 30 ∧ selectLoss (100 : Int) 40 70 = 10 ∧
    ¬ (batch 100).OptimalVia 100 ∧
    (learn true - 40, selectLoss (100 : Int) 40 70, solve 2 - 70,
      charge 100 (some (true,2))) = (40,10,30,180) ∧
    (learn false - 40, selectLoss (100 : Int) 40 70, solve 1 - 70,
      charge 100 (some (false,1))) = (0,10,5,115) := by
  have h : (batch 100).Optima 100 40 70 := batch_optima 100
  refine ⟨h.whole,Cut.forced_cost h.before h.after,rfl,rfl,?_,rfl,rfl⟩
  exact fun hit => (by decide : value (100 : Int) 70 ≠ 40)
    ((Cut.optimal_via_exact h).mp hit).1

theorem tie :
    (batch 110).OptimalVia 110 ∧ (batch 110).OptimalAvoid 110 ∧
    selectLoss (110 : Int) 40 70 = 0 ∧ necessity (110 : Int) 110 = 0 := by
  have h : (batch 110).Optima 110 40 70 := batch_optima 110
  have n := bypass 110
  exact ⟨(Cut.zero_iff h ⟨false,rfl⟩ ⟨0,rfl⟩).mp rfl,
    (Cut.zero_avoid_iff h.whole n.1 n.2).mp rfl,rfl,rfl⟩

theorem mandatory :
    necessity (110 : Int) 120 = 10 ∧ (batch 120).OptimalVia 110 ∧
    ∀ p, (batch 120).price p = 110 → (batch 120).hits p := by
  have h : (batch 120).Optima 110 40 70 := batch_optima 120
  have n := bypass 120
  exact ⟨rfl,(Cut.zero_iff h ⟨false,rfl⟩ ⟨0,rfl⟩).mp rfl,
    (Cut.mandatory_iff h.whole n.1 n.2).mp (by decide)⟩
end Examples


/-! ### Negative control

Here a weak linker can always return a cheaper whole plan, but that
plan bypasses K. The value bound is sharp and all minima are attained.
Even the forward splitting property holds. The converse still fails.
-/
namespace WeakLink
def cost (p : Bool) : Int := if p then 11 else 10
def build (b : Bool) : Int := if b then 5 else 4
def finish (_ : Unit) : Int := 6
def hit (p : Bool) := p = true

theorem weak_link_insufficient :
    (∀ p, ∃ z, finish z ≤ cost p) ∧
    (∀ p, hit p → ∃ b z, cost p = build b + finish z) ∧
    (∀ b z, ∃ p, cost p ≤ build b + finish z) ∧
    GLB cost 10 ∧ GLB build 4 ∧ GLB finish 6 ∧
    AtPrice cost 10 ∧ AtPrice build 4 ∧ AtPrice finish 6 ∧
    value (10 : Int) 6 = 4 ∧
    ¬ (∃ p, hit p ∧ cost p = 10) := by
  refine ⟨?_,?_,?_,GLB.of_min ?_ ⟨false,rfl⟩, GLB.of_min ?_ ⟨false,rfl⟩,
    GLB.of_min (fun _ => Int.le_refl _) ⟨(),rfl⟩,
    ⟨false,rfl⟩,⟨false,rfl⟩,⟨(),rfl⟩,rfl,?_⟩
  · intro p
    exact ⟨(),by cases p <;> decide⟩
  · rintro p (rfl : p = true)
    exact ⟨true,(),rfl⟩
  · intro b z
    exact ⟨false,by cases b <;> cases z <;> decide⟩
  · intro p; cases p <;> decide
  · intro b; cases b <;> decide
  · rintro ⟨p,h,e⟩
    change p = true at h
    subst p
    exact (by decide : cost true ≠ 10) e
end WeakLink

/-! ### Dependency audit -/
#print axioms Cut.forced_cost
#print axioms Cut.forced_eq
#print axioms Cut.selection_gap
#print axioms Cut.loss_identity
#print axioms Cut.select_nonneg
#print axioms Cut.value_bounds
#print axioms Cut.minimum_regret
#print axioms Cut.optimal_pieces
#print axioms Cut.optimal_via_exact
#print axioms Cut.value_eq_iff
#print axioms Cut.zero_iff
#print axioms Cut.near_optimal_iff
#print axioms Cut.open_budget_iff
#print axioms Cut.three_losses
#print axioms Cut.necessity_nonneg
#print axioms Cut.one_gap_zero
#print axioms Cut.zero_avoid_iff
#print axioms Cut.mandatory_iff
#print axioms Cut.no_bypass
#print axioms Cut.trichotomy
#print axioms Paths.Walk.append_visit
#print axioms Paths.Walk.append_cost
#print axioms Paths.Walk.split_visit
#print axioms Paths.discrete_minimum
#print axioms Paths.available
#print axioms Paths.optimal_state
#print axioms Paths.reachable_state
#print axioms Examples.batch_optima
#print axioms Examples.bypass
#print axioms Examples.user_example
#print axioms Examples.tie
#print axioms Examples.mandatory
#print axioms WeakLink.weak_link_insufficient

end KnowledgeSelection

namespace KnowledgeSelection.Cut
open Scale
variable {R P B U : Type} [LE R] [LT R] [Add R] [Sub R] [OfNat R 0] [Scale R]
  {m : Cut P B U R} {j c u q : R}

/-- Theorem 5.2. No attainment is required. The supplied state must have
exactly the continuation menu, with free disposal witnessed by CanIgnore. -/
theorem value_selection (h : m.Optima j c u) (hq : GLB m.via q) (free : m.CanIgnore) :
    q = c + u ∧ c = value j u + (q-j) ∧ 0 ≤ value j u ∧ value j u ≤ c ∧
    0 ≤ q-j ∧ (value j u = c ↔ q = j) := by
  have gap := loss_identity h hq
  obtain ⟨lo,hi⟩ := value_bounds h free
  refine ⟨forced_eq h hq,?_,lo,hi,gap ▸ select_nonneg h,?_⟩
  · rw [comm, ← gap, selectLoss, cancel]
  · rw [← subZero (x := q) (y := j), ← gap, selectLoss, subZero, eq_comm]

end KnowledgeSelection.Cut
