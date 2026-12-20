import Std
/-!
# What can be identified from optimized performance?
Lean 4.19.0 and Std. A raw intervention is forced. An envelope gives
the best intervention among all allowed subsets, including doing nothing.
Costs and finite differences are signed.
-/
namespace Envelope
variable {A : Type} (sub : A → A → Prop) (g v : A → Int)

structure Realizes : Prop where
  bound : ∀ s t, sub t s → g t ≤ v s
  attain : ∀ s, ∃ t, sub t s ∧ g t = v s

def Record (s : A) := ∀ t, sub t s → t ≠ s → v t < v s
def Identified (s : A) := ∀ f : A → Int, Realizes sub f v → f s = v s

variable {sub g v}
theorem monotone (tr : ∀ a b c, sub a b → sub b c → sub a c)
    (h : Realizes sub g v) {x y} (le : sub x y) : v x ≤ v y := by
  obtain ⟨t,ht,e⟩ := h.attain x
  exact e ▸ h.bound y t (tr _ _ _ ht le)

theorem forced (re : ∀ a, sub a a) (h : Realizes sub g v)
    {s} (r : Record sub v s) : g s = v s := by
  obtain ⟨t,u,e⟩ := h.attain s
  by_cases eq : t = s
  · exact eq ▸ e
  · have lo := h.bound t t (re _)
    have hi := r t u eq
    omega

/-- If there is a tie with a proper subset, ANY smaller value at the
tied point is observationally equivalent in the unrestricted payoff model.
All other cells can be set to their observed envelope values. -/
theorem variable_cell (re : ∀ a, sub a a)
    (tr : ∀ a b c, sub a b → sub b c → sub a c)
    (h : Realizes sub g v) {s} (flat : ¬ Record sub v s)
    (w : Int) (le : w ≤ v s) :
    ∃ f, Realizes sub f v ∧ f s = w ∧ ∀ a, a ≠ s → f a = v a := by
  classical
  have tie : ∃ t, sub t s ∧ t ≠ s ∧ v t = v s := by
    apply Classical.byContradiction
    intro no
    apply flat
    intro t ht ne
    have hi := monotone tr h ht
    have neq : v t ≠ v s := fun e => no ⟨_,ht,ne,e⟩
    omega
  let f := fun a => if a = s then w else v a
  refine ⟨f,⟨?_,?_⟩,by simp [f],fun a ne => by simp [f,ne]⟩
  · intro a t ht
    have u := monotone tr h ht
    by_cases e : t = s
    · subst t; simpa [f] using Int.le_trans le u
    · simpa [f,e] using u
  · intro a
    by_cases e : a = s
    · subst a
      obtain ⟨t,r,n,u⟩ := tie
      exact ⟨t,r,by simp [f,n,u]⟩
    · exact ⟨a,re a,by simp [f,e]⟩

theorem identification (re : ∀ a, sub a a)
    (tr : ∀ a b c, sub a b → sub b c → sub a c)
    (h : Realizes sub g v) (s : A) :
    Identified sub v s ↔ Record sub v s := by
  constructor
  · intro id
    apply Classical.byContradiction
    intro flat
    obtain ⟨f,rf,w,_⟩ := variable_cell re tr h flat (v s - 1) (by omega)
    have hi := id f rf
    omega
  · exact fun r f hf => forced re hf r
#print axioms monotone
#print axioms forced
#print axioms variable_cell
#print axioms identification
end Envelope

namespace Contrast
abbrev Table := Bool → Bool → Bool → Int
def third (g : Table) := g true true true - g true true false -
  g true false true - g false true true + g true false false +
  g false true false + g false false true - g false false false
def on (b : Bool) : Int := if b then 1 else 0
def old : Table := fun k r l => (if k && r && l then 500 else 0) - 99*on k - 5*on l
def pairs : Table := fun k r l =>
  264*(on (k && r)+on (k && l)+on (r && l))-132*(on k+on r+on l)
def negative : Table := fun k r l => pairs k r l - (if k && !r && !l then 50 else 0)
def visible : Table := fun k r l => if k && r && l then 396 else 0
def allowed (a x : Bool) := a = true → x = true
def Optimal (f v : Table) := ∀ x y z,
  (∃ a b c, allowed a x ∧ allowed b y ∧ allowed c z ∧ f a b c = v x y z) ∧
  ∀ a b c, allowed a x → allowed b y → allowed c z → f a b c ≤ v x y z

theorem same_observation :
    Optimal old visible ∧ Optimal pairs visible ∧ Optimal negative visible ∧
    third old = 500 ∧ third pairs = 0 ∧ third negative = -50 ∧ third visible = 396 := by
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl⟩ <;> unfold Optimal allowed <;> decide +kernel

theorem split (g v : Table) :
    third v = third g + third (fun k r l => v k r l - g k r l) := by
  simp only [third]
  omega

/-- Shift in the raw triple contrast under arbitrary separate module
activation costs is zero. The envelope need not have this invariance. -/
theorem fixed_prices (g : Table) (u w z : Bool → Int) :
    third (fun k r l => g k r l - u k - w r - z l) = third g := by
  simp only [third]
  omega
#print axioms same_observation
#print axioms split
#print axioms fixed_prices
end Contrast

namespace Continuing
def blind (m : Nat) := 30*m
def early (m : Nat) := 99+5+25*m
/-- There are t+1 new questions. The first blind verified submission
costs 30 in expectation. Use its feedback for calibration. -/
def late (t : Nat) := 99+30+5+25*t
theorem gap (t : Nat) : late t = early (t+1) + 5 := by
  unfold late early
  omega
theorem optional_gap (t : Nat) :
    min (blind (t+1)) (early (t+1)) ≤ min (blind (t+1)) (late t) ∧
    min (blind (t+1)) (late t) ≤ min (blind (t+1)) (early (t+1)) + 5 := by
  rw [gap]
  omega
theorem costs : blind 100 = 3000 ∧ early 100 = 2604 ∧ late 99 = 2609 :=
  ⟨rfl,rfl,rfl⟩
#print axioms gap
#print axioms optional_gap
#print axioms costs
end Continuing

namespace Matched
/-- The common public PA machine. Build L2 if seeded, read the
training multiplication 3*1 and build L3 if updating. Every enabled
tactic pays one private selector slot. A lemma scan costs one per entry. -/
def n (b : Bool) : Nat := if b then 1 else 0
def init (k r l : Bool) :=
  n k+n r+n l + (if k then 3 else 0) +
    (if l then 1+n k+(if k then 2 else 4) else 0)
def run (k r l : Bool) (a b : Nat) :=
  let best := if l && a ≥ 3 then 3 else if k && a ≥ 2 then 2 else 0
  let t := a+1-best
  b+1+n k+n l +
    (if r && t>1 && b≥2 then 3+min (b*t) (t+b) else b*t)
def online (k r l : Bool) := run k r l 2 3 + run k r l 3 8
def cost (k r l : Bool) := init k r l + online k r l
def profile (k r l : Bool) : Int × Int × Int :=
  ((online false r false : Int)-online k r false,
   (online false false false : Int)-online false r false,
   (online k r false : Int)-online k r l)

theorem tie : cost true false false = 38 ∧ cost false true false = 38 ∧
    cost false false true = 38 ∧ cost true true true = 38 :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem best_eight : cost true true false = 36 ∧ ∀ k r l, 36 ≤ cost k r l := by
  decide +kernel
theorem components :
    profile true false false = (20,0,0) ∧ profile false true false = (0,17,0) ∧
    profile false false true = (0,0,22) ∧ profile true true true = (6,17,3) := by
  decide +kernel

/-- Only a timer is visible to the decoder. Its first input controls
whether training has occurred. None of these events is a scored item. -/
def decode (time : Bool → Nat → Nat → Nat) : Bool × Bool × Bool :=
  (decide (time false 2 1 < time false 1 1),
   decide (time false 9 10 = time false 9 9 + 2),
   decide (time true 3 5 < time false 3 5))

theorem heldout :
    ∀ k r l : Bool, decode (fun train => run k r (l && train)) = (k,r,l) := by
  decide +kernel

def Timer (k r l : Bool) := fun train => run k r (l && train)
theorem identifiable (k r l k' r' l' : Bool) (h : Timer k r l = Timer k' r' l') :
    (k,r,l)=(k',r',l') := by
  have c := congrArg decode h
  unfold Timer at c
  simpa only [heldout] using c

#print axioms tie
#print axioms best_eight
#print axioms components
#print axioms heldout
#print axioms identifiable
end Matched

namespace Mechanism
/-- A raw response table cannot by itself certify the arity of the
implementing primitives when hidden variables can be introduced. -/
theorem cascade (g : Contrast.Table) :
    ∃ (stage1 : Bool → Bool → Bool × Bool)
      (stage2 : Bool × Bool → Bool → Int),
        ∀ k r l, g k r l = stage2 (stage1 k r) l :=
  ⟨Prod.mk, fun x l => g x.1 x.2 l, fun _ _ _ => rfl⟩

def chain : Contrast.Table := fun k r l =>
  Contrast.on ((k && r) && l)
theorem two_binary_steps : Contrast.third chain = 1 := rfl
#print axioms cascade
#print axioms two_binary_steps
end Mechanism

/-! Learning as a finite, verifiable synthesis task. The output is one
uniform choice of a builder before the histories are drawn. Test rows
represent the declared empirical objective; selection uses histories
only. A fee per row is charged for the corresponding build and a fixed
number of later uses. The meta-level auditing work is not an extra
event in the deployed program. -/
namespace Synthesis
structure Row (H X : Type) where
  history : H
  future : List X

structure Protocol (A H K X : Type) where
  build : A → H → K
  fee : A → H → Nat
  valid : K → X → Bool
  solve : K → X → Nat

variable {A H K X : Type} (p : Protocol A H K X)
def rowCost (a : A) (w : Row H X) : Nat :=
  p.fee a w.history + (w.future.map (p.solve (p.build a w.history))).sum
def total (ws : List (Row H X)) (a : A) : Nat :=
  (ws.map (rowCost p a)).sum
def solves (ws : List (Row H X)) (a : A) :=
  ∀ w ∈ ws, ∀ x ∈ w.future, p.valid (p.build a w.history) x = true
def verify (ws : List (Row H X)) (budget : Nat) (a : A) : Bool :=
  (ws.all (fun w => w.future.all (p.valid (p.build a w.history)))) &&
    decide (total p ws a ≤ budget)

theorem same_witness (ws : List (Row H X)) (budget : Nat) (a : A) :
    verify p ws budget a = true ↔ solves p ws a ∧ total p ws a ≤ budget := by
  simp [verify,solves,List.all_eq_true]

theorem reduction (ws : List (Row H X)) (budget : Nat) :
    (∃ a, solves p ws a ∧ total p ws a ≤ budget) ↔
    ∃ a, verify p ws budget a = true := by
  simp only [same_witness]

theorem amortize (build without withK m : Nat) (weak : withK ≤ without) :
    build + m*withK ≤ m*without ↔ build ≤ m*(without-withK) := by
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left m weak
  omega
#print axioms same_witness
#print axioms reduction
#print axioms amortize
end Synthesis
