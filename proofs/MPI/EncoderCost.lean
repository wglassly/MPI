import MPI.DiscoveryBound
import MPI.TransferLearning

/-!
# Target risk, stored states and the price of constructing a key

A deterministic tree can read coordinates adaptively. Only a terminal key
crosses the interface. The decoder cannot observe the path. Its computation
and the encoder's other operations are free in this coordinate-query model.
Coordinates are numbered from zero. Finite cubes use the first n positions
of DiscoveryBound.Input. Unused positions can be fixed to a public padding.
The path arguments even permit additional independent coordinates.
-/
set_option autoImplicit false
namespace EncoderCost
open DiscoveryBound
variable {Z A C : Type}

/-- A single preinstalled finite tree may revisit coordinates or stop early. -/
inductive Tree (Z : Type) where
  | leaf (z : Z)
  | ask (i : Nat) (no yes : Tree Z)

namespace Tree
def run : Tree Z → Input → Z
  | .leaf z, _ => z
  | .ask i l r, x => if x i then r.run x else l.run x

def trace : Tree Z → Input → List Nat
  | .leaf _, _ => []
  | .ask i l r, x => i :: (if x i then r.trace x else l.trace x)

def reads (t : Tree Z) (x : Input) := (t.trace x).length

def relabel (g : Z → A) : Tree Z → Tree A
  | .leaf z => .leaf (g z)
  | .ask i l r => .ask i (l.relabel g) (r.relabel g)

theorem labels (g : Z → A) (t : Tree Z) (x : Input) :
    (t.relabel g).run x = g (t.run x) ∧ (t.relabel g).trace x = t.trace x := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask i l r hl hr => cases v : x i <;> simp [relabel,run,trace,v,hl,hr]

theorem stable (t : Tree Z) (x : Input) {i : Nat} (free : i ∉ t.trace x) :
    t.run (flip i x) = t.run x := by
  induction t with
  | leaf => rfl
  | ask j l r hl hr =>
    simp only [trace,List.mem_cons,not_or] at free
    rw [run,run,flip_other (Ne.symm free.1)]
    cases e : x j
    · simp [e] at free ⊢; exact hl free.2
    · simp [e] at free ⊢; exact hr free.2

theorem must (t : Tree Z) (x : Input) (i : Nat)
    (changes : t.run (flip i x) ≠ t.run x) : i ∈ t.trace x := by
  by_cases h : i ∈ t.trace x
  · exact h
  · exact False.elim (changes (t.stable x h))
end Tree

/-- Section 10, for a particular installed decoder. Histories can be
repeated in xs to represent positive integral weights. -/
theorem risk_iff (xs : List Input) (risk : Input → A → Int) (best : Input → A)
    (opt : QuotientRisk.Full xs risk best) (t : Tree Z) (g : Z → A) :
    QuotientRisk.cost xs risk best = QuotientRisk.cost xs risk (g ∘ t.run) ↔
    ∀ x ∈ xs, QuotientRisk.BestAt risk x (g (t.run x)) := by
  have v := (QuotientRisk.mono_exact xs (fun x => risk x (best x))
    (fun x => risk x (g (t.run x))) (fun x h => opt x h _)).2
  constructor
  · intro e x h a
    rw [← v.mp e x h]
    exact opt x h a
  · intro w
    exact v.mpr (fun x h => Int.le_antisymm (opt x h _) (w x h _))

/-- A decision tree restricted to actions in the image of an installed
menu has precisely the same achievable trace profiles as encoding keys.
The trace test can specify a worst case or an aggregate query budget. -/
theorem menu_iff [Inhabited Z] (ok : Input → A → Prop)
    (accept : (Input → List Nat) → Prop) :
    (∃ (t : Tree Z) (g : Z → A), accept t.trace ∧ ∀ x, ok x (g (t.run x))) ↔
    (∃ (p : Tree A) (menu : Z → A), accept p.trace ∧
      ∀ x, ok x (p.run x) ∧ ∃ z, menu z = p.run x) := by
  constructor
  · rintro ⟨t,g,b,u⟩
    refine ⟨t.relabel g,g,?_,?_⟩
    · rwa [show (t.relabel g).trace = t.trace from funext fun x => (t.labels g x).2]
    · intro x
      rw [(t.labels g x).1]
      exact ⟨u x,t.run x,rfl⟩
  · rintro ⟨p,g,b,u⟩
    classical
    let index (a : A) : Z := if h : ∃ z, g z = a then h.choose else default
    refine ⟨p.relabel index,g,?_,?_⟩
    · rwa [show (p.relabel index).trace = p.trace from funext fun x => (p.labels index x).2]
    · intro x
      have h := (u x).2
      have e : g (index (p.run x)) = p.run x := by
        unfold index; rw [dif_pos h]; exact h.choose_spec
      rw [(p.labels index x).1,e]
      exact (u x).1

/-- With unique optimal actions, the minimum acquisition profile is
unchanged if one stores just the action. Additional labels cannot help. -/
theorem compress (t : Tree Z) (g : Z → A) (f : Input → A)
    (h : ∀ x, g (t.run x) = f x) :
    ∃ p : Tree A, p.run = f ∧ p.trace = t.trace :=
  ⟨t.relabel g,funext fun x => ((t.labels g x).1).trans (h x),
    funext fun x => (t.labels g x).2⟩

/-- Compute XOR directly into the one stored bit. -/
def scan : List Nat → Tree Bool
  | [] => .leaf false
  | i::s => .ask i (scan s) ((scan s).relabel Bool.not)

theorem scan_exact (s : List Nat) (x : Input) :
    (scan s).run x = parity s x ∧ (scan s).trace x = s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i s ih =>
    have h := (scan s).labels Bool.not x
    cases e : x i <;> simp [scan,Tree.run,Tree.trace,parity,e,h,ih]

theorem need_all (s : List Nat) (nd : s.Nodup) (t : Tree Z) (g : Z → Bool)
    (lossless : ∀ x, g (t.run x) = parity s x) (x : Input) :
    s ⊆ t.trace x ∧ s.length ≤ t.reads x := by
  have inc : s ⊆ t.trace x := by
    intro i hi
    apply t.must x i
    intro e
    have h := congrArg g e
    rw [lossless,lossless,parity_switch nd hi] at h
    cases a : parity s x <;> simp [a] at h
  refine ⟨inc,Nat.le_of_not_gt ?_⟩
  intro less
  obtain ⟨i,hi,f⟩ := missing (seen:=t.trace x) nd less
  exact f (inc hi)

theorem both_outputs {s : List Nat} (nd : s.Nodup) {i : Nat} (hi : i ∈ s)
    (t : Tree Z) (g : Z → Bool) (h : ∀ x, g (t.run x) = parity s x)
    (x : Input) : t.run (flip i x) ≠ t.run x := by
  intro e
  have v := congrArg g e
  rw [h,h,parity_switch nd hi] at v
  cases a : parity s x <;> simp [a] at v

def hits (f : Input → Bool) (b : Bool) (x : Input) : Nat :=
  if f x = b then 1 else 0

/-- Enumeration is exactly uniform on the listed coordinates. -/
theorem balanced {s sample : List Nat} {i : Nat} (nd : s.Nodup) (hi : i ∈ s)
    (mem : i ∈ sample) (b : Bool) (x : Input) :
    2 * tally sample (hits (parity s) b) x = 2 ^ sample.length := by
  let f := hits (parity s) b
  have e : (fun y => f (flip i y)+f y) = (fun _ => 1) := by
    funext y
    simp only [f,hits,parity_switch nd hi]
    cases b <;> cases parity s y <;> rfl
  have a := tally_add sample (fun y => f (flip i y)) f x
  rw [e,tally_const,Nat.mul_one,tally_flip mem] at a
  exact (Nat.two_mul _).trans a.symm

def first : Input → Bool := fun x => x 0

theorem first_eq : first = parity [0] := by
  funext x
  simp [first,parity]

/-- Exactly one bit of output for each canonical key. The lower
bound quantifies over encoders and decoders into any key alphabet Z. -/
theorem separation (n : Nat) (hn : 0 < n) (x : Input) :
    let s := List.range n
    (∀ b, tally s (hits first b) x = 2^(n-1) ∧
          tally s (hits (parity s) b) x = 2^(n-1)) ∧
    ((scan [0]).run x = first x ∧ (scan [0]).reads x = 1) ∧
    ((scan s).run x = parity s x ∧ (scan s).reads x = n) ∧
    (∀ (t : Tree Z) (g : Z → Bool),
      (∀ y, g (t.run y) = first y) → 1 ≤ t.reads x) ∧
    (∀ (t : Tree Z) (g : Z → Bool),
      (∀ y, g (t.run y) = parity s y) → n ≤ t.reads x) := by
  intro s
  have u : 0 ∈ s := List.mem_range.mpr hn
  have v : s.length = n := List.length_range
  have nd : s.Nodup := List.nodup_range
  have e : 2^n = 2^(n-1)*2 := by
    rw [← Nat.pow_succ, show (n-1).succ = n by omega]
  rw [first_eq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b
    have a := balanced (s:=[0]) (by simp) (by simp) u b x
    have d := balanced nd u u b x
    rw [v,e] at a d
    omega
  · exact ⟨(scan_exact ..).1,by rw [Tree.reads,(scan_exact ..).2]; rfl⟩
  · exact ⟨(scan_exact ..).1,by rw [Tree.reads,(scan_exact ..).2,v]⟩
  · intro t g h
    exact (need_all [0] (by simp) t g h x).2
  · intro t g h
    exact v ▸ (need_all s nd t g h x).2

theorem tally_mono (s : List Nat) (f g : Input → Nat)
    (h : ∀ x, f x ≤ g x) (x : Input) :
    tally s f x ≤ tally s g x := by
  induction s generalizing f g with
  | nil => exact h x
  | cons i s ih =>
    rw [tally,tally]
    exact ih _ _ (fun y => Nat.add_le_add (h _) (h _))

namespace Ties
inductive Group | left | mid | right deriving DecidableEq
inductive Action | bit (b : Bool) | tag (u : Group) deriving DecidableEq

def bucket (x : Input) : Group :=
  if x 0 then (if x 1 then .right else .mid) else .left

def good (n : Nat) (x : Input) (a : Action) : Prop :=
  a = .bit (parity (List.range n) x) ∨ a = .tag (bucket x)

def loss (n : Nat) (x : Input) (a : Action) : Int :=
  if a == .bit (parity (List.range n) x) || a == .tag (bucket x) then 0 else 1

theorem best_iff (n : Nat) (x : Input) (a : Action) :
    QuotientRisk.BestAt (loss n) x a ↔ good n x a := by
  have eq (u : Action) : loss n x u = 0 ↔ good n x u := by
    by_cases v : u = .bit (parity (List.range n) x) <;> simp [loss,good,v]
  constructor
  · intro h
    have v := h (.tag (bucket x))
    rw [(eq _).mpr (.inr rfl)] at v
    apply (eq _).mp
    unfold loss at v ⊢
    split at v <;> simp_all
  · intro h u
    rw [(eq _).mpr h]
    unfold loss; split <;> omega

def legal (n : Nat) (t : Tree Z) (g : Z → Action) : Prop :=
  ∀ x, good n x (g (t.run x))

theorem risk_cut (n : Nat) (xs : List Input) (t : Tree Z) (g : Z → Action) :
    QuotientRisk.cost xs (loss n) (Action.tag ∘ bucket) =
      QuotientRisk.cost xs (loss n) (g ∘ t.run) ↔
    ∀ x ∈ xs, good n x (g (t.run x)) := by
  have h : QuotientRisk.Full xs (loss n) (Action.tag ∘ bucket) :=
    fun x _ => (best_iff n x _).mpr (.inr rfl)
  rw [risk_iff xs (loss n) _ h]
  simp only [best_iff]

/-- Every edge of the 2 by 3 action relation is realized. -/
theorem realize (n : Nat) (hn : 3 ≤ n) (b : Bool) (u : Group) :
    ∃ x : Input, parity (List.range n) x = b ∧ bucket x = u := by
  let x : Input := fun i =>
    if i = 0 then decide (u ≠ .left) else decide (i = 1 ∧ u = .right)
  have e : bucket x = u := by cases u <;> simp [bucket,x]
  by_cases p : parity (List.range n) x = b
  · exact ⟨x,p,e⟩
  refine ⟨flip 2 x,?_,?_⟩
  · rw [parity_switch List.nodup_range (List.mem_range.mpr hn)]
    cases a : parity (List.range n) x <;> cases b <;> simp_all
  · simpa only [bucket,flip_other (show 0 ≠ 2 by decide),
      flip_other (show 1 ≠ 2 by decide)] using e

theorem three_required (f : Bool → Action)
    (h : ∀ u, ∃ z, f z = .tag u) : False := by
  obtain ⟨a,p⟩ := h .left
  obtain ⟨b,q⟩ := h .mid
  obtain ⟨c,r⟩ := h .right
  cases a <;> cases b <;> cases c <;> simp_all

/-- With a two-key memory the decoder is forced to use both parity
actions. No other menu of size at most two works. -/
theorem forced {n : Nat} (hn : 3 ≤ n) {t : Tree Bool} {g : Bool → Action}
    (h : legal n t g) (b : Bool) : ∃ z, g z = .bit b := by
  apply Classical.byContradiction
  intro absent
  apply three_required g
  intro u
  obtain ⟨x,e,p⟩ := realize n hn b u
  have v := h x
  rw [good,e,p] at v
  exact ⟨t.run x,v.resolve_left (fun k => absent ⟨_,k⟩)⟩

theorem forced_bit {n : Nat} (hn : 3 ≤ n) {t : Tree Bool} {g : Bool → Action}
    (h : legal n t g) (x : Input) :
    g (t.run x) = .bit (parity (List.range n) x) := by
  obtain ⟨a,p⟩ := forced hn h false
  obtain ⟨b,q⟩ := forced hn h true
  rcases h x with u|u
  · exact u
  · cases a <;> cases b <;> cases v : t.run x <;> simp_all

theorem two_lower {n : Nat} (hn : 3 ≤ n) {t : Tree Bool} {g : Bool → Action}
    (h : legal n t g) (x : Input) : n ≤ t.reads x := by
  let decode : Action → Bool := fun a => match a with
    | .bit b => b
    | .tag _ => false
  have e : ∀ y, (decode ∘ g) (t.run y) = parity (List.range n) y := by
    intro y
    rw [Function.comp_apply,forced_bit hn h]
  simpa only [List.length_range] using
    (need_all (List.range n) List.nodup_range t (decode ∘ g) e x).2

theorem two_upper (n : Nat) :
    legal n (scan (List.range n)) Action.bit ∧
    ∀ x, (scan (List.range n)).reads x = n := by
  constructor
  · intro x
    rw [(scan_exact ..).1]; exact .inl rfl
  · intro x
    rw [Tree.reads,(scan_exact ..).2,List.length_range]

variable {n : Nat}

def route : Tree Group := .ask 0 (.leaf .left) (.ask 1 (.leaf .mid) (.leaf .right))
def fee (x : Input) := if x 0 then 2 else 1

theorem three_upper (n : Nat) :
    legal n route Action.tag ∧ ∀ x, route.reads x = fee x := by
  constructor
  · intro x
    right
    cases e : x 0 <;> cases v : x 1 <;> simp [route,Tree.run,bucket,e,v]
  · intro x
    cases e : x 0 <;> cases v : x 1 <;> simp [route,Tree.reads,Tree.trace,fee,e,v]

/-- On both sides of the first coordinate, flipping it changes both
acceptable actions. On the right side coordinate 1 has this property too. -/
theorem incompatible (x : Input) {i : Nat} (m : i < n)
    (u : bucket (flip i x) ≠ bucket x) {a : Action} (p : good n x a) :
    ¬ good n (flip i x) a := by
  intro q
  rw [good,parity_switch List.nodup_range (List.mem_range.mpr m)] at q
  rcases p with rfl|rfl <;> simp [Ne.symm u] at q

theorem cross_zero (x : Input) : bucket (flip 0 x) ≠ bucket x := by
  cases u : x 0 <;> cases v : x 1 <;> simp [bucket,flip_same,flip_other,u,v]

theorem cross_one (x : Input) (u : x 0 = true) : bucket (flip 1 x) ≠ bucket x := by
  cases v : x 1 <;> simp [bucket,flip_same,flip_other,u,v]

theorem one_impossible (hn : 3 ≤ n) (t : Tree Unit) (g : Unit → Action) :
    ¬legal n t g := by
  intro h
  let x : Input := fun _ => false
  have w := h (flip 0 x)
  rw [Subsingleton.elim (t.run (flip 0 x)) (t.run x)] at w
  exact incompatible (n:=n) x (i:=0) (by omega) (cross_zero x) (h x) w

/-- The lower bound is pointwise even with unlimited storage and a
decoder of arbitrary size. -/
theorem any_lower (hn : 3 ≤ n) {t : Tree Z} {g : Z → Action}
    (h : legal n t g) (x : Input) : fee x ≤ t.reads x := by
  have sensitive (i : Nat) (hi : i < n) (u : bucket (flip i x) ≠ bucket x) :
      i ∈ t.trace x := by
    apply t.must x i
    intro e
    have v := h (flip i x)
    rw [e] at v
    exact incompatible x hi u (h x) v
  have a := sensitive 0 (by omega) (cross_zero x)
  unfold fee Tree.reads
  split
  · rename_i u
    have b := sensitive 1 (by omega) (cross_one x u)
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨i,f,w⟩ := missing (s:=[0,1]) (seen:=t.trace x) (by decide) small
    simp only [List.mem_cons,List.not_mem_nil,or_false] at f
    rcases f with rfl|rfl <;> contradiction
  · exact List.length_pos_of_mem a

theorem fee_sum (hn : 3 ≤ n) (x : Input) :
    2*tally (List.range n) fee x = 3*2^n := by
  have e : (fun y => fee (flip 0 y) + fee y) = fun _ => 3 := by
    funext y
    cases h : y 0 <;> simp [fee,flip_same,h]
  have t := tally_add (List.range n) (fun y => fee (flip 0 y)) fee x
  have p : 0 ∈ List.range n := List.mem_range.mpr (by omega)
  rw [e,tally_const,List.length_range,tally_flip p,Nat.mul_comm _ 3] at t
  exact (Nat.two_mul _).trans t.symm

theorem frontier (hn : 3 ≤ n) (x : Input) :
    let cube := List.range n
    (∀ (t : Tree Unit) (g : Unit → Action), ¬ legal n t g) ∧
    (∀ (t : Tree Bool) (g : Bool → Action), legal n t g →
      n * 2^n ≤ tally cube t.reads x) ∧
    (∃ (t : Tree Bool) (g : Bool → Action), legal n t g ∧
      tally cube t.reads x = n * 2^n) ∧
    (∀ (t : Tree Z) (g : Z → Action), legal n t g →
      3 * 2^n ≤ 2 * tally cube t.reads x) ∧
    (legal n route Action.tag ∧ 2 * tally cube route.reads x = 3 * 2^n) := by
  intro cube
  have p : tally cube (fun _ => n) x = n*2^n := by
    rw [tally_const,show cube.length = n from List.length_range,Nat.mul_comm]
  refine ⟨one_impossible hn,?_,?_,?_,(three_upper n).1,?_⟩
  · intro t g h
    rw [← p]
    exact tally_mono _ _ _ (two_lower hn h) _
  · obtain ⟨v,w⟩ := two_upper n
    exact ⟨_,_,v,(congrArg (fun f => tally cube f x) (funext w)).trans p⟩
  · intro t g h
    rw [← fee_sum hn x]
    exact Nat.mul_le_mul_left 2 (tally_mono _ _ _ (any_lower hn h) _)
  · rw [show route.reads = fee from funext (three_upper n).2]
    exact fee_sum hn x

/-- Twice the uniform expected cost, with a fixed charge per stored
bit. One bit supports the two-label code. Two bits support three labels. -/
theorem bit_price (n p d : Nat) :
    2*n*d+2*p ≤ 3*d+4*p ↔ 2*n*d ≤ 3*d+2*p := by
  omega

end Ties

/-! A control where either the first coordinate or parity may be reported
with its name. The two keys are individually state-minimal, yet the optimal
query count for this common task is one. -/
namespace Either
inductive Answer | firstBit (b : Bool) | xorBit (b : Bool) deriving DecidableEq

def accepts (n : Nat) (x : Input) (a : Answer) :=
  a = .firstBit (first x) ∨ a = .xorBit (parity (List.range n) x)

theorem common_task (n : Nat) (hn : 0 < n) :
    (∀ x, accepts n x (.firstBit ((scan [0]).run x))) ∧
    (∀ x, accepts n x (.xorBit ((scan (List.range n)).run x))) ∧
    (∀ a, ¬ ∀ x, accepts n x a) := by
  refine ⟨fun x => .inl ?_,fun x => .inr ?_,?_⟩
  · rw [(scan_exact ..).1,first_eq]
  · rw [(scan_exact ..).1]
  · intro a h
    let x : Input := fun _ => false
    have u := h x
    have v := h (flip 0 x)
    have e := parity_switch (s:=List.range n) List.nodup_range (List.mem_range.mpr hn) x
    cases a <;> simp [accepts,first,flip_same,e] at u v <;> simp_all

end Either

namespace Ties
variable {n : Nat}

/-- Price per stored bit is p/d, d positive. Tally is a sum over the cube.
Scale expected bills by d times the number of histories before comparing. -/
def scaled (n p d bits : Nat) (t : Tree Z) (x : Input) :=
  d * tally (List.range n) t.reads x + p * bits * 2^n

theorem two_priced (hn : 3 ≤ n) (p d : Nat) (x : Input)
    {t : Tree Bool} {g : Bool → Action} (h : legal n t g) :
    scaled n p d 1 (scan (List.range n)) x ≤ scaled n p d 1 t x := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply tally_mono
  intro y
  rw [(two_upper n).2 y]
  exact two_lower hn h y

theorem many_priced (hn : 3 ≤ n) (p d bits : Nat) (hb : 2 ≤ bits) (x : Input)
    {t : Tree Z} {g : Z → Action} (h : legal n t g) :
    scaled n p d 2 route x ≤ scaled n p d bits t x := by
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply tally_mono
    intro y
    rw [(three_upper n).2 y]
    exact any_lower hn h y
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)

theorem switch (hn : 3 ≤ n) (p d : Nat) (x : Input) :
    scaled n p d 1 (scan (List.range n)) x ≤ scaled n p d 2 route x ↔
      2*n*d ≤ 3*d + 2*p := by
  have q : tally (List.range n) (scan (List.range n)).reads x = 2^n*n := by
    rw [show (scan (List.range n)).reads = (fun _ => n) from funext (two_upper n).2,
        tally_const,List.length_range]
  have f := (frontier (Z:=Bool) hn x).2.2.2.2.2
  have a : 2*scaled n p d 1 (scan (List.range n)) x = (2*n*d+2*p)*2^n := by
    rw [scaled,q,Nat.mul_one,Nat.mul_add,Nat.add_mul]
    ac_rfl
  have b : 2*scaled n p d 2 route x = (3*d+4*p)*2^n := by
    rw [scaled,Nat.mul_add,← Nat.mul_assoc 2 d,Nat.mul_comm 2 d,Nat.mul_assoc d 2,
        f,Nat.add_mul,show (4:Nat) = 2*2 from rfl]
    ac_rfl
  rw [← bit_price n p d]
  have lt := Nat.two_pow_pos n
  constructor
  · intro h
    have w := Nat.mul_le_mul_left 2 h
    rw [a,b] at w
    exact Nat.le_of_mul_le_mul_right w lt
  · intro h
    have w := Nat.mul_le_mul_right (2^n) h
    rw [← a,← b] at w
    exact Nat.le_of_mul_le_mul_left w (by decide)

end Ties
end EncoderCost
