import Std

/-!
# Transfer, quotient states and interdependent abilities
Lean 4.19.0, Std. All differences are signed. Finite rational expectations
are represented by sums with a common positive denominator. The test solver
and the update algorithm are fixed before the fresh environment is drawn.
-/
namespace Transfer

/-- All branches start equally warm. The decoy retains a state from
an independent history. The learning bill is incremental, paid once. -/
structure Trial where
  warm : Int
  aligned : Int
  decoy : Int
  bill : Int

def gross (t : Trial) := t.warm - t.aligned
def alignment (t : Trial) := t.decoy - t.aligned
def common (t : Trial) := t.warm - t.decoy
def net (t : Trial) (m : Nat) := (m:Int) * gross t - t.bill

theorem paired (t : Trial) : gross t = common t + alignment t := by
  unfold gross common alignment
  omega

theorem no_update (t : Trial) (h : t.aligned = t.warm) (m : Nat) :
    gross t = 0 ∧ net t m = -t.bill := by simp [gross,net,h]

theorem same_startup (t : Trial) (b : Int) :
    gross ⟨t.warm+b,t.aligned+b,t.decoy+b,t.bill⟩ = gross t ∧
    alignment ⟨t.warm+b,t.aligned+b,t.decoy+b,t.bill⟩ = alignment t := by
  simp [gross,alignment]; omega

theorem break_even (t : Trial) (m : Nat) :
    0 < net t m ↔ t.bill < (m:Int) * gross t := by unfold net; omega

theorem user_example (b : Int) :
    gross ⟨1000,10,1000,b⟩ = 990 ∧ net ⟨1000,10,1000,b⟩ 1 = 990-b := by
  simp [gross,net]

/-- Compare adjacent ratios by cross multiplication with positive
denominators. This growth occurs for a solver with no update. -/
theorem amortization_only (m : Nat) :
    m * (100+(m+1)) < (m+1)*(100+m) := by
  rw [Nat.succ_mul, show 100+(m+1)=(100+m)+1 by omega,Nat.mul_succ]
  omega

/-- A performance gap in the non-adaptive baseline can inflate gross gain. -/
theorem baseline (cold post blind adaptive : Int) :
    cold - post = (blind - adaptive) + (cold - blind) - (post - adaptive) := by omega

#print axioms paired
#print axioms no_update
#print axioms same_startup
#print axioms break_even
#print axioms user_example
#print axioms amortization_only
#print axioms baseline
end Transfer

namespace QuotientRisk
variable {H A K : Type}
def sum (xs : List H) (f : H → Int) : Int := (xs.map f).sum

theorem mono_exact (xs : List H) (f g : H → Int)
    (le : ∀ h ∈ xs, f h ≤ g h) :
    sum xs f ≤ sum xs g ∧
      (sum xs f = sum xs g ↔ ∀ h ∈ xs, f h = g h) := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have h := le x List.mem_cons_self
    obtain ⟨lb,eq⟩ := ih (fun y m => le y (List.mem_cons_of_mem x m))
    simp only [sum,List.map_cons,List.sum_cons] at lb eq ⊢
    constructor
    · omega
    · constructor
      · intro e y hy
        rcases List.mem_cons.mp hy with rfl|ht
        · omega
        · exact eq.mp (by omega) y ht
      · intro all
        have a := all x List.mem_cons_self
        have b := eq.mpr (fun y hy => all y (List.mem_cons_of_mem x hy))
        omega

variable (xs : List H) (risk : H → A → Int)
def cost (policy : H → A) := sum xs (fun h => risk h (policy h))
def BestAt (h : H) (a : A) := ∀ b, risk h a ≤ risk h b
def Full (f : H → A) := ∀ h ∈ xs, BestAt risk h (f h)
def ByKey (k : H → K) (g : K → A) :=
  ∀ b : K → A, cost xs risk (g ∘ k) ≤ cost xs risk (b ∘ k)

/-- At a fixed key, each positive-mass history must allow the same
optimizing action. This permits ties. -/
theorem lossless (k : H → K) (f : H → A) (opt : Full xs risk f) :
    (∃ g : K → A, cost xs risk f = cost xs risk (g ∘ k)) ↔
    ∀ c, ∃ a, ∀ h ∈ xs, k h = c → BestAt risk h a := by
  constructor
  · rintro ⟨g,e⟩ c
    have z := mono_exact xs (fun h => risk h (f h)) (fun h => risk h (g (k h)))
      (fun h u => opt h u _)
    refine ⟨g c,?_⟩
    intro h u hc b
    have eq : risk h (f h) = risk h (g (k h)) := z.2.mp e h u
    rw [← hc,← eq]
    exact opt h u b
  · intro ok
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice ok
    refine ⟨g,?_⟩
    apply (mono_exact xs (fun h => risk h (f h)) (fun h => risk h (g (k h)))
      (fun h u => opt h u _)).2.mpr
    intro h u
    exact Int.le_antisymm (opt h u _) (hg (k h) h u rfl _)

/-- A compressed key cannot improve ideal decision cost. -/
theorem bounds (k : H → K) (f : H → A) (opt : Full xs risk f)
    (g : K → A) (kg : ByKey xs risk k g) (blind : A) (use : K → A) :
    cost xs risk f ≤ cost xs risk (g ∘ k) ∧
    cost xs risk (g ∘ k) ≤ cost xs risk (fun _ => blind) ∧
    cost xs risk (g ∘ k) ≤ cost xs risk (use ∘ k) :=
  ⟨(mono_exact xs (fun h => risk h (f h)) (fun h => risk h (g (k h)))
    (fun h u => opt h u _)).1,kg (fun _ => blind),kg use⟩

/-- Exact account of realized savings. The setup bill is not folded
into the oracle comparison. -/
theorem account (blind full compressed actual bill : Int)
    (a : full ≤ compressed) (b : compressed ≤ actual) (c : compressed ≤ blind) :
    0 ≤ blind-full ∧ 0 ≤ compressed-full ∧ 0 ≤ actual-compressed ∧
    blind - (actual + bill) =
      (blind - full) - (compressed - full) - (actual - compressed) - bill := by
  omega

/-- The optimal number of abstract memory states is exactly the minimum
size of a menu of actions hitting every supported history's argmin set. -/
theorem menu (b : Nat) (f : H → A) (opt : Full xs risk f) (pos : 0 < b) :
    (∃ (k : H → Fin b) (g : Fin b → A), cost xs risk f = cost xs risk (g ∘ k)) ↔
    (∃ g : Fin b → A, ∀ h ∈ xs, ∃ i, BestAt risk h (g i)) := by
  constructor
  · rintro ⟨k,g,e⟩
    have z := mono_exact xs (fun h => risk h (f h)) (fun h => risk h (g (k h)))
      (fun h u => opt h u _)
    refine ⟨g,?_⟩
    intro h u
    refine ⟨k h,?_⟩
    intro a
    have eq : risk h (f h) = risk h (g (k h)) := z.2.mp e h u
    rw [← eq]
    exact opt h u a
  · rintro ⟨g,hg⟩
    have ex : ∀ h, ∃ i, h ∈ xs → BestAt risk h (g i) := by
      intro h
      by_cases u : h ∈ xs
      · obtain ⟨i,v⟩ := hg h u
        exact ⟨i,fun _ => v⟩
      · exact ⟨⟨0,pos⟩,fun v => False.elim (u v)⟩
    obtain ⟨k,hk⟩ := Classical.axiomOfChoice ex
    refine ⟨k,g,?_⟩
    apply (mono_exact xs (fun h => risk h (f h)) (fun h => risk h (g (k h)))
      (fun h u => opt h u _)).2.mpr
    intro h u
    exact Int.le_antisymm (opt h u _) (hk h u _)
#print axioms lossless
#print axioms bounds
#print axioms account
#print axioms menu
end QuotientRisk

/-! A star of n+1 training edges. Each edge reports whether the two
hidden colors differ. The new questions ask only about pairs of leaves.
The reference leaf is none; the other leaves are indexed by Fin n. -/
namespace Star
variable {n m : Nat} {K : Type}
abbrev H (n : Nat) := Bool × BitVec n
abbrev Leaf (n : Nat) := Option (Fin n)
def raw (x : H n) : Leaf n → Bool
  | none => x.1
  | some i => x.2[i.val]
def value (x : H n) (a b : Leaf n) := raw x a ^^ raw x b
def canon (x : H n) := if x.1 then ~~~x.2 else x.2
def decode (v : BitVec n) := value (false,v)
def complement (x : H n) : H n := (!x.1,~~~x.2)

theorem path (c u v : Bool) : ((c ^^ u) ^^ (c ^^ v)) = (u ^^ v) := by
  cases c <;> cases u <;> cases v <;> rfl

theorem key_bit (x : H n) (i : Leaf n) :
    raw (false,canon x) i = (x.1 ^^ raw x i) := by
  cases i with
  | none => simp [raw]
  | some i =>
    cases h : x.1 <;> simp [canon,h,raw]

theorem recovery (x : H n) (a b : Leaf n) :
    decode (canon x) a b = value x a b := by
  unfold decode value
  rw [key_bit,key_bit,path]

def Sufficient (k : H n → K) :=
  ∃ g : K → Leaf n → Leaf n → Bool,
    ∀ x a b, a ≠ b → g (k x) a b = value x a b

theorem achieves : Sufficient (canon (n:=n)) :=
  ⟨decode,fun x a b _ => recovery x a b⟩

theorem exact_classes (x y : H n) :
    (∀ a b, a ≠ b → value x a b = value y a b) ↔ canon x = canon y := by
  constructor
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have r := h none (some ⟨i,hi⟩) (by simp)
    rw [← recovery,← recovery y] at r
    simpa [decode,value,raw] using r
  · intro h a b _
    rw [← recovery,← recovery y,h]

theorem quotient (x y : H n) :
    canon x = canon y ↔ y = x ∨ y = complement x := by
  obtain ⟨b,x⟩ := x
  obtain ⟨c,y⟩ := y
  cases b <;> cases c <;> simp [canon,complement] <;>
    constructor <;> intro h <;> first | exact h.symm | simpa using congrArg (fun z => ~~~z) h | simpa using (congrArg (fun z => ~~~z) h).symm

theorem refines {k : H n → K} (h : Sufficient k) {x y : H n}
    (eq : k x = k y) : canon x = canon y := by
  obtain ⟨g,u⟩ := h
  exact (exact_classes x y).mp (fun i j neq => by rw [← u x i j neq,← u y i j neq,eq])

theorem injection {k : H n → K} (h : Sufficient k) :
    ∃ f : BitVec n → K, ∀ x y, f x = f y → x = y := by
  refine ⟨fun v => k (false,v),?_⟩
  intro x y eq
  exact refines h (x:=(false,x)) (y:=(false,y)) eq

private theorem count {a b : List Nat} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp nd
    have hz : z ∈ b := sub (by simp)
    have rest : zs ⊆ b.erase z := by
      intro j hj
      have ne : j ≠ z := by intro e; subst j; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hj))
    have cut := ih hn rest
    rw [List.length_erase_of_mem hz] at cut
    have pos : b.length > 0 := by cases b <;> simp_all
    rw [List.length_cons]
    omega

private theorem finite_bound (f : Fin n → Fin m) (inj : ∀ x y, f x = f y → x = y) :
    n ≤ m := by
  let l := List.ofFn (fun i => (f i).val)
  have nd : l.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    unfold l at *
    rw [List.getElem_ofFn,List.getElem_ofFn] at eq
    have e := congrArg Fin.val (inj _ _ (Fin.ext eq))
    exact Nat.ne_of_lt lt e
  have sub : l ⊆ List.range m := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact List.mem_range.mpr (f j).isLt
  simpa [l] using count nd sub

theorem bits_required {k : H n → BitVec m} (h : Sufficient k) : n ≤ m := by
  obtain ⟨f,inj⟩ := injection h
  have le : 2^n ≤ 2^m := by
    apply finite_bound (fun v => (f (BitVec.ofFin v)).toFin)
    intro x y e
    have z := congrArg BitVec.ofFin e
    simp only [BitVec.ofFin_toFin] at z
    exact congrArg BitVec.toFin (inj _ _ z)
  apply Nat.le_of_not_gt
  intro gt
  have bound := Nat.pow_le_pow_right (n:=2) (by decide) gt
  change 2^(m+1) ≤ 2^n at bound
  rw [Nat.pow_succ] at bound
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  omega

theorem hundred :
    Sufficient (canon (n:=99)) ∧
    ∀ b, ∀ f : H 99 → BitVec b, Sufficient f → 99 ≤ b :=
  ⟨achieves,fun _ _ h => bits_required h⟩

#print axioms path
#print axioms recovery
#print axioms exact_classes
#print axioms quotient
#print axioms refines
#print axioms bits_required
#print axioms hundred
end Star

/-! Hidden polarity. The calibration question is the edge (1,2).
Spoke values s_i = center XOR leaf_i XOR polarity. A query for two
leaves has answer s_i XOR s_j XOR polarity. -/
namespace Calibration
def response (si sj d : Bool) := (si ^^ sj) ^^ d
def infer (si sj tag : Bool) := (si ^^ sj) ^^ tag

theorem generated (z i j d : Bool) :
    response (response z i d) (response z j d) d = response i j d := by
  cases z <;> cases i <;> cases j <;> cases d <;> rfl
theorem recover (si sj d : Bool) :
    infer si sj (response si sj d) = d := by
  cases si <;> cases sj <;> cases d <;> rfl

theorem calibrated (s1 s2 si sj d : Bool) :
    response si sj (infer s1 s2 (response s1 s2 d)) = response si sj d := by
  rw [recover]

theorem no_signal (si sj guess : Bool) :
    (guess = response si sj true) ↔ (guess ≠ response si sj false) := by
  cases si <;> cases sj <;> cases guess <;> decide

theorem indistinguishable (z i j d : Bool) :
    response z (!i) (!d) = response z i d ∧
    response (!i) (!j) (!d) ≠ response i j d := by
  cases z <;> cases i <;> cases j <;> cases d <;> decide

/- Exact quotient for any evaluation set that includes all edges out of
one reference leaf and at least one edge between two other leaves.
For 99 training spokes use leaf 3 as reference and edge (4,5) as the
extra edge. No test needs the withheld calibration edge (1,2). -/
open Star
variable {n : Nat}
abbrev State (n : Nat) := H n × Bool
def label (x : State n) (i j : Leaf n) := response (raw x.1 i) (raw x.1 j) x.2
def key (x : State n) := (canon x.1,x.2)

theorem triangle (p q r d : Bool) :
    ((response p q d ^^ response p r d) ^^ response q r d) = d := by
  cases p <;> cases q <;> cases r <;> cases d <;> rfl

theorem same_key (x y : State n) (test : Leaf n → Leaf n → Prop)
    (spokes : ∀ a, test none (some a)) (a b : Fin n)
    (cross : test (some a) (some b)) :
    (∀ i j, test i j → label x i j = label y i j) ↔ key x = key y := by
  constructor
  · intro agree
    have pol : x.2 = y.2 := by
      have hx := triangle (raw x.1 none) (raw x.1 (some a)) (raw x.1 (some b)) x.2
      have hy := triangle (raw y.1 none) (raw y.1 (some a)) (raw y.1 (some b)) y.2
      unfold label at agree
      rw [agree _ _ (spokes a),agree _ _ (spokes b),agree _ _ cross] at hx
      exact hx.symm.trans hy
    have eq : canon x.1 = canon y.1 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have e := agree none (some ⟨i,hi⟩) (spokes _)
      change (value x.1 none (some ⟨i,hi⟩) ^^ x.2) =
          (value y.1 none (some ⟨i,hi⟩) ^^ y.2) at e
      rw [pol,← recovery,← recovery y.1] at e
      cases t : y.2 <;> simp [t,decode,value,raw] at e <;> exact e
    exact Prod.ext eq pol
  · intro eq i j _
    have bits : canon x.1 = canon y.1 := congrArg Prod.fst eq
    have pol : x.2 = y.2 := congrArg (fun q : BitVec n × Bool => q.2) eq
    change (value x.1 i j ^^ x.2) = (value y.1 i j ^^ y.2)
    rw [← recovery,← recovery y.1,bits,pol]

theorem full_range (a : BitVec n) (d : Bool) :
    ∃ x : State n, key x = (a,d) := ⟨((false,a),d),rfl⟩

def trialCost (guess answer : Bool) : Int := if guess = answer then 20 else 40

theorem blind_pair (si sj guess : Bool) :
    trialCost guess (response si sj false) + trialCost guess (response si sj true) = 60 := by
  cases si <;> cases sj <;> cases guess <;> decide

theorem aligned_cost (s1 s2 si sj d : Bool) :
    5 + trialCost (response si sj (infer s1 s2 (response s1 s2 d))) (response si sj d) = 25 := by
  rw [calibrated]; simp [trialCost]

def episode : Transfer.Trial := ⟨30,25,35,104⟩
theorem economics (m : Nat) :
    Transfer.gross episode = 5 ∧ Transfer.alignment episode = 10 ∧
    Transfer.net episode 1 = -99 ∧ (0 < Transfer.net episode m ↔ 21 ≤ m) := by
  simp [Transfer.gross,Transfer.alignment,Transfer.net,episode]
  omega

#print axioms generated
#print axioms calibrated
#print axioms no_signal
#print axioms indistinguishable
#print axioms same_key
#print axioms full_range
#print axioms blind_pair
#print axioms aligned_cost
#print axioms economics
end Calibration

/-! Unit interventions on prior knowledge, reasoning, and learning.
No additivity assumptions on their joint performance table. -/
namespace Interaction
abbrev Table := Bool → Bool → Bool → Int
def third (g : Table) : Int :=
  g true true true - g true true false - g true false true - g false true true +
  g true false false + g false true false + g false false true - g false false false
def PairForm (g : Table) :=
  ∃ f h u : Bool → Bool → Int, ∀ k r l, g k r l = f k r + h k l + u r l

theorem pair_iff (g : Table) : PairForm g ↔ third g = 0 := by
  constructor
  · rintro ⟨f,h,u,e⟩
    simp only [third,e]
    omega
  · intro zero
    unfold third at zero
    refine ⟨fun k r => g k r false,
            fun k l => g k false l - g k false false,
            fun r l => g false r l - g false r false - g false false l + g false false false,?_⟩
    intro k r l
    cases k <;> cases r <;> cases l <;> dsimp <;> omega

def Additive (g : Table) :=
  ∃ b : Int, ∃ u v w : Bool → Int, ∀ k r l, g k r l = b + u k + v r + w l
def kr (g : Table) := g true true false - g true false false - g false true false + g false false false
def kl (g : Table) := g true false true - g true false false - g false false true + g false false false
def rl (g : Table) := g false true true - g false true false - g false false true + g false false false

theorem additive_iff (g : Table) :
    Additive g ↔ kr g = 0 ∧ kl g = 0 ∧ rl g = 0 ∧ third g = 0 := by
  constructor
  · rintro ⟨b,u,v,w,h⟩
    simp only [kr,kl,rl,third,h]
    omega
  · intro hz
    simp only [kr,kl,rl,third] at hz
    refine ⟨g false false false,
            fun k => g k false false - g false false false,
            fun r => g false r false - g false false false,
            fun l => g false false l - g false false false,?_⟩
    intro k r l
    cases k <;> cases r <;> cases l <;> dsimp <;> omega

/-- Reusable observations, an XOR predictor, and polarity extraction.
Each enabled module is charged even when its complement is absent.
Common costs cancel. Activation prices can be arbitrary. -/
def gain (m : Nat) (ck cr cl : Int) : Table := fun k r l =>
  (if k && r && l then 5*(m:Int) else 0)
   - (if k then ck else 0) - (if r then cr else 0) - (if l then cl else 0)

theorem three_way (m : Nat) (a b c : Int) :
    third (gain m a b c) = 5*(m:Int) := by
  simp [third,gain]
  omega

theorem irreducible (m : Nat) (hm : 0 < m) (a b c : Int) :
    ¬PairForm (gain m a b c) ∧ ¬Additive (gain m a b c) := by
  rw [pair_iff,additive_iff,three_way]
  omega

/-- A full factorial table has one constant, three main effects, three
pair effects and one triple effect, uniquely recovered by differences. -/
theorem expansion (g : Table) (k r l : Bool) :
    g k r l = g false false false +
    (g k false false - g false false false) +
    (g false r false - g false false false) +
    (g false false l - g false false false) +
    (if k && r then kr g else 0) +
    (if k && l then kl g else 0) +
    (if r && l then rl g else 0) +
    (if k && r && l then third g else 0) := by
  cases k <;> cases r <;> cases l <;>
    simp [kr,kl,rl,third] <;> omega

#print axioms pair_iff
#print axioms additive_iff
#print axioms three_way
#print axioms irreducible
#print axioms expansion
end Interaction

/-! The intervention envelope is the best attainable saving if one may
replace only the indicated components. The status quo remains allowed. -/
namespace Interaction
def FreeOfOrder (v : Table) :=
   (∀ r l, v true r l - v false r l = v true false false - v false false false) ∧
   (∀ k l, v k true l - v k false l = v false true false - v false false false) ∧
   (∀ k r, v k r true - v k r false = v false false true - v false false false)

theorem unique_credit_iff (v : Table) : FreeOfOrder v ↔ Additive v := by
  constructor
  · rintro ⟨k,r,l⟩
    rw [additive_iff]
    simp only [kr,kl,rl,third]
    have a := k true false
    have b := k false true
    have c := r false true
    have d := l true true
    omega
  · rintro ⟨b,f,g,h,e⟩
    unfold FreeOfOrder
    refine ⟨?_,?_,?_⟩ <;> intro a c <;> simp only [e] <;> omega

theorem conditional_credit (start one two all : Int)
    (h0 : start ≤ one) (h1 : one ≤ two) (h2 : two ≤ all) :
    0 ≤ one-start ∧ 0 ≤ two-one ∧ 0 ≤ all-two ∧
      (one-start)+(two-one)+(all-two) = all-start := by omega

def allowed (present unlocked : Bool) := present = true → unlocked = true
def Envelope (actual free : Table) :=
  ∀ k r l, (∃ a b c, allowed a k ∧ allowed b r ∧ allowed c l ∧
     actual a b c = free k r l) ∧
    ∀ a b c, allowed a k → allowed b r → allowed c l → actual a b c ≤ free k r l

def demo : Table := gain 100 99 0 5
def scope : Table := fun k r l => if k && r && l then 396 else 0

theorem joint_only : Envelope demo scope := by
  unfold Envelope allowed
  decide +kernel

theorem last_takes_all :
    ¬FreeOfOrder scope ∧ third scope = 396 ∧
    scope true true true - scope false true true = 396 ∧
    scope true true true - scope true false true = 396 ∧
    scope true true true - scope true true false = 396 := by
  unfold FreeOfOrder
  decide +kernel

#print axioms unique_credit_iff
#print axioms conditional_credit
#print axioms joint_only
#print axioms last_takes_all
end Interaction
