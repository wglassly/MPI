import Std

/-!
# Proof costs and discovery under partial information
Lean 4.19.0. Standalone, standard library only.

1. AdditionExamples — optimal normalization, multiplication and divisibility.
2. LogicExamples — exact costs with scoped sharing and classical reductio.
3. InductionExamples — symbolic addition under a specified induction grammar.
4. SearchFrontier and Pruning — decision trees, certificates and cost trade-offs.
5. Regret — exact decomposition for policies against a fixed weighted prior.

Each section ends with dependency checks. No third-party tactics are needed.
-/

/-!
# Exact normalization with constant-addend lemmas

The right-recursion rules and any installed lemma L_k: x + k = S^k x
may be applied under *any* term context, at unit cost. With rev=true the
same moves are also allowed backwards. The index k must match the entire
right-hand numeral. No reassociation or variable-tail block shift is free.

A library extension is a sequence of complete proofs of fresh or repeated
L_k, each using the then-current library; its proof lengths are charged once.
The endpoint of a single goal is the term S^n a, not an arbitrary
semantically equal expression. The letter v in a lemma is a free variable.
-/
namespace AdditionExamples

inductive Term where
  | z
  | v
  | s (x : Term)
  | add (x y : Term)
  deriving Repr
open Term

def iter (a : Term) : Nat → Term
  | 0 => a
  | n+1 => s (iter a n)

def num (k : Nat) := iter z k

-- At any assignment to the free variable, all moves preserve value.
def eval (t : Nat) : Term → Nat
  | z => 0
  | v => t
  | s a => eval t a + 1
  | add a b => eval t a + eval t b

theorem eval_iter (t : Nat) (a : Term) (n : Nat) :
    eval t (iter a n) = eval t a + n := by
  induction n with
  | zero => rfl
  | succ n h => simp only [iter,eval,h]; omega

@[simp] theorem eval_num (t n : Nat) : eval t (num n) = n := by
  simp [num,eval_iter,eval]

theorem num_add (m n : Nat) : iter (num m) n = num (m+n) := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg s h

inductive Forward (J : List Nat) : Term → Term → Prop where
  | zero (a) : Forward J (add a z) a
  | next (a b) : Forward J (add a (s b)) (s (add a b))
  | call {k} (h : k ∈ J) (a) : Forward J (add a (num k)) (iter a k)
  | under {a b} : Forward J a b → Forward J (s a) (s b)
  | left {a b} (c) : Forward J a b → Forward J (add a c) (add b c)
  | right {a b} (c) : Forward J a b → Forward J (add c a) (add c b)

def Edge (rev : Bool) (J : List Nat) (a b : Term) :=
  Forward J a b ∨ (rev = true ∧ Forward J b a)

inductive Walk (rev : Bool) (J : List Nat) : Term → Term → Nat → Prop where
  | stop (a) : Walk rev J a a 0
  | go {a b c m} : Edge rev J a b → Walk rev J b c m → Walk rev J a c (m+1)

variable {rev : Bool} {K J : List Nat} {a b : Term} {m n r : Nat}

theorem sound_forward (t : Nat) (h : Forward J a b) : eval t a = eval t b := by
  induction h with
  | zero => simp [eval]
  | next => simp [eval,Nat.add_assoc]
  | call => simp [eval,eval_iter]
  | under _ ih | left _ _ ih | right _ _ ih => simp [eval,ih]

theorem sound_walk (t : Nat) (h : Walk rev J a b m) : eval t a = eval t b := by
  induction h with
  | stop => rfl
  | go e _ ih =>
    rcases e with f|⟨_,f⟩
    · exact (sound_forward t f).trans ih
    · exact (sound_forward t f).symm.trans ih

inductive Build (rev : Bool) (K : List Nat) : List Nat → Nat → Prop where
  | start : Build rev K K 0
  | more {J r n m} : Build rev K J r →
      Walk rev J (add v (num n)) (iter v n) m → Build rev K (n::J) (r+m)

def Paid (rev : Bool) (K : List Nat) (a b : Term) (t : Nat) :=
  ∃ J r m, Build rev K J r ∧ Walk rev J a b m ∧ t=r+m

def Opt (rev : Bool) (K : List Nat) (a b : Term) (t : Nat) :=
  Paid rev K a b t ∧ ∀ k, Paid rev K a b k → t ≤ k

def fee (K : List Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if n+1 ∈ K then 1 else fee K n + 1

@[simp] theorem fee_mem (h : n ∈ K) : fee K n = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [fee,h]

def best (K : List Nat) (n : Nat) : Nat :=
  ((K.filter fun k => decide (k ≤ n)).foldr max 0)

theorem strongest (K : List Nat) (n : Nat) :
    best K n ≤ n ∧ (best K n = 0 ∨ best K n ∈ K) ∧
    ∀ k ∈ K, k ≤ n → k ≤ best K n := by
  induction K with
  | nil => simp [best]
  | cons x xs ih =>
    obtain ⟨le,mem,all⟩ := ih
    by_cases h : x ≤ n
    · have eq : best (x::xs) n = max x (best xs n) := by simp [best,h]
      rw [eq]
      refine ⟨by omega,?_,?_⟩
      · by_cases b : best xs n ≤ x
        · simp [Nat.max_eq_left b]
        · rw [Nat.max_eq_right (by omega)]
          rcases mem with z|u
          · exact .inl z
          · exact .inr (List.mem_cons_of_mem _ u)
      · intro k hk reg
        rcases List.mem_cons.mp hk with rfl|a
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (all k a reg) (Nat.le_max_right _ _)
    · have eq : best (x::xs) n = best xs n := by simp [best,h]
      rw [eq]
      refine ⟨le,?_,?_⟩
      · rcases mem with z|u
        · exact .inl z
        · exact .inr (List.mem_cons_of_mem _ u)
      · intro k hk reg
        rcases List.mem_cons.mp hk with rfl|a
        · contradiction
        · exact all _ a reg

theorem closed_fee (K : List Nat) (n : Nat) :
    fee K n = n - best K n + 1 := by
  induction n with
  | zero => simp [fee]
  | succ n ih =>
    obtain ⟨le,mem,all⟩ := strongest K (n+1)
    obtain ⟨le',mem',all'⟩ := strongest K n
    rw [fee]
    split
    · rename_i m
      have := all _ m (Nat.le_refl _)
      omega
    · rename_i m
      have small : best K (n+1) ≤ best K n := by
        rcases mem with z|k
        · omega
        · have neq : best K (n+1) ≠ n+1 := by
            intro e
            exact m (e ▸ k)
          exact all' _ k (by omega)
      have big : best K n ≤ best K (n+1) := by
        rcases mem' with z|k
        · omega
        · exact all _ k (by omega)
      omega

/- The lower bound is specialized to a clean left input of value m and
a target right numeral n. Evaluate the free variable at m. Every term
in a proof of value at most m+n has this property: if any addition has
left value m, its right value is at most n. This rules out any shortcut
using a larger installed constant, even by backwards detours.
We use MAX rather than SUM, because new lemmas can be reused many times. -/

structure Gauge where
  pivot : Nat
  cap : Nat
  credit : Nat

namespace Gauge
variable (g : Gauge)

def label (a b : Nat) := if a = g.pivot then b-g.credit+1 else 0

def pot : Term → Nat
  | z | v => 0
  | s a => pot a
  | add a b => max (max (pot a) (pot b))
      (g.label (eval g.pivot a) (eval g.pivot b))

@[simp] theorem pot_iter (a : Term) (n : Nat) :
    g.pot (iter a n) = g.pot a := by
  induction n with
  | zero => rfl
  | succ n h => exact h

@[simp] theorem pot_num (n : Nat) : g.pot (num n) = 0 := by
  simp [num,pot]

def Covered (J : List Nat) (r : Nat) :=
  ∀ i ∈ J, i ≤ g.cap → i-g.credit+1 ≤ r+1

theorem change (lib : g.Covered J r) (f : Forward J a b)
    (top : eval g.pivot a ≤ g.pivot+g.cap) :
    g.pot a ≤ max r (g.pot b) + 1 ∧ g.pot b ≤ max r (g.pot a) + 1 := by
  induction f with
  | zero =>
    simp only [pot,eval,label]
    split <;> omega
  | next a b =>
    simp only [pot,eval,label]
    split <;> omega
  | @call k h a =>
    simp only [pot,pot_num,pot_iter,eval_num,label]
    simp only [eval,eval_num] at top
    split
    · have := lib _ h (by omega)
      omega
    · omega
  | under _ ih =>
    simp only [eval] at top
    exact ih (by omega)
  | left _ h ih =>
    simp only [eval] at top
    have bound := ih (by omega)
    simp only [pot,sound_forward g.pivot h]; omega
  | right _ h ih =>
    simp only [eval] at top
    have bound := ih (by omega)
    simp only [pot,sound_forward g.pivot h]; omega

theorem walk_est (lib : g.Covered J r) (h : Walk rev J a b m)
    (top : eval g.pivot a ≤ g.pivot+g.cap) :
    g.pot a ≤ max r (g.pot b) + m := by
  induction h with
  | stop => omega
  | go e _ ih =>
    rcases e with f|⟨_,f⟩
    · have bnd := g.change lib f top
      rw [sound_forward g.pivot f] at top
      have tail := ih top
      omega
    · rw [← sound_forward g.pivot f] at top
      have bnd := g.change lib f top
      have tail := ih top
      omega

theorem extend (base : g.Covered K 0) (p : Build rev K J r) :
    g.Covered J r := by
  induction p with
  | start => exact base
  | more _ h ih =>
    intro i hi le
    rcases List.mem_cons.mp hi with rfl|hi
    · have w := g.walk_est ih h (by simp [eval,le])
      simp [pot,eval,label] at w
      omega
    · have := ih _ hi le
      omega
end Gauge

theorem lower (p : Paid rev K (add a (num n)) (iter a n) m)
    (clean : ∀ g : Gauge, g.pot a = 0) (fix : eval (eval 0 a) a = eval 0 a) : fee K n ≤ m := by
  obtain ⟨J,r,t,init,path,rfl⟩ := p
  let g : Gauge := ⟨eval 0 a,n,best K n⟩
  have base : g.Covered K 0 := by
    intro i hi le
    have := (strongest K n).2.2 i hi le
    change i-best K n+1 ≤ 0+1
    omega
  -- A numeral and the free variable satisfy eval (eval 0 a) a = eval 0 a.
  have stable : eval g.pivot a = g.pivot := fix
  have h := g.walk_est (g.extend base init) path
    (by simp [eval,stable,show g.cap = n from rfl])
  simp only [Gauge.pot,Gauge.pot_num,Gauge.pot_iter,eval_num,clean,stable,
    Gauge.label,if_pos rfl,show g.credit = best K n from rfl] at h
  simp at h
  rw [closed_fee]
  omega

theorem lift_s (h : Walk rev J a b m) : Walk rev J (s a) (s b) m := by
  induction h with
  | stop => exact .stop _
  | go e _ ih =>
    refine .go ?_ ih
    rcases e with f|⟨eq,f⟩
    · exact .inl (.under f)
    · exact .inr ⟨eq,.under f⟩

theorem realize (rev : Bool) (K : List Nat) (a : Term) (n : Nat) :
    Walk rev K (add a (num n)) (iter a n) (fee K n) := by
  induction n with
  | zero => exact .go (.inl (.zero a)) (.stop _)
  | succ n ih =>
    rw [fee]
    split
    · rename_i h
      exact .go (.inl (.call h a)) (.stop _)
    · exact .go (.inl (.next _ _)) (lift_s ih)

theorem exact_cost (rev : Bool) (K : List Nat) (a : Term)
    (clean : ∀ g : Gauge, g.pot a = 0) (fix : eval (eval 0 a) a = eval 0 a) (n : Nat) :
    Opt rev K (add a (num n)) (iter a n) (fee K n) := by
  refine ⟨⟨K,0,_,.start,realize _ _ _ _,by simp⟩,fun _ p => lower p clean fix⟩

theorem exact_digits (rev : Bool) (K : List Nat) (m n : Nat) :
    Opt rev K (add (num m) (num n)) (num (m+n)) (n - best K n + 1) := by
  rw [← num_add, ← closed_fee]
  exact exact_cost rev K _ (by simp) (by simp) n

theorem exact_lemma (rev : Bool) (K : List Nat) (n : Nat) :
    Opt rev K (add v (num n)) (iter v n) (n - best K n + 1) := by
  rw [← closed_fee]
  exact exact_cost rev K v (by intro; rfl) rfl n

theorem lemma_two (rev : Bool) : Opt rev [] (add v (num 2)) (iter v 2) 3 :=
  exact_lemma rev [] 2

def Row (rev : Bool) (x y z base relative gain : Nat) :=
  Opt rev [] (add (num x) (num y)) (num z) base ∧
  Opt rev [2] (add (num x) (num y)) (num z) relative ∧ base = relative+gain

theorem table (rev : Bool) :
    Row rev 1 1 2 2 2 0 ∧
    Row rev 2 2 4 3 1 2 ∧
    Row rev 2 3 5 4 2 2 ∧
    Row rev 3 2 5 3 1 2 ∧
    Row rev 5 5 10 6 4 2 :=
  ⟨⟨exact_digits rev [] 1 1, exact_digits rev [2] 1 1, rfl⟩,
   ⟨exact_digits rev [] 2 2, exact_digits rev [2] 2 2, rfl⟩,
   ⟨exact_digits rev [] 2 3, exact_digits rev [2] 2 3, rfl⟩,
   ⟨exact_digits rev [] 3 2, exact_digits rev [2] 3 2, rfl⟩,
   ⟨exact_digits rev [] 5 5, exact_digits rev [2] 5 5, rfl⟩⟩

#print axioms sound_walk
#print axioms closed_fee
#print axioms Gauge.change
#print axioms Gauge.extend
#print axioms lower
#print axioms realize
#print axioms exact_digits
#print axioms exact_lemma
#print axioms lemma_two
#print axioms table
end AdditionExamples

/-! Multiplication. Fix a left factor a, a right numeral b, and reduce
the recursive multiplication argument to a numeral before each addition.
Only constant-addend lemmas can be installed. Each installation is charged.
No multiplication lemmas or other changes of the multiplication spine. -/
namespace AdditionExamples
open Term
variable {rev : Bool} {K J : List Nat} {r a b t : Nat}

inductive Multi (rev : Bool) (J : List Nat) (a : Nat) : Nat → Nat → Prop where
  | zero : Multi rev J a 0 1
  | succ {b c d} : Multi rev J a b c →
      Walk rev J (add (num (a*b)) (num a)) (num (a*(b+1))) d →
      Multi rev J a (b+1) (c+d+1)

def ProdCost (rev : Bool) (K : List Nat) (a b w : Nat) :=
  ∃ J r t, Build rev K J r ∧ Multi rev J a b t ∧ w=r+t

def Least (P : Nat → Prop) (n : Nat) := P n ∧ ∀ m, P m → n ≤ m

theorem multi_lower (p : Multi rev J a b t) : 1+b+b*fee J a ≤ t := by
  induction p with
  | zero => simp
  | @succ b c d u w ih =>
    rw [Nat.mul_succ] at w
    have l := (exact_digits rev J (a*b) a).2 d ⟨J,0,d,.start,w,by omega⟩
    rw [← closed_fee] at l
    rw [Nat.succ_mul]
    omega

theorem multi_upper (rev : Bool) (J : List Nat) (a b : Nat) :
    Multi rev J a b (1+b+b*fee J a) := by
  induction b with
  | zero => simpa using Multi.zero (rev:=rev) (J:=J) (a:=a)
  | succ b ih =>
    have v := realize rev J (num (a*b)) a
    rw [num_add,← Nat.mul_succ] at v
    have h := Multi.succ ih v
    rw [show 1+(b+1)+(b+1)*fee J a = 1+b+b*fee J a+fee J a+1 by
      rw [Nat.succ_mul];omega]
    exact h

theorem install_lower (p : Build rev K J r) (i : Nat) (hi : i ∈ J) (fresh : i ∉ K) :
    fee K i ≤ r := by
  induction p with
  | start => contradiction
  | @more J r n m p w ih =>
    rcases List.mem_cons.mp hi with rfl | mem
    · rw [closed_fee]
      exact (exact_lemma rev K i).2 _ ⟨J,r,m,p,w,rfl⟩
    · exact Nat.le_trans (ih mem) (Nat.le_add_right _ _)

theorem build_saved (p : Build rev K J r) (better : fee J a < fee K a) :
    fee K a + 1 ≤ r + fee J a := by
  have k := strongest K a
  have j := strongest J a
  rw [closed_fee,closed_fee] at better ⊢
  have pos : best K a < best J a := by omega
  have mem := j.2.1.resolve_left (by omega)
  have fresh : best J a ∉ K := fun z => Nat.not_le_of_gt pos (k.2.2 _ z j.1)
  have lower := install_lower p _ mem fresh
  rw [closed_fee] at lower
  have sub : best K (best J a) ≤ best K a := by
    obtain ⟨small,alt,_⟩ := strongest K (best J a)
    exact alt.elim (fun z => by omega) (fun h => k.2.2 _ h (Nat.le_trans small j.1))
  omega

def productFee (K : List Nat) (a b : Nat) :=
  1+b+min (b * fee K a) (fee K a + b)

theorem product_exact (rev : Bool) (K : List Nat) (a b : Nat) :
    Least (ProdCost rev K a b) (productFee K a b) := by
  constructor
  · unfold productFee
    by_cases h : b * fee K a ≤ fee K a + b
    · rw [Nat.min_eq_left h]
      exact ⟨K,0,_,.start,multi_upper rev K a b,by omega⟩
    · rw [Nat.min_eq_right (by omega)]
      have m : Build rev K (a::K) (0+fee K a) :=
        .more .start (realize rev K v a)
      refine ⟨_,_,_,m,multi_upper rev (a::K) a b,?_⟩
      rw [fee_mem (List.mem_cons_self (a:=a) (l:=K)),Nat.mul_one]
      omega
  · rintro w ⟨J,r,t,p,q,rfl⟩
    have l := multi_lower q
    unfold productFee
    by_cases c : fee J a < fee K a
    · have u := build_saved p c
      have pos : 1 ≤ fee J a := by rw [closed_fee]; omega
      cases b with
      | zero => simp at l ⊢; omega
      | succ b =>
        have w := Nat.mul_le_mul_left b pos
        rw [Nat.mul_one] at w
        rw [Nat.succ_mul] at l
        omega
    · have u := Nat.mul_le_mul_left b (Nat.le_of_not_lt c)
      omega

/-- Numeral witness, multiplication by the fixed left factor, then one
existential-introduction step. The positive divisor makes the witness unique. -/
def DivProof (rev : Bool) (K : List Nat) (a n w : Nat) :=
  ∃ b c, a*b=n ∧ ProdCost rev K a b c ∧ w=c+1

theorem divides_exact (rev : Bool) (K : List Nat) {a : Nat} (ha : 0<a) (b : Nat) :
    Least (DivProof rev K a (a*b)) (productFee K a b+1) := by
  constructor
  · exact ⟨b,_,rfl,(product_exact rev K a b).1,rfl⟩
  · rintro _ ⟨b',c,e,p,rfl⟩
    have eq := Nat.eq_of_mul_eq_mul_left ha e
    subst b'
    exact Nat.succ_le_succ ((product_exact rev K a b).2 _ p)

theorem products (rev : Bool) :
    Least (ProdCost rev [] 2 2) 8 ∧ Least (ProdCost rev [2] 2 2) 5 ∧
    Least (ProdCost rev [] 5 5) 17 ∧ Least (ProdCost rev [2] 5 5) 15 ∧
    Least (DivProof rev [] 2 6) 11 ∧ Least (DivProof rev [2] 2 6) 8 ∧
    Least (DivProof rev [] 3 6) 10 ∧ Least (DivProof rev [2] 3 6) 8 :=
  ⟨product_exact rev [] 2 2,product_exact rev [2] 2 2,
   product_exact rev [] 5 5,product_exact rev [2] 5 5,
   divides_exact rev [] (a:=2) (by decide) 3,divides_exact rev [2] (a:=2) (by decide) 3,
   divides_exact rev [] (a:=3) (by decide) 2,divides_exact rev [2] (a:=3) (by decide) 2⟩

#print axioms multi_lower
#print axioms install_lower
#print axioms product_exact
#print axioms divides_exact
#print axioms products
end AdditionExamples

/-!
# Classical natural-deduction benchmarks with an optional, fixed lemma

The language is conjunction, implication and false. Arbitrary auxiliary
formulas, modus ponens, weakening, shared lines, explosion and classical
reductio are allowed. Each inference costs one. Local assumptions are free.
When warm = true a previously checked fixed instance K is in the initial
book. Use of K by MP costs one step. There is no uniform substitution rule
for previously proved formulas.

Lower bounds use proof tags. In the warm model a necessary projection of p
can come from either p∧q or q∧p, and likewise for q. Producing q∧p uses
either a conjunction introduction or an MP step. The coloring below merges
these alternatives, retaining enough different tags to force optimality.
We modify the evaluation at one color at a time. Every proof that omits
that color is still sound for the modified evaluation. A failing evaluation
of its conclusion then proves the color necessary.

Standalone, Lean 4.19.0 and Std. No external dependency on the earlier
ConjunctionCost file; the retained rules and modeling choices are identical.
-/
namespace LogicExamples
inductive F where
  | var : Nat → F
  | bot : F
  | imp : F → F → F
  | pair : F → F → F
  deriving DecidableEq, Repr

inductive Tag where
  | left : F → F → Tag
  | right : F → F → Tag
  | join : F → F → Tag
  | mp : Tag
  | other : Tag
  deriving DecidableEq, Repr

def p := F.var 0
def q := F.var 1
def r := F.var 2
def P := F.pair p q
def Q := F.pair q p
def K := F.imp P Q
def T := F.pair P r

def color (warm : Bool) : Tag → Tag
  | .left x y  => if warm ∧ x = q ∧ y = p then .right p q else .left x y
  | .right x y => if warm ∧ x = q ∧ y = p then .left p q else .right x y
  | .mp => if warm then .join q p else .other
  | z => z

abbrev Ctx := List F
abbrev Book := List (Ctx × F)

def Have (b : Book) (g : Ctx) (x : F) : Prop :=
  x ∈ g ∨ ∃ d, (d,x) ∈ b ∧ d ⊆ g

inductive Step (b : Book) (g : Ctx) : Tag → F → Prop where
  | left {x y} : Have b g (.pair x y) → Step b g (.left x y) x
  | right {x y} : Have b g (.pair x y) → Step b g (.right x y) y
  | join {x y} : Have b g x → Have b g y → Step b g (.join x y) (.pair x y)
  | introI {x y} : Have b (x::g) y → Step b g .other (.imp x y)
  | mp {x y} : Have b g (.imp x y) → Have b g x → Step b g .mp y
  | absurd {x} : Have b g .bot → Step b g .other x
  | raa {x} : Have b ((.imp x .bot)::g) .bot → Step b g .other x

/-- Each occurrence in the log is one paid line. -/
inductive Run : Book → List Tag → Book → Prop where
  | done {b} : Run b [] b
  | more {b e g t x ts} : Step b g t x →
      Run ((g,x)::b) ts e → Run b (t::ts) e

def library (warm : Bool) : Book := if warm then [([],K)] else []

def Proves (warm : Bool) (x : F) (ts : List Tag) := ∃ b, Run (library warm) ts b ∧ Have b [] x

def ExactCost (warm : Bool) (x : F) (n : Nat) :=
  (∃ ts, Proves warm x ts ∧ ts.length = n) ∧ ∀ ts, Proves warm x ts → n ≤ ts.length

/-- Marker atom used to refute a missing projection. -/
def first : F → Nat
  | .var i => i
  | .bot => 0
  | .imp x _ | .pair x _ => first x

def atom (t : Tag) (i : Nat) : Bool :=
  match t with
  | .left x _ => decide (first x ≠ i)
  | .right _ y => decide (first y ≠ i)
  | _ => true

def ev (warm : Bool) (t : Tag) : F → Bool
  | .var i => atom t i
  | .bot => false
  | .imp x y =>
    if t = .other then decide (warm ∧ x = P ∧ y = Q)
    else if warm ∧ t = .join q p ∧ x = P ∧ y = Q then true
    else (!ev warm t x || ev warm t y)
  | .pair x y =>
    if t = .join x y then false
    else if t = color warm (.left x y) then ev warm t y
    else if t = color warm (.right x y) then ev warm t x
    else (ev warm t x && ev warm t y)

def Holds (warm : Bool) (t : Tag) (g : Ctx) := ∀ x ∈ g, ev warm t x = true

def Sound (warm : Bool) (t : Tag) (b : Book) :=
  ∀ g x, (g,x) ∈ b → Holds warm t g → ev warm t x = true

variable {warm : Bool}
variable {b e : Book} {t u : Tag} {x y : F} {g : Ctx} {ts : List Tag}

theorem Have.sound (h : Have b g x) (hb : Sound warm t b) (hg : Holds warm t g) :
    ev warm t x = true := by
  rcases h with mem | ⟨d,mem,sub⟩
  · exact hg _ mem
  · exact hb d x mem (fun a ha => hg _ (sub ha))

theorem Holds.add (hg : Holds warm t g) (hx : ev warm t x = true) : Holds warm t (x::g) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hx
  · exact hg _ ha

theorem warm_K (t : Tag) : ev true t K = true := by
  by_cases h₁ : t = .other
  · subst t; decide
  by_cases h₂ : t = .join q p
  · subst t; decide
  by_cases h₃ : t = .left p q
  · subst t; decide
  by_cases h₄ : t = .right p q
  · subst t; decide
  simp [K,P,Q,ev,color,h₁,h₂,h₃,h₄,p,q] at *
  cases atom t 0 <;> cases atom t 1 <;> simp_all

theorem library_sound (w : Bool) (t : Tag) : Sound w t (library w) := by
  intro ctx x h _
  cases w with
  | false => simp [library] at h
  | true =>
    have e : (ctx,x) = ([],K) := by simpa [library] using h
    cases e
    exact warm_K _

theorem Step.sound (h : Step b g u x) (hne : t ≠ color warm u)
    (hb : Sound warm t b) (hg : Holds warm t g) : ev warm t x = true := by
  cases h with
  | left h =>
    have v := h.sound hb hg
    simp only [ev,if_neg hne] at v
    split at v
    · contradiction
    · split at v
      · exact v
      · exact (Bool.and_eq_true _ _).mp v |>.1
  | right h =>
    have v := h.sound hb hg
    simp only [ev,if_neg hne] at v
    split at v
    · contradiction
    · split at v
      · exact v
      · exact (Bool.and_eq_true _ _).mp v |>.2
  | join h k =>
    simp only [color] at hne
    rw [ev,if_neg hne]
    simp [h.sound hb hg,k.sound hb hg]
  | @introI a c h =>
    simp only [color] at hne
    rw [ev,if_neg hne]
    split
    · rfl
    · cases hval : ev warm t a with
      | false => simp
      | true => simp [h.sound hb (hg.add hval)]
  | mp h k =>
    have v := h.sound hb hg
    cases warm with
    | false =>
      simp only [color,Bool.false_eq_true,if_false] at hne
      simpa [ev,hne,k.sound hb hg] using v
    | true =>
      by_cases ho : t = .other
      · subst t
        simp [ev] at v
        rcases v with ⟨_,rfl⟩
        decide
      · simp only [color,if_true] at hne
        simpa [ev,ho,hne,k.sound hb hg] using v
  | absurd h => exact Bool.false_ne_true (h.sound hb hg) |>.elim
  | raa h =>
    have hn : t ≠ .other := hne
    cases hval : ev warm t x with
    | true => rfl
    | false =>
      have z : ev warm t (.imp x .bot) = true := by simp [ev,hn,hval,Q]
      exact Bool.false_ne_true (h.sound hb (hg.add z)) |>.elim

theorem Run.sound (h : Run b ts e) (missing : t ∉ ts.map (color warm)) (hb : Sound warm t b) :
    Sound warm t e := by
  induction h with
  | done => exact hb
  | @more b e g u x ts s _ ih =>
    have m : t ≠ color warm u ∧ t ∉ ts.map (color warm) := by simpa using missing
    apply ih m.2
    intro d y hy hd
    rcases List.mem_cons.mp hy with eq | old
    · cases eq
      exact s.sound m.1 hb hd
    · exact hb d y old hd

theorem required (h : Proves warm x ts) (bad : ev warm t x = false) : t ∈ ts.map (color warm) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨e,r,q⟩ := h
  have hv := q.sound (r.sound hn (library_sound warm t)) (by simp [Holds])
  simp [bad] at hv

private theorem length_le {a b : List Tag} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp nd
    have hz : z ∈ b := sub (by simp)
    have rest : zs ⊆ b.erase z := by
      intro k hk
      have ne : k ≠ z := by intro e; subst k; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hk))
    have cut := ih hn rest
    rw [List.length_erase_of_mem hz] at cut
    have pos : b.length > 0 := by cases b <;> simp_all
    rw [List.length_cons]
    omega

theorem lower {tags : List Tag} (nd : tags.Nodup)
    (w : ∀ t ∈ tags, ev warm t x = false) (p : Proves warm x ts) :
    tags.length ≤ ts.length := by
  rw [← List.length_map (f := color warm) (as := ts)]
  apply length_le nd
  intro a ha
  exact required p (w a ha)

/- A constructive upper bound. Each non-final line has context [src]. -/
def seen (src : F) (b : Book) (x : F) :=
  decide (x = src ∨ ([src],x) ∈ b)

theorem seen_have {src : F} (h : seen src b x = true) : Have b [src] x := by
  rcases of_decide_eq_true h with rfl | mem
  · exact Or.inl (by simp)
  · exact Or.inr ⟨_,mem,List.Subset.refl _⟩

def nextLine (src : F) (b : Book) : Tag → Option F
  | .left a c => if seen src b (.pair a c) then some a else none
  | .right a c => if seen src b (.pair a c) then some c else none
  | .join a c => if seen src b a && seen src b c then some (.pair a c) else none
  | .mp => if decide (([],K) ∈ b) && seen src b P then some Q else none
  | .other => none

theorem next_sound {src : F} (h : nextLine src b t = some x) : Step b [src] t x := by
  cases t with
  | left a c =>
    simp [nextLine] at h
    obtain ⟨v,rfl⟩ := h
    exact .left (seen_have v)
  | right a c =>
    simp [nextLine] at h
    obtain ⟨v,rfl⟩ := h
    exact .right (seen_have v)
  | join a c =>
    simp [nextLine] at h
    obtain ⟨⟨v,w⟩,rfl⟩ := h
    exact .join (seen_have v) (seen_have w)
  | mp =>
    simp [nextLine] at h
    obtain ⟨⟨v,w⟩,rfl⟩ := h
    exact .mp (.inr ⟨[],v,by simp⟩) (seen_have w)
  | other => contradiction

def replay (src dst : F) : Book → List Tag → Bool
  | b, [] => seen src b dst
  | b, t::qs =>
    match nextLine src b t with
    | none => false
    | some f => replay src dst (([src],f)::b) qs

theorem replay_sound (h : replay x y b ts = true) :
    ∃ e, Run b (ts ++ [Tag.other]) e ∧ Have e [] (.imp x y) := by
  induction ts generalizing b with
  | nil =>
    have s : Step b [] .other (.imp x y) := .introI (seen_have h)
    exact ⟨_,.more s .done,Or.inr ⟨[],by simp, List.Subset.refl _⟩⟩
  | cons t qs ih =>
    rw [replay] at h
    split at h
    · contradiction
    · rename_i a he
      obtain ⟨e,r,p⟩ := ih h
      exact ⟨e,.more (next_sound he) r,p⟩

/-- Check one constructive trace and use its different colors as witnesses
against every strictly shorter unrestricted natural-deduction proof. -/
def check (warm : Bool) (src dst : F) (xs : List Tag) : Bool :=
  let labels := (xs ++ [Tag.other]).map (color warm)
  replay src dst (library warm) xs && decide labels.Nodup &&
    labels.all (fun z => !(ev warm z (.imp src dst)))

theorem check_exact (h : check warm x y ts = true) :
    ExactCost warm (.imp x y) (ts.length + 1) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at h
  refine ⟨⟨ts ++ [Tag.other],replay_sound h.1.1,by simp⟩,?_⟩
  intro qs p0
  simpa using lower h.1.2 h.2 p0

def test (src dst : F) (coldTrace warmTrace : List Tag) (a b : Nat) : Bool :=
  decide (coldTrace.length+1 = a) && decide (warmTrace.length+1 = b) &&
  check false src dst coldTrace && check true src dst warmTrace

/-- First component is cold cost and second is cost with K available. -/
def Costs (f : F) (a b : Nat) := ExactCost false f a ∧ ExactCost true f b

theorem verified {src dst : F} {a b : Nat} (coldTrace warmTrace : List Tag)
    (h : test src dst coldTrace warmTrace a b = true) :
    Costs (.imp src dst) a b := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← h.1.1.1,← h.1.1.2]
  exact ⟨check_exact h.1.2,check_exact h.2⟩

def outerL := Tag.left P r
def outerR := Tag.right P r
def innerL := Tag.left p q
def innerR := Tag.right p q
def swap := [innerL,innerR,Tag.join q p]
def apart := [outerL,outerR]
def splitAll := apart ++ [innerL,innerR]

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem cost_K : Costs K 4 0 := by
  have h : check false P Q swap = true := by decide +kernel
  refine ⟨check_exact h,⟨⟨[],?_,rfl⟩,fun _ _ => Nat.zero_le _⟩⟩
  exact ⟨_,.done,.inr ⟨[],by simp [library],List.Subset.refl _⟩⟩

theorem projection : Costs (.imp T P) 2 2 :=
  verified [outerL] [outerL] (by decide +kernel)

theorem outer_swap : Costs (.imp T (.pair r P)) 4 4 :=
  verified (apart ++ [.join r P]) (apart ++ [.join r P]) (by decide +kernel)

def reassociate := splitAll ++ [.join q r,.join p (.pair q r)]

theorem association : Costs (.imp T (.pair p (.pair q r))) 7 7 :=
  verified reassociate reassociate (by decide +kernel)

theorem inner_swap : Costs (.imp T (.pair Q r)) 7 5 :=
  verified (apart ++ swap ++ [.join Q r]) (apart ++ [.mp,.join Q r]) (by decide +kernel)

theorem reversal : Costs (.imp T (.pair r Q)) 7 5 :=
  verified (apart ++ swap ++ [.join r Q]) (apart ++ [.mp,.join r Q]) (by decide +kernel)

/- Some controls. A fixed instance K does not swap arbitrary pairs. -/
theorem identity : Costs (.imp T T) 1 1 :=
  verified [] [] (by decide +kernel)

theorem extract_swap : Costs (.imp T Q) 5 3 :=
  verified ([outerL] ++ swap) [outerL,.mp] (by decide +kernel)

theorem nested_projection : Costs (.imp T p) 3 3 :=
  verified [outerL,innerL] [outerL,innerL] (by decide +kernel)

theorem repeated_goal : Costs (.imp T (.pair Q Q)) 6 4 :=
  verified ([outerL] ++ swap ++ [.join Q Q]) [outerL,.mp,.join Q Q] (by decide +kernel)

theorem swap_other_pair : Costs (.imp (.pair q r) (.pair r q)) 4 4 :=
  verified [.left q r,.right q r,.join r q] [.left q r,.right q r,.join r q]
    (by decide +kernel)

#print axioms Step.sound
#print axioms warm_K
#print axioms lower
#print axioms replay_sound
#print axioms check_exact
#print axioms verified
#print axioms cost_K
#print axioms projection
#print axioms outer_swap
#print axioms association
#print axioms inner_swap
#print axioms reversal
#print axioms identity
#print axioms extract_swap
#print axioms nested_projection
#print axioms repeated_goal
#print axioms swap_other_pair
end LogicExamples

/-!
# A finite, explicitly specified calculus for symbolic addition.
The judgment is a universally schematic equality. The allowed certificate
is either a pair of reductions meeting at the same term, or one induction
whose base and step are such pairs of reductions. Try every variable occurring
in the goal, every redex on either side, and every split of the step budget.
The induction hypothesis may rewrite its exact left side to its right side.
No reassociation, commutativity or implicit induction is built into a step.
The executable predicates below are the definition of this certificate grammar.
-/
namespace InductionExamples
inductive E where
  | z
  | v (i : Nat)
  | s (a : E)
  | add (a b : E)
  deriving DecidableEq, Repr
open E
abbrev Eqn := E × E
def x := v 0
def y := v 1
def w := v 2
def L0 : Eqn := (add z x,x)
def LS : Eqn := (add (s x) y,s (add x y))
def one : Eqn := (add (s z) x,s x)
def comm : Eqn := (add x y,add y x)
def assoc : Eqn := (add (add x y) w,add x (add y w))

structure Book where
  zero : Bool
  succ : Bool

def cold : Book := ⟨false,false⟩
def warm : Book := ⟨true,true⟩

def subs (i : Nat) (b : E) : E → E
  | .z => .z
  | .v j => if i=j then b else .v j
  | .s t => .s (subs i b t)
  | .add u rightArg => .add (subs i b u) (subs i b rightArg)

def substEq (p : Eqn) (i : Nat) (b : E) : Eqn := (subs i b p.1,subs i b p.2)
def vars : E → List Nat
  | .z => []
  | .v i => [i]
  | .s t => vars t
  | .add a b => vars a ++ vars b

def headRight : E → List E
  | .add a .z => [a]
  | .add a (.s b) => [.s (.add a b)]
  | _ => []

def headLeft (lib : Book) : E → List E
  | .add .z b => if lib.zero then [b] else []
  | .add (.s a) b => if lib.succ then [.s (.add a b)] else []
  | _ => []

def headIH (ih : Option Eqn) (t : E) : List E :=
  match ih with
  | none => []
  | some p => if t=p.1 then [p.2] else []

def moves (b : Book) (h : Option Eqn) (t : E) : List E :=
  headRight t ++ headLeft b t ++ headIH h t ++
    match t with
    | .add u rightArg => (moves b h u).map (fun a => add a rightArg) ++
                   (moves b h rightArg).map (fun a => add u a)
    | .s u => (moves b h u).map E.s
    | _ => []

/-- Exactly n primitive reductions, interleaved on the two sides. -/
def meet (b : Book) (h : Option Eqn) : Nat → Eqn → Bool
  | 0, p => decide (p.1 = p.2)
  | n+1,p => (moves b h p.1).any (fun a => meet b h n (a,p.2)) ||
             (moves b h p.2).any (fun a => meet b h n (p.1,a))

def inductionAt (b : Book) (p : Eqn) (i : Nat) (n : Nat) : Bool :=
  (List.range (n+1)).any fun j =>
    meet b none j (substEq p i z) &&
    meet b (some p) (n-j) (substEq p i (s (v i)))

def registered (b : Book) (p : Eqn) :=
  (b.zero && decide (p=L0)) || (b.succ && decide (p=LS))

def direct (b : Book) (p : Eqn) : Nat → Bool
  | 0 => registered b p || meet b none 0 p
  | n+1 => meet b none (n+1) p ||
      (vars p.1 ++ vars p.2).any (fun i => inductionAt b p i n)

/-- A checked upper bound plus rejection of ALL smaller costs. -/
def audit (f : Nat → Bool) (n : Nat) := f n && (List.range n).all (fun i => !(f i))
def Exact (f : Nat → Bool) (n : Nat) := f n = true ∧ ∀ j, f j = true → n ≤ j
theorem fromAudit {f : Nat → Bool} {n : Nat} (h : audit f n = true) : Exact f n := by
  obtain ⟨upper,lower⟩ := Bool.and_eq_true _ _ |>.mp h
  refine ⟨upper,?_⟩
  intro j yes
  apply Nat.le_of_not_gt
  intro lt
  have := List.all_eq_true.mp lower j (List.mem_range.mpr lt)
  simp [yes] at this

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Obtaining one registration has the same minimum price with or
without the other. For total cost it suffices to use these least fees. -/
theorem build_zero (b : Bool) : Exact (direct ⟨false,b⟩ L0) 4 := by
  cases b <;> apply fromAudit <;> decide +kernel
theorem build_succ (b : Bool) : Exact (direct ⟨b,false⟩ LS) 6 := by
  cases b <;> apply fromAudit <;> decide +kernel

/-- Start empty. Install neither, either, or both named rules before
the final stage. All installed-rule applications still cost one. -/
def paid (p : Eqn) (n : Nat) : Bool :=
  direct cold p n ||
  (decide (4 ≤ n) && direct ⟨true,false⟩ p (n-4)) ||
  (decide (6 ≤ n) && direct ⟨false,true⟩ p (n-6)) ||
  (decide (10 ≤ n) && direct warm p (n-10))

def Row (p : Eqn) (a b : Nat) :=
  Exact (paid p) a ∧ Exact (direct warm p) b

theorem zero_left : Row L0 4 0 := by
  constructor <;> apply fromAudit <;> decide +kernel
theorem succ_left : Row LS 6 0 := by
  constructor <;> apply fromAudit <;> decide +kernel
theorem one_left : Row one 4 2 := by
  constructor <;> apply fromAudit <;> decide +kernel
theorem commutation : Row comm 16 6 := by
  constructor <;> apply fromAudit <;> decide +kernel
theorem association : Row assoc 7 7 := by
  constructor <;> apply fromAudit <;> decide +kernel

#print axioms fromAudit
#print axioms build_zero
#print axioms build_succ
#print axioms zero_left
#print axioms succ_left
#print axioms one_left
#print axioms commutation
#print axioms association
end InductionExamples

/-!
# A sharp separation between separate worst-case budgets and pathwise cost
One deterministic tree must work for every hidden input. A query reveals
one bit, costs one, and can depend on all previous observations. A final
certificate has a tag and a data payload. We count proof nodes, not payload
bits. Unused input or output bits have no semantics. No partial knowledge of
the particular input is compiled into a policy.
-/
namespace SearchFrontier

/- A general cost comparison. Both prices are in the same units. -/
section Budget
variable {P X : Type} (ok : P → Prop) (q l : P → X → Nat)
def PathCap (n : Nat) := ∃ p, ok p ∧ ∀ x, q p x + l p x ≤ n
def BoxCap (n : Nat) :=
  ∃ p a b, ok p ∧ a+b ≤ n ∧ ∀ x, q p x ≤ a ∧ l p x ≤ b

theorem path_of_box {n : Nat} (h : BoxCap ok q l n) : PathCap ok q l n := by
  obtain ⟨p,a,b,u,ab,r⟩ := h
  exact ⟨p,u,fun x => Nat.le_trans (Nat.add_le_add (r x).1 (r x).2) ab⟩

theorem box_of_path {n : Nat} (h : PathCap ok q l n) : BoxCap ok q l (2*n) := by
  obtain ⟨p,u,r⟩ := h
  exact ⟨p,n,n,u,by omega,fun x => by have := r x; omega⟩

theorem box_positive (pos : ∀ p, ok p → ∀ x, 1 ≤ q p x ∧ 1 ≤ l p x)
    {n : Nat} (h : PathCap ok q l n) : BoxCap ok q l (2*n-2) := by
  obtain ⟨p,u,r⟩ := h
  refine ⟨p,n-1,n-1,u,by omega,?_⟩
  intro x
  have := r x
  obtain ⟨_,_⟩ := pos p u x
  omega
end Budget

abbrev Input := Nat → Bool
structure Cert where
  long : Bool
  payload : Input
inductive Tree where
  | leaf : Cert → Tree
  | ask : Nat → (Bool → Tree) → Tree

def out : Tree → Input → Cert
  | .leaf a, _ => a
  | .ask i next, x => out (next (x i)) x

def reads : Tree → Input → List Nat
  | .leaf _, _ => []
  | .ask i next, x => i :: reads (next (x i)) x

def queries (t : Tree) (x : Input) := (reads t x).length
def price (k : Nat) (b : Bool) := if b then k+1 else 1
def size (k : Nat) (t : Tree) (x : Input) := price k (out t x).long

/-- Short answers always need (2k,k) payload bits. Long answers need
(k,0) in system false and (0,k) in system true. In all cases the first
bit giving the branch must be included. -/
def payloadSize (mode : Bool) (k : Nat) (branch long : Bool) : Nat :=
  if long then (if mode == branch then k else 0)
  else (if branch then k else 2*k)

def need (mode : Bool) (k : Nat) (branch long : Bool) :=
  payloadSize mode k branch long + 1

def Valid (mode : Bool) (k : Nat) (t : Tree) :=
  ∀ x i, i < need mode k (x 0) (out t x).long → (out t x).payload i = x i

def put (x : Input) (i : Nat) (b : Bool) : Input :=
  fun j => if j = i then b else x j

theorem unchanged (t : Tree) (x : Input) (i : Nat) (b : Bool)
    (miss : i ∉ reads t x) : out t (put x i b) = out t x := by
  induction t with
  | leaf => rfl
  | ask j next ih =>
    simp only [reads,List.mem_cons,not_or] at miss
    have e : put x i b j = x j := by simp [put,Ne.symm miss.1]
    rw [out,out,e]
    exact ih _ miss.2

theorem every_bit {mode : Bool} {k : Nat} {t : Tree} (h : Valid mode k t)
    (x : Input) (i : Nat) (hi : i < need mode k (x 0) (out t x).long) :
    i ∈ reads t x := by
  apply Classical.byContradiction
  intro miss
  let y := put x i (!(x i))
  have e : out t y = out t x := unchanged _ _ _ _ miss
  have hy : i < need mode k (y 0) (out t y).long := by
    by_cases z : i = 0
    · subst i; simp [need]
    · have r : y 0 = x 0 := by simp [y,put,Ne.symm z]
      rwa [r,e]
  have u := h y i hy
  rw [e,h x i hi] at u
  simp [y,put] at u

private theorem card_le {a b : List Nat} (nd : a.Nodup) (sub : a ⊆ b) :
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

theorem lower {mode : Bool} {k : Nat} {t : Tree} (h : Valid mode k t) (x : Input) :
    need mode k (x 0) (out t x).long ≤ queries t x := by
  have s : List.range (need mode k (x 0) (out t x).long) ⊆ reads t x :=
    fun {i} hi => every_bit h x i (List.mem_range.mp hi)
  simpa [queries] using card_le List.nodup_range s

/-- Read exactly the remaining number of bits required on this branch. -/
def collect (tag : Bool) (answers : Input) (start : Nat) : Nat → Tree
  | 0 => .leaf ⟨tag,answers⟩
  | n+1 => .ask start (fun b => collect tag (put answers start b) (start+1) n)

theorem collect_ok (tag : Bool) (x : Input) (n : Nat) (ans : Input) (start : Nat)
    (ok : ∀ i, i < start → ans i = x i) :
    (out (collect tag ans start n) x).long = tag ∧
    queries (collect tag ans start n) x = n ∧
    ∀ i, i < start+n → (out (collect tag ans start n) x).payload i = x i := by
  induction n generalizing ans start with
  | zero => exact ⟨rfl,rfl,ok⟩
  | succ n ih =>
    have r : ∀ i, i < start+1 → put ans start (x start) i = x i := by
      intro i hi
      by_cases e : i = start
      · simp [put,e]
      · simp [put,e,ok i (by omega)]
    obtain ⟨a,b,c⟩ := ih _ _ r
    refine ⟨a,?_,?_⟩
    · simp only [queries,collect,reads,List.length_cons] at b ⊢
      exact congrArg Nat.succ b
    · exact fun i hi => c i (by omega)

def policy (mode : Bool) (k : Nat) (g : Bool → Bool) : Tree :=
  .ask 0 fun b => collect (g b) (fun _ => b) 1 (payloadSize mode k b (g b))

theorem policy_cost (mode : Bool) (k : Nat) (g : Bool → Bool) (x : Input) :
    queries (policy mode k g) x = need mode k (x 0) (g (x 0)) ∧
    size k (policy mode k g) x = price k (g (x 0)) := by
  obtain ⟨r,s,_⟩ := collect_ok (g (x 0)) x (payloadSize mode k (x 0) (g (x 0)))
    (fun _ => x 0) 1 (by intro i hi; exact congrArg x (show 0=i by omega))
  constructor
  · exact congrArg Nat.succ s
  · exact congrArg (price k) r

theorem policy_valid (mode : Bool) (k : Nat) (g : Bool → Bool) :
    Valid mode k (policy mode k g) := by
  intro x i hi
  obtain ⟨r,_,v⟩ := collect_ok (g (x 0)) x (payloadSize mode k (x 0) (g (x 0)))
    (fun _ => x 0) 1 (by intro j hj; exact congrArg x (show 0=j by omega))
  simp only [policy,out,r,need] at hi
  exact v i (by omega)

def Caps (mode : Bool) (k q l : Nat) :=
  ∃ t, Valid mode k t ∧ ∀ x, queries t x ≤ q ∧ size k t x ≤ l

theorem caps_exact (mode : Bool) (k q l : Nat) :
    Caps mode k q l ↔
      (1 ≤ l ∧ 2*k+1 ≤ q) ∨ (k+1 ≤ l ∧ k+1 ≤ q) := by
  constructor
  · rintro ⟨t,v,u⟩
    have obs : ∀ b : Bool, ∃ tag, need mode k b tag ≤ q ∧ price k tag ≤ l := by
      intro b
      exact ⟨_,Nat.le_trans (lower v (fun _ => b)) (u _).1,(u _).2⟩
    obtain ⟨a,qa,la⟩ := obs false
    obtain ⟨b,qb,lb⟩ := obs true
    cases mode <;> cases a <;> cases b <;> simp [need,payloadSize,price] at * <;> omega
  · rintro (⟨hl,hq⟩|⟨hl,hq⟩)
    · refine ⟨_,policy_valid mode k (fun _ => false),?_⟩
      intro x
      rw [(policy_cost _ _ _ _).1, (policy_cost _ _ _ _).2]
      cases x 0 <;> simp [need,payloadSize,price] <;> omega
    · refine ⟨_,policy_valid mode k (fun _ => true),?_⟩
      intro x
      rw [(policy_cost _ _ _ _).1, (policy_cost _ _ _ _).2]
      cases x 0 <;> cases mode <;> simp [need,payloadSize,price] <;> omega

theorem identical_frontier (k q l : Nat) : Caps false k q l ↔ Caps true k q l := by
  rw [caps_exact,caps_exact]

theorem rectangular (mode : Bool) (k n : Nat) :
    BoxCap (Valid mode k) queries (size k) n ↔ 2*k+2 ≤ n := by
  constructor
  · rintro ⟨t,q,l,v,h,u⟩
    have r := (caps_exact mode k q l).mp ⟨t,v,u⟩
    omega
  · intro h
    obtain ⟨t,v,u⟩ := (caps_exact mode k (2*k+1) 1).mpr (.inl ⟨by omega,by omega⟩)
    exact ⟨t,2*k+1,1,v,by omega,u⟩

theorem path_A (k n : Nat) :
    PathCap (Valid false k) queries (size k) n ↔ 2*k+2 ≤ n := by
  constructor
  · rintro ⟨t,v,u⟩
    have h := lower v (fun _ => false)
    have r := u (fun _ => false)
    unfold size at r
    cases g : (out t (fun _ => false)).long <;>
      simp [g,need,payloadSize,price] at r h <;> omega
  · exact fun h => path_of_box _ _ _ ((rectangular false k n).mpr h)

theorem path_B (k n : Nat) :
    PathCap (Valid true k) queries (size k) n ↔ k+2 ≤ n := by
  constructor
  · rintro ⟨t,v,u⟩
    have h := lower v (fun _ => true)
    have r := u (fun _ => true)
    unfold size at r
    cases g : (out t (fun _ => true)).long <;>
      simp [g,need,payloadSize,price] at r h <;> omega
  · intro h
    refine ⟨_,policy_valid true k Bool.not,?_⟩
    intro x
    rw [(policy_cost _ _ _ _).1,(policy_cost _ _ _ _).2]
    cases x 0 <;> simp [need,payloadSize,price] <;> omega

theorem unbounded_gap (m : Nat) :
    ∃ k n, PathCap (Valid true k) queries (size k) n ∧
      ¬ PathCap (Valid false k) queries (size k) (n+m) ∧
      ∀ q l, Caps false k q l ↔ Caps true k q l := by
  refine ⟨m+1,m+3,?_,?_,identical_frontier _⟩
  · rw [path_B]; omega
  · rw [path_A]; omega

#print axioms path_of_box
#print axioms box_of_path
#print axioms box_positive
#print axioms every_bit
#print axioms lower
#print axioms policy_valid
#print axioms caps_exact
#print axioms identical_frontier
#print axioms rectangular
#print axioms path_A
#print axioms path_B
#print axioms unbounded_gap
end SearchFrontier

/-! Equal numbers of candidates under two different observation interfaces. -/
namespace SearchFrontier

def WordOK (t : Tree) (m : Nat) :=
  ∀ x i, i < m → (out t x).payload i = x i

theorem words (m q : Nat) :
    (∃ t, WordOK t m ∧ ∀ x, queries t x ≤ q) ↔ m ≤ q := by
  constructor
  · rintro ⟨t,ok,bound⟩
    let x : Input := fun _ => false
    have all : List.range m ⊆ reads t x := by
      intro i hi
      have lt := List.mem_range.mp hi
      apply Classical.byContradiction
      intro miss
      have e := ok (put x i true) i lt
      rw [unchanged t x i true miss,ok x i lt] at e
      simp [x,put] at e
    have l := card_le List.nodup_range all
    rw [List.length_range] at l
    exact Nat.le_trans l (bound x)
  · intro le
    let u : Input := fun _ => false
    have c := fun x => collect_ok false x m u 0 (by simp)
    exact ⟨collect false u 0 m,fun x i h => (c x).2.2 i (by omega),
      fun x => Nat.le_trans (Nat.le_of_eq (c x).2.1) le⟩

def zeros : Input := fun _ => false
def hot (i : Nat) : Input := put zeros i true
def HotOK (t : Tree) (n : Nat) :=
  ∀ i, i ≤ n → (out t (hot i)).payload = hot i

theorem unique_missing {n i j : Nat} {t : Tree} (h : HotOK t n)
    (a : i ≤ n) (b : j ≤ n) (mi : i ∉ reads t zeros) (mj : j ∉ reads t zeros) :
    i = j := by
  have u := h i a
  have v := h j b
  unfold hot at u v
  rw [unchanged t zeros i true mi] at u
  rw [unchanged t zeros j true mj] at v
  have eq := congrFun (u.symm.trans v) i
  by_cases e : i = j
  · exact e
  · simp [put,zeros,e] at eq

theorem hot_lower {n q : Nat} {t : Tree} (h : HotOK t n)
    (bound : ∀ i, i ≤ n → queries t (hot i) ≤ q) : n ≤ q := by
  -- Truncate at q. All valid inputs keep their answers, and the
  -- all-zero transcript now also has length at most q.
  have truncate : ∀ (r : Nat) (u : Tree), ∃ s : Tree,
      (∀ x, queries s x ≤ r) ∧
      (∀ x, queries u x ≤ r → out s x = out u x) := by
    intro r
    induction r with
    | zero =>
      intro u
      cases u with
      | leaf a => exact ⟨.leaf a,fun _ => Nat.le_refl _,fun _ _ => rfl⟩
      | ask j next =>
        exact ⟨.leaf ⟨false,zeros⟩,fun _ => Nat.le_refl _,
          fun x h => by simp [queries,reads] at h⟩
    | succ r ih =>
      intro u
      cases u with
      | leaf a => exact ⟨.leaf a,fun _ => Nat.zero_le _,fun _ _ => rfl⟩
      | ask j next =>
        let s := fun y => (ih (next y)).choose
        have spec := fun y => (ih (next y)).choose_spec
        refine ⟨.ask j s,fun x => Nat.succ_le_succ ((spec (x j)).1 x),?_⟩
        intro x hx
        exact (spec (x j)).2 x (Nat.le_of_succ_le_succ hx)
  obtain ⟨s,u,v⟩ := truncate q t
  have hs : HotOK s n := by
    intro i le
    rw [v _ (bound i le)]
    exact h i le
  have cover : ∃ i, List.range (n+1) ⊆ i :: reads s zeros := by
    by_cases ex : ∃ i, i ≤ n ∧ i ∉ reads s zeros
    · obtain ⟨i,le,miss⟩ := ex
      refine ⟨i,?_⟩
      intro j hj
      have a := List.mem_range.mp hj
      by_cases m : j ∈ reads s zeros
      · exact List.mem_cons_of_mem _ m
      · exact List.mem_cons.mpr (.inl (unique_missing hs (by omega) le m miss))
    · refine ⟨0,?_⟩
      intro j hj
      have a := List.mem_range.mp hj
      exact List.mem_cons_of_mem _ (Classical.byContradiction fun m => ex ⟨j,by omega,m⟩)
  obtain ⟨i,sub⟩ := cover
  have low := card_le List.nodup_range sub
  have hi := u zeros
  simp [queries] at low hi
  omega

def locate : Nat → Tree
  | 0 => .leaf ⟨false,hot 0⟩
  | n+1 => .ask (n+1) (fun v => if v then .leaf ⟨false,hot (n+1)⟩ else locate n)

theorem locate_ok (n i : Nat) (h : i ≤ n) :
    (out (locate n) (hot i)).payload = hot i ∧ queries (locate n) (hot i) ≤ n := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i; exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    by_cases e : i=n+1
    · subst i
      simp [locate,out,queries,reads,hot,put]
    · have z : hot i (n+1) = false := by simp [hot,put,zeros,Ne.symm e]
      obtain ⟨a,b⟩ := ih (by omega)
      simp only [locate,out,queries,reads,z,Bool.false_eq_true,if_false,List.length_cons]
      exact ⟨a,Nat.succ_le_succ b⟩

theorem onehot (n q : Nat) :
    (∃ t, HotOK t n ∧ ∀ i, i ≤ n → queries t (hot i) ≤ q) ↔ n ≤ q := by
  constructor
  · rintro ⟨t,h,b⟩
    exact hot_lower h b
  · exact fun le => ⟨locate n,fun i h => (locate_ok n i h).1,
      fun i h => Nat.le_trans (locate_ok n i h).2 le⟩

#print axioms words
#print axioms onehot
end SearchFrontier

/-!
Restricted completeness result: every decision tree that fits a
worst-case path budget has an equally feasible tree with no uninformative
query. Leaves need only agree on a valid certificate, not a world.
No fee is charged for internally selecting an action in this model.
-/
namespace Pruning
variable {World Question Answer : Type}
inductive Plan (Q A : Type) where
  | emit : A → Plan Q A
  | probe : Q → Plan Q A → Plan Q A → Plan Q A

structure Game (W Q A : Type) where
  test : Q → W → Bool
  accepts : W → A → Prop
  fee : A → Nat

variable (g : Game World Question Answer)
abbrev Region (W : Type) := W → Prop

def branch (S : Region World) (q : Question) (b : Bool) : Region World :=
  fun w => S w ∧ g.test q w = b

def succeeds (w : World) : Plan Question Answer → Nat → Prop
  | .emit a, n => g.accepts w a ∧ g.fee a ≤ n
  | .probe _ _ _, 0 => False
  | .probe q l r, n+1 =>
    if g.test q w then succeeds w r n else succeeds w l n

def Works (S : Region World) (p : Plan Question Answer) (n : Nat) :=
  ∀ w, S w → succeeds g w p n

inductive Bellman : Region World → Nat → Prop where
  | stop {S n} (a : Answer) : g.fee a ≤ n →
      (∀ w, S w → g.accepts w a) → Bellman S n
  | split {S n} (q : Question) :
      (∃ w, branch g S q false w) → (∃ w, branch g S q true w) →
      Bellman (branch g S q false) n → Bellman (branch g S q true) n →
      Bellman S (n+1)

variable {S : Region World} {n : Nat} {p : Plan Question Answer}

theorem loosen (b : Bellman g S n) : Bellman g S (n+1) := by
  induction b with
  | stop a le h => exact .stop a (Nat.le.step le) h
  | split q a b _ _ il ir => exact .split q a b il ir

theorem complete (h : Works g S p n) (live : ∃ w, S w) : Bellman g S n := by
  induction p generalizing S n with
  | emit a =>
    obtain ⟨w,hw⟩ := live
    exact .stop a (h w hw).2 (fun x hx => (h x hx).1)
  | probe q l r il ir =>
    cases n with
    | zero =>
      obtain ⟨w,hw⟩ := live
      exact False.elim (h w hw)
    | succ n =>
      have lh : Works g (branch g S q false) l n := by
        intro w e
        simpa only [succeeds,e.2,Bool.false_eq_true,if_false] using h w e.1
      have rh : Works g (branch g S q true) r n := by
        intro w e
        simpa only [succeeds,e.2,if_true] using h w e.1
      by_cases a : ∃ w, branch g S q false w
      · by_cases b : ∃ w, branch g S q true w
        · exact .split q a b (il lh a) (ir rh b)
        · apply loosen
          apply il _ live
          intro w hw
          apply lh w
          refine ⟨hw,?_⟩
          exact Bool.eq_false_iff.mpr (fun e => b ⟨w,hw,e⟩)
      · apply loosen
        apply ir _ live
        intro w hw
        apply rh w
        refine ⟨hw,?_⟩
        cases hq : g.test q w with
        | true => rfl
        | false => exact False.elim (a ⟨w,hw,hq⟩)

theorem realize (b : Bellman g S n) : ∃ p, Works g S p n := by
  induction b with
  | stop a le valid =>
    exact ⟨.emit a,fun w hw => ⟨valid w hw,le⟩⟩
  | split q _ _ _ _ il ir =>
    obtain ⟨l,lh⟩ := il
    obtain ⟨r,rh⟩ := ir
    refine ⟨.probe q l r,?_⟩
    intro w hw
    cases hq : g.test q w with
    | true => simpa [succeeds,hq] using rh w ⟨hw,hq⟩
    | false => simpa [succeeds,hq] using lh w ⟨hw,hq⟩

theorem exact (live : ∃ w, S w) :
    (∃ p, Works g S p n) ↔ Bellman g S n :=
  ⟨fun ⟨_,h⟩ => complete g h live,realize g⟩

#print axioms complete
#print axioms realize
#print axioms exact
end Pruning

/-! A relation can be solved without deleting any possible output.
An answer is a pair of bits (the tag, the first payload bit). All four
cost one. It must disagree with the pair of ANDs of two disjoint blocks.
Only 2m input coordinates matter. -/
namespace SearchFrontier
namespace Avoid

def Block (x : Input) (s m : Nat) (a : Bool) :=
  a = true ↔ ∀ i, s ≤ i → i < s+m → x i = true
def Good (m : Nat) (x : Input) (a b : Bool) :=
  ¬ (Block x 0 m a ∧ Block x m m b)
def Solves (t : Tree) (m : Nat) :=
  ∀ x, Good m x (out t x).long ((out t x).payload 0)

def inspect : Nat → Tree
  | 0 => .leaf ⟨false,zeros⟩
  | n+1 => .ask n fun v => if v then inspect n else .leaf ⟨true,zeros⟩

theorem inspect_ok (m : Nat) (x : Input) :
    queries (inspect m) x ≤ m ∧ ¬Block x 0 m (out (inspect m) x).long := by
  induction m with
  | zero => simp [queries,inspect,reads,out,Block]
  | succ m ih =>
    cases e : x m with
    | false =>
      simp only [inspect,queries,reads,e,Bool.false_eq_true,if_false,out,List.length_cons,
        List.length_nil]
      refine ⟨by omega, fun h => ?_⟩
      have u := h.mp rfl m (by omega) (by omega)
      simp [e] at u
    | true =>
      simp only [inspect,queries,reads,e,if_true,out,List.length_cons]
      refine ⟨Nat.succ_le_succ ih.1,fun h => ih.2 ⟨?_,?_⟩⟩
      · exact fun a i lo hi => h.mp a i lo (by omega)
      · intro f
        apply h.mpr
        intro i lo hi
        by_cases z : i=m
        · exact z.symm ▸ e
        · exact f i lo (by omega)

theorem miss (s m : Nat) (l : List Nat) (h : l.length < m) :
    ∃ i, s ≤ i ∧ i < s+m ∧ i ∉ l := by
  apply Classical.byContradiction
  intro bad
  have sub : List.range' s m ⊆ l := by
    intro i mem
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp mem
    exact Classical.byContradiction (fun hn => bad ⟨_,by omega,by omega,hn⟩)
  have low := card_le (List.nodup_range' 1) sub
  rw [List.length_range'] at low
  omega

theorem avoids_exact (m q : Nat) :
    (∃ t, Solves t m ∧ ∀ x, queries t x ≤ q) ↔ m ≤ q := by
  constructor
  · rintro ⟨t,valid,h⟩
    apply Nat.le_of_not_gt
    intro lt
    let x : Input := fun _ => true
    have small : (reads t x).length < m := Nat.lt_of_le_of_lt (h x) lt
    obtain ⟨i,_,hi,mi⟩ := miss 0 m _ small
    obtain ⟨j,lo,hj,mj⟩ := miss m m _ small
    let a := (out t x).long
    let b := (out t x).payload 0
    let y := put (put x i a) j b
    have agree : ∀ u : Tree, i ∉ reads u x → j ∉ reads u x → out u y = out u x := by
      intro u
      induction u with
      | leaf => exact fun _ _ => rfl
      | ask l next ih =>
        simp only [reads,List.mem_cons,not_or]
        intro ni nj
        have eq : y l = x l := by simp [y,put,Ne.symm ni.1,Ne.symm nj.1]
        rw [out,out,eq]
        exact ih _ ni.2 nj.2
    have no := valid y
    rw [agree t mi mj] at no
    apply no
    change Block y 0 m a ∧ Block y m m b
    constructor
    · constructor
      · intro e z _ hz
        simp [y,put,e,show z ≠ j by omega,x]
      · intro f
        simpa [y,put,show i ≠ j by omega] using f i (by omega) hi
    · constructor
      · intro e z hz _
        simp [y,put,e,show z ≠ i by omega,x]
      · intro f
        simpa [y,put] using f j lo hj
  · exact fun le => ⟨inspect m,fun x h => (inspect_ok m x).2 h.1,
      fun x => Nat.le_trans (inspect_ok m x).1 le⟩

/-- Even after revealing the entire first block, each of the four answers
is correct for some compatible input. This holds for all shorter prefixes too. -/
theorem still_possible {m : Nat} (hm : 0 < m) (x : Input) (a b : Bool) :
    ∃ y, (∀ i, i < m → y i = x i) ∧ Good m y a b := by
  let y : Input := fun i => if i<m then x i else !b
  refine ⟨y,fun i h => if_pos h,fun h => ?_⟩
  cases e : b with
  | false =>
    have z := h.2.mpr (fun i lo _ => by simp [y, Nat.not_lt.mpr lo,e])
    simp [e] at z
  | true =>
    have z := h.2.mp e m (by omega) (by omega)
    simp [y,e] at z

theorem guaranteed {m : Nat} (hm : 0 < m) (x : Input) (a b : Bool) :
    (∀ y, (∀ i, i < m → y i = x i) → Good m y a b) ↔ ¬Block x 0 m a := by
  constructor
  · intro all h
    let y : Input := fun i => if i<m then x i else b
    apply all y (fun i le => if_pos le)
    constructor
    · constructor
      · intro e i lo hi
        rw [Nat.zero_add] at hi
        exact (if_pos hi).trans (h.mp e i lo (by omega))
      · intro f
        apply h.mpr
        intro i lo hi
        simpa [y,show i<m by omega] using f i lo hi
    · constructor
      · intro e i lo _
        simp [y,Nat.not_lt.mpr lo,e]
      · intro f
        simpa [y] using f m (by omega) (by omega)
  · intro h y eq bad
    apply h
    constructor
    · intro e i lo hi
      rw [← eq i (by omega)]
      exact bad.1.mp e i lo hi
    · intro f
      apply bad.1.mpr
      intro i lo hi
      rw [eq i (by omega)]
      exact f i lo hi

#print axioms avoids_exact
#print axioms still_possible
#print axioms guaranteed
end Avoid
end SearchFrontier

namespace SearchFrontier
/-- A public certificate of two nodes is always valid. A one-node
certificate must carry the hidden position as its payload. -/
def Fallback (n q l : Nat) :=
  ∃ t, ∀ i, i ≤ n →
    queries t (hot i) ≤ q ∧ size 1 t (hot i) ≤ l ∧
      ((out t (hot i)).long = true ∨ (out t (hot i)).payload = hot i)

theorem fallback_exact (n q l : Nat) : Fallback n q l ↔
    (1 ≤ l ∧ n ≤ q) ∨ 2 ≤ l := by
  constructor
  · rintro ⟨t,h⟩
    by_cases two : 2 ≤ l
    · exact .inr two
    have short : ∀ i, i ≤ n → (out t (hot i)).long ≠ true := by
      intro i le hi
      have f := (h i le).2.1
      simp [size,price,hi] at f
      omega
    have f := (h 0 (Nat.zero_le _)).2.1
    simp [size,price,short 0 (Nat.zero_le _)] at f
    exact .inl ⟨f,hot_lower (t:=t) (n:=n)
      (fun i le => (h i le).2.2.resolve_left (short i le)) (fun i le => (h i le).1)⟩
  · rintro (⟨pos,cap⟩ | two)
    · refine ⟨locate n, fun i hi => ⟨Nat.le_trans (locate_ok n i hi).2 cap,?_,
        .inr (locate_ok n i hi).1⟩⟩
      have short : ∀ u x, (out (locate u) x).long = false := by
        intro u
        induction u with
        | zero => exact fun _ => rfl
        | succ u ih =>
          intro x
          cases e : x (u+1) <;> simp [locate,out,e,ih]
      simpa [size,price,short] using pos
    · exact ⟨.leaf ⟨true,zeros⟩,fun _ _ => ⟨Nat.zero_le _,two,.inl rfl⟩⟩

theorem ten_vs_1023 (q l : Nat) :
    ((∃ t, WordOK t 10 ∧ ∀ x, queries t x ≤ q) ↔ 10 ≤ q) ∧
    ((∃ t, HotOK t 1023 ∧ ∀ i, i ≤ 1023 → queries t (hot i) ≤ q) ↔ 1023 ≤ q) ∧
    (Fallback 1023 q l ↔ (1 ≤ l ∧ 1023 ≤ q) ∨ 2 ≤ l) :=
  ⟨words _ _,onehot _ _,fallback_exact _ _ _⟩
#print axioms fallback_exact
#print axioms ten_vs_1023
end SearchFrontier

/-! Exact agent regret with a prior of integer weights.
Score is the unnormalized expectation. Each question costs one on
every world still present. A terminal fee is paid on every such world.
For probability semantics, use state masses that add over binary splits.
The algebra below works even without this extra condition. -/
namespace Regret
open Pruning
variable {S Q A : Type}
structure Model (S Q A : Type) where
  mass : S → Nat
  question : S → Q → Prop
  next : S → Q → Bool → S
  accepts : S → A → Prop
  price : A → Nat
variable (g : Model S Q A)
def legal (s : S) : Plan Q A → Prop
  | .emit a => g.accepts s a
  | .probe q l r => g.question s q ∧ legal (g.next s q false) l ∧ legal (g.next s q true) r
def score (s : S) : Plan Q A → Nat
  | .emit a => g.mass s * g.price a
  | .probe q l r => g.mass s + score (g.next s q false) l + score (g.next s q true) r

def Optimal (V : S → Nat) := ∀ s,
    (∃ t, legal g s t ∧ score g s t = V s) ∧
    ∀ t, legal g s t → V s ≤ score g s t
def Shortest (L : S → Nat) := ∀ s a, g.accepts s a →
    (∃ b, g.accepts s b ∧ g.price b = L s) ∧ L s ≤ g.price a

private theorem least_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,u⟩ := e
      exact ih m lt u
    · exact ⟨n,hn,fun m p => Nat.le_of_not_gt (fun lt => e ⟨m,lt,p⟩)⟩

theorem minima (h : ∀ s, ∃ t, legal g s t) :
    (∃ V, Optimal g V) ∧ (∃ L, Shortest g L) := by
  constructor
  · refine Classical.axiomOfChoice (β:=fun _ : S => Nat)
      (r:=fun s n => (∃ t, legal g s t ∧ score g s t = n) ∧
        ∀ t, legal g s t → n ≤ score g s t) ?_
    intro s
    obtain ⟨t,u⟩ := h s
    obtain ⟨n,a,b⟩ := least_nat (fun n => ∃ p, legal g s p ∧ score g s p = n)
      ⟨_,t,u,rfl⟩
    exact ⟨n,a,fun z v => b _ ⟨z,v,rfl⟩⟩
  · refine Classical.axiomOfChoice (β:=fun _ : S => Nat)
      (r:=fun s n => ∀ a, g.accepts s a →
        (∃ b, g.accepts s b ∧ g.price b = n) ∧ n ≤ g.price a) ?_
    intro s
    by_cases e : ∃ a, g.accepts s a
    · obtain ⟨t,u⟩ := e
      obtain ⟨n,a,b⟩ := least_nat (fun n => ∃ p, g.accepts s p ∧ g.price p = n)
        ⟨_,t,u,rfl⟩
      exact ⟨n,fun z v => ⟨a,b _ ⟨z,v,rfl⟩⟩⟩
    · exact ⟨0,fun z v => False.elim (e ⟨z,v⟩)⟩

variable (V L : S → Nat)
def askLoss (s : S) : Plan Q A → Nat
  | .emit _ => 0
  | .probe q l r =>
    let i := g.next s q false
    let j := g.next s q true
    (g.mass s + V i + V j - V s) + askLoss i l + askLoss j r
def stopLoss (s : S) : Plan Q A → Nat
  | .emit _ => g.mass s * L s - V s
  | .probe q l r => stopLoss (g.next s q false) l + stopLoss (g.next s q true) r
def lengthLoss (s : S) : Plan Q A → Nat
  | .emit a => g.mass s * (g.price a - L s)
  | .probe q l r => lengthLoss (g.next s q false) l + lengthLoss (g.next s q true) r

theorem ask_bound (opt : Optimal g V) (s : S) (q : Q) (h : g.question s q) :
    V s ≤ g.mass s + V (g.next s q false) + V (g.next s q true) := by
  obtain ⟨l,hl,el⟩ := (opt (g.next s q false)).1
  obtain ⟨r,hr,er⟩ := (opt (g.next s q true)).1
  simpa only [score,el,er] using (opt s).2 (.probe q l r) ⟨h,hl,hr⟩

theorem decomposition (opt : Optimal g V) (short : Shortest g L)
    (s : S) (t : Plan Q A) (h : legal g s t) :
    score g s t =
      V s + askLoss g V s t + stopLoss g V L s t + lengthLoss g L s t := by
  induction t generalizing s with
  | emit a =>
    obtain ⟨⟨b,hb,eb⟩,le⟩ := short s a h
    have low := (opt s).2 (.emit b) hb
    simp only [score,eb] at low
    have hi := Nat.mul_le_mul_left (g.mass s) le
    simp only [score,askLoss,stopLoss,lengthLoss,Nat.mul_sub]
    omega
  | probe q l r il ir =>
    obtain ⟨hq,hl,hr⟩ := h
    have le := ask_bound g V opt s q hq
    simp only [score,askLoss,stopLoss,lengthLoss,il _ hl,ir _ hr]
    omega

#print axioms minima
#print axioms ask_bound
#print axioms decomposition
end Regret
