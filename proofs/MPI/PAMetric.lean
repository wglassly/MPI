import Std

/-!
# Two unit-cost models of Peano addition

Part I proves optimal closed normalization for right recursion, and
for the four equations together, allowing all steps backwards too.
Part II checks both 10-unit compilation certificates in an explicit
language of substitutions, equational reasoning and induction.  It
proves the uniform transfer bound on arbitrary portfolios of goals.

These are certificate costs. No bound on discovery time is assumed.
-/
namespace PAMetric

inductive Term where
  | z
  | s (x : Term)
  | plus (x y : Term)
  deriving Repr

open Term

def num : Nat → Term
  | 0 => z
  | n+1 => s (num n)

def value : Term → Nat
  | z => 0
  | s a => value a + 1
  | plus a b => value a + value b

def amount (both : Bool) (a b : Nat) : Nat :=
  if both then min a b else b

def H (both : Bool) : Term → Nat
  | z => 0
  | s a => H both a
  | plus a b => H both a + H both b + (amount both (value a) (value b) + 1)

@[simp] theorem hnum (both n) : H both (num n) = 0 := by
  induction n with
  | zero => rfl
  | succ n h => exact h

inductive Forward (both : Bool) : Term → Term → Prop where
  | zeroR (a) : Forward both (plus a z) a
  | succR (a b) : Forward both (plus a (s b)) (s (plus a b))
  | zeroL (a) : both = true → Forward both (plus z a) a
  | succL (a b) : both = true → Forward both (plus (s a) b) (s (plus a b))
  | underS {a b} : Forward both a b → Forward both (s a) (s b)
  | left (c) {a b} : Forward both a b → Forward both (plus a c) (plus b c)
  | right (c) {a b} : Forward both a b → Forward both (plus c a) (plus c b)

theorem change_bound {mode a b} (h : Forward mode a b) :
    value a = value b ∧ H mode b ≤ H mode a ∧ H mode a ≤ H mode b + 1 := by
  induction h with
  | zeroR a => cases mode <;> simp [value,H,amount]
  | succR a b => cases mode <;> simp [value,H,amount] <;> omega
  | zeroL a eq => subst mode; simp [value,H,amount]
  | succL a b eq => subst mode; simp [value,H,amount]; omega
  | underS _ ih => simp only [value,H]; omega
  | left c _ ih => simp only [value,H,ih.1]; exact ⟨True.intro,by omega⟩
  | right c _ ih => simp only [value,H,ih.1]; exact ⟨True.intro,by omega⟩

def Edge (mode a b) := Forward mode a b ∨ Forward mode b a

inductive Walk (mode : Bool) : Term → Term → Nat → Prop where
  | stop (a) : Walk mode a a 0
  | go {a b c k} : Edge mode a b → Walk mode b c k → Walk mode a c (k+1)

theorem walk_lower {mode a b k} (p : Walk mode a b k) :
    H mode a ≤ H mode b + k := by
  induction p with
  | stop a => omega
  | go e _ ih =>
    rcases e with h|h
    · have b := change_bound h; omega
    · have b := change_bound h; omega

theorem concat {mode a b c j k} (p : Walk mode a b j) (q : Walk mode b c k) :
    Walk mode a c (j+k) := by
  induction p with
  | stop => simpa using q
  | @go a b d i h _ ih =>
    rw [show i+1+k = i+k+1 by omega]
    exact .go h (ih q)

theorem lift {mode a b j} (p : Walk mode a b j) (f : Term → Term)
    (h : ∀ {u v}, Forward mode u v → Forward mode (f u) (f v)) :
    Walk mode (f a) (f b) j := by
  induction p with
  | stop => exact .stop _
  | go e _ ih => exact .go (Or.imp h h e) ih

theorem by_right (mode : Bool) (x y : Nat) :
    Walk mode (plus (num x) (num y)) (num (x+y)) (y+1) := by
  induction y with
  | zero => exact .go (.inl (.zeroR _)) (.stop _)
  | succ y ih => exact .go (.inl (.succR _ _)) (lift ih s Forward.underS)

theorem by_left (x y : Nat) :
    Walk true (plus (num x) (num y)) (num (x+y)) (x+1) := by
  induction x with
  | zero =>
    rw [Nat.zero_add]
    exact .go (.inl (.zeroL _ rfl)) (.stop _)
  | succ x ih =>
    rw [Nat.succ_add]
    exact .go (.inl (.succL _ _ rfl)) (lift ih s Forward.underS)

theorem by_digits (mode : Bool) (x y : Nat) :
    Walk mode (plus (num x) (num y)) (num (x+y)) (amount mode x y+1) := by
  cases mode with
  | false => exact by_right false x y
  | true =>
    change Walk true _ _ (min x y + 1)
    by_cases e : x ≤ y
    · rw [Nat.min_eq_left e]; exact by_left x y
    · rw [Nat.min_eq_right (by omega)]; exact by_right true x y

theorem normalize (mode : Bool) (a : Term) :
    Walk mode a (num (value a)) (H mode a) := by
  induction a with
  | z => exact .stop _
  | s a ih => exact lift ih s Forward.underS
  | plus a b ha hb =>
    have l := lift ha (fun t => plus t b) (Forward.left b)
    have r := lift hb (plus (num (value a))) (Forward.right _)
    exact concat (concat l r) (by_digits mode (value a) (value b))

/-- 'false' gives the right-only formula. 'true' gives the minimum formula. -/
theorem exact_normalization (mode : Bool) (a : Term) :
    Walk mode a (num (value a)) (H mode a) ∧
    ∀ k, Walk mode a (num (value a)) k → H mode a ≤ k := by
  refine ⟨normalize mode a, ?_⟩
  intro k p
  simpa using walk_lower p

def nested : Nat → Term
  | 0 => num 1
  | n+1 => plus (num 1) (nested n)

theorem nested_values (n) : value (nested n) = n+1 ∧
    2 * H false (nested n) = n * (n+3) ∧ H true (nested n) = 2*n := by
  induction n with
  | zero => decide
  | succ n h =>
    rw [nested]
    simp only [value,H,hnum,h.1,amount,if_false,if_true,Bool.false_eq_true]
    change 1+(n+1) = _ ∧ 2*(0+H false (nested n)+(n+1+1)) = _ ∧
      0+H true (nested n)+(min 1 (n+1)+1) = _
    rw [Nat.min_eq_left (show 1 ≤ n+1 by omega)]
    rw [Nat.succ_mul n (n+1+3), show n+1+3=n+3+1 by omega, Nat.mul_succ n (n+3)]
    omega
end PAMetric

namespace PAReuse

inductive E where
  | v (x : Nat)
  | z
  | s (t : E)
  | a (t u : E)

open E

def sub (f : Nat → E) : E → E
  | v i => f i
  | z => z
  | s t => s (sub f t)
  | a t u => a (sub f t) (sub f u)

def setVar (i : Nat) (t : E) (j : Nat) : E := if j = i then t else v j

abbrev Fact := E × E
abbrev Pool := Fact → Prop
abbrev Hyp := E → E → Prop

/-- Every instance of a stored rule costs 1. The induction hypothesis
    is rigid, with no instantiation at arbitrary terms. -/
inductive EqCost (B : Pool) (h : Hyp) : E → E → Nat → Prop where
  | same (t) : EqCost B h t t 0
  | invoke {l r} : B (l,r) → (f : Nat → E) →
      EqCost B h (sub f l) (sub f r) 1
  | fixed {l r} : h l r → EqCost B h l r 1
  | rev {l r k} : EqCost B h l r k → EqCost B h r l k
  | cat {l m r k j} : EqCost B h l m k → EqCost B h m r j → EqCost B h l r (k+j)
  | suc {l r k} : EqCost B h l r k → EqCost B h (s l) (s r) k
  | left (u) {l r k} : EqCost B h l r k → EqCost B h (a l u) (a r u) k
  | right (u) {l r k} : EqCost B h l r k → EqCost B h (a u l) (a u r) k

def noHyp : Hyp := fun _ _ => False
def rigid (l r : E) : Hyp := fun x y => x = l ∧ y = r

inductive Derive (B : Pool) : Fact → Nat → Prop where
  | direct {l r k} : EqCost B noHyp l r k → Derive B (l,r) k
  | inductionOn {l r k j} (i : Nat) :
      EqCost B noHyp (sub (setVar i z) l) (sub (setVar i z) r) k →
      EqCost B (rigid l r) (sub (setVar i (s (v i))) l)
        (sub (setVar i (s (v i))) r) j →
      Derive B (l,r) (k+j+1)

def includeFact (B : Pool) (p : Fact) : Pool := fun f => B f ∨ f = p

/-- Libraries are reusable. Forgetting stored facts is free.
    Concatenation literally concatenates two certificates. -/
inductive Book : Pool → Pool → Nat → Prop where
  | restrict {B C : Pool} : (∀ f, C f → B f) → Book B C 0
  | add {B : Pool} {p k} : Derive B p k → Book B (includeFact B p) k
  | cat {B C D k j} : Book B C k → Book C D j → Book B D (k+j)

def Cheapest (B T : Pool) (k : Nat) :=
  Book B T k ∧ ∀ j, Book B T j → k ≤ j

theorem compare {B C T a b d}
    (bc : Book B C d) (ha : Cheapest B T a) (hb : Cheapest C T b) : a ≤ d+b :=
  ha.2 _ (.cat bc hb.1)

def R0 : Fact := (a (v 0) z,v 0)
def RS : Fact := (a (v 0) (s (v 1)),s (a (v 0) (v 1)))
def L0 : Fact := (a z (v 0),v 0)
def LS : Fact := (a (s (v 0)) (v 1),s (a (v 0) (v 1)))
def R : Pool := fun p => p = R0 ∨ p = RS
def L : Pool := fun p => p = L0 ∨ p = LS

def two (t u : E) (i : Nat) := if i = 0 then t else u

theorem rz {h} (t) : EqCost R h (a t z) t 1 :=
  EqCost.invoke (l:=R0.1) (r:=R0.2) (Or.inl rfl) (fun _ => t)

theorem rs {h} (t u) : EqCost R h (a t (s u)) (s (a t u)) 1 :=
  EqCost.invoke (l:=RS.1) (r:=RS.2) (Or.inr rfl) (two t u)

theorem lz {h} (t) : EqCost L h (a z t) t 1 :=
  EqCost.invoke (l:=L0.1) (r:=L0.2) (Or.inl rfl) (fun _ => t)

theorem ls {h} (t u) : EqCost L h (a (s t) u) (s (a t u)) 1 :=
  EqCost.invoke (l:=LS.1) (r:=LS.2) (Or.inr rfl) (two t u)

theorem deriveL0 : Derive R L0 4 := by
  apply Derive.inductionOn (l:=L0.1) (r:=L0.2) (k:=1) (j:=2) 0
  · exact rz z
  · exact EqCost.cat (rs z (v 0)) (.suc (.fixed ⟨rfl,rfl⟩))

theorem deriveLS : Derive R LS 6 := by
  apply Derive.inductionOn (l:=LS.1) (r:=LS.2) (k:=2) (j:=3) 1
  · exact EqCost.cat (rz (s (v 0))) (.rev (.suc (rz (v 0))))
  · have hypothesis : EqCost R (rigid LS.1 LS.2) LS.1 LS.2 1 := .fixed ⟨rfl,rfl⟩
    exact EqCost.cat (rs (s (v 0)) (v 1))
      (.cat (.suc hypothesis) (.rev (.suc (rs (v 0) (v 1)))))

theorem deriveR0 : Derive L R0 4 := by
  apply Derive.inductionOn (l:=R0.1) (r:=R0.2) (k:=1) (j:=2) 0
  · exact lz z
  · exact EqCost.cat (ls (v 0) z) (.suc (.fixed ⟨rfl,rfl⟩))

theorem deriveRS : Derive L RS 6 := by
  apply Derive.inductionOn (l:=RS.1) (r:=RS.2) (k:=2) (j:=3) 0
  · exact EqCost.cat (lz (s (v 1))) (.rev (.suc (lz (v 1))))
  · have hypothesis : EqCost L (rigid RS.1 RS.2) RS.1 RS.2 1 := .fixed ⟨rfl,rfl⟩
    exact EqCost.cat (ls (v 0) (s (v 1)))
      (.cat (.suc hypothesis) (.rev (.suc (ls (v 0) (v 1)))))

theorem weakenEq {B C : Pool} {h l r k} (le : ∀ f, B f → C f)
    (c : EqCost B h l r k) : EqCost C h l r k := by
  induction c with
  | same t => exact .same _
  | invoke e f => exact .invoke (le _ e) f
  | fixed e => exact .fixed e
  | rev _ ih => exact .rev ih
  | cat _ _ ih ig => exact .cat ih ig
  | suc _ ih => exact .suc ih
  | left t _ ih => exact .left t ih
  | right t _ ih => exact .right t ih

theorem weaken {B C : Pool} {p k} (le : ∀ f, B f → C f)
    (c : Derive B p k) : Derive C p k := by
  cases c with
  | direct e => exact .direct (weakenEq le e)
  | inductionOn i b st => exact .inductionOn i (weakenEq le b) (weakenEq le st)

theorem combine {B : Pool} {p q k j} (d : Derive B p k) (e : Derive B q j) :
    Book B (fun f => f = p ∨ f = q) (k+j) := by
  have e' : Derive (includeFact B p) q j := weaken (fun _ a => Or.inl a) e
  have s := Book.cat (.add d) (.add e')
  apply Book.cat s (j:=0)
  apply Book.restrict
  intro f hf
  rcases hf with rfl|rfl
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

theorem rToL : Book R L 10 := combine deriveL0 deriveLS
theorem lToR : Book L R 10 := combine deriveR0 deriveRS

theorem gap_ten {T : Pool} {a b : Nat}
    (ha : Cheapest R T a) (hb : Cheapest L T b) :
    a ≤ b + 10 ∧ b ≤ a + 10 := by
  have h := compare rToL ha hb
  have g := compare lToR hb ha
  omega

end PAReuse

#print axioms PAMetric.exact_normalization
#print axioms PAMetric.nested_values
#print axioms PAReuse.rToL
#print axioms PAReuse.lToR
#print axioms PAReuse.gap_ten
