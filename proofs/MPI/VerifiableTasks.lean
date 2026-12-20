import MPI.ProofDag

/-!
# General verifiable tasks and the cost of selecting a certificate

All expected-cost results in this file use integer total mass, i.e.
finite rational priors after multiplication by the common denominator.
A "program" below always acts on the entire family before averaging.
-/

/-!
## P1. Moving from persistent judgments to effectful execution.

A state contains the entire versioned store, private program and control
state. One transition is one charged event. Inputs are external sources.
An event's integer stamp records the number of transitions completed.
A control edge to the preceding event serializes effects. Even when
the underlying data subgraph is shared, this costs no extra vertex.
-/
namespace ChargedRun
open ProofDag
variable {S : Type} (step : S → S → Prop) (start : S)

inductive Run : S → Nat → S → Prop where
  | nil (s) : Run s 0 s
  | cons {s u t n} : step s u → Run u n t → Run s (n+1) t

inductive Rule : List (Nat × S) → (Nat × S) → Prop where
  | first {u} : step start u → Rule [] (1,u)
  | next {i s u} : step s u → Rule [(i,s)] (i+1,u)

def Network (n : Nat) (t : S) : Prop :=
  (n = 0 ∧ t = start) ∨ (0 < n ∧ DagCost (Rule step start) [(n,t)] n)

variable {step start} {s u t : S} {n : Nat}

theorem append (p : Run step s n t) (e : step t u) : Run step s (n+1) u := by
  induction p with
  | nil => exact .cons e (.nil _)
  | cons a _ ih => exact .cons a (ih e)

private theorem checkSeq {Γ goals : List (Nat × S)}
    (d : ProofDag.Seq (Rule step start) Γ goals n)
    (base : ∀ p ∈ Γ, Run step start p.1 p.2) :
    ∀ p ∈ goals, Run step start p.1 p.2 := by
  induction d with
  | done h => exact fun p u => base p (h u)
  | line mem ok _ ih =>
    apply ih
    intro p hp
    rcases List.mem_cons.mp hp with rfl|old
    · cases ok with
      | first a => exact .cons a (.nil _)
      | next a => exact append (base _ (mem List.mem_cons_self)) a
    · exact base _ old

private theorem generate {Γ : List (Nat × S)} (i : Nat)
    (h : Run step s n t) (base : (i = 0 ∧ s = start) ∨ (i,s) ∈ Γ)
    (pos : 0 < i+n) :
    ProofDag.Seq (Rule step start) Γ [(i+n,t)] n := by
  induction h generalizing i Γ with
  | nil =>
    apply ProofDag.Seq.done
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rcases base with ⟨z,_⟩|u
    · omega
    · exact u
  | @cons x y z m a _ ih =>
    rw [show i+(m+1)=i+1+m by omega]
    have tail := ih (Γ:=(i+1,y)::Γ) (i+1) (.inr List.mem_cons_self) (by omega)
    rcases base with ⟨rfl,rfl⟩|u
    · exact .line (by simp) (.first a) tail
    · exact .line (by simpa using u) (.next a) tail

theorem run_iff_dag : Run step start n t ↔ Network step start n t := by
  constructor
  · intro h
    by_cases z : n = 0
    · subst n
      cases h
      exact .inl ⟨rfl,rfl⟩
    · refine .inr ⟨by omega,(exact_spectrum _ _ _).mp ?_⟩
      simpa using generate (start:=start) (Γ:=[]) 0 h (.inl ⟨rfl,rfl⟩) (by omega)
  · rintro (⟨rfl,rfl⟩|⟨_,h⟩)
    · exact .nil _
    · exact checkSeq ((exact_spectrum _ _ _).mpr h) (by simp) _ List.mem_cons_self

theorem paste {m : Nat} (a : Run step s n u) (b : Run step u m t) :
    Run step s (n+m) t := by
  induction a with
  | nil => simpa using b
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih b)

theorem cut {i : Nat} (a : Run step s n t) (le : i ≤ n) :
    ∃ u, Run step s i u ∧ Run step u (n-i) t := by
  induction a generalizing i with
  | nil =>
    have : i = 0 := by omega
    subst i
    exact ⟨_,.nil _,.nil _⟩
  | @cons x y z m e h ih =>
    cases i with
    | zero => exact ⟨_,.nil _,.cons e h⟩
    | succ i =>
      obtain ⟨u,b,c⟩ := ih (i:=i) (by omega)
      exact ⟨u,.cons e b,by simpa using c⟩

#print axioms run_iff_dag
#print axioms cut
#print axioms paste
end ChargedRun

/-! ## P2. One program per task family, additive initial knowledge. -/
namespace Family
variable {X A B K : Type}

/-- A list repeats an input according to its integer weight. Correctness
is universal over X; the list is used only for averaging. -/
def mass (xs : List X) (f : X → Nat) := (xs.map f).sum

theorem mass_add (xs : List X) (f g : X → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,List.map_cons,List.sum_cons] at *; omega

theorem mass_const (xs : List X) (c : Nat) :
    mass xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *; omega

theorem mass_le (xs : List X) {f g : X → Nat} (h : ∀ x, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

structure Model (X A K : Type) where
  correct : K → A → X → Prop
  setup : K → A → Nat
  online : K → A → X → Nat

variable (m : Model X A K) (xs : List X)
def legal (k : K) (a : A) := ∀ x, m.correct k a x
def total (k : K) (a : A) := xs.length * m.setup k a + mass xs (m.online k a)
def fits (k : K) (n : Nat) := ∃ a, legal m k a ∧ total m xs k a ≤ n
def least (k : K) (n : Nat) :=
  fits m xs k n ∧ ∀ v, fits m xs k v → n ≤ v

theorem nonnegative (k : K) (a : A) : 0 ≤ total m xs k a := Nat.zero_le _

/-- General transfer of a uniform program, with the same input weights. -/
def Sim (k : K) (m' : Model X B K) (j : K) :=
  ∀ a, legal m k a → ∃ b, legal m' j b ∧ m'.setup j b ≤ m.setup k a ∧
    ∀ x, m'.online j b x ≤ m.online k a x

theorem transport {k j : K} {m' : Model X B K} {n : Nat}
    (s : Sim m k m' j) (f : fits m xs k n) : fits m' xs j n := by
  obtain ⟨a,u,h⟩ := f
  obtain ⟨b,v,d,e⟩ := s a u
  exact ⟨b,v,Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ d) (mass_le xs e)) h⟩

theorem free_knowledge {k j : K} {v n : Nat} (extend : Sim m k m j)
    (lhs : least m xs k v) (rhs : least m xs j n) : n ≤ v :=
  rhs.2 v (transport m xs extend lhs.1)

theorem invariant {k j : K} {v n : Nat} {m' : Model X B K}
    (f : Sim m k m' j) (g : Sim m' j m k)
    (lhs : least m xs k v) (rhs : least m' xs j n) : v = n :=
  Nat.le_antisymm (lhs.2 _ (transport m' xs g rhs.1))
    (rhs.2 _ (transport m xs f lhs.1))

/-- Pasting a frozen library onto a uniform program has to be executable.
Any linking and interface overhead must already be included. -/
structure Library (m : Model X A K) where
  empty : K
  cost : K → Nat
  zero : cost empty = 0
  link : ∀ k a, legal m k a → ∃ b, legal m empty b ∧
    m.setup empty b ≤ cost k + m.setup k a ∧
    ∀ x, m.online empty b x ≤ m.online k a x

variable (lib : Library m)
theorem paid_paste (k : K) {n : Nat} (f : fits m xs k n) :
    fits m xs lib.empty (xs.length * lib.cost k + n) := by
  obtain ⟨a,u,h⟩ := f
  obtain ⟨b,v,d,e⟩ := lib.link k a u
  have bound := Nat.mul_le_mul_left xs.length d
  rw [Nat.mul_add] at bound
  have other := mass_le xs e
  refine ⟨b,v,?_⟩
  unfold total at *
  omega

theorem eliminate (n : Nat) :
    fits m xs lib.empty n ↔
    ∃ k v, fits m xs k v ∧ xs.length * lib.cost k + v ≤ n := by
  constructor
  · intro h
    exact ⟨lib.empty,n,h,by simp [lib.zero]⟩
  · rintro ⟨k,v,h,u⟩
    obtain ⟨a,b,c⟩ := paid_paste m xs lib k h
    exact ⟨a,b,Nat.le_trans c u⟩

theorem value_bound {k : K} {v n : Nat} (extend : Sim m lib.empty m k)
    (lhs : least m xs lib.empty v) (rhs : least m xs k n) :
    n ≤ v ∧ v ≤ xs.length * lib.cost k + n :=
  ⟨free_knowledge m xs extend lhs rhs,lhs.2 _ (paid_paste m xs lib k rhs.1)⟩

#print axioms mass_add
#print axioms free_knowledge
#print axioms invariant
#print axioms eliminate
#print axioms value_bound
end Family

/-! A binary tree specialization. ExactEquality of weighted expected
costs requires the whole private setup as well as internal control to be
free. A positive common setup instead produces an additive constant. -/
namespace Binary
variable {X Q Y : Type}
inductive Plan (Q Y : Type) where
  | done (y : Y)
  | ask (q : Q) (l r : Plan Q Y)
structure Spec (X Q Y : Type) where
  read : Q → X → Bool
  ok : X → Y → Prop
  fee : Y → Nat
variable (g : Spec X Q Y)
def answer (x : X) : Plan Q Y → Y
  | .done y => y
  | .ask q l r => if g.read q x then answer x r else answer x l
def cnt (x : X) : Plan Q Y → Nat
  | .done _ => 0
  | .ask q l r => 1 + (if g.read q x then cnt x r else cnt x l)
def model : Family.Model X (Plan Q Y) Unit where
  correct _ a x := g.ok x (answer g x a)
  setup _ _ := 0
  online _ a x := cnt g x a + g.fee (answer g x a)

theorem reduction (xs : List X) (n : Nat) :
    Family.fits (model g) xs () n ↔
      ∃ a, (∀ x, g.ok x (answer g x a)) ∧
        Family.mass xs (fun x => cnt g x a + g.fee (answer g x a)) ≤ n := by
  simp [Family.fits, Family.total, Family.legal, model]
#print axioms reduction
end Binary

/-! ## P3. Exact selection gap and the corrected decomposition.
A ranges over correct shared programs. d, p, ell are costs already
aggregated with one fixed prior. All Nat subtractions have order proofs.
-/
namespace Selection
variable {A : Type}
def Best (f : A → Nat) (n : Nat) := (∃ a, f a = n) ∧ ∀ a, n ≤ f a

private theorem chooseLowest (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,u⟩ := e
      exact ih m lt u
    · exact ⟨n,hn,fun m p => Nat.le_of_not_gt (fun lt => e ⟨m,lt,p⟩)⟩

theorem attainable (f : A → Nat) (a : A) : ∃ n, Best f n := by
  obtain ⟨n,r,h⟩ := chooseLowest (fun n => ∃ x, f x = n) ⟨_,a,rfl⟩
  exact ⟨n,r,fun b => h _ ⟨b,rfl⟩⟩

variable (d p ell : A → Nat) {j f : Nat}
def joint (a : A) := d a + p a
def relaxed (a : A) := d a + ell a
def oracleProof (a : A) := p a - ell a
def oracleDiscovery (f : Nat) (a : A) := relaxed d ell a - f

theorem relaxed_le (price : ∀ a, ell a ≤ p a)
    (opt : Best (joint d p) j) (low : Best (relaxed d ell) f) : f ≤ j := by
  obtain ⟨a,h⟩ := opt.1
  rw [← h]
  exact Nat.le_trans (low.2 a) (Nat.add_le_add_left (price a) _)

theorem identity (price : ∀ a, ell a ≤ p a)
    (opt : Best (joint d p) j) (low : Best (relaxed d ell) f) (a : A) :
    oracleDiscovery d ell f a + oracleProof p ell a =
      (joint d p a - j) + (j - f) := by
  have u := relaxed_le d p ell price opt low
  have v := opt.2 a
  have w := low.2 a
  have r := price a
  unfold oracleDiscovery oracleProof joint relaxed at * <;> omega

theorem iff_equal (price : ∀ a, ell a ≤ p a)
    (opt : Best (joint d p) j) (low : Best (relaxed d ell) f) :
    (∀ a, oracleDiscovery d ell f a + oracleProof p ell a = joint d p a - j) ↔ j=f := by
  constructor
  · intro h
    obtain ⟨a,_⟩ := opt.1
    have i := identity d p ell price opt low a
    have h' := h a
    have l := relaxed_le d p ell price opt low
    omega
  · intro e a
    rw [identity d p ell price opt low,e,Nat.sub_self,Nat.add_zero]

theorem gap_is_minimum (price : ∀ a, ell a ≤ p a)
    (opt : Best (joint d p) j) (low : Best (relaxed d ell) f) :
    Best (fun a => oracleDiscovery d ell f a + oracleProof p ell a) (j-f) := by
  constructor
  · obtain ⟨a,h⟩ := opt.1
    exact ⟨a,by simp [identity d p ell price opt low,h]⟩
  · intro a
    simp only [identity d p ell price opt low]
    omega

theorem compatibility (price : ∀ a, ell a ≤ p a)
    (opt : Best (joint d p) j) (low : Best (relaxed d ell) f) :
    j=f ↔ ∃ a, relaxed d ell a = f ∧ p a = ell a := by
  constructor
  · intro h
    obtain ⟨a,g⟩ := opt.1
    have r := price a
    have w := low.2 a
    refine ⟨a,?_⟩
    unfold relaxed joint at * <;> omega
  · rintro ⟨a,v,w⟩
    have r := opt.2 a
    have l := relaxed_le d p ell price opt low
    unfold relaxed joint at * <;> omega

/- A cut partitions programs by the paid discovery interface it retains.
All charges that can vary within a class go to the completion, including
its private code. The optimizer must use ONE legal completion across inputs. -/
variable {H : Type} (cut : A → H)
def Within (v : H → Nat) := ∀ a,
    (∃ b, cut b = cut a ∧ p b = v (cut a)) ∧ v (cut a) ≤ p a

theorem local_minima : ∃ v, Within p cut v := by
  have aux : ∀ h, ∃ n, ∀ a, cut a = h →
      (∃ b, cut b = cut a ∧ p b = n) ∧ n ≤ p a := by
    intro h
    by_cases e : ∃ a, cut a = h
    · obtain ⟨a,ha⟩ := e
      obtain ⟨n,⟨b,hb,pb⟩,lb⟩ :=
        chooseLowest (fun n => ∃ b, cut b=h ∧ p b=n) ⟨_,a,ha,rfl⟩
      exact ⟨n,fun c hc => ⟨⟨b,hb.trans hc.symm,pb⟩,lb _ ⟨c,hc,rfl⟩⟩⟩
    · exact ⟨0,fun a ha => False.elim (e ⟨a,ha⟩)⟩
  obtain ⟨v,h⟩ := Classical.axiomOfChoice aux
  exact ⟨v,fun a => h (cut a) a rfl⟩

variable (v : H → Nat)
def profiled (a : A) := d a + v (cut a)
def finishLoss (a : A) := p a - v (cut a)
def planLoss (n : Nat) (a : A) := profiled d cut v a - n

theorem profile_minimum (fixed : ∀ a b, cut b = cut a → d b = d a)
    (inside : Within p cut v) (opt : Best (joint d p) j) :
    Best (profiled d cut v) j := by
  have lower : ∀ a, j ≤ profiled d cut v a := by
    intro a
    obtain ⟨b,c,r⟩ := (inside a).1
    have h := opt.2 b
    unfold joint at h
    rwa [fixed a b c,r] at h
  obtain ⟨a,e⟩ := opt.1
  have u := lower a
  have w := (inside a).2
  refine ⟨⟨a,?_⟩,lower⟩
  unfold profiled joint at * <;> omega

theorem corrected (inside : Within p cut v) (bestCut : Best (profiled d cut v) f)
    (a : A) :
    f + planLoss d cut v f a + finishLoss p cut v a = joint d p a := by
  have w := (inside a).2
  have z := bestCut.2 a
  unfold planLoss finishLoss profiled joint at * <;> omega

theorem two_losses (fixed : ∀ a b, cut b = cut a → d b = d a)
    (inside : Within p cut v) (opt : Best (joint d p) j) (a : A) :
    j + planLoss d cut v j a + finishLoss p cut v a = joint d p a :=
  corrected d p cut v inside (profile_minimum d p cut v fixed inside opt) a

/-- If a nonnegative decomposition retains the original proof excess,
it must vanish on every optimum. -/
theorem obstruction (a : A) (optimal : joint d p a = j) (strict : ell a < p a) :
    ¬ ∃ r : A → Nat, ∀ b, j + r b + oracleProof p ell b = joint d p b := by
  rintro ⟨r,h⟩
  have ha := h a
  unfold oracleProof at ha
  omega

#print axioms attainable
#print axioms identity
#print axioms iff_equal
#print axioms gap_is_minimum
#print axioms compatibility
#print axioms local_minima
#print axioms profile_minimum
#print axioms two_losses
#print axioms obstruction
end Selection

/-! A finer, preregistered cut can only move regret from completion to
discovery when the cost allocation d,p is kept fixed. -/
namespace Selection
theorem refine_cut {A H K : Type} (d p : A → Nat) (c : A → H) (r : A → K)
    (u : H → Nat) (v : K → Nat)
    (fine : ∀ a b, r b = r a → c b = c a)
    (coarseOpt : Within p c u) (fineOpt : Within p r v) (j : Nat) (a : A) :
    u (c a) ≤ v (r a) ∧ finishLoss p r v a ≤ finishLoss p c u a ∧
      planLoss d c u j a ≤ planLoss d r v j a := by
  obtain ⟨b,hb,pb⟩ := (fineOpt a).1
  have h := (coarseOpt b).2
  rw [fine a b hb,pb] at h
  unfold finishLoss planLoss profiled
  omega
#print axioms refine_cut
end Selection

/-! ## A paid, uniform counterexample for every n.
One read site per index. It costs one to install and one to execute.
Each distinct literal emission instruction at the site costs one to
install, even if only one is executed. The complete input log is mandatory.
Generating a specific certificate and checking it costs two; a generic
certificate requires one more execution node. Choosing a branch on a
read result is free. Each paid site and its literal slots may be shared
by all incoming histories. Site labels include the coordinate index.

An implementation is represented by its literal banks and output function.
For the lower bound we even allow arbitrary routing at no extra cost.
Both upper bounds route only on the bit just read and need no extra work.
-/
namespace PaidSelector
open Family Selection
abbrev Input := Nat → Bool
inductive Token where
  | any
  | bit (b : Bool)
  deriving DecidableEq

def accepts (b : Bool) : Token → Prop
  | .any => True
  | .bit c => b = c

def fee : Token → Nat
  | .any => 3
  | .bit _ => 2

theorem shortest (b : Bool) :
    (∃ a, accepts b a ∧ fee a = 2) ∧ ∀ a, accepts b a → 2 ≤ fee a := by
  refine ⟨⟨.bit b,rfl,rfl⟩,?_⟩
  intro a _
  cases a <;> simp [fee]

structure Site (i : Nat) where
  bank : List Token
  emit : Input → Token
  installed : ∀ x, emit x ∈ bank
  sound : ∀ x, accepts (x i) (emit x)
  extra : Input → Nat

def fixed (i : Nat) : Site i where
  bank := [.any]
  emit _ := .any
  installed _ := by simp
  sound _ := True.intro
  extra _ := 0

def select (i : Nat) : Site i where
  bank := [.bit false,.bit true]
  emit x := .bit (x i)
  installed x := by cases h : x i <;> simp
  sound _ := rfl
  extra _ := 0

def D {i} (s : Site i) (x : Input) := 2 + s.bank.length + s.extra x
def P {i} (s : Site i) (x : Input) := fee (s.emit x)

theorem per_site {i} (s : Site i) (x : Input) :
    3 ≤ D s x ∧ 2 ≤ P s x ∧ 6 ≤ D s x + P s x := by
  have h : 0 < s.bank.length := List.length_pos_of_mem (s.installed x)
  have u : 2 ≤ P s x := (shortest _).2 _ (s.sound x)
  unfold D
  refine ⟨by omega,u,?_⟩
  by_cases k : 2 ≤ s.bank.length
  · omega
  have same : ∀ z, s.emit z = s.emit x := by
    intro z
    have v := s.installed z
    have w := s.installed x
    cases eq : s.bank with
    | nil => simp [eq] at v
    | cons a l =>
      have e : l.length = 0 := by rw [eq,List.length_cons] at k; omega
      have emp := List.length_eq_zero_iff.mp e
      simp [eq,emp] at v w
      exact v.trans w.symm
  have any : s.emit x = .any := by
    cases c : s.emit x with
    | any => rfl
    | bit b =>
      have v := s.sound (fun _ => !b)
      rw [same _,c] at v
      cases b <;> simp [accepts] at v
  have e : P s x = 3 := by simp [P,any,fee]
  omega

/-- Each site is shared across the task family. Only the first n sites
are used. The infinite suffix is inert. -/
abbrev Program := (i : Nat) → Site i

def d (a : Program) (x : Input) : Nat → Nat
  | 0 => 0
  | n+1 => d a x n + D (a n) x
def p (a : Program) (x : Input) : Nat → Nat
  | 0 => 0
  | n+1 => p a x n + P (a n) x

theorem bounds (a : Program) (x : Input) (n : Nat) :
    3*n ≤ d a x n ∧ 2*n ≤ p a x n ∧ 6*n ≤ d a x n + p a x n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    have z := per_site (a n) x
    rw [d,p]
    omega

theorem two_programs (x : Input) (n : Nat) :
    d fixed x n = 3*n ∧ p fixed x n = 3*n ∧
    d select x n = 4*n ∧ p select x n = 2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [d,p,D,P,fixed,select,List.length_cons,List.length_nil,fee] at *
    omega

variable (xs : List Input) (n : Nat)
def actual (a : Program) := mass xs (fun x => d a x n + p a x n)
def ideal (a : Program) := mass xs (fun x => d a x n + 2*n)

theorem gap :
    Best (actual xs n) (xs.length * (6*n)) ∧
    Best (ideal xs n) (xs.length * (5*n)) := by
  have hj : actual xs n fixed = xs.length * (6*n) := by
    unfold actual
    rw [← mass_const]
    apply congrArg (mass xs)
    funext x
    have h := two_programs x n
    omega
  have hf : ideal xs n fixed = xs.length * (5*n) := by
    unfold ideal
    rw [← mass_const]
    apply congrArg (mass xs)
    funext x
    have h := two_programs x n
    omega
  refine ⟨⟨⟨fixed,hj⟩,?_⟩,⟨⟨fixed,hf⟩,?_⟩⟩
  · intro a
    rw [← mass_const]
    exact mass_le xs (fun x => (bounds a x n).2.2)
  · intro a
    rw [← mass_const]
    apply mass_le
    intro x
    have h := bounds a x n
    omega

theorem same_optimal_cost (x : Input) :
    d fixed x n + p fixed x n = 6*n ∧ d select x n + p select x n = 6*n ∧
    p fixed x n - 2*n = n ∧ d select x n + 2*n - 5*n = n := by
  have h := two_programs x n
  omega

theorem unbounded (r : Nat) (x : Input) :
    ∃ k a b, Best (actual [x] k) a ∧ Best (ideal [x] k) b ∧ b+r < a := by
  obtain ⟨u,v⟩ := gap [x] (r+1)
  refine ⟨r+1,_,_,u,v,?_⟩
  simp only [List.length_cons,List.length_nil,Nat.one_mul]
  omega

#print axioms shortest
#print axioms per_site
#print axioms bounds
#print axioms two_programs
#print axioms gap
#print axioms same_optimal_cost
#print axioms unbounded
end PaidSelector

/- The bank is paid only on the first run. On later runs each site
requires one read, any extra internal work, and its delivery fee. -/
namespace PaidSelector
open Family Selection
def repeatWork (a : Program) (x : Input) : Nat → Nat
  | 0 => 0
  | n+1 => repeatWork a x n + 1 + (a n).extra x

theorem later (a : Program) (x : Input) (n : Nat) :
    n ≤ repeatWork a x n ∧ repeatWork fixed x n = n ∧ repeatWork select x n = n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,rfl,rfl⟩
  | succ n ih =>
    simp only [repeatWork,fixed,select] at * <;> omega

def batch (x : Input) (ys : List Input) (n : Nat) (a : Program) :=
  d a x n + p a x n + mass ys (fun y => repeatWork a y n + p a y n)
def relaxedBatch (x : Input) (ys : List Input) (n : Nat) (a : Program) :=
  d a x n + 2*n + mass ys (fun y => repeatWork a y n + 2*n)

theorem amortized (x : Input) (ys : List Input) (n : Nat) :
    Best (batch x ys n) (6*n + ys.length * (3*n)) ∧
    Best (relaxedBatch x ys n) (5*n + ys.length * (3*n)) := by
  have full : batch x ys n select = 6*n + ys.length * (3*n) := by
    have eq : (fun y => repeatWork select y n + p select y n) = fun _ => 3*n := by
      funext y
      have := later select y n
      have h := two_programs y n
      omega
    unfold batch
    rw [eq,mass_const]
    have := two_programs x n
    omega
  have low : relaxedBatch x ys n fixed = 5*n + ys.length * (3*n) := by
    have eq : (fun y => repeatWork fixed y n + 2*n) = fun _ => 3*n := by
      funext y
      have := later fixed y n
      omega
    unfold relaxedBatch
    rw [eq,mass_const]
    have := two_programs x n
    omega
  refine ⟨⟨⟨_,full⟩,?_⟩,⟨⟨_,low⟩,?_⟩⟩
  · intro a
    rw [← mass_const]
    apply Nat.add_le_add (bounds a x n).2.2
    apply mass_le
    intro y
    have h := later a y n
    have u := bounds a y n
    omega
  · intro a
    rw [← mass_const]
    apply Nat.add_le_add
    · have h := bounds a x n; omega
    · apply mass_le
      intro y
      have := later a y n
      omega

#print axioms amortized
end PaidSelector

/-! ## P4. Same evidence, same delivered tokens, different compute cost.
Gate instructions take two pointers into the live register bank. A gate
costs one to install and one to execute. Final emission and verification
are identical in both circuits and occur after this discovery stage. -/
namespace Reuse
abbrev Input := Bool × Bool × Bool
abbrev Answer := Bool × Bool
def target (x : Input) : Answer := (x.1 ^^ x.2.1, x.1 ^^ x.2.1 ^^ x.2.2)
def initial (x : Input) := [x.1, x.2.1, x.2.2]
abbrev Gate := Nat × Nat
def atReg (l : List Bool) (i : Nat) := l[i]?.getD false
def evaluate (l : List Bool) : List Gate → List Bool
  | [] => l
  | (i,j)::gs => evaluate (l ++ [atReg l i ^^ atReg l j]) gs
structure Circuit where
  gates : List Gate
  first : Nat
  second : Nat

def out (c : Circuit) (x : Input) : Answer :=
  let regs := evaluate (initial x) c.gates
  (atReg regs c.first,atReg regs c.second)

def correct (c : Circuit) := ∀ x, out c x = target x
def separate : Circuit := ⟨[(0,1),(1,2),(0,4)],3,5⟩
def reuse : Circuit := ⟨[(0,1),(3,2)],3,4⟩
def work (c : Circuit) := 2*c.gates.length

theorem direct : correct separate := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl
theorem shared : correct reuse := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

private theorem out_is_initial {l : List Bool} {i : Nat} (h : l.length ≤ i) :
    atReg l i = false := by simp [atReg,List.getElem?_eq_none h]

/-- Neither target is a raw input bit or a constant. A single new
register cannot carry the two different functions. -/
private theorem pointer (c : Circuit) (few : c.gates.length ≤ 1)
    (i : Nat) (f : Input → Bool) (eq : ∀ x, atReg (evaluate (initial x) c.gates) i = f x)
    (ha : f (true,false,false) = true) (hb : f (false,true,false) = true) : i = 3 := by
  have a := eq (true,false,false)
  have b := eq (false,true,false)
  rw [ha] at a
  rw [hb] at b
  cases g : c.gates with
  | nil =>
    rw [g] at a b
    cases i with
    | zero => contradiction
    | succ i =>
      cases i with
      | zero => contradiction
      | succ i =>
        cases i with
        | zero => contradiction
        | succ i =>
          rw [out_is_initial (by simp [evaluate,initial])] at a
          contradiction
  | cons v tail =>
    have z : tail.length = 0 := by rw [g,List.length_cons] at few; omega
    have empty := List.length_eq_zero_iff.mp z
    obtain ⟨j,k⟩ := v
    rw [g,empty] at a b
    cases i with
    | zero => contradiction
    | succ i =>
      cases i with
      | zero => contradiction
      | succ i =>
        cases i with
        | zero => contradiction
        | succ i =>
          cases i with
          | zero => rfl
          | succ i =>
            rw [out_is_initial (by simp [evaluate,initial])] at a
            contradiction

theorem optimal (c : Circuit) (h : correct c) : work reuse ≤ work c := by
  change 4 ≤ 2*c.gates.length
  apply Nat.le_of_not_gt
  intro lt
  have few : c.gates.length ≤ 1 := by omega
  have u := pointer c few c.first (fun x => (target x).1)
    (fun x => congrArg Prod.fst (h x)) rfl rfl
  have v := pointer c few c.second (fun x => (target x).2)
    (fun x => congrArg Prod.snd (h x)) rfl rfl
  have bad := h (false,false,true)
  simp only [out,u,v,target] at bad
  have e := (congrArg Prod.fst bad).symm.trans (congrArg Prod.snd bad)
  contradiction

def compatible (history : List Bool) (x : Input) :=
  history = (initial x).take history.length
def possible (c : Circuit) (history : List Bool) (y : Answer) :=
  ∃ x, compatible history x ∧ out c x = y

theorem same_candidates (history : List Bool) (y : Answer) :
    possible separate history y ↔ possible reuse history y := by
  simp only [possible,direct _,shared _]

theorem strict_saving :
    (∀ x, out separate x = out reuse x) ∧
    (∀ h y, possible separate h y ↔ possible reuse h y) ∧
    work separate = work reuse + 2 :=
  ⟨fun x => (direct x).trans (shared x).symm,same_candidates,rfl⟩
#print axioms optimal
#print axioms strict_saving
end Reuse
