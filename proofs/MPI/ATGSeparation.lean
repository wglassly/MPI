import Std

/-!
# Two-terminal tests and three-terminal separation
MPI v0.3, Sections 11–12 and Appendix A. Run from the repository root with Lean 4.19.0:
    lake env lean -DwarningAsError=true proofs/MPI/ATGSeparation.lean

One supply of n copies per run. Each new wire of width w multiplies the capacity
by w. Joint local linear maps are free. Their rows are the arguments of a form.
No free duplication of a supplied tensor. See the final theorem for the test.

The tensors come from Arithmetic tensor geometry, introduction after
Corollary 1.2 (Dec 11, 2026 edition). The exact proof eliminates slices
directly and needs no external spectral theorem.

Guide to the declarations
* common R d n supplies n copies of the three-site diagonal of size d.
  sparse R (d-1) n supplies n little Coppersmith–Winograd tensors, with
  slot 0 distinguished. Each workload receives one supply.
* Paid charges the product b of new widths on the unit triangle. The bit
  cost is log₂ b. ThreeAt and pair_minima use whole-bit budgets.
* all_pairs gives budget-by-budget equivalence. finite_tests supplies
  attained optima and equal savings for every finite matrix. The two outputs
  may be chosen by cyclic relabelling and transposing the requested matrix.
* price_bound is the exact integer inequality. half_bound implies
  d^n ≤ 216^n b² for target size (d/2)^n. unbounded chooses d=2^(8+2k)
  before n and yields a gap above kn bits for every positive n.
  concrete specializes the result to integers and the two-element field.
* transfer assumes a wire certificate for general errors. The exact case
  proves that certificate internally. The analytic result of ATG for two
  simultaneous errors is an external input to the extension in Appendix A.
* supply_control reduces the cost of this target to zero at 2n copies.
  Reusing the description of an operation does not supply a fresh tensor.

Source for the tensor pair:
https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026
Each fresh width-w wire joins two endpoints. Arbitrary joint local rows can
be chosen after all wire purchases. The inductive language also permits a
row selection before the next purchase. In a row, a new local wire label
simply indexes the corresponding row of the previous input. At intermediate
steps the dummy slot on an unused endpoint holds the only row used there.
Every sum inside a contraction is a finite algebraic sum. A sum of separate
plans is a distinct extension, treated only in the SumOf section.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ATGSeparation

class Scalars (R : Type) extends Add R, Mul R, Neg R, Zero R, OfNat R 1 where
  az (a : R) : a + 0 = a
  ac (a b : R) : a + b = b + a
  aa (a b c : R) : a + b + c = a + (b + c)
  an (a : R) : a + -a = 0
  mz (a : R) : a * 0 = 0
  mo (a : R) : a * 1 = a
  mc (a b : R) : a * b = b * a
  ma (a b c : R) : a * b * c = a * (b * c)
  md (a b c : R) : a * (b + c) = a * b + a * c
  nz : (1 : R) ≠ 0
  domain {a b : R} : a ≠ 0 → b ≠ 0 → a * b ≠ 0

open Scalars
variable {R A B C : Type} [Scalars R] {m n k d q : Nat}

theorem za (a : R) : 0 + a = a := by rw [ac, az]
theorem zm (a : R) : 0 * a = 0 := by rw [mc, mz]
theorem om (a : R) : 1 * a = a := by rw [mc, mo]
theorem dm (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mc, md, mc c a, mc c b]
theorem shuffle (a b c e : R) : (a+b)+(c+e) = (a+c)+(b+e) := by
  rw [aa, ← aa b, ac b c, aa c, aa]
theorem perm (a b c : R) : a*(b*c) = b*(a*c) := by rw [← ma, mc a, ma]
theorem negmul (a b : R) : (-a)*b = -(a*b) := by
  have h : a*b + (-a)*b = 0 := by rw [← dm, an, zm]
  calc
    _ = - (a*b) + (a*b + (-a)*b) := by rw [← aa, ac (-_), an, za]
    _ = _ := by rw [h, az]

def cons {α : Type} (x : α) (f : Fin n → α) : Fin (n+1) → α := Fin.cases x f
@[simp] theorem cons_z {α : Type} (x : α) (f : Fin n → α) : cons x f 0 = x := rfl
@[simp] theorem cons_s {α : Type} (x : α) (f : Fin n → α) (i : Fin n) :
    cons x f i.succ = f i := rfl

def total : (r : Nat) → (Fin r → R) → R
  | 0, _ => 0
  | r+1, f => f 0 + total r (fun i => f i.succ)

theorem sumEq {f g : Fin n → R} (h : ∀ i, f i = g i) :
    total n f = total n g := by rw [funext h]

theorem total_zero (n : Nat) : total n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, az]

theorem total_add (f g : Fin n → R) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp only [total, az]
  | succ n ih => simp only [total, ih, shuffle (f 0) (g 0)]

theorem total_scale (a : R) (f : Fin n → R) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => exact (mz a).symm
  | succ n ih => simp only [total, ih, md]

theorem total_swap (f : Fin n → Fin m → R) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => exact (total_zero m).symm
  | succ n ih =>
    simp only [total, total_add]
    rw [ih (fun i => f i.succ)]

theorem total_split' (n m r : Nat) (e : r = n+m) (f : Fin r → R) :
    total r f = total n (fun i => f ⟨i.val, by omega⟩) +
      total m (fun j => f ⟨n+j.val, by omega⟩) := by
  induction n generalizing r with
  | zero =>
    have he : r = m := by omega
    subst m
    simp only [total, za, Nat.zero_add]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [total]
      rw [ih r (by omega), aa]
      congr 2
      apply sumEq
      intro i
      congr 1
      apply Fin.ext
      simp [Nat.succ_add]

theorem total_split (n m : Nat) (f : Fin (n+m) → R) :
    total (n+m) f = total n (fun i => f (Fin.castAdd m i)) +
      total m (fun j => f (Fin.natAdd n j)) := total_split' n m _ rfl f

theorem blocks (n m : Nat) : ∃ I : Fin n → Fin m → Fin (n*m),
    ∀ f : Fin (n*m) → R, total (n*m) f = total n (fun i => total m (fun j => f (I i j))) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨Fin.elim0, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨I,h⟩ := ih
    rw [Nat.succ_mul, Nat.add_comm (n*m)]
    refine ⟨cons (Fin.castAdd (n*m)) (fun i j => Fin.natAdd m (I i j)), ?_⟩
    intro f
    rw [total_split, h]
    rfl

abbrev Form (A R : Type) := A → A → A → R
def plus (P Q : Form A R) : Form A R := fun x y z => P x y z + Q x y z
def rot (P : Form A R) : Form A R := fun x y z => P z x y
def pull (P : Form A R) (u v w : B → A) : Form B R :=
  fun x y z => P (u x) (v y) (w z)
def onX (f : A → R) (g : A → A → R) : Form A R := fun x y z => f x * g y z

def XRank (P : Form A R) (r : Nat) : Prop :=
  ∃ (f : Fin r → A → R) (g : Fin r → A → A → R),
    ∀ x y z, P x y z = total r (fun i => f i x * g i y z)

theorem XRank.reindex {P : Form A R} (h : XRank P n) (u v w : B → A) :
    XRank (pull P u v w) n := by
  obtain ⟨f,g,e⟩ := h
  exact ⟨fun i x => f i (u x), fun i y z => g i (v y) (w z),
    fun x y z => e (u x) (v y) (w z)⟩

theorem XRank.add {P Q : Form A R} (h : XRank P n) (j : XRank Q m) :
    XRank (plus P Q) (n+m) := by
  obtain ⟨f,g,e⟩ := h
  obtain ⟨u,v,a⟩ := j
  refine ⟨Fin.addCases f u, Fin.addCases g v, ?_⟩
  intro x y z
  rw [plus, e, a, total_split]
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem XRank.sum (F : Fin n → Form A R) (h : ∀ i, XRank (F i) m) :
    XRank (fun x y z => total n (fun i => F i x y z)) (n*m) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨Fin.elim0, Fin.elim0, fun _ _ _ => rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*m)]
    exact (h 0).add (ih (fun i => F i.succ) (fun i => h i.succ))

theorem XRank.shared {P : Form A R} (h : XRank P m)
    (u : B → A) (v w : Fin n → B → A) :
    XRank (fun x y z => total n (fun i => P (u x) (v i y) (w i z))) m := by
  obtain ⟨f,g,e⟩ := h
  refine ⟨fun j x => f j (u x), fun j y z => total n (fun i => g j (v i y) (w i z)), ?_⟩
  intro x y z
  simp only [e]
  rw [total_swap (fun i j => f j (u x) * g j (v i y) (w i z))]
  exact sumEq (fun _ => total_scale _ _)


/-! Slice rank. A cover can freely mix all three orientations. -/
inductive Cover : Form A R → Nat → Prop
  | nil : Cover (fun _ _ _ => 0) 0
  | x {P : Form A R} {r : Nat} (f : A → R) (g : A → A → R) :
      Cover P r → Cover (plus (onX f g) P) (r+1)
  | y {P : Form A R} {r : Nat} (f : A → R) (g : A → A → R) :
      Cover P r → Cover (plus (fun x y z => f y * g z x) P) (r+1)
  | z {P : Form A R} {r : Nat} (f : A → R) (g : A → A → R) :
      Cover P r → Cover (plus (fun x y z => f z * g x y) P) (r+1)

theorem Cover.cycle {P : Form A R} (h : Cover P n) : Cover (rot P) n := by
  induction h with
  | nil => exact .nil
  | x f g _ ih => exact .z f g ih
  | y f g _ ih => exact .x f g ih
  | z f g _ ih => exact .y f g ih

theorem plus_assoc (P Q S : Form A R) :
    plus (plus P Q) S = plus P (plus Q S) := by
  funext x y z
  exact aa _ _ _

theorem Cover.add {P Q : Form A R} (h : Cover P n) (j : Cover Q m) :
    Cover (plus P Q) (n+m) := by
  induction h with
  | nil =>
    have e : plus (fun _ _ _ => 0) Q = Q := by funext x y z; exact za _
    rw [e, Nat.zero_add]
    exact j
  | x f g _ ih => rw [plus_assoc, Nat.succ_add]; exact .x f g ih
  | y f g _ ih => rw [plus_assoc, Nat.succ_add]; exact .y f g ih
  | z f g _ ih => rw [plus_assoc, Nat.succ_add]; exact .z f g ih

theorem XRank.cover {P : Form A R} (h : XRank P n) : Cover P n := by
  obtain ⟨f,g,e⟩ := h
  rw [show P = _ from funext (fun x => funext (fun y => funext (e x y)))]
  clear e
  induction n with
  | zero => exact .nil
  | succ n ih => exact .x (f 0) (g 0) (ih (fun i => f i.succ) (fun i => g i.succ))

def exc (i : Fin (n+1)) (j : Fin n) : Fin (n+1) :=
  ⟨if j.val < i.val then j.val else j.val+1, by split <;> omega⟩

theorem exc_ne (i : Fin (n+1)) (j : Fin n) : i ≠ exc i j := by
  intro e
  have h := congrArg Fin.val e
  simp only [exc] at h
  split at h <;> omega

theorem exc_inj (i : Fin (n+1)) (j k : Fin n) : exc i j = exc i k → j = k := by
  intro e
  have h := congrArg Fin.val e
  simp only [exc] at h
  split at h <;> split at h <;> omega

/-- Pivot one leg, leave out the same label at the other two legs. -/
def pivot (i : Fin (n+1)) (c : R) (u : Fin n → R)
    (P : Form (Fin (n+1)) R) : Form (Fin n) R :=
  fun x y z => c * P (exc i x) (exc i y) (exc i z) + u x * P i (exc i y) (exc i z)

theorem pivot_plus (i : Fin (n+1)) (c : R) (u : Fin n → R)
    (P Q : Form (Fin (n+1)) R) :
    pivot i c u (plus P Q) = plus (pivot i c u P) (pivot i c u Q) := by
  funext x y z
  simp only [pivot, plus, md]
  exact shuffle _ _ _ _

theorem Cover.pivoted {P : Form (Fin (n+1)) R} (h : Cover P k) (i : Fin (n+1))
    (c : R) (u : Fin n → R) : Cover (pivot i c u P) k := by
  induction h with
  | nil =>
    have e : pivot i c u (fun _ _ _ => 0) = fun _ _ _ => 0 := by
      funext x y z; simp only [pivot, mz, az]
    rw [e]
    exact .nil
  | x f g _ ih =>
    rw [pivot_plus]
    have e : pivot i c u (onX f g) =
        onX (fun x => c*f (exc i x) + u x*f i) (fun y z => g (exc i y) (exc i z)) := by
      funext x y z; simp only [pivot, onX, dm, ma]
    rw [e]
    exact .x _ _ ih
  | y f g _ ih =>
    rw [pivot_plus]
    have e : pivot i c u (fun x y z => f y * g z x) =
        fun x y z => f (exc i y)*(c*g (exc i z) (exc i x) + u x*g (exc i z) i) := by
      funext x y z; simp only [pivot, md]
      rw [perm c, perm (u x)]
    rw [e]
    exact .y (fun y => f (exc i y)) (fun z x => c*g (exc i z) (exc i x) + u x*g (exc i z) i) ih
  | z f g _ ih =>
    rw [pivot_plus]
    have e : pivot i c u (fun x y z => f z * g x y) =
        fun x y z => f (exc i z)*(c*g (exc i x) (exc i y) + u x*g i (exc i y)) := by
      funext x y z; simp only [pivot, md]
      rw [perm c, perm (u x)]
    rw [e]
    exact .z (fun z => f (exc i z)) (fun x y => c*g (exc i x) (exc i y) + u x*g i (exc i y)) ih

def Diagonal (P : Form A R) : Prop := ∀ x y z, P x y z ≠ 0 ↔ x = y ∧ y = z

theorem Diagonal.cycle {P : Form A R} (h : Diagonal P) : Diagonal (rot P) := by
  intro x y z
  rw [rot, h]
  exact ⟨fun ⟨a,b⟩ => ⟨b,(a.trans b).symm⟩, fun ⟨a,b⟩ => ⟨(a.trans b).symm,a⟩⟩

theorem Diagonal.pivoted {P : Form (Fin (n+1)) R} (h : Diagonal P) (i : Fin (n+1))
    {c : R} (hc : c ≠ 0) (u : Fin n → R) : Diagonal (pivot i c u P) := by
  intro x y z
  have e : P i (exc i y) (exc i z) = 0 := by
    apply Classical.byContradiction
    intro h0
    exact exc_ne i y ((h ..).mp h0).1
  rw [pivot, e, mz, az]
  constructor
  · intro ne
    have h0 : P (exc i x) (exc i y) (exc i z) ≠ 0 := fun e0 => ne (by rw [e0,mz])
    obtain ⟨a,b⟩ := (h ..).mp h0
    exact ⟨exc_inj _ _ _ a, exc_inj _ _ _ b⟩
  · rintro ⟨rfl,rfl⟩
    exact domain hc ((h ..).mpr ⟨rfl,rfl⟩)

theorem eliminate {P : Form (Fin (n+1)) R} (h : Cover P k)
    {f : Fin (n+1) → R} {g : Fin (n+1) → Fin (n+1) → R}
    (hd : Diagonal (plus (onX f g) P)) :
    ∃ Q : Form (Fin n) R, Cover Q k ∧ Diagonal Q := by
  have aux : ∃ i : Fin (n+1), ∃ c : R, ∃ u : Fin n → R, c ≠ 0 ∧
      ∀ x, c*f (exc i x) + u x*f i = 0 := by
    by_cases hp : ∃ j, f j ≠ 0
    · obtain ⟨i,hi⟩ := hp
      refine ⟨i,f i,fun x => -f (exc i x),hi,?_⟩
      intro x
      rw [negmul, mc (f i), an]
    · refine ⟨0,1,fun _ => 0,nz,?_⟩
      intro x
      have he : f (exc 0 x) = 0 := Classical.byContradiction (fun ne => hp ⟨_,ne⟩)
      rw [he,mz,zm,az]
  obtain ⟨i,c,u,hc,hu⟩ := aux
  refine ⟨_,h.pivoted i c u,?_⟩
  have hp := hd.pivoted i hc u
  rw [pivot_plus] at hp
  have eq : plus (pivot i c u (onX f g)) (pivot i c u P) = pivot i c u P := by
    funext x y z
    unfold plus
    conv => lhs; lhs; unfold pivot onX
    rw [← ma, ← ma (u x), ← dm, hu, zm, za]
  exact eq ▸ hp

theorem diagonal_bound {P : Form (Fin n) R} (h : Cover P k) (hd : Diagonal P) : n ≤ k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases h with
    | nil => exact False.elim (((hd 0 0 0).mpr ⟨rfl,rfl⟩) rfl)
    | x f g h =>
      obtain ⟨_,h1,h2⟩ := eliminate h (f := f) (g := g) hd
      exact Nat.succ_le_succ (ih h1 h2)
    | y f g h =>
      obtain ⟨_,h1,h2⟩ := eliminate h.cycle (f := f) (g := g) hd.cycle
      exact Nat.succ_le_succ (ih h1 h2)
    | z f g h =>
      obtain ⟨_,h1,h2⟩ := eliminate h.cycle.cycle (f := f) (g := g) hd.cycle.cycle
      exact Nat.succ_le_succ (ih h1 h2)


/-! Tensor networks. Slot zero on the unused edge endpoint is a dummy.
The other slots on that endpoint are ignored. -/
def edge (r : Nat) (P : Form A R) : Form (Fin (r+1) → A) R :=
  fun x y z => total r (fun i => P (x 0) (y i.succ) (z i.succ))

def U (q : Nat) (P : Form A R) : Form (Fin (q+1) → A) R :=
  plus (edge q P) (plus (rot (edge q (rot (rot P)))) (rot (rot (edge q (rot P)))))

def D (d : Nat) (P : Form A R) : Form (Fin d → A) R :=
  fun x y z => total d (fun i => P (x i) (y i) (z i))

def unitForm (R : Type) [Scalars R] : Form R R := fun x y z => x * (y*z)

def Rows (R : Type) (d : Nat) : Nat → Type
  | 0 => R
  | n+1 => Fin d → Rows R d n

def common (R : Type) [Scalars R] (d : Nat) : (n : Nat) → Form (Rows R d n) R
  | 0 => unitForm R
  | n+1 => D d (common R d n)

def sparse (R : Type) [Scalars R] (q : Nat) : (n : Nat) → Form (Rows R (q+1) n) R
  | 0 => unitForm R
  | n+1 => U q (sparse R q n)

/-- Capacity is multiplicative. The constructors implement free cyclic relabelling,
free local row selection and the purchase of any positive-width edge. -/
inductive Paid (P : Form A R) : {B : Type} → Form B R → Nat → Prop
  | start : Paid P P 1
  | cycle {B : Type} {Q : Form B R} {b : Nat} : Paid P Q b → Paid P (rot Q) b
  | maps {B C : Type} {Q : Form B R} {b : Nat} (u v w : C → B) :
      Paid P Q b → Paid P (pull Q u v w) b
  | wire {B : Type} {Q : Form B R} {b r : Nat} (hr : 0 < r) :
      Paid P Q b → Paid P (edge r Q) (r*b)

structure Ranks (P : Form A R) (a b c : Nat) : Prop where
  x : XRank P a
  y : XRank (rot P) b
  z : XRank (rot (rot P)) c

variable {P Q : Form A R} {a b c r : Nat}

theorem Ranks.cycle (h : Ranks P a b c) : Ranks (rot P) b c a :=
  ⟨h.y,h.z,h.x⟩

theorem Ranks.maps (h : Ranks P a b c) (u v w : B → A) : Ranks (pull P u v w) a b c :=
  ⟨h.x.reindex u v w, h.y.reindex v w u, h.z.reindex w u v⟩

theorem Ranks.wire (h : Ranks P a b c) (r : Nat) :
    Ranks (edge r P) a (r*b) (r*c) := by
  refine ⟨h.x.shared (B:=Fin (r+1) → A) (n:=r) (fun x => x 0) (fun i y => y i.succ) (fun i z => z i.succ),?_,?_⟩
  · exact XRank.sum (fun i : Fin r => pull (rot P)
      (fun x : Fin (r+1) → A => x i.succ) (fun y => y i.succ) (fun z => z 0))
      (fun _ => h.y.reindex _ _ _)
  · exact XRank.sum (fun i : Fin r => pull (rot (rot P))
      (fun x : Fin (r+1) → A => x i.succ) (fun y => y 0) (fun z => z i.succ))
      (fun _ => h.z.reindex _ _ _)

theorem unit_rank : XRank (unitForm R) 1 := by
  exact ⟨fun _ x => x, fun _ y z => y*z, fun _ _ _ => (az _).symm⟩

theorem unit_sym : rot (unitForm R) = unitForm R := by
  funext x y z
  simp only [rot,unitForm]
  rw [mc z,ma]

theorem unit_ranks : Ranks (unitForm R) 1 1 1 :=
  ⟨unit_rank, by rw [unit_sym]; exact unit_rank, by rw [unit_sym,unit_sym]; exact unit_rank⟩

/-- Exactly t terms, each of which has a product of three flattening
bounds at most b². The wire update is derived below. -/
inductive Expansion : Form A R → Nat → Nat → Prop
  | atom {P : Form A R} {a b c s : Nat} : Ranks P a b c → a*b*c ≤ s^2 → Expansion P 1 s
  | add {P Q : Form A R} {t u s : Nat} :
      Expansion P t s → Expansion Q u s → Expansion (plus P Q) (t+u) s

theorem Expansion.cycle (h : Expansion P n b) : Expansion (rot P) n b := by
  induction h with
  | @atom P a b c s h e =>
    apply Expansion.atom h.cycle
    rwa [Nat.mul_comm (b*c), ← Nat.mul_assoc]
  | add _ _ h j => exact .add h j

theorem Expansion.maps (h : Expansion P n b) (u v w : B → A) :
    Expansion (pull P u v w) n b := by
  induction h with
  | atom h e => exact .atom (h.maps u v w) e
  | add _ _ h j => exact .add h j

theorem Expansion.wire (h : Expansion P n b) (r : Nat) :
    Expansion (edge r P) n (r*b) := by
  induction h with
  | @atom P a b c s h e =>
    apply Expansion.atom (h.wire r)
    rw [Nat.mul_pow]
    have id : a*(r*b)*(r*c) = r^2*(a*b*c) := by
      rw [Nat.pow_two]
      ac_rfl
    rw [id]
    exact Nat.mul_le_mul_left _ e
  | @add F G _ _ _ _ _ h j =>
    have eq : edge r (plus F G) = plus (edge r F) (edge r G) := by
      funext x y z
      simp only [edge,plus,total_add]
    rw [eq]
    exact .add h j

theorem Expansion.pay {T : Form B R} (h : Expansion P n b) (p : Paid P T c) :
    Expansion T n (c*b) := by
  induction p with
  | start => rw [Nat.one_mul]; exact h
  | cycle _ ih => exact ih.cycle
  | maps u v w _ ih => exact ih.maps u v w
  | @wire _ _ _ r _ _ ih => rw [Nat.mul_assoc]; exact ih.wire r

theorem sparse_expansion (q n : Nat) :
    Expansion (sparse R q n) (3^n) (q^n) := by
  induction n with
  | zero => exact .atom unit_ranks (by simp)
  | succ n ih =>
    rw [sparse, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ q,
        show 3^n*3 = 3^n+(3^n+3^n) by omega]
    exact .add (ih.wire q) (.add (ih.cycle.cycle.wire q).cycle (ih.cycle.wire q).cycle.cycle)

/-- Select the cheapest axis separately in each summand. -/
theorem cheap_axis (h : Ranks P a b c) (e : a*b*c ≤ r^2) :
    ∃ k, Cover P k ∧ k^3 ≤ r^2 := by
  have bound (i j l : Nat) (h1 : i ≤ j) (h2 : i ≤ l) (he : i*j*l ≤ r^2) :
      i^3 ≤ r^2 := by
    rw [show i^3 = i*i*i by rw [Nat.pow_succ,Nat.pow_two]]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) he
  by_cases ha : a ≤ b ∧ a ≤ c
  · exact ⟨a,h.x.cover,bound a b c ha.1 ha.2 e⟩
  by_cases hb : b ≤ c
  · exact ⟨b,h.y.cover.cycle.cycle,bound b a c (by omega) hb (by rwa [Nat.mul_comm b a])⟩
  · exact ⟨c,h.z.cover.cycle,bound c a b (by omega) (by omega)
      (by rwa [Nat.mul_assoc, Nat.mul_comm c])⟩

theorem Expansion.cover (h : Expansion P n b) :
    ∃ k, Cover P k ∧ k^3 ≤ n^3 * b^2 := by
  induction h with
  | atom h e =>
    obtain ⟨k,c,hk⟩ := cheap_axis h e
    exact ⟨k,c,by simpa using hk⟩
  | @add F G t u s _ _ h j =>
    obtain ⟨k1,c1,b1⟩ := h
    obtain ⟨k2,c2,b2⟩ := j
    -- Compare the two average costs by cross multiplication.
    refine ⟨k1+k2,c1.add c2,?_⟩
    have join (x y l m : Nat) (hx : x^3 ≤ l^3*s^2) (hy : y^3 ≤ m^3*s^2)
        (hxy : l*y ≤ m*x) : (x+y)^3 ≤ (l+m)^3*s^2 := by
      by_cases hl : l = 0
      · subst l
        have xe : x = 0 := by
          cases x with
          | zero => rfl
          | succ x =>
            have hp : 0 < (x+1)^3 := Nat.pow_pos (by omega)
            simp at hx
            omega
        simpa [xe] using hy
      have hh : l*(x+y) ≤ (l+m)*x := by
        rw [Nat.mul_add,Nat.add_mul]; exact Nat.add_le_add_left hxy _
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=3) (Nat.pos_of_ne_zero hl))
      rw [← Nat.mul_pow]
      apply Nat.le_trans (Nat.pow_le_pow_left hh 3)
      rw [Nat.mul_pow, Nat.mul_left_comm (l^3)]
      exact Nat.mul_le_mul_left _ hx
    rcases Nat.le_total (t*k2) (u*k1) with h'|h'
    · exact join _ _ _ _ b1 b2 h'
    · rw [Nat.add_comm k1, Nat.add_comm t]
      exact join _ _ _ _ b2 b1 h'


/-! Two-terminal outputs. We account for wires to the unused third site as well. -/
theorem XRank.both (h : XRank P m) (u v w v' w' : B → A) :
    XRank (plus (pull P u v w) (pull P u v' w')) m := by
  obtain ⟨f,g,e⟩ := h
  refine ⟨fun j x => f j (u x), fun j y z => g j (v y) (w z) + g j (v' y) (w' z), ?_⟩
  intro x y z
  simp only [plus,pull,e,md,total_add]

theorem XRank.sparseStep (h : XRank P m) (q : Nat) :
    XRank (U q P) ((q+1)*m) := by
  let at0 : (Fin (q+1) → A) → A := fun x => x 0
  let atS : Fin q → (Fin (q+1) → A) → A := fun i x => x i.succ
  have j := XRank.sum _ (fun i : Fin q => h.both (atS i) (atS i) at0 at0 (atS i))
  have eq : U q P = plus (edge q P)
      (fun x y z => total q (fun i => plus (pull P (atS i) (atS i) at0)
        (pull P (atS i) at0 (atS i)) x y z)) := by
    funext x y z
    simp only [U,plus,rot,pull,edge,total_add,atS,at0]
  rw [eq,Nat.succ_mul,Nat.add_comm (q*m)]
  exact (h.shared at0 atS atS).add j

theorem U_sym (hs : rot P = P) (q : Nat) : rot (U q P) = U q P := by
  rw [U,hs,hs]
  funext x y z
  simp only [plus,rot]
  rw [← aa, ac (_+_)]

theorem D_sym (hs : rot P = P) (d : Nat) : rot (D d P) = D d P := by
  have eq : rot (D d P) = D d (rot P) := rfl
  rw [eq,hs]

theorem sparse_sym (q n : Nat) : rot (sparse R q n) = sparse R q n := by
  induction n with
  | zero => exact unit_sym
  | succ _ ih => exact U_sym ih q

theorem common_sym (d n : Nat) : rot (common R d n) = common R d n := by
  induction n with
  | zero => exact unit_sym
  | succ _ ih => exact D_sym ih d

theorem sparse_x (q n : Nat) : XRank (sparse R q n) ((q+1)^n) := by
  induction n with
  | zero => exact unit_rank
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact ih.sparseStep q

theorem common_x (d n : Nat) : XRank (common R d n) (d^n) := by
  induction n with
  | zero => exact unit_rank
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact XRank.sum _ (fun i : Fin d => ih.reindex
      (fun x : Fin d → Rows R d n => x i) (fun y => y i) (fun z => z i))

theorem paid_ranks {T : Form B R} (p : Paid P T b) (hs : rot P = P) (h : XRank P m) :
    ∃ u v w, Ranks T u v w ∧ u ≤ b*m ∧ v ≤ b*m ∧ w ≤ b*m := by
  induction p with
  | start =>
    rw [Nat.one_mul]
    exact ⟨m,m,m,⟨h,by rwa [hs],by rwa [hs,hs]⟩,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cycle _ ih =>
    obtain ⟨_,_,_,hr,hx,hy,hz⟩ := ih
    exact ⟨_,_,_,hr.cycle,hy,hz,hx⟩
  | maps u v w _ ih =>
    obtain ⟨_,_,_,hr,hx,hy,hz⟩ := ih
    exact ⟨_,_,_,hr.maps u v w,hx,hy,hz⟩
  | @wire _ _ _ r hr _ ih =>
    obtain ⟨_,_,_,hn,hx,hy,hz⟩ := ih
    rw [Nat.mul_assoc]
    exact ⟨_,_,_,hn.wire r,Nat.le_trans hx (Nat.le_mul_of_pos_left _ hr),
      Nat.mul_le_mul_left _ hy, Nat.mul_le_mul_left _ hz⟩

def dot (x y : Fin n → R) := total n (fun i => x i * y i)

/-- Decoder for a full two-site identity and a null row at the third site. -/
def Full (P : Form A R) (m : Nat) : Prop :=
  (∃ (l r : (Fin m → R) → A) (z : A), ∀ x y, P (l x) (r y) z = dot x y) ∧
  (∃ o : A, ∀ x y, P x y o = 0)

theorem unit_full : Full (unitForm R) 1 := by
  refine ⟨⟨fun x => x 0, fun y => y 0, 1, ?_⟩,⟨0,?_⟩⟩
  · intro x y; simp only [dot,total,unitForm,mo,az]
  · intro x y; simp only [unitForm,mz]

theorem Full.commonStep (h : Full P m) (d : Nat) : Full (D d P) (d*m) := by
  obtain ⟨⟨l,r,z,e⟩,⟨o,ho⟩⟩ := h
  obtain ⟨I,hi⟩ := blocks (R:=R) d m
  refine ⟨⟨fun x i => l (fun j => x (I i j)), fun y i => r (fun j => y (I i j)),
      fun _ => z,?_⟩, ⟨fun _ => o,?_⟩⟩
  · intro x y; simp only [D,e,dot]; exact (hi (fun i => x i * y i)).symm
  · intro x y; simp only [D,ho,total_zero]

theorem dot_cancel (x y z : Fin m → R) :
    dot x y + dot x (fun i => z i + -(y i)) = dot x z := by
  unfold dot
  rw [← total_add]
  apply sumEq
  intro i
  change x i * y i + x i * (z i + -(y i)) = x i * z i
  rw [← md,ac (z i),← aa,an,za]

/-- Contract the third leg at e₀+e₁. On the first two slots the matrix is
[[0,1],[1,1]]. Send (y₀,y₁) to (y₁-y₀,y₀). The remaining slots are fixed. -/
theorem Full.sparseStep (h : Full P m) (q : Nat) : Full (U (q+1) P) ((q+2)*m) := by
  obtain ⟨⟨l,r,z,e⟩,⟨o,ho⟩⟩ := h
  obtain ⟨I,hi⟩ := blocks (R:=R) (q+2) m
  let part := fun (x : Fin ((q+2)*m) → R) i j => x (I i j)
  let L := fun x i => l (part x i)
  let V := fun y => cons (r (fun j => part y (Fin.succ 0) j + -(part y 0 j)))
      (cons (r (part y 0)) (fun i : Fin q => r (part y i.succ.succ)))
  let Z := cons z (cons z (fun _ : Fin q => o))
  refine ⟨⟨L,V,Z,?_⟩,⟨fun _ => o,?_⟩⟩
  · intro x y
    have t : dot x y = total (q+2) (fun i => dot (part x i) (part y i)) := hi _
    rw [t]
    simp only [U,plus,rot,edge,total,L,V,Z,cons_z,cons_s,e,ho,total_zero,az]
    rw [ac (_ + _) (dot _ _), ← aa (dot (part x (Fin.succ 0)) _), ac (dot _ (fun j => _ + -_)), dot_cancel]
  · intro x y
    simp only [U,plus,rot,edge,ho,total_zero,az]

theorem sparse_full (q n : Nat) : Full (sparse R (q+1) n) ((q+2)^n) := by
  induction n with
  | zero => exact unit_full
  | succ n ih => rw [Nat.pow_succ, Nat.mul_comm]; exact ih.sparseStep q

theorem common_full (d n : Nat) : Full (common R d n) (d^n) := by
  induction n with
  | zero => exact unit_full
  | succ n ih => rw [Nat.pow_succ, Nat.mul_comm]; exact ih.commonStep d


/-- Reachability at a capacity budget, before taking any minima. B and C may differ. -/
def PairAt (P : Form A R) (T : B → C → R) (budget : Nat) : Prop :=
  ∃ (J : Type) (Q : Form J R) (w : Nat), Paid P Q w ∧ w ≤ budget ∧
    ∃ (u : B → J) (v : C → J) (z : J), ∀ x y, T x y = Q (u x) (v y) z

theorem XRank.pad (h : XRank P n) (le : n ≤ m) : XRank P m := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  have zero : XRank (fun _ _ _ : A => (0 : R)) l :=
    ⟨fun _ _ => 0, fun _ _ _ => 0, by intro x y z; simp only [mz,total_zero]⟩
  have eq : plus P (fun _ _ _ => 0) = P := by funext x y z; exact az _
  exact eq ▸ h.add zero

theorem Paid.positive {Q : Form B R} (p : Paid P Q b) : 0 < b := by
  induction p with
  | start => exact Nat.zero_lt_one
  | cycle _ ih | maps _ _ _ _ ih => exact ih
  | wire hr _ ih => exact Nat.mul_pos hr ih

/-- Exact characterization. Arbitrary routing through the third site buys
no advantage over placing the entire new capacity on the tested pair. -/
theorem pair_iff (hs : rot P = P) (h : XRank P m) (f : Full P m)
    (T : B → C → R) (b : Nat) :
    PairAt P T b ↔ 0 < b ∧ ∃ (u : B → Fin (b*m) → R) (v : C → Fin (b*m) → R),
      ∀ x y, T x y = dot (u x) (v y) := by
  constructor
  · rintro ⟨J,Q,w,p,le,l,r,z,e⟩
    obtain ⟨_,_,_,hr,hx,_,_⟩ := paid_ranks p hs h
    obtain ⟨u,v,hv⟩ := hr.x.pad (Nat.le_trans hx (Nat.mul_le_mul_right _ le))
    exact ⟨Nat.lt_of_lt_of_le p.positive le,fun x i => u i (l x), fun y i => v i (r y) z,
      fun x y => (e x y).trans (hv _ _ _)⟩
  · rintro ⟨hb,u,v,e⟩
    obtain ⟨⟨l,r,z,t⟩,⟨o,_⟩⟩ := f
    obtain ⟨I,hi⟩ := blocks (R:=R) b m
    refine ⟨_,rot (edge b P),b*1,.cycle (.wire hb .start),by simp,
      fun x => cons o (fun i => l (fun j => u x (I i j))),
      fun y => cons o (fun i => r (fun j => v y (I i j))),fun _ => z,?_⟩
    intro x y
    rw [e]
    have eq : ∀ a b c, P c a b = P a b c := fun a b c =>
      congrFun (congrFun (congrFun hs a) b) c
    simp only [rot,edge,cons_s]
    apply Eq.trans (hi (fun j => u x j * v y j))
    apply sumEq
    intro i
    rw [eq,t]
    rfl

theorem all_pairs (q n : Nat) (T : B → C → R) (b : Nat) :
    PairAt (common R (q+2) n) T b ↔ PairAt (sparse R (q+1) n) T b := by
  rw [pair_iff (common_sym ..) (common_x ..) (common_full ..),
      pair_iff (sparse_sym ..) (sparse_x ..) (sparse_full ..)]

/-! The three-terminal task. Demand a diagonal smaller than the common library. -/
def target (R : Type) [Scalars R] (r : Nat) : Form (Fin r) R :=
  fun i j k => if i = j ∧ j = k then 1 else 0

theorem target_diag (r : Nat) : Diagonal (target R r) := by
  intro i j k
  unfold target
  split
  · exact iff_of_true nz (by assumption)
  · exact iff_of_false (fun h => h rfl) (by assumption)

def delta (R : Type) [Scalars R] (i j : Fin r) : R := if i = j then 1 else 0

theorem pick (i : Fin r) (f : Fin r → R) :
    total r (fun j => delta R i j * f j) = f i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [total,delta,if_true,om,show ∀ i : Fin r, (0 : Fin (r+1)) ≠ i.succ from fun i => Ne.symm (Fin.succ_ne_zero i),if_false,zm,total_zero,az]
    | succ i =>
      simp only [total,delta,Fin.succ_ne_zero,if_false,Fin.succ_inj,zm,za]
      exact ih i (fun j => f j.succ)

def TripleFull (P : Form A R) (m : Nat) : Prop :=
  ∃ (a : (Fin m → R) → A), ∀ x y z, P (a x) (a y) (a z) =
    total m (fun i => x i * (y i * z i))

theorem common_triple (d n : Nat) : TripleFull (common R d n) (d^n) := by
  induction n with
  | zero => rw [Nat.pow_zero]; exact ⟨fun x => x 0,fun _ _ _ => (az _).symm⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    rw [common,Nat.pow_succ,Nat.mul_comm]
    obtain ⟨I,e⟩ := blocks (R:=R) d (d^n)
    refine ⟨fun x i => a (fun j => x (I i j)),?_⟩
    intro x y z
    rw [e (fun i => x i * (y i * z i))]
    simp only [D,ha]

theorem cast_delta (le : r ≤ m) (i j k : Fin r) :
    delta R (Fin.castLE le j) (Fin.castLE le i) *
    delta R (Fin.castLE le k) (Fin.castLE le i) = target R r i j k := by
  have eq (u v : Fin r) : Fin.castLE le u = Fin.castLE le v ↔ u = v :=
    ⟨fun h => Fin.ext (congrArg (@Fin.val m) h),fun h => by rw [h]⟩
  simp only [delta,eq,target]
  by_cases e : j = i
  · subst j
    by_cases h : k = i
    · subst k; simp [mo]
    · simp [h,Ne.symm h,mz]
  · simp [e,Ne.symm e,zm]

theorem free_common (le : r ≤ d^n) : Paid (common R d n) (target R r) 1 := by
  obtain ⟨a,h⟩ := common_triple (R:=R) d n
  let u := fun i => a (delta R (Fin.castLE le i))
  have eq : pull (common R d n) u u u = target R r := by
    funext i j k
    simp only [pull,u,h,pick]
    exact cast_delta le i j k
  exact eq ▸ (Paid.maps u u u (.start : Paid (common R d n) _ 1))

/-- Log-free form of the exact lower bound. Here d=q+1 and r is the requested
diagonal size. Taking binary logs gives 3 log r ≤ 3n log 3 + 2 log b + 2n log q. -/
theorem price_bound (p : Paid (sparse R q n) (target R r) b) :
    r^3 ≤ (3^n)^3 * (b*q^n)^2 := by
  obtain ⟨k,c,h⟩ := ((sparse_expansion q n).pay p).cover
  exact Nat.le_trans (Nat.pow_le_pow_left (diagonal_bound c (target_diag r)) 3) h


/-! Attainability. Selecting a single term gives the cold scalar.
Two new wires from one site suffice for any nonempty target. -/
theorem Paid.compose {T : Form B R} {V : Form C R} (p : Paid P T b)
    (j : Paid T V c) : Paid P V (c*b) := by
  induction j with
  | start => rw [Nat.one_mul]; exact p
  | cycle _ ih => exact .cycle ih
  | maps u v w _ ih => exact .maps u v w ih
  | wire hr _ ih => rw [Nat.mul_assoc]; exact .wire hr ih

theorem sparse_reduce (hs : rot P = P) (h : Full P m) (q : Nat) :
    Paid (U (q+1) P) P 1 := by
  obtain ⟨_,o,ho⟩ := h
  have hy (x z : A) : P x o z = 0 := by
    have t : P x o z = P z x o := congrFun (congrFun (congrFun hs x) o) z |>.symm
    rw [t,ho]
  let u := fun x => cons x (fun _ : Fin (q+1) => o)
  let v := fun x => cons o (cons x (fun _ : Fin q => o))
  have e : pull (U (q+1) P) u v v = P := by
    funext x y z
    simp only [pull,U,rot,edge,plus,total,u,v,cons_z,cons_s,ho,hy,total_zero,az]
  have hp := Paid.maps u v v (.start : Paid (U (q+1) P) _ 1)
  rwa [e] at hp

theorem sparse_scalar (q n : Nat) : Paid (sparse R (q+1) n) (unitForm R) 1 := by
  induction n with
  | zero => exact .start
  | succ n ih => exact (sparse_reduce (sparse_sym ..) (sparse_full ..) q).compose ih

theorem star (hr : 0 < r) : Paid (unitForm R) (target R r) (r*r) := by
  let u := fun (a : Fin r) (_ : Fin (r+1)) => cons 0 (delta R a)
  let v := fun b => cons (fun _ : Fin (r+1) => (0 : R))
    (fun j : Fin r => cons 0 (fun i : Fin r => delta R b i * delta R b j))
  let w := fun c => cons (fun _ : Fin (r+1) => (0 : R))
    (fun j : Fin r => fun _ : Fin (r+1) => delta R c j)
  let S := edge r (rot (edge r (unitForm R)))
  have e : pull S u v w = target R r := by
    funext a b c
    simp only [pull,S,rot,edge,u,v,w,cons_s,cons_z,unitForm]
    have h (j : Fin r) :
        total r (fun i => delta R c j * (delta R a i * (delta R b i * delta R b j))) =
          delta R c j * (delta R b a * delta R b j) := by
      rw [total_scale, pick]
    simp only [h,pick]
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c; simp [delta,target,mo]
      · simp [delta,target,hac,mz]
    · simp [delta,target,hab,Ne.symm hab,zm]
  have paid : Paid (unitForm R) S (r*(r*1)) := .wire hr (.cycle (.wire hr .start))
  rw [Nat.mul_one] at paid
  rw [← e]
  exact .maps u v w paid

theorem sparse_finite (q n : Nat) (hr : 0 < r) :
    Paid (sparse R (q+1) n) (target R r) (r*r) := by
  simpa using (sparse_scalar (R:=R) q n).compose (star hr)

/-- No logarithm approximation. For d=2t this reads
       log₂ b ≥ n (log₂ d / 2 - 3 log₂ 6 / 2).
The stronger integer inequality price_bound retains q=d-1. -/
theorem half_bound {t : Nat} (eq : q+1 = 2*t)
    (p : Paid (sparse R q n) (target R (t^n)) b) :
    (q+1)^n ≤ 216^n * b^2 := by
  have h := price_bound p
  have hq := Nat.pow_le_pow_left (Nat.le_succ q) n
  have hd : (q+1)^n = 2^n*t^n := by rw [eq,Nat.mul_pow]
  have id : (2^n)^3 * (3^n)^3 = 216^n := by
    rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n, Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2)
    (Nat.pow_pos (n:=n) (Nat.succ_pos q)))
  calc
    (q+1)^n * ((q+1)^n)^2 = (2^n)^3 * (t^n)^3 := by rw [← Nat.pow_succ' (n:=2),hd,Nat.mul_pow]
    _ ≤ (2^n)^3 * ((3^n)^3 * (b*q^n)^2) := Nat.mul_le_mul_left _ h
    _ = 216^n * b^2 * (q^n)^2 := by rw [← Nat.mul_assoc,id,Nat.mul_pow, Nat.mul_assoc]
    _ ≤ 216^n * b^2 * ((q+1)^n)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)

theorem cost_gap {t : Nat} (eq : q+1 = 2*t) (hd : 216 * 2^(2*k) < q+1) (hn : 0 < n)
    (p : Paid (sparse R q n) (target R (t^n)) b) : 2^(k*n) < b := by
  have h := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hd (Nat.ne_of_gt hn)) (half_bound eq p)
  rw [Nat.mul_pow,← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm 2 (k*n), Nat.pow_mul] at h
  apply Nat.lt_of_not_le
  intro le
  exact Nat.not_le_of_lt h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))


/-! Integer bit pricing by budget thresholds. Capacities themselves are exact.
A workload gets one fresh supply per evaluation, including a batch of n copies. -/
def ThreeAt (P : Form A R) (r bits : Nat) : Prop :=
  ∃ b, Paid P (target R r) b ∧ b ≤ 2^bits

def Minimum (F : Nat → Prop) (u : Nat) : Prop := F u ∧ ∀ v, F v → u ≤ v

theorem least {F : Nat → Prop} {a : Nat} (h : F a) : ∃ u, Minimum F u := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : ∃ v, v < a ∧ F v
    · obtain ⟨v,hv,hf⟩ := e
      exact ih v hv hf
    · exact ⟨a,h,fun v hv => Nat.le_of_not_lt (fun he => e ⟨v,he,hv⟩)⟩

theorem Minimum.unique {F : Nat → Prop} (h : Minimum F a) (j : Minimum F b) : a = b :=
  Nat.le_antisymm (h.2 _ j.1) (j.2 _ h.1)

theorem cost_exists (p : Paid P (target R r) b) :
    ∃ u, Minimum (ThreeAt P r) u :=
  least (F:=ThreeAt P r) (a:=b) ⟨b,p,Nat.le_of_lt Nat.lt_two_pow_self⟩

def saving (cold warm : Nat) : Int := (cold : Int) - (warm : Int)

theorem pair_minima (q n : Nat) (T : B → C → R) (u : Nat) :
    Minimum (fun i => PairAt (common R (q+2) n) T (2^i)) u ↔
    Minimum (fun i => PairAt (sparse R (q+1) n) T (2^i)) u := by
  simp only [Minimum,all_pairs]

theorem pair_savings (q n cold : Nat) (T : B → C → R) (u v : Nat)
    (h : Minimum (fun i => PairAt (common R (q+2) n) T (2^i)) u)
    (j : Minimum (fun i => PairAt (sparse R (q+1) n) T (2^i)) v) :
    saving cold u = saving cold v := by
  rw [((pair_minima q n T u).mp h).unique j]

theorem zero_cost (le : r ≤ d^n) : Minimum (ThreeAt (common R d n) r) 0 :=
  ⟨⟨1,free_common le,Nat.le_refl _⟩,fun _ _ => Nat.zero_le _⟩

theorem baseline (q n : Nat) {r u v : Nat} (h : Minimum (ThreeAt (unitForm R) r) u)
    (j : Minimum (ThreeAt (sparse R (q+1) n) r) v) : v ≤ u := by
  obtain ⟨b,p,hb⟩ := h.1
  exact j.2 u ⟨b,by simpa using (sparse_scalar (R:=R) q n).compose p,hb⟩

/-- Simultaneous comparison at all two-site budgets, plus a finite,
attained, strictly larger than k*n gap for an explicit three-site task. -/
theorem separation (R : Type) [Scalars R] (q t k n : Nat)
    (he : q+2 = 2*t) (hd : 216 * 2^(2*k) < q+2) (hn : 0 < n) :
    (∀ (B C : Type) (T : B → C → R) (b : Nat),
      PairAt (common R (q+2) n) T b ↔ PairAt (sparse R (q+1) n) T b) ∧
    ∃ cold u v,
      Minimum (ThreeAt (unitForm R) (t^n)) cold ∧
      Minimum (ThreeAt (common R (q+2) n) (t^n)) u ∧
      Minimum (ThreeAt (sparse R (q+1) n) (t^n)) v ∧
      u = 0 ∧ v ≤ cold ∧
      (q+2)^n ≤ 216^n * (2^v)^2 ∧
      ((k*n : Nat) : Int) < saving cold u - saving cold v := by
  have hr : 0 < t^n := Nat.pow_pos (by omega)
  obtain ⟨cold,hc⟩ := cost_exists (star (R:=R) hr)
  obtain ⟨v,hv⟩ := cost_exists (sparse_finite (R:=R) q n hr)
  have hu := zero_cost (R:=R) (Nat.pow_le_pow_left (show t ≤ q+2 by omega) n)
  obtain ⟨b,p,hb⟩ := hv.1
  refine ⟨fun _ _ T w => all_pairs q n T w, cold,0,v,hc,hu,hv,rfl,baseline q n hc hv,?_,?_⟩
  · exact Nat.le_trans (half_bound he p) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
  · have lt : k*n < v := by
      apply Nat.lt_of_not_le
      intro le
      exact Nat.not_le_of_lt (cost_gap he hd hn p)
        (Nat.le_trans hb (Nat.pow_le_pow_right (by decide) le))
    unfold saving
    omega

/-- Choose d=2^(8+2k), t=d/2. Fix the two libraries before choosing
the batch length. The gap per copy exceeds k, for every positive length. -/
theorem unbounded (R : Type) [Scalars R] (k : Nat) :
    ∃ q t, q+2 = 2^(8+2*k) ∧ q+2 = 2*t ∧
    ∀ n : Nat, 0 < n →
      (∀ (B C : Type) (T : B → C → R) (b : Nat),
         PairAt (common R (q+2) n) T b ↔ PairAt (sparse R (q+1) n) T b) ∧
      ∃ cold u v, Minimum (ThreeAt (unitForm R) (t^n)) cold ∧
        Minimum (ThreeAt (common R (q+2) n) (t^n)) u ∧
        Minimum (ThreeAt (sparse R (q+1) n) (t^n)) v ∧
        u = 0 ∧ v ≤ cold ∧ (q+2)^n ≤ 216^n * (2^v)^2 ∧
        ((k*n : Nat) : Int) < saving cold u - saving cold v := by
  let t := 128 * 2^(2*k)
  let q := 2*t - 2
  have hp : 0 < 2^(2*k) := Nat.pow_pos (by decide)
  have he : q+2 = 2*t := by unfold q t; omega
  refine ⟨q,t,?_,he,?_⟩
  · rw [he,Nat.pow_add]; unfold t; omega
  · intro n hn
    exact separation R q t k n he (by rw [he]; unfold t; omega) hn


/-! Extension to sums, and a precise boundary for applying the ATG
two-error result. The exact and mod-two cases below use no such assumption.

A sum of L local restrictions of wire products of capacity ≤ W has
P₂(Z) ≤ log₂ W + (3/2) log₂ L by the direct-sum argument of ATG Cor. 1.2.
If the analytic two-error theorem gives 2(P₂(target)-P₂(Z)) ≤ e, then
the interface WireCertificate Z (2^e) below holds for integral e ≥ 0.
No analytic estimate is asserted here. In the exact case the certificate
has factor one, proved below from elimination over the actual scalar ring.
-/
inductive SumOf (P : Form A R) : {B : Type} → Form B R → Nat → Nat → Prop
  | atom {B : Type} {Q : Form B R} {b w : Nat} :
      Paid P Q b → b ≤ w → SumOf P Q 1 w
  | add {B : Type} {Q T : Form B R} {l m w : Nat} :
      SumOf P Q l w → SumOf P T m w → SumOf P (plus Q T) (l+m) w

theorem SumOf.cycle {T : Form B R} (h : SumOf P T n b) : SumOf P (rot T) n b := by
  induction h with
  | atom p e => exact .atom p.cycle e
  | add _ _ h j => exact .add h j

theorem SumOf.maps {T : Form B R} (h : SumOf P T n b) (u v w : C → B) :
    SumOf P (pull T u v w) n b := by
  induction h with
  | atom p e => exact .atom (.maps u v w p) e
  | add _ _ h j => exact .add h j

theorem SumOf.wire {T : Form B R} (h : SumOf P T n b) (hr : 0 < r) :
    SumOf P (edge r T) n (r*b) := by
  induction h with
  | atom p e => exact .atom (.wire hr p) (Nat.mul_le_mul_left r e)
  | @add F G _ _ _ _ _ h j =>
    have eq : edge r (plus F G) = plus (edge r F) (edge r G) := by
      funext x y z
      simp only [edge,plus,total_add]
    rw [eq]
    exact .add h j

theorem SumOf.weaken {T : Form B R} (h : SumOf P T n b) (e : b ≤ c) : SumOf P T n c := by
  induction h with
  | atom p j => exact .atom p (Nat.le_trans j e)
  | add _ _ h j => exact .add (h e) (j e)

theorem SumOf.pay {Q : Form C R} {T : Form B R} (h : SumOf P Q n b) (p : Paid Q T c) :
    SumOf P T n (c*b) := by
  induction p with
  | start => rw [Nat.one_mul]; exact h
  | cycle _ ih => exact ih.cycle
  | maps u v w _ ih => exact ih.maps u v w
  | wire hr _ ih => rw [Nat.mul_assoc]; exact ih.wire hr

theorem SumOf.substitute {Q : Form C R} {T : Form B R} (h : SumOf P Q n b) (p : SumOf Q T m c) :
    SumOf P T (m*n) (c*b) := by
  induction p with
  | atom p e =>
    rw [Nat.one_mul]
    exact (h.pay p).weaken (Nat.mul_le_mul_right _ e)
  | add _ _ ih jh => rw [Nat.add_mul]; exact .add ih jh

theorem sparse_wires (hq : 0 < q) (n : Nat) :
    SumOf (unitForm R) (sparse R q n) (3^n) (q^n) := by
  induction n with
  | zero => exact .atom .start (Nat.le_refl _)
  | succ n ih =>
    rw [sparse, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ q,
        show 3^n*3 = 3^n+(3^n+3^n) by omega]
    exact .add (ih.wire hq) (.add (ih.cycle.cycle.wire hq).cycle (ih.cycle.wire hq).cycle.cycle)

def WireCertificate (Z : Form (Fin r) R) (loss : Nat) : Prop :=
  ∀ l w, SumOf (unitForm R) Z l w → r^3 ≤ l^3*w^2*loss

theorem Expansion.weaken (h : Expansion P n b) (e : b ≤ c) : Expansion P n c := by
  induction h with
  | atom p j => exact .atom p (Nat.le_trans j (Nat.pow_le_pow_left e _))
  | add _ _ h j => exact .add (h e) (j e)

theorem SumOf.expand (h : SumOf (unitForm R) P n b) : Expansion P n b := by
  induction h with
  | atom p e =>
    have h0 : Expansion (unitForm R) 1 1 := .atom unit_ranks (by decide)
    exact (h0.pay p).weaken (by simpa using e)
  | add _ _ h j => exact .add h j

theorem diagonal_certificate {Z : Form (Fin r) R} (h : Diagonal Z) : WireCertificate Z 1 := by
  intro l w p
  obtain ⟨k,c,v⟩ := p.expand.cover
  rw [Nat.mul_one]
  exact Nat.le_trans (Nat.pow_le_pow_left (diagonal_bound c h) 3) v

/-- Transfer a wire-only certificate to arbitrary sums using supplied knowledge.
Here m counts summands, b is the largest additional wire capacity. -/
theorem transfer {t loss : Nat} {Z : Form (Fin (t^n)) R}
    (he : q+1 = 2*t) (hq : 0 < q)
    (cert : WireCertificate Z loss) (p : SumOf (sparse R q n) Z m b) :
    (q+1)^n ≤ 216^n * b^2 * m^3 * loss := by
  have h := cert _ _ ((sparse_wires hq n).substitute p)
  have hq' := Nat.pow_le_pow_left (Nat.le_succ q) n
  have hd : (q+1)^n = 2^n*t^n := by rw [he,Nat.mul_pow]
  have id : (2^n)^3 * (3^n)^3 = 216^n := by
    rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n, Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2)
    (Nat.pow_pos (n:=n) (Nat.succ_pos q)))
  calc
    (q+1)^n * ((q+1)^n)^2 = (2^n)^3 * (t^n)^3 := by rw [← Nat.pow_succ' (n:=2),hd,Nat.mul_pow]
    _ ≤ (2^n)^3 * ((m*3^n)^3 * (b*q^n)^2 * loss) := Nat.mul_le_mul_left _ h
    _ = 216^n * b^2 * m^3 * loss * (q^n)^2 := by
      rw [← id,Nat.mul_pow,Nat.mul_pow]; ac_rfl
    _ ≤ 216^n * b^2 * m^3 * loss * ((q+1)^n)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq' _)


/-! Concrete scalar systems. These specializations close all algebraic
parameters, including cancellation, nontriviality and absence of zero divisors. -/
local instance integers : Scalars Int where
  az := Int.add_zero
  ac := Int.add_comm
  aa := Int.add_assoc
  an := Int.add_right_neg
  mz := Int.mul_zero
  mo := Int.mul_one
  mc := Int.mul_comm
  ma := Int.mul_assoc
  md := Int.mul_add
  nz := by decide
  domain := Int.mul_ne_zero

local instance modTwo : Scalars Bool where
  add := Bool.xor
  mul := Bool.and
  neg := id
  zero := false
  ofNat := true
  az := by intro a; cases a <;> rfl
  ac := by intro a b; cases a <;> cases b <;> rfl
  aa := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  an := by intro a; cases a <;> rfl
  mz := by intro a; cases a <;> rfl
  mo := by intro a; cases a <;> rfl
  mc := by intro a b; cases a <;> cases b <;> rfl
  ma := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  md := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  nz := by decide
  domain := by intro a b; cases a <;> cases b <;> decide

/-- 16 input bits per copy, 15-bit three-party demand. More than 4n bits required. -/
theorem int_test (n : Nat) (hn : 0 < n) {b : Nat}
    (p : Paid (sparse Int 65535 n) (target Int (32768^n)) b) : 2^(4*n) < b :=
  cost_gap (by decide) (by decide) hn p

theorem mod_two_test (n : Nat) (hn : 0 < n) {b : Nat}
    (p : Paid (sparse Bool 65535 n) (target Bool (32768^n)) b) : 2^(4*n) < b :=
  cost_gap (by decide) (by decide) hn p

/-- In either scalar system this is a non-vacuous, unbounded gap.
Specializing the full package, rather than checking just the lower inequality,
also supplies the matching two-terminal tests and finite upper bounds. -/
def GapFamily (R : Type) [Scalars R] : Prop :=
  ∀ k : Nat, ∃ q t : Nat, q+2 = 2^(8+2*k) ∧ q+2 = 2*t ∧
    ∀ n : Nat, 0 < n →
      (∀ (B C : Type) (T : B → C → R) (b : Nat),
         PairAt (common R (q+2) n) T b ↔ PairAt (sparse R (q+1) n) T b) ∧
      ∃ cold u v, Minimum (ThreeAt (unitForm R) (t^n)) cold ∧
        Minimum (ThreeAt (common R (q+2) n) (t^n)) u ∧
        Minimum (ThreeAt (sparse R (q+1) n) (t^n)) v ∧
        u = 0 ∧ v ≤ cold ∧ (q+2)^n ≤ 216^n * (2^v)^2 ∧
        ((k*n : Nat) : Int) < saving cold u - saving cold v

theorem concrete : GapFamily Int ∧ GapFamily Bool := ⟨unbounded Int, unbounded Bool⟩


/-! Negative control. Two copies per input suffice to erase this particular
gap. The following is a construction by local rows alone, not a new rule. -/
def Restricts (P : Form A R) (T : Form B R) : Prop :=
  ∃ u v w : B → A, pull P u v w = T

omit [Scalars R] in
theorem Restricts.trans {T : Form B R} {V : Form C R} (h : Restricts P T)
    (j : Restricts T V) : Restricts P V := by
  obtain ⟨u,v,w,rfl⟩ := h
  obtain ⟨f,g,l,rfl⟩ := j
  exact ⟨u ∘ f,v ∘ g,w ∘ l,rfl⟩

theorem Restricts.liftD {T : Form B R} (h : Restricts P T) (r : Nat) :
    Restricts (D r P) (D r T) := by
  obtain ⟨u,v,w,rfl⟩ := h
  exact ⟨fun x => u ∘ x,fun y => v ∘ y,fun z => w ∘ z,rfl⟩

theorem Restricts.free {T : Form B R} (h : Restricts P T) : Paid P T 1 := by
  obtain ⟨u,v,w,rfl⟩ := h
  exact .maps u v w .start

theorem single_entry (j : Fin q) (g : Fin q → R)
    (h : ∀ i, i ≠ j → g i = 0) : total q g = g j := by
  rw [← pick j g]
  apply sumEq
  intro i
  by_cases e : i = j
  · subst i; simp [delta,om]
  · rw [h i e,mz]

/-- Use one copy for the y-z edge, one for x-y, and impose equality at y. -/
theorem two_to_one (hs : rot P = P) (f : Full P m) (q : Nat) :
    Restricts (U q (U q P)) (D q P) := by
  obtain ⟨_,o,ho⟩ := f
  have hy (x z : A) : P x o z = 0 := by
    have t : P x o z = P z x o := congrFun (congrFun (congrFun hs x) o) z |>.symm
    rw [t,ho]
  let O := fun _ : Fin (q+1) => o
  have uz (x y) : U q P x y O = 0 := by
    simp only [U,plus,edge,rot,O,ho,total_zero,az]
  have uy (x z) : U q P x O z = 0 := by
    simp only [U,plus,edge,rot,O,hy,total_zero,az]
  let X := fun (x : Fin q → A) (_ : Fin (q+1)) => cons o x
  let Y := fun (y : Fin q → A) =>
    cons O (fun j : Fin q => cons o (fun i : Fin q => if i = j then y i else o))
  let Z := fun (z : Fin q → A) => cons O (fun j : Fin q => fun _ : Fin (q+1) => z j)
  refine ⟨X,Y,Z,?_⟩
  funext x y z
  have first : pull (U q (U q P)) X Y Z x y z =
      total q (fun i => U q P (X x 0) (Y y i.succ) (Z z i.succ)) := by
    unfold pull
    rw [U]
    simp only [plus,edge,rot,Y,Z,cons_z,uz,uy,total_zero,az]
  rw [first,D]
  apply sumEq
  intro j
  have hx (y z : A) : P o y z = 0 := by
    have e : P o y z = P y z o := congrFun (congrFun (congrFun hs y) z) o
    rw [e,ho]
  simp only [U,plus,edge,rot,X,Y,Z,cons_z,cons_s,hx,hy,total_zero,az,za]
  rw [single_entry j]
  · simp
  · intro i hi; simp [hi,hy]

theorem duplicate (q n : Nat) :
    Restricts (sparse R (q+1) (2*n)) (common R (q+1) n) := by
  induction n with
  | zero => exact ⟨id,id,id,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,sparse,sparse,common]
    exact (two_to_one (sparse_sym ..) (sparse_full ..) _).trans (ih.liftD _)

theorem free_copy_control (R : Type) [Scalars R] (q t n : Nat) (he : q+2 = 2*t) :
    Minimum (ThreeAt (sparse R (q+1) (2*n)) (t^n)) 0 := by
  have le := Nat.pow_le_pow_left (show t ≤ q+1 by omega) n
  have p := (duplicate (R:=R) q n).free.compose (free_common le)
  exact ⟨⟨1,p,Nat.le_refl _⟩,fun _ _ => Nat.zero_le _⟩


/-- Every finite matrix has an attained optimum, including the empty matrix.
An explicit padded identity on the left factor suffices. -/
theorem pair_exists (hs : rot P = P) (h : XRank P m) (f : Full P m) (hm : 0 < m)
    (T : Fin d → B → R) : ∃ u, Minimum (fun i => PairAt P T (2^i)) u := by
  apply least (a:=d)
  rw [pair_iff hs h f]
  have le : d ≤ 2^d * m :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ hm)
  refine ⟨Nat.pow_pos (by decide),fun x => delta R (Fin.castLE le x),
    fun y j => if h : j.val < d then T ⟨j.val,h⟩ y else 0,?_⟩
  intro x y
  unfold dot
  rw [pick]
  simp [x.isLt]

theorem finite_tests (q n : Nat) (T : Fin d → B → R) :
    ∃ cold u v,
      Minimum (fun i => PairAt (unitForm R) T (2^i)) cold ∧
      Minimum (fun i => PairAt (common R (q+2) n) T (2^i)) u ∧
      Minimum (fun i => PairAt (sparse R (q+1) n) T (2^i)) v ∧
      saving cold u = saving cold v := by
  obtain ⟨c,hc⟩ := pair_exists unit_sym unit_rank unit_full (by decide) T
  obtain ⟨u,hu⟩ := pair_exists (common_sym (q+2) n) (common_x ..) (common_full ..)
    (Nat.pow_pos (by omega)) T
  exact ⟨c,u,u,hc,hu,(pair_minima q n T u).mp hu,rfl⟩

/-- A single non-vacuous theorem juxtaposing the one-supply lower bound and
the two-supply upper bound for the very same test. -/
theorem supply_control (R : Type) [Scalars R] (k n : Nat) (hn : 0 < n) :
    ∃ q t v, q+2 = 2^(8+2*k) ∧ t*2 = q+2 ∧
      Minimum (ThreeAt (sparse R (q+1) n) (t^n)) v ∧ k*n < v ∧
      Minimum (ThreeAt (sparse R (q+1) (2*n)) (t^n)) 0 := by
  obtain ⟨q,t,h,h',hs⟩ := unbounded R k
  obtain ⟨_,_,_,_,_,_,hv,ez,_,_,he⟩ := hs n hn
  refine ⟨q,t,_,h,by omega,hv,?_,free_copy_control R q t n h'⟩
  unfold saving at he
  omega


end ATGSeparation
