import Std

/-!
# Ordinal comparisons and an optional cardinal calibration

Lean 4.19.0, Std only. No logarithm, continuity, differentiability or prior
choice of a utility scale. Scalar assumptions describe POSITIVE magnitudes.
In particular, geom is the Archimedean property of the ordered multiplicative
group. Positive real numbers satisfy it, as do positive rationals.

The optional reporting convention Audit compares one uniform selection among
three equal-paid blocks in two packings of the same independent output.
Only the order of the expected reports is at issue. No relation between
the score of a whole and the average score of its parts is assumed.
-/

set_option autoImplicit false
namespace MPIRepresentation

def it {A : Type} [OfNat A 1] [Mul A] (x : A) : Nat → A
  | 0 => 1
  | n+1 => it x n * x

class Qty (A : Type) extends LE A, Mul A, Add A, Div A, OfNat A 1 where
  refl (x : A) : x ≤ x
  trans {x y z : A} : x ≤ y → y ≤ z → x ≤ z
  anti {x y : A} : x ≤ y → y ≤ x → x = y
  total (x y : A) : x ≤ y ∨ y ≤ x
  plus (x y : A) : x ≤ x+y
  proper (x y : A) : x ≠ x+y
  diff {x y : A} : x ≤ y → x ≠ y → ∃ z, y = x+z
  ac (x y : A) : x+y = y+x
  aa (x y z : A) : x+y+z = x+(y+z)
  cancelAdd {x y z : A} : x+y = x+z → y=z
  mc (x y : A) : x*y = y*x
  ma (x y z : A) : x*y*z = x*(y*z)
  unit (x : A) : x*1 = x
  dist (x y z : A) : (x+y)*z = x*z+y*z
  scale (c : A) {x y : A} : x*c ≤ y*c ↔ x ≤ y
  quotient (x y : A) : x / y * y = x
  geom (x : A) : ¬ 1 ≤ x → ∀ y : A, ∃ n : Nat, it x n ≤ y

open Qty
variable {A : Type} [Qty A] {x y z : A}

def two (A : Type) [Qty A] : A := 1+1
def half (A : Type) [Qty A] : A := 1 / two A

theorem leftUnit (x : A) : 1*x=x := by rw [mc,unit]
theorem leftScale (c : A) : c*x ≤ c*y ↔ x ≤ y := by rw [mc c,mc c,scale]
theorem cancelMul (z : A) (e : x*z=y*z) : x=y :=
  anti ((scale z).mp (e ▸ refl _ : x*z ≤ y*z))
       ((scale z).mp (e.symm ▸ refl _ : y*z ≤ x*z))

theorem twiceHalf : half A * two A = 1 := quotient _ _
theorem halfLe : half A ≤ 1 := by
  apply (scale (two A)).mp
  rw [twiceHalf,leftUnit]
  exact plus _ _
theorem halfLt : ¬ (1 : A) ≤ half A := by
  intro e
  have h := twiceHalf (A:=A)
  rw [anti halfLe e,leftUnit] at h
  exact proper 1 1 h.symm

theorem div_le_one (h : x ≤ y) : x/y ≤ 1 := by
  apply (scale y).mp
  rw [quotient,leftUnit]
  exact h

theorem prodLe (a : x ≤ 1) (b : y ≤ 1) : x*y ≤ 1 :=
  Qty.trans ((scale y).mpr a) (by rw [leftUnit]; exact b)

theorem itLe (h : x ≤ 1) (n : Nat) : it x n ≤ 1 := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact prodLe ih h

theorem itProd (x y : A) (n : Nat) : it (x*y) n = it x n * it y n := by
  induction n with
  | zero => exact (unit _).symm
  | succ n ih =>
    rw [it,it,it,ih,ma,← ma (it y n),mc (it y n) x,ma x,← ma]

theorem itOne (n : Nat) : it (1 : A) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [it,ih,unit]

/-- A bounded multiplicative distortion at *every* power gives exact order. -/
theorem comparePowers (h : ∀ n, it x n ≤ two A * it y n) : x ≤ y := by
  apply Classical.byContradiction
  intro no
  have lt : ¬ 1 ≤ y/x := by
    intro le
    have := (scale x).mpr le
    rw [leftUnit,quotient] at this
    exact no this
  obtain ⟨n,hn⟩ := geom _ lt (half A * half A)
  have t := h n
  have eq : it y n = it (y/x) n * it x n := by rw [← itProd,quotient]
  rw [eq,← ma] at t
  have lower : 1 ≤ two A * it (y/x) n :=
    (scale (it x n)).mp (by rw [leftUnit]; exact t)
  have upper := (leftScale (two A)).mpr hn
  rw [← ma,mc (two A) (half A),twiceHalf,leftUnit] at upper
  exact halfLt (trans lower upper)

theorem bracket (hx : x ≤ 1) :
    ∃ k : Nat, x ≤ it (half A) k ∧ it (half A) (k+1) ≤ x := by
  obtain ⟨n,hn⟩ := geom _ halfLt x
  induction n with
  | zero => exact ⟨0,hx,trans (itLe halfLe 1) hn⟩
  | succ n ih =>
    rcases total x (it (half A) n) with h|h
    · exact ⟨n,h,hn⟩
    · exact ih h

theorem twiceBound (a : x ≤ z) (b : z * half A ≤ y) : x ≤ two A * y := by
  have h := (scale (two A)).mpr b
  rw [ma,twiceHalf,unit,mc y] at h
  exact trans a h

/-- Each parameter pair denotes the best attainable bill (or infimum)
and the actual bill. Sanity conditions are used only on valid pairs. -/
structure Laws (s : A → A → A) : Prop where
  norm (x : A) : s x x = 1
  order {x y b : A} : x ≤ y → y ≤ b → s x b ≤ s y b
  units {a b : A} (r : A) : a ≤ b → s (a*r) (b*r) = s a b
  chain {a b c : A} : a ≤ b → b ≤ c → s a c = s a b * s b c

/-- One tie in expected single-block scores. Both ledgers pay (4,4,4).
The optimal bills are (1,1,4) and (2,2,2), in a common unit. -/
def Audit (s : A → A → A) : Prop :=
  let t := two A
  let b := t*t
  s 1 b + s 1 b + s b b = s t b + s t b + s t b

variable {s : A → A → A}
theorem Laws.reduce (l : Laws s) (h : x ≤ y) : s x y = s (x/y) 1 := by
  have e := l.units y (div_le_one h)
  rw [quotient,leftUnit] at e
  exact e

theorem Laws.prod (l : Laws s) (a : x ≤ 1) (b : y ≤ 1) :
    s (x*y) 1 = s x 1 * s y 1 := by
  have h := (scale y).mpr a
  have e := l.units y a
  rw [leftUnit] at h e
  rw [l.chain h b, e]

theorem Laws.power (l : Laws s) (a : x ≤ 1) (n : Nat) :
    s (it x n) 1 = it (s x 1) n := by
  induction n with
  | zero => exact l.norm 1
  | succ n ih => rw [it,it,l.prod (itLe a n) a,ih]

theorem Laws.audit_iff (l : Laws s) :
    Audit s ↔ let z := s 1 (two A); z*z+z*z+1 = z+z+z := by
  have a : (1:A) ≤ two A := plus _ _
  have b := (scale (two A)).mpr a
  have u := l.units (two A) a
  rw [leftUnit] at b u
  unfold Audit
  dsimp only
  rw [l.norm,l.chain a b,u]

theorem audit_root (p : x ≤ 1) (e : x*x+x*x+1=x+x+x) : x=1 ∨ x=half A := by
  by_cases h : x=1
  · exact Or.inl h
  obtain ⟨z,hz⟩ := diff p h
  have mul : x*x+x*z=x := by
    rw [mc x z,← dist,← hz,leftUnit]
  have aux : x*x+x*x+z=x+x := by
    rw [hz,ac x z,← aa] at e
    exact cancelAdd (x:=x) (by rw [ac x,ac x (x+x)]; exact e)
  have eq : (x+x)*z = 1*z := by
    rw [leftUnit,dist]
    apply cancelAdd (x:=x*x+x*x)
    rw [aux,aa (x*x),← aa (x*x) (x*z),mul,← aa,ac (x*x) x,aa,mul]
  have t := cancelMul z eq
  right
  apply cancelMul (two A)
  rw [twiceHalf,mc,show two A = 1+1 from rfl,dist,leftUnit,t]

theorem Laws.calibrate (l : Laws s) (a : Audit s) (sep : s 1 (two A) ≠ 1) :
    s (half A) 1 = half A := by
  have le : (1:A) ≤ two A := plus _ _
  have p := l.order le (refl _)
  rw [l.norm] at p
  have h := (audit_root p (l.audit_iff.mp a)).resolve_left sep
  rw [l.reduce le] at h
  exact h

/-- Calibration at one factor determines the entire scale. -/
theorem Laws.rigid (l : Laws s) (c : s (half A) 1 = half A) (a : x ≤ 1) :
    s x 1 = x := by
  have fix (k : Nat) : s (it (half A) k) 1 = it (half A) k := by
    rw [l.power halfLe,c]
  have both (n : Nat) :
      it (s x 1) n ≤ two A * it x n ∧ it x n ≤ two A * it (s x 1) n := by
    obtain ⟨k,u,v⟩ := bracket (itLe a n)
    have u' := l.order u (itLe halfLe k)
    have v' := l.order v (itLe a n)
    rw [fix,l.power a] at u' v'
    exact ⟨twiceBound u' v,twiceBound u v'⟩
  exact anti (comparePowers fun n => (both n).1) (comparePowers fun n => (both n).2)

/-- No assumption that a joint optimal bill equals a sum for arbitrary tasks. -/
theorem unique_score (l : Laws s) (a : Audit s) (sep : s 1 (two A) ≠ 1)
    (h : x ≤ y) : s x y = x/y := by
  rw [l.reduce h]
  exact l.rigid (l.calibrate a sep) (div_le_one h)

/-- Even without a nondegeneracy requirement, the only other case is flat. -/
theorem dichotomy (l : Laws s) (a : Audit s) :
    (∀ x y, x ≤ y → s x y = x/y) ∨ (∀ x y, x ≤ y → s x y = 1) := by
  by_cases sep : s 1 (two A) = 1
  · right
    have le : (1:A) ≤ two A := plus _ _
    rw [l.reduce le] at sep
    intro u v h
    obtain ⟨n,hn⟩ := geom _ halfLt (u/v)
    have p := l.order hn (div_le_one h)
    have q := l.order (div_le_one h) (refl _)
    rw [l.power halfLe,show s (half A) 1=1 from sep,itOne] at p
    rw [l.norm] at q
    rw [l.reduce h]
    exact anti q p
  · exact Or.inl fun _ _ h => unique_score l a sep h

/-- Consistency witnesses and a negative control. -/
def ratio (x y : A) := x/y
def square (x y : A) := x/y*(x/y)

theorem ratioLaws : Laws (ratio (A:=A)) where
  norm x := cancelMul x (by rw [ratio,quotient,leftUnit])
  order {x y b} h _ := (scale b).mp (by simp only [ratio,quotient]; exact h)
  units {a b} r _ := cancelMul (b*r) (by rw [ratio,ratio,quotient,← ma,quotient])
  chain {a b c} _ _ := cancelMul c (by simp only [ratio,ma,quotient])

theorem ratioAudit : Audit (ratio (A:=A)) := by
  apply ratioLaws.audit_iff.mpr
  change half A * half A + half A * half A + 1 = half A + half A + half A
  have he : half A + half A = 1 := by
    have t := twiceHalf (A:=A)
    rw [mc,show two A=1+1 from rfl,dist,leftUnit] at t
    exact t
  rw [← dist,he,leftUnit,ac]

theorem ratioSeparates : ratio 1 (two A) ≠ 1 :=
  fun e => halfLt (A:=A) (by change half A=1 at e; rw [e]; exact refl _)

theorem squareLaws : Laws (square (A:=A)) where
  norm x := by change ratio x x * ratio x x=1; rw [ratioLaws.norm,unit]
  order {x y b} h h' := by
    have i := ratioLaws.order h h'
    exact Qty.trans ((scale _).mpr i) ((leftScale _).mpr i)
  units {a b} r h := by
    change ratio (a*r) (b*r) * ratio (a*r) (b*r) = ratio a b * ratio a b
    rw [ratioLaws.units r h]
  chain {a b c} h h' := by
    change ratio a c * ratio a c = (ratio a b * ratio a b)*(ratio b c * ratio b c)
    rw [ratioLaws.chain h h',ma,← ma (ratio b c),mc (ratio b c) (ratio a b),ma,ma]

theorem squareSeparates : square 1 (two A) ≠ 1 := by
  intro e
  change half A * half A = 1 at e
  have h := (scale (half A)).mpr (halfLe (A:=A))
  rw [e,leftUnit] at h
  exact halfLt h

theorem squareFails : ¬ Audit (square (A:=A)) := by
  intro a
  have e := unique_score squareLaws a squareSeparates (show (1:A) ≤ two A from plus _ _)
  change half A * half A = half A at e
  exact ratioSeparates (A:=A) (cancelMul (half A) (by rw [leftUnit]; exact e))

theorem flatLaws : Laws (fun (_ _ : A) => (1:A)) where
  norm _ := rfl
  order _ _ := refl _
  units _ _ := rfl
  chain _ _ := (unit _).symm

theorem flatAudit : Audit (fun (_ _ : A) => (1:A)) := rfl

/-- A fixed nonconstant score orders all valid pairs before any Audit.
Prove strictness by taking powers of a hypothetical tie. -/
theorem Laws.order_only (l : Laws s) (sep : s 1 (two A) ≠ 1)
    {a b c d : A} (ab : a ≤ b) (cd : c ≤ d) :
    s a b ≤ s c d ↔ a/b ≤ c/d := by
  rw [l.reduce ab,l.reduce cd]
  have ac' := div_le_one ab
  have cc' := div_le_one cd
  refine ⟨fun h => ?_, fun h => l.order h cc'⟩
  apply Classical.byContradiction
  intro no
  let w := (c/d) / (a/b)
  have lt : ¬ 1 ≤ w := by
    intro h'
    have hw := (scale (a/b)).mpr h'
    rw [leftUnit,show w * (a/b) = c/d from quotient _ _] at hw
    exact no hw
  have le := (total w 1).resolve_right lt
  have eq : s w 1 = 1 := by
    have k := l.prod le ac'
    rw [show w * (a/b) = c/d from quotient _ _] at k
    rw [k] at h
    have u := l.order le (refl _)
    rw [l.norm] at u
    exact anti u ((scale (s (a/b) 1)).mp (by rw [leftUnit]; exact h))
  obtain ⟨n,hn⟩ := geom _ lt (half A)
  have j := l.order hn halfLe
  have k := l.order halfLe (refl _)
  rw [l.power le,eq,itOne] at j
  rw [l.norm] at k
  apply sep
  rw [l.reduce (show (1:A) ≤ two A from plus _ _)]
  exact anti k j

/-- Given separation, the packet equality is *equivalent* to setting the
score at double cost to one half. It supplies cardinal information. -/
theorem Laws.audit_iff_half (l : Laws s) (sep : s 1 (two A) ≠ 1) :
    Audit s ↔ s 1 (two A) = half A := by
  have h : (1:A) ≤ two A := plus _ _
  constructor
  · intro a
    rw [l.reduce h]
    exact l.calibrate a sep
  · intro e
    apply l.audit_iff.mpr
    dsimp only
    rw [e]
    exact ratioLaws.audit_iff.mp (ratioAudit (A:=A))

end MPIRepresentation

/-! A concrete model of every scalar hypothesis. Fractions use arbitrary
positive representatives. This keeps the formal result non-vacuous in Std. -/
namespace MPIRepresentation.Positive

structure Rep where
  n : Nat
  d : Nat
  hn : 0 < n
  hd : 0 < d

def le (x y : Rep) := x.n*y.d ≤ y.n*x.d
def eqv (x y : Rep) := x.n*y.d = y.n*x.d

theorem leTrans {x y z : Rep} (h : le x y) (g : le y z) : le x z := by
  apply Nat.le_of_mul_le_mul_right (c:=y.d) (hc:=y.hd)
  calc
    _ = x.n*y.d*z.d := by ac_rfl
    _ ≤ y.n*x.d*z.d := Nat.mul_le_mul_right _ h
    _ = y.n*z.d*x.d := by ac_rfl
    _ ≤ z.n*y.d*x.d := Nat.mul_le_mul_right _ g
    _ = _ := by ac_rfl

theorem eqTrans {x y z : Rep} (h : eqv x y) (g : eqv y z) : eqv x z :=
  Nat.le_antisymm (leTrans (y:=y) (Nat.le_of_eq h) (Nat.le_of_eq g))
    (leTrans (x:=z) (y:=y) (z:=x) (Nat.le_of_eq (Eq.symm g)) (Nat.le_of_eq (Eq.symm h)))

instance rel : Setoid Rep where
  r := eqv
  iseqv := ⟨fun _ => rfl,fun e => Eq.symm e,eqTrans⟩

abbrev Q := Quotient rel
def mk (x : Rep) : Q := Quotient.mk rel x

def prod (x y : Rep) : Rep := ⟨x.n*y.n,x.d*y.d,Nat.mul_pos x.hn y.hn,Nat.mul_pos x.hd y.hd⟩
def inv (x : Rep) : Rep := ⟨x.d,x.n,x.hd,x.hn⟩
def sum (x y : Rep) : Rep :=
  ⟨x.n*y.d+y.n*x.d,x.d*y.d,Nat.add_pos_left (Nat.mul_pos x.hn y.hd) _,Nat.mul_pos x.hd y.hd⟩

theorem prodEq (x y a b : Rep) (h : x ≈ a) (g : y ≈ b) : mk (prod x y) = mk (prod a b) := by
  apply Quotient.sound
  change x.n*a.d = a.n*x.d at h
  change y.n*b.d = b.n*y.d at g
  change x.n*y.n*(a.d*b.d) = a.n*b.n*(x.d*y.d)
  calc
    _ = (x.n*a.d)*(y.n*b.d) := by ac_rfl
    _ = _ := by rw [h,g]; ac_rfl

theorem sumEq (x y a b : Rep) (h : x ≈ a) (g : y ≈ b) : mk (sum x y) = mk (sum a b) := by
  apply Quotient.sound
  change x.n*a.d = a.n*x.d at h
  change y.n*b.d = b.n*y.d at g
  change (x.n*y.d+y.n*x.d)*(a.d*b.d) = (a.n*b.d+b.n*a.d)*(x.d*y.d)
  rw [Nat.add_mul,Nat.add_mul]
  calc
    _ = (x.n*a.d)*(y.d*b.d)+(y.n*b.d)*(x.d*a.d) := by ac_rfl
    _ = _ := by rw [h,g]; ac_rfl

def one : Rep := ⟨1,1,by decide,by decide⟩
instance : OfNat Q 1 := ⟨mk one⟩
instance : Mul Q := ⟨Quotient.lift₂ (fun a b => mk (prod a b)) prodEq⟩
instance : Add Q := ⟨Quotient.lift₂ (fun a b => mk (sum a b)) sumEq⟩
instance : Div Q := ⟨fun x y => x * Quotient.lift (fun a => mk (inv a)) (by
  intro a b h
  apply Quotient.sound
  change a.n*b.d=b.n*a.d at h
  change a.d*b.n=b.d*a.n
  rw [Nat.mul_comm,← h,Nat.mul_comm]) y⟩
instance : LE Q := ⟨Quotient.lift₂ le (by
  intro a b x y h g
  have ax : le a x := Nat.le_of_eq h
  have by' : le b y := Nat.le_of_eq g
  have xa : le x a := Nat.le_of_eq (Eq.symm h)
  have yb : le y b := Nat.le_of_eq (Eq.symm g)
  exact propext ⟨fun w => leTrans xa (leTrans w by'), fun w => leTrans ax (leTrans w yb)⟩)⟩

theorem bernoulli {a b : Nat} (h : a < b) (n : Nat) :
    (a+n)*a^n ≤ a*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_right b ih)
    rw [Nat.mul_right_comm (a+n),Nat.add_succ, Nat.mul_right_comm (a+n).succ,
      Nat.succ_mul]
    have aux : (a+n)*a + a ≤ (a+n)*b := by
      apply Nat.le_trans _ (Nat.mul_le_mul_left (a+n) h)
      rw [Nat.mul_succ]
      omega
    exact Nat.mul_le_mul_right _ aux

theorem power (x : Rep) (k : Nat) :
    it (mk x) k = mk ⟨x.n^k,x.d^k,Nat.pow_pos x.hn,Nat.pow_pos x.hd⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [it,ih]; rfl

theorem geometric (x y : Rep) (h : ¬ (1:Q) ≤ mk x) :
    ∃ k, it (mk x) k ≤ mk y := by
  change ¬ 1*x.d ≤ x.n*1 at h
  simp only [Nat.one_mul,Nat.mul_one] at h
  let k := x.n*y.d
  refine ⟨k,?_⟩
  rw [power]
  change x.n^k*y.d ≤ y.n*x.d^k
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ y.hn)
  apply Nat.le_of_mul_le_mul_left (c:=x.n) (hc:=x.hn)
  rw [← Nat.mul_assoc,Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left k x.n))
    (bernoulli (Nat.lt_of_not_le h) k)

theorem gap {x y : Rep} (h : mk x ≤ mk y) (e : mk x ≠ mk y) :
    ∃ z : Q, mk y=mk x+z := by
  have lt : x.n*y.d < y.n*x.d := Nat.lt_of_le_of_ne h (fun g => e (Quotient.sound g))
  let z : Rep := ⟨y.n*x.d-x.n*y.d,x.d*y.d,by omega,Nat.mul_pos x.hd y.hd⟩
  refine ⟨mk z,Quotient.sound ?_⟩
  change y.n*(x.d*(x.d*y.d))=(x.n*(x.d*y.d)+(y.n*x.d-x.n*y.d)*x.d)*y.d
  rw [← Nat.mul_assoc x.n,Nat.mul_right_comm x.n,← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  ac_rfl

theorem addCancel {x y z : Rep} (h : mk x+mk y=mk x+mk z) : mk y=mk z := by
  have a : mk (sum x y) = mk (sum x z) := h
  have b := Quotient.exact a
  change (x.n*y.d+y.n*x.d)*(x.d*z.d)=(x.n*z.d+z.n*x.d)*(x.d*y.d) at b
  rw [Nat.add_mul,Nat.add_mul, show x.n*y.d*(x.d*z.d)=x.n*z.d*(x.d*y.d) by ac_rfl] at b
  have c := Nat.add_left_cancel b
  apply Quotient.sound
  change y.n*z.d=z.n*y.d
  apply Nat.mul_right_cancel (Nat.mul_pos x.hd x.hd)
  calc
    _ = y.n*x.d*(x.d*z.d) := by ac_rfl
    _ = _ := c
    _ = _ := by ac_rfl

instance positiveRationals : Qty Q where
  refl x := Quotient.inductionOn x fun _ => Nat.le_refl _
  trans {x y z} := Quotient.inductionOn₃ x y z fun _ _ _ => leTrans
  anti {x y} := Quotient.inductionOn₂ x y fun _ _ h g => Quotient.sound (Nat.le_antisymm h g)
  total x y := Quotient.inductionOn₂ x y fun _ _ => Nat.le_total _ _
  plus x y := Quotient.inductionOn₂ x y fun a b => by
    change a.n*(a.d*b.d) ≤ (a.n*b.d+b.n*a.d)*a.d
    rw [← Nat.mul_assoc,Nat.mul_right_comm a.n]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  proper x y := Quotient.inductionOn₂ x y fun a b e => by
    have t : mk a = mk (sum a b) := e
    have k := Quotient.exact t
    change a.n*(a.d*b.d) = (a.n*b.d+b.n*a.d)*a.d at k
    rw [← Nat.mul_assoc,Nat.mul_right_comm a.n] at k
    exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos b.hn a.hd))
      (Nat.mul_right_cancel a.hd k)
  diff {x y} := Quotient.inductionOn₂ x y fun _ _ => gap
  ac x y := Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change (a.n*b.d+b.n*a.d)*(b.d*a.d)=(b.n*a.d+a.n*b.d)*(a.d*b.d)
    ac_rfl
  aa x y z := Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change ((a.n*b.d+b.n*a.d)*c.d+c.n*(a.d*b.d))*(a.d*(b.d*c.d)) =
      (a.n*(b.d*c.d)+(b.n*c.d+c.n*b.d)*a.d)*(a.d*b.d*c.d)
    simp only [Nat.add_mul]
    ac_rfl
  cancelAdd {x y z} := Quotient.inductionOn₃ x y z fun _ _ _ => addCancel
  mc x y := Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change a.n*b.n*(b.d*a.d) = b.n*a.n*(a.d*b.d)
    ac_rfl
  ma x y z := Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change a.n*b.n*c.n*(a.d*(b.d*c.d)) = a.n*(b.n*c.n)*(a.d*b.d*c.d)
    ac_rfl
  unit x := Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change a.n*1*a.d=a.n*(a.d*1)
    simp
  dist x y z := Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change (a.n*b.d+b.n*a.d)*c.n*(a.d*c.d*(b.d*c.d)) =
      (a.n*c.n*(b.d*c.d)+b.n*c.n*(a.d*c.d))*(a.d*b.d*c.d)
    simp only [Nat.add_mul]
    ac_rfl
  scale z {x y} := Quotient.inductionOn₃ x y z fun a b c => by
    change a.n*c.n*(b.d*c.d) ≤ b.n*c.n*(a.d*c.d) ↔ a.n*b.d ≤ b.n*a.d
    rw [show a.n*c.n*(b.d*c.d)=a.n*b.d*(c.n*c.d) by ac_rfl,
        show b.n*c.n*(a.d*c.d)=b.n*a.d*(c.n*c.d) by ac_rfl]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.mul_pos c.hn c.hd),
           Nat.mul_le_mul_right _⟩
  quotient x y := Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change a.n*b.d*b.n*a.d=a.n*(a.d*b.n*b.d)
    ac_rfl
  geom x := Quotient.inductionOn x fun a h y => Quotient.inductionOn y fun b => geometric a b h

theorem witness : ∃ s : Q → Q → Q, Laws s ∧ Audit s ∧ s 1 (two Q) ≠ 1 :=
  ⟨ratio,ratioLaws,ratioAudit,ratioSeparates (A:=Q)⟩

end MPIRepresentation.Positive
