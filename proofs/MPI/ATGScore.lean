import MPI.ATGSeparation
import MPI.MPIRepresentation

/-!
# From terminal tests to an identified score and an unidentified resource

Build in MPI with both imports, Lean 4.19.0, Std only. The tensor supply is
chosen once before the order is revealed. The exact model charges added
wires at whole-bit thresholds, with free local rows and finite dispatch.
One resource is common and one sparse. They are alternatives within ONE
policy class, with the same setup tariff and the same denominator convention.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1100
set_option maxRecDepth 3400
set_option maxHeartbeats 1200000
namespace ATGScore
open ATGSeparation
open ATGSeparation.Scalars
variable {A B R : Type} [Scalars R] {P : Form A R} {b m n r d q : Nat}

/-- A factorization of the identity gives a slice cover of the diagonal. -/
theorem identity_rank {u v : Fin r → Fin m → R}
    (e : ∀ i j, delta R i j = dot (u i) (v j)) : r ≤ m := by
  have rank : XRank (target R r) m := by
    refine ⟨fun a i => u i a, fun a j k => delta R j k * v j a, ?_⟩
    intro i j k
    by_cases h : j = k
    · subst k
      simp only [delta,if_true,om]
      have h' := e i j
      simpa [target,delta,dot] using h'
    · have hz (a : Fin m) : u i a * (delta R j k * v j a) = 0 := by
        rw [delta,if_neg h,zm,mz]
      simp only [hz,total_zero,target]
      split
      · exact (h ‹i = j ∧ j = k›.2).elim
      · rfl
  exact diagonal_bound rank.cover (target_diag _)

/-- Identity workload of size b*m given a supplied matrix of rank m. -/
theorem pair_exact (hs : rot P = P) (h : XRank P m) (f : Full P m)
    (hm : 0 < m) (t : Nat) :
    Minimum (fun i => PairAt P (@delta (2^t*m) R _) (2^i)) t := by
  constructor
  · apply (pair_iff hs h f _ _).mpr
    refine ⟨Nat.two_pow_pos _,delta R,delta R,?_⟩
    intro i j
    unfold dot
    rw [pick]
    simp only [delta]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij,Ne.symm hij]
  · intro i hi
    obtain ⟨_,u,v,e⟩ := (pair_iff hs h f _ _).mp hi
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right (identity_rank (u:=u) (v:=v) e) hm)

/-- The calibration targets really have optima 1,2,4 and a common paid
implementation budget of four. Padding means purchasing width 16 and
restricting to the required submatrix. -/
theorem packet (R : Type) [Scalars R] (t : Nat) (h : t ≤ 4) :
    Minimum (fun i => PairAt (unitForm R) (@delta (2^t) R _) (2^i)) t ∧
    ∃ (u v : Fin (2^t) → Fin (2^4) → R), ∀ i j,
      delta R i j = dot (u i) (v j) := by
  constructor
  · have e := pair_exact (R:=R) unit_sym unit_rank unit_full (by decide) t
    rw [Nat.mul_one] at e
    exact e
  · have e := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    refine ⟨fun i => delta R (Fin.castLE e i),fun j => delta R (Fin.castLE e j),?_⟩
    intro i j
    unfold dot
    rw [pick]
    have eq : Fin.castLE e j = Fin.castLE e i ↔ i=j :=
      ⟨fun k => Fin.ext (congrArg (@Fin.val (2^4)) k.symm),fun k => by rw [k]⟩
    simp only [delta,eq]

theorem same_output_size :
    (2^1 * 2^1 * 2^4 : Nat) = 2^2 * 2^2 * 2^2 := by decide

/-- With capacity below four, at most one genuinely new wire is possible.
Even after rotations and arbitrary free maps one cut stays small. -/
theorem small_capacity {T : Form B R} (p : Paid P T b)
    (hs : rot P=P) (h : XRank P m) (hb : b < 4) :
    ∃ u v w, Ranks T u v w ∧ (u ≤ m ∨ v ≤ m ∨ w ≤ m) := by
  induction p with
  | start => exact ⟨m,m,m,⟨h,by rwa [hs],by rwa [hs,hs]⟩,Or.inl (Nat.le_refl _)⟩
  | cycle _ ih =>
    obtain ⟨a,c,e,hr,t⟩ := ih hb
    exact ⟨_,_,_,hr.cycle,by omega⟩
  | maps u v w _ ih =>
    obtain ⟨_,_,_,hr,t⟩ := ih hb
    exact ⟨_,_,_,hr.maps u v w,t⟩
  | @wire _ _ b r hr g ih =>
    by_cases e : r=1
    · subst r
      rw [Nat.one_mul] at hb
      obtain ⟨a,c,f,rk,t⟩ := ih hb
      exact ⟨_,_,_,rk.wire 1,by simpa only [Nat.one_mul] using t⟩
    · have l : b ≤ 1 := by
        have := Nat.mul_le_mul_right b (show 2 ≤ r by omega)
        omega
      obtain ⟨_,_,_,rk,t,_,_⟩ := paid_ranks g hs h
      exact ⟨_,_,_,rk.wire r,Or.inl (Nat.le_trans t
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right m l))⟩

theorem min_capacity (hs : rot P = P) (h : XRank P m) (hr : m < r)
    (p : Paid P (target R r) b) : 4 ≤ b := by
  apply Nat.le_of_not_lt
  intro hb
  obtain ⟨_,_,_,rk,e⟩ := small_capacity p hs h hb
  have hd := target_diag (R:=R) r
  have x := diagonal_bound rk.x.cover hd
  have y := diagonal_bound rk.y.cover hd.cycle
  have z := diagonal_bound rk.z.cover hd.cycle.cycle
  omega

/-- Two wires with an equality check at the central site extend a
three-site diagonal by an independent shared label of width r. -/
theorem extend_wire (hs : rot P=P) (f : Full P m) (hr : 0 < r) :
    Paid P (D r P) (r*r) := by
  obtain ⟨_,o,ho⟩ := f
  have hy (x z : A) : P x o z = 0 := by
    have t : P x o z = P z x o := congrFun (congrFun (congrFun hs x) o) z |>.symm
    rw [t,ho]
  let u := fun (x : Fin r → A) (_ : Fin (r+1)) => cons o x
  let v := fun (y : Fin r → A) => cons (fun _ : Fin (r+1) => o)
    (fun j : Fin r => cons o (fun i : Fin r => if i=j then y i else o))
  let w := fun (z : Fin r → A) => cons (fun _ : Fin (r+1) => o)
    (fun j : Fin r => fun _ : Fin (r+1) => z j)
  let Q := edge r (rot (edge r P))
  have eq : pull Q u v w = D r P := by
    funext x y z
    simp only [pull,Q,rot,edge,u,v,w,cons_z,cons_s,D]
    apply sumEq
    intro j
    have rotP (a b c : A) : P c a b = P a b c :=
      congrFun (congrFun (congrFun hs a) b) c
    simp only [rotP (x _) (if _ then _ else _) (z _)]
    rw [single_entry j]
    · simp
    · intro i hi; simp [hi,hy]
  have p : Paid P Q (r*(r*1)) := .wire hr (.cycle (.wire hr .start))
  rw [Nat.mul_one] at p
  rw [← eq]
  exact .maps u v w p

theorem extend_full (f : TripleFull P m) (r : Nat) : TripleFull (D r P) (r*m) := by
  obtain ⟨a,ha⟩ := f
  obtain ⟨I,e⟩ := blocks (R:=R) r m
  refine ⟨fun x i => a (fun j => x (I i j)),?_⟩
  intro x y z
  rw [e (fun i => x i * (y i * z i))]
  simp only [D,ha]

theorem from_full (f : TripleFull P r) : Paid P (target R r) 1 := by
  obtain ⟨a,h⟩ := f
  let u := fun i => a (delta R i)
  have eq : pull P u u u = target R r := by
    funext i j k
    simp only [pull,u,h,pick]
    exact cast_delta (Nat.le_refl r) i j k
  exact eq ▸ (Paid.maps u u u (.start : Paid P _ 1))

theorem common_exact (R : Type) [Scalars R] (d n : Nat) (hd : 0 < d) :
    Minimum (ThreeAt (common R d n) (2*d^n)) 2 := by
  have p := extend_wire (common_sym (R:=R) d n) (common_full ..) (show 0 < 2 by decide)
  have g := p.compose (from_full (extend_full (common_triple ..) 2))
  refine ⟨⟨_,g,by decide⟩,?_⟩
  rintro i ⟨b,h,e⟩
  have hn : 0 < d^n := Nat.pow_pos hd
  have hb := min_capacity (common_sym ..) (common_x ..) (by omega) h
  exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (Nat.le_trans hb e)

/-- Exact input for the rate calculation. The log-free capacity certificate
also applies before rounding. -/
theorem sparse_capacity (p : Paid (sparse R q n) (target R (2*(q+1)^n)) b) :
    8 * (q+1)^n ≤ 27^n * b^2 := by
  have e := price_bound p
  rw [Nat.mul_pow,Nat.mul_pow b] at e
  apply Nat.le_of_mul_le_mul_right (c:=((q+1)^n)^2) (hc:=Nat.pow_pos (Nat.pow_pos (by omega)))
  have aux : (3^n)^3 = 27^n := by
    rw [← Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul]
  rw [aux,← Nat.mul_assoc (27^n),Nat.pow_succ ((q+1)^n) 2, Nat.mul_comm (((q+1)^n)^2)] at e
  rw [Nat.mul_assoc 8]
  exact Nat.le_trans e (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ q) n) 2))

abbrev alphabet : Nat := 65536
abbrev width (n : Nat) : Nat := 2 * alphabet^n
abbrev C (R : Type) [Scalars R] (n : Nat) := common R alphabet n
abbrev Ulib (R : Type) [Scalars R] (n : Nat) := sparse R 65535 n

/-- A slack exponent w can absorb the number of summands and the
analytic loss. All numerical comparisons use exact natural arithmetic. -/
theorem rate_with_slack {v w : Nat} (hn : 0 < n)
    (h : 2^3 * (2^16)^n ≤ 27^n * (2^v)^2 * 2^w) :
    600 + 2249*n < 400*v + 200*w := by
  have h' := Nat.pow_le_pow_left h 200
  have base : (27:Nat)^200 < 2^951 := by decide
  have lt := Nat.pow_lt_pow_left base (Nat.ne_of_gt hn)
  have inc := Nat.mul_lt_mul_of_pos_right lt
    (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos v) (n:=2))
      (Nat.two_pow_pos w)) (n:=200))
  rw [Nat.mul_assoc (27^n),Nat.mul_pow,Nat.mul_pow (27^n),← Nat.pow_mul 27,
      Nat.mul_comm n 200,Nat.pow_mul 27] at h'
  have cmp := Nat.lt_of_le_of_lt h' inc
  simp only [← Nat.pow_mul,← Nat.pow_add] at cmp
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega

/-- A strict linear bound certified with small integers, independent of logs. -/
theorem sparse_rate (hn : 0 < n) {v : Nat} (p : ThreeAt (Ulib R n) (width n) v) :
    600 + 2249*n < 400*v := by
  obtain ⟨b,p,e⟩ := p
  have h : 2^3 * (2^16)^n ≤ 27^n * (2^v)^2 :=
    Nat.le_trans (sparse_capacity (q:=65535) p)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2))
  have t := rate_with_slack (w:=0) (v:=v) hn (by simpa using h)
  omega

theorem sparse_opt (R : Type) [Scalars R] (n : Nat) (hn : 0 < n) :
    ∃ v, Minimum (ThreeAt (Ulib R n) (width n)) v ∧
      600+2249*n < 400*v ∧ v ≤ 2+32*n := by
  have hr : 0 < width n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have t := sparse_finite (R:=R) 65534 n hr
  obtain ⟨v,h⟩ := cost_exists t
  refine ⟨v,h,sparse_rate hn h.1,h.2 _ ⟨_,t,?_⟩⟩
  have eq : width n = 2^(1+16*n) := by rw [Nat.pow_add,Nat.pow_mul]
  rw [eq,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


/-- A program fixes one resource, one response for each of two possible
orders, and pays setup F once. Neither order can be omitted. The integer
bill is the expected bill times (a+b), including masses equal to zero. -/
def Bills (P : Form A R) (r F a b bill : Nat) : Prop :=
  ∃ i j, PairAt P (@delta r R _) (2^i) ∧ ThreeAt P r j ∧ bill = (a+b)*F+a*i+b*j

def tab (F a b j : Nat) := (a+b)*F+a+b*j

theorem tab_opt {F a b v : Nat}
    (p : Minimum (fun i => PairAt P (@delta r R _) (2^i)) 1)
    (t : Minimum (ThreeAt P r) v) :
    Minimum (Bills P r F a b) (tab F a b v) := by
  refine ⟨⟨1,v,p.1,t.1,by rw [tab,Nat.mul_one]⟩,?_⟩
  rintro z ⟨i,j,h,g,rfl⟩
  have e := Nat.mul_le_mul_left a (p.2 i h)
  rw [Nat.mul_one] at e
  exact Nat.add_le_add (Nat.add_le_add_left e _) (Nat.mul_le_mul_left _ (t.2 j g))

def Menu (R : Type) [Scalars R] (n F a b z : Nat) : Prop :=
  Bills (C R n) (width n) F a b z ∨ Bills (Ulib R n) (width n) F a b z

theorem menu_min {F a b v : Nat}
    (p : Minimum (Bills (C R n) (width n) F a b) (tab F a b 2))
    (q : Minimum (Bills (Ulib R n) (width n) F a b) (tab F a b v))
    (h : 2 ≤ v) :
    Minimum (Menu R n F a b) (tab F a b 2) := by
  refine ⟨Or.inl p.1,?_⟩
  rintro z (e|e)
  · exact p.2 z e
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left b h) _) (q.2 z e)

structure Experiment (R : Type) [Scalars R] (n v : Nat) : Prop where
  pairs : ∀ (X Y : Type) (T : X → Y → R) (cost : Nat),
    PairAt (C R n) T cost ↔ PairAt (Ulib R n) T cost
  pairC : Minimum (fun i => PairAt (C R n) (@delta (width n) R _) (2^i)) 1
  pairU : Minimum (fun i => PairAt (Ulib R n) (@delta (width n) R _) (2^i)) 1
  triC : Minimum (ThreeAt (C R n) (width n)) 2
  triU : Minimum (ThreeAt (Ulib R n) (width n)) v
  rate : 600 + 2249*n < 400*v
  cap : v ≤ 2 + 32*n

theorem experiment (R : Type) [Scalars R] (n : Nat) (hn : 0 < n) :
    ∃ v, Experiment R n v := by
  obtain ⟨v,t,h,g⟩ := sparse_opt R n hn
  have p := pair_exact (common_sym (R:=R) alphabet n) (common_x ..) (common_full ..)
    (Nat.pow_pos (by decide)) 1
  exact ⟨v,fun _ _ T c => all_pairs 65534 n T c,p,
    (pair_minima 65534 n _ 1).mp p,common_exact R alphabet n (by decide),t,h,g⟩

variable {v : Nat}

theorem Experiment.opt (e : Experiment R n v) (F a b : Nat) :
    Minimum (Bills (C R n) (width n) F a b) (tab F a b 2) ∧
    Minimum (Bills (Ulib R n) (width n) F a b) (tab F a b v) ∧
    Minimum (Menu R n F a b) (tab F a b 2) := by
  have g := e.rate
  have c := tab_opt (F:=F) (a:=a) (b:=b) e.pairC e.triC
  have u := tab_opt (F:=F) (a:=a) (b:=b) e.pairU e.triU
  exact ⟨c,u,menu_min c u (by omega)⟩

/-- Excess relative to the reference bill controls the odds of inefficiency.
This two-sided estimate also holds when frequency and setup vary with n. -/
theorem Experiment.odds (e : Experiment R n v) (F a b : Nat) :
    tab F a b 2 + 5*n*b ≤ tab F a b v ∧
    tab F a b v ≤ tab F a b 2 + 32*n*b := by
  have r := e.rate
  have lo := Nat.mul_le_mul_left b (show 2+5*n ≤ v by omega)
  have hi := Nat.mul_le_mul_left b e.cap
  rw [Nat.mul_add, Nat.mul_comm b (5*n)] at lo
  rw [Nat.mul_add, Nat.mul_comm b (32*n)] at hi
  unfold tab
  omega

/-- If a supplied tensor can be built from the scalar by exactly the
same primitive purchases, any through-plan compiles into a cold plan.
A route bypassing the acquisition must still be admissible to get equality. -/
def BuyOrBypass (P : Form A R) (r k : Nat) : Prop :=
  ThreeAt (unitForm R) r k ∨
    ∃ a b, Paid (unitForm R) P a ∧ Paid P (target R r) b ∧ b*a ≤ 2^k

theorem bypass (P : Form A R) (r k : Nat) :
    BuyOrBypass P r k ↔ ThreeAt (unitForm R) r k := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨a,b,p,t,e⟩)
  · exact h
  · exact ⟨_,p.compose t,e⟩

/-- Error extension. The analytic certificate is an explicit hypothesis.
In contrast with the old 15n-bit demand, the target now has 16n+1 bits. -/
theorem transfer_extra {t loss : Nat} {Z : Form (Fin (2*(q+1)^n)) R}
    (hq : 0 < q) (cert : WireCertificate Z loss) (p : SumOf (sparse R q n) Z t b) :
    8 * (q+1)^n ≤ 27^n * b^2 * t^3 * loss := by
  have e := cert _ _ ((sparse_wires hq n).substitute p)
  apply Nat.le_of_mul_le_mul_right (c:=((q+1)^n)^2) (hc:=Nat.pow_pos (Nat.pow_pos (by omega)))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow b] at e
  have aux : (3^n)^3 = 27^n := by rw [← Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul]
  rw [aux,Nat.pow_succ ((q+1)^n) 2] at e
  have le := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ q) n) 2
  have step : 8 * (q+1)^n * ((q+1)^n)^2 ≤ (t^3*27^n)*(b^2*(q^n)^2)*loss := by
    rw [Nat.mul_assoc 8, Nat.mul_comm ((q+1)^n)]
    exact e
  refine Nat.le_trans step ?_
  · have g := Nat.mul_le_mul_left (27^n*b^2*t^3*loss) le
    apply Nat.le_trans _ g
    exact Nat.le_of_eq (by ac_rfl)

/-- Every permitted sparse response must have a certificate. In this
interface t^3 times the loss is at most 2^n. The ATG two-error estimate
supplies this eventually for subexponentially many terms and loss 2^o(n). -/
def Certified (R : Type) [Scalars R] (n v : Nat) : Prop :=
  ∃ (Z : Form (Fin (width n)) R) (t loss : Nat),
    SumOf (Ulib R n) Z t (2^v) ∧ WireCertificate Z loss ∧ t^3*loss ≤ 2^n

theorem exact_cert (p : ThreeAt (Ulib R n) (width n) v) : Certified R n v := by
  obtain ⟨b,p,h⟩ := p
  exact ⟨_,1,1,.atom p h,diagonal_certificate (target_diag _),
    by simpa only [Nat.one_pow,Nat.one_mul] using Nat.two_pow_pos n⟩

theorem cert_rate (hn : 0 < n) (p : Certified R n v) : 600+2049*n < 400*v := by
  obtain ⟨Z,t,loss,g,c,h⟩ := p
  have a := transfer_extra (q:=65535) (n:=n) (by decide) c g
  rw [Nat.mul_assoc _ (t^3) loss] at a
  have z := rate_with_slack (v:=v) (w:=n) hn
    (Nat.le_trans a (Nat.mul_le_mul_left _ h))
  omega

/-- Fair-order bill multiplied by two. The two-site order remains exact.
The three-site order can now have an arbitrary admissible error test. -/
def Fair (P : Form A R) (n : Nat) (ok : Nat → Prop) (z : Nat) : Prop :=
  ∃ i j, PairAt P (@delta (width n) R _) (2^i) ∧ ok j ∧ z=i+j

theorem fair_min {ok : Nat → Prop} (p : Minimum
    (fun i => PairAt P (@delta (width n) R _) (2^i)) 1) (q : Minimum ok v) :
    Minimum (Fair P n ok) (1+v) := by
  refine ⟨⟨1,v,p.1,q.1,rfl⟩,?_⟩
  rintro z ⟨i,j,g,h,rfl⟩
  exact Nat.add_le_add (p.2 i g) (q.2 j h)

/-! The interface to positive scores. The order embedding below uses the
successor representation so that no scalar zero or division by zero occurs. -/
section Scoring
open MPIRepresentation
variable {V : Type} [Qty V]

/-- ticks V k is the positive bill for k+1 unit charges. -/
def ticks (V : Type) [Qty V] : Nat → V
  | 0 => 1
  | n+1 => ticks V n + 1

theorem ticks_le {a b : Nat} (h : a ≤ b) : ticks V a ≤ ticks V b := by
  induction h with
  | refl => exact Qty.refl _
  | step _ ih => exact Qty.trans ih (Qty.plus _ _)

theorem ticks_lt {a b : Nat} (h : a < b) : ¬ ticks V b ≤ ticks V a := by
  intro le
  have t : ticks V (a+1) ≤ ticks V a := Qty.trans (ticks_le h) le
  exact Qty.proper (ticks V a) 1 (Qty.anti (Qty.plus _ _) t)

theorem ticks_add (a b : Nat) : ticks V a + ticks V b = ticks V (a+(b+1)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change ticks V a + (ticks V b + 1) = _
    rw [← Qty.aa,ih]
    rfl

theorem times_three (k : Nat) :
    ticks V k * ticks V 2 = ticks V (3*k+2) := by
  rw [Qty.mc]
  change ((1:V)+1+1)*ticks V k = _
  rw [Qty.dist,Qty.dist,leftUnit,ticks_add,ticks_add]
  exact congrArg (ticks V) (by omega)

theorem Experiment.score {s : V → V → V} (e : Experiment R n v)
    (l : Laws s) (audit : Audit s) (sep : s 1 (two V) ≠ 1)
    (F a b : Nat) (hm : 0 < a+b) :
    let u := ticks V (tab F a b 2 - 1)
    let w := ticks V (tab F a b v - 1)
    s u u = 1 ∧ s u w = u/w ∧ 0 < tab F a b 2 ∧ tab F a b 2 ≤ tab F a b v := by
  have g := e.rate
  have h := Nat.mul_le_mul_left b (show 2 ≤ v by omega)
  have le : tab F a b 2 ≤ tab F a b v := Nat.add_le_add_left h _
  exact ⟨l.norm _,unique_score l audit sep (ticks_le (Nat.sub_le_sub_right le 1)),
    by unfold tab; omega,le⟩

/-- A hidden fair order. The charge pairs are (1,2) and (1,v), so the
unscaled costs are 3/2 and (1+v)/2. The common reference is optimal in
the union of both program classes. The sparse score is below 1/n. -/
theorem Experiment.fair {s : V → V → V} (e : Experiment R n v)
    (hn : 0 < n) (l : Laws s) (audit : Audit s) (sep : s 1 (two V) ≠ 1) :
    Minimum (Menu R n 0 1 1) 3 ∧
    Minimum (Bills (Ulib R n) (width n) 0 1 1) (1+v) ∧
    s (ticks V 2) (ticks V 2) = 1 ∧
    s (ticks V 2) (ticks V v) = ticks V 2 / ticks V v ∧
    ¬ 1 ≤ ticks V (n-1) * s (ticks V 2) (ticks V v) := by
  obtain ⟨_,p,g⟩ := e.opt 0 1 1
  have r := e.rate
  have eq := unique_score l audit sep (ticks_le (V:=V) (a:=2) (b:=v) (by omega))
  refine ⟨g,by simpa only [tab,Nat.mul_zero,Nat.zero_add,Nat.one_mul] using p,l.norm _,eq,?_⟩
  intro le
  have bad := (Qty.scale (ticks V v)).mpr le
  rw [eq,leftUnit,Qty.ma,Qty.quotient,times_three] at bad
  exact ticks_lt (by omega) bad

/-- Single statement linking all two-site observations to the identified
scores of two policies in one hidden-order experiment. -/
theorem main (R : Type) [Scalars R] (n : Nat) (hn : 0 < n)
    {s : V → V → V} (l : Laws s) (audit : Audit s) (sep : s 1 (two V) ≠ 1) :
    ∃ v, Experiment R n v ∧
      Minimum (Menu R n 0 1 1) 3 ∧
      Minimum (Bills (Ulib R n) (width n) 0 1 1) (1+v) ∧
      s (ticks V 2) (ticks V 2) = 1 ∧
      s (ticks V 2) (ticks V v) = ticks V 2 / ticks V v ∧
      ¬ 1 ≤ ticks V (n-1) * s (ticks V 2) (ticks V v) := by
  obtain ⟨v,e⟩ := experiment R n hn
  exact ⟨v,e,e.fair hn l audit sep⟩
/-- The score separation survives relaxation of the three-site order.
Certify *all* accepted sparse plans. No assumption of a positive three-site
optimum after relaxation is needed for the common supply. -/
theorem robust {s : V → V → V} (l : Laws s) (audit : Audit s)
    (sep : s 1 (two V) ≠ 1) (hn : 0 < n)
    (K L : Nat → Prop)
    (admitK : ∀ j, ThreeAt (C R n) (width n) j → K j)
    (admitL : ∀ j, ThreeAt (Ulib R n) (width n) j → L j)
    (sound : ∀ j, L j → Certified R n j) :
    ∃ u v, u ≤ 2 ∧ 600+2049*n < 400*v ∧
      Minimum (Fair (C R n) n K) (1+u) ∧
      Minimum (Fair (Ulib R n) n L) (1+v) ∧
      Minimum (fun z => Fair (C R n) n K z ∨ Fair (Ulib R n) n L z) (1+u) ∧
      s (ticks V u) (ticks V u) = 1 ∧
      s (ticks V u) (ticks V v) = ticks V u / ticks V v ∧
      ¬ 1 ≤ ticks V (n-1) * s (ticks V u) (ticks V v) := by
  obtain ⟨j,e⟩ := experiment R n hn
  obtain ⟨u,hu⟩ := least (admitK _ e.triC.1)
  obtain ⟨w,hw⟩ := least (admitL j e.triU.1)
  have le := hu.2 2 (admitK _ e.triC.1)
  have rate := cert_rate hn (sound _ hw.1)
  have hc := fair_min e.pairC hu
  have hs := fair_min e.pairU hw
  have eq := unique_score l audit sep (ticks_le (V:=V) (a:=u) (b:=w) (by omega))
  refine ⟨u,w,le,rate,hc,hs,⟨Or.inl hc.1,?_⟩,l.norm _,eq,?_⟩
  · rintro z (h|h)
    · exact hc.2 _ h
    · exact Nat.le_trans (by omega) (hs.2 _ h)
  · intro bad
    have r := (Qty.scale (ticks V w)).mpr bad
    rw [eq,leftUnit,Qty.ma,Qty.quotient] at r
    have h := Qty.trans r ((leftScale _).mpr (ticks_le le))
    rw [times_three] at h
    exact ticks_lt (by omega) h

end Scoring

end ATGScore

namespace ATGScore
open MPIRepresentation
open ATGSeparation

attribute [local instance] ATGSeparation.integers
/-- No open scalar assumptions in this specialization. The menu, both
plans and the separation can all be realized with integer tensors and
positive rational scores. -/
theorem concrete_fair (n : Nat) (hn : 0 < n) :
    ∃ v, Experiment Int n v ∧
      Minimum (Menu Int n 0 1 1) 3 ∧
      Minimum (Bills (Ulib Int n) (width n) 0 1 1) (1+v) ∧
      ¬ (1 : Positive.Q) ≤ ticks Positive.Q (n-1) *
        ratio (ticks Positive.Q 2) (ticks Positive.Q v) := by
  obtain ⟨v,e,h,g,_,_,p⟩ := main Int n hn (V:=Positive.Q)
    ratioLaws ratioAudit (ratioSeparates (A:=Positive.Q))
  exact ⟨v,e,h,g,p⟩

end ATGScore
