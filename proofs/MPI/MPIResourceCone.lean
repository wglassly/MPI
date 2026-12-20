import MPI.MPIFullCost
/-!
# Prices from two operational rates, and the equal-pair full-cost constant
Lean 4.19.0. Use ordered pairs (g,w) of integer rates and clear rational
denominators by common block replication. G is a three-site diagonal bit.
W is the triangle of binary wires. Rates are asymptotic, not single-shot.
The external tensor inputs are the sharp unassisted rates W → 2G and
9G → 4W. The theorem below only assumes them for PURE conversions. No
halfspace description or characterization of mixed conversions is assumed.
-/
set_option autoImplicit false
namespace MPIResourceCone
open MPIFullCost

structure Pack where
  g : Nat
  w : Nat
  deriving DecidableEq, Repr

instance : Add Pack := ⟨fun x y => ⟨x.g+y.g,x.w+y.w⟩⟩
def rep (k : Nat) (x : Pack) : Pack := ⟨k*x.g,k*x.w⟩
def G (i : Nat) : Pack := ⟨i,0⟩
def W (i : Nat) : Pack := ⟨0,i⟩
def pair (x : Pack) : Nat := x.g + 2*x.w
def high (x : Pack) : Nat := 4*x.g + 9*x.w
def endpoint (x y : Pack) : Prop := pair y ≤ pair x ∧ high y ≤ high x
def value (q p : Nat) (x : Pack) : Nat := q*x.g + p*x.w
def Keeps (C : Pack → Pack → Prop) (q p : Nat) : Prop :=
  ∀ x y, C x y → value q p y ≤ value q p x

@[simp] theorem plusG (x y : Pack) : (x+y).g = x.g + y.g := rfl
@[simp] theorem plusW (x y : Pack) : (x+y).w = x.w + y.w := rfl

theorem plusMk (a b c d : Nat) : (Pack.mk a b + Pack.mk c d) = ⟨a+c,b+d⟩ := rfl

/-- Comparisons at closed asymptotic rates. unscale is required only at 4.
All variables count copies and the two pure comparison laws are biconditional. -/
structure Technology (C : Pack → Pack → Prop) : Prop where
  drop {x y : Pack} : y.g ≤ x.g → y.w ≤ x.w → C x y
  comp {x y z : Pack} : C x y → C y z → C x z
  parallel {x y u v : Pack} : C x y → C u v → C (x+u) (y+v)
  unscale {x y : Pack} : C (rep 4 x) (rep 4 y) → C x y
  toG (a b : Nat) : C (W a) (G b) ↔ b ≤ 2*a
  toW (a b : Nat) : C (G a) (W b) ↔ 9*b ≤ 4*a

variable {C : Pack → Pack → Prop} {x y : Pack}
namespace Technology
theorem same (t : Technology C) (x : Pack) : C x x :=
  t.drop (Nat.le_refl _) (Nat.le_refl _)

theorem copies (t : Technology C) (c : C x y) (k : Nat) : C (rep k x) (rep k y) := by
  induction k with
  | zero => simp only [rep,Nat.zero_mul]; exact t.same _
  | succ k ih =>
    have eq (a : Pack) : rep (k+1) a = rep k a + a := by simp [rep,Nat.succ_mul]; rfl
    rw [eq,eq]
    exact t.parallel ih c

theorem split (x : Pack) : x = G x.g + W x.w := by
  cases x; simp [G,W,plusMk]

theorem extract (t : Technology C) (x : Pack) : C x (G (pair x)) := by
  have c := t.parallel (t.same (G x.g)) ((t.toG x.w (2*x.w)).mpr (by omega))
  rw [← split] at c
  simpa [G,pair,plusMk] using c

theorem assemble (t : Technology C) (x : Pack) : C (W (pair x)) (rep 2 x) := by
  have c := t.parallel ((t.toG x.g (2*x.g)).mpr (by omega)) (t.same (W (2*x.w)))
  simpa [G,W,pair,rep,plusMk] using c

theorem highIn (t : Technology C) (x : Pack) : C (G (high x)) (rep 4 x) := by
  have c := t.parallel (t.same (G (4*x.g))) ((t.toW (9*x.w) (4*x.w)).mpr (by omega))
  simpa [G,W,high,rep,plusMk] using c

theorem highOut (t : Technology C) (x : Pack) : C (rep 9 x) (W (high x)) := by
  have c := t.parallel ((t.toW (9*x.g) (4*x.g)).mpr (by omega)) (t.same (W (9*x.w)))
  simpa [G,W,high,rep,plusMk] using c

/-- A violation at either endpoint would beat a pure rate by composition. -/
theorem necessary (t : Technology C) (c : C x y) : endpoint x y := by
  have a := (t.toG _ _).mp (t.comp (t.assemble x) (t.comp (t.copies c 2) (t.extract _)))
  have p := t.copies (t.highIn x) 9
  have e := t.copies (t.highOut y) 4
  have i : C (G (9*high x)) (rep 36 x) := by
    simpa only [G,rep,Nat.mul_zero,← Nat.mul_assoc] using p
  have j : C (rep 36 y) (W (4*high y)) := by
    simpa only [W,rep,Nat.mul_zero,← Nat.mul_assoc] using e
  have b := (t.toW _ _).mp (t.comp i (t.comp (t.copies c 36) j))
  simp only [pair,rep] at a
  unfold endpoint pair
  omega

/-- Construct the mixed conversion by keeping the common part, converting
one surplus and discarding any remainder. -/
theorem sufficient (t : Technology C) (e : endpoint x y) : C x y := by
  unfold endpoint pair high at e
  rcases Nat.le_total y.w x.w with h|h
  · let z : Pack := ⟨x.g,y.w⟩
    have c := t.parallel (t.same z)
      ((t.toG (x.w-y.w) (2*(x.w-y.w))).mpr (by omega))
    have k : z + W (x.w-y.w) = x := by
      change Pack.mk (x.g+0) (y.w+(x.w-y.w)) = x
      rw [Nat.add_zero,Nat.add_sub_of_le h]
    rw [k] at c
    exact t.comp c (t.drop (by simp only [plusG,z,G]; omega)
      (by simp only [plusW,z,G]; omega))
  · let z : Pack := ⟨4*y.g,4*x.w⟩
    have c := t.parallel (t.same z)
      ((t.toW (9*(y.w-x.w)) (4*(y.w-x.w))).mpr (by omega))
    apply t.unscale
    apply t.comp _ (t.comp c _)
    · apply t.drop <;> simp only [rep,plusG,plusW,z,G] <;> omega
    · apply t.drop <;> simp only [rep,plusG,plusW,z,W] <;> omega

theorem closed_cone (t : Technology C) : C x y ↔ endpoint x y :=
  ⟨t.necessary,t.sufficient⟩
end Technology

/-- A non-vacuous operational model of the hypotheses. -/
theorem endpoints_are_consistent : Technology endpoint where
  drop a b := by unfold endpoint pair high; omega
  comp a b := by unfold endpoint at *; omega
  parallel a b := by simp only [endpoint,pair,high,plusG,plusW] at *; omega
  unscale h := by simp only [endpoint,pair,high,rep] at *; omega
  toG a b := by simp only [endpoint,pair,high,G,W]; omega
  toW a b := by simp only [endpoint,pair,high,G,W]; omega

theorem interpolate (a b : Nat) (x : Pack) :
    value (a+4*b) (2*a+9*b) x = a*pair x + b*high x := by
  unfold value pair high
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

/-- EXACT polar. Zero prices allowed. No a priori restrictions on the
exchange rate beyond nonnegativity. Rational prices by denominator clearing. -/
theorem prices (t : Technology C) (q p : Nat) :
    Keeps C q p ↔ 2*q ≤ p ∧ 4*p ≤ 9*q := by
  constructor
  · intro k
    have a := k _ _ ((t.toG 1 2).mpr (by decide))
    have b := k _ _ ((t.toW 9 4).mpr (by decide))
    simp only [value,W,G] at a b
    omega
  · rintro ⟨l,h⟩ x y c
    obtain ⟨u,v⟩ := t.necessary c
    let a := 9*q-4*p
    let b := p-2*q
    have eq (z : Pack) : value q p z = a*pair z + b*high z := by
      have f := interpolate a b z
      rw [show a+4*b=q by unfold a b; omega,show 2*a+9*b=p by unfold a b; omega] at f
      exact f
    rw [eq,eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ u) (Nat.mul_le_mul_left _ v)

/-- A block ratio a/b is feasible precisely when it clears BOTH prices.
For a feasible nontrivial input x this gives the max of the two fractions. -/
theorem radial (t : Technology C) (a b : Nat) :
    C (rep a x) (rep b y) ↔
      b*pair y ≤ a*pair x ∧ b*high y ≤ a*high x := by
  have f (k : Nat) (z : Pack) : pair (rep k z) = k * pair z := by
    simp only [pair,rep,Nat.mul_add]; ac_rfl
  have g (k : Nat) (z : Pack) : high (rep k z) = k * high z := by
    simp only [high,rep,Nat.mul_add]; ac_rfl
  rw [t.closed_cone,endpoint,f,f,g,g]

theorem polar_complete (t : Technology C) :
    C x y ↔ ∀ p q, Keeps C q p → value q p y ≤ value q p x := by
  refine ⟨fun h _ _ k => k _ _ h,?_⟩
  intro h
  have a := h 2 1 ((prices t 1 2).mpr (by decide))
  have b := h 9 4 ((prices t 4 9).mpr (by decide))
  apply t.sufficient
  simpa only [endpoint,pair,high,value,Nat.one_mul] using And.intro a b

/-- The dual price also equals the optimum at an endpoint: y itself
implements y, and no legal input can cost less. -/
theorem price_opt (t : Technology C) (q p : Nat) (k : Keeps C q p) (y : Pack) :
    C y y ∧ ∀ x, C x y → value q p y ≤ value q p x :=
  ⟨t.same y,fun _ e => k _ y e⟩

/-- A planar triangle charges one perimeter to W and half of it to G.
The second price actually distinguishes the conversions below. -/
theorem euclidean_misses (t : Technology C) :
    pair (G 2) = pair (W 1) ∧ C (W 1) (G 2) ∧ ¬ C (G 2) (W 1) ∧
    C (rep 3 (G 3)) (rep 4 (W 1)) ∧
    (∀ a b, C (rep a (G 3)) (rep b (W 1)) → 3*b ≤ 4*a) := by
  refine ⟨rfl,(t.toG 1 2).mpr (by decide),fun c => ?_,t.sufficient (by
    simp only [endpoint,pair,high,rep,G,W]; omega),?_⟩
  · have := (t.toW _ _).mp c
    omega
  · intro a b c
    have h := (radial t _ _).mp c
    simp only [pair,high,G,W] at h
    omega

/-- Bills in units of 1/18 triangle. A cold build needs pair/2
triangles. extra T K is the least additional triangle rate. -/
def build (x : Pack) := 9*pair x
def extra (y x : Pack) := max (9*pair y - 9*pair x) (2*high y - 2*high x)

theorem build_iff (t : Technology C) (x : Pack) (c : Nat) :
    C (W c) (rep 18 x) ↔ build x ≤ c := by
  rw [t.closed_cone]
  simp only [endpoint,pair,high,rep,build,W]; omega

theorem extra_iff (t : Technology C) (y x : Pack) (c : Nat) :
    C (rep 18 x + W c) (rep 18 y) ↔ extra y x ≤ c := by
  rw [t.closed_cone]
  simp only [endpoint,pair,high,rep,extra,W,plusG,plusW]; omega

def ledger : Model Pack where
  B := build
  h := extra
  self k := by unfold extra; omega
  ignore y x := by unfold extra build high pair; omega
  paste z y x := by unfold extra; omega
  cold y x := by unfold build extra; omega

theorem pair_dist (h : pair x = pair y) :
    ledger.d x y = 2 * max (x.w-y.w) (y.w-x.w) := by
  change max (extra x y) (extra y x) = _
  unfold extra high pair at *
  omega

theorem pair_cost (h : pair x = pair y) :
    ledger.B x = 9 * pair x ∧ ledger.B y = ledger.B x ∧ 9 * ledger.d x y ≤ ledger.B x := by
  rw [pair_dist h]
  change 9 * pair x = 9 * pair x ∧ 9 * pair y = 9 * pair x ∧ _ ≤ 9 * pair x
  unfold pair at *
  omega

/-- At equal pair capacity the factor-two theorem sharpens to 10/9,
simultaneously over ALL targets in this sector. -/
theorem pair_sharp (h : pair x = pair y) (p : 0 < pair x) :
    (∀ a b, (ledger.Controls x y a b ∧ ledger.Controls y x a b) ↔
      b * (9*pair x + 2*max (x.w-y.w) (y.w-x.w)) ≤ a*(9*pair x)) ∧
    (ledger.Controls x y 10 9 ∧ ledger.Controls y x 10 9) ∧
    (∃ T, (T=x ∨ T=y) ∧ 0 < ledger.B T ∧
      ((ledger.bill x T = ledger.B x ∧ ledger.bill y T = ledger.B x + ledger.d x y) ∨
       (ledger.bill y T = ledger.B x ∧ ledger.bill x T = ledger.B x + ledger.d x y))) := by
  obtain ⟨f,g,k⟩ := pair_cost h
  have pos : 0 < ledger.B x := by omega
  refine ⟨?_,(ledger.exact x y pos g 10 9).mpr (by omega),ledger.attained x y pos g⟩
  intro a b
  rw [ledger.exact x y pos g,pair_dist h,f]

/-- Unbounded conditional gap and the sharp lifetime ratio use the same
resources and the same unit. The worst-case target is K, while W^(n+1)
has strictly positive costs for both conditional programs. -/
theorem family (n : Nat) (hn : 0 < n) :
    let K := W n
    let L := G (2*n)
    let T := W (n+1)
    pair K = pair L ∧
    ledger.B K = 18*n ∧ ledger.B L = 18*n ∧ ledger.d K L = 2*n ∧
    ledger.h T K = 18 ∧ ledger.h T L = 18 + 2*n ∧
    ledger.bill K T = 18*n+18 ∧ ledger.bill L T = 20*n+18 ∧
    0 < ledger.bill K K ∧ 9*ledger.bill L K = 10*ledger.bill K K ∧
    ledger.Controls K L 10 9 ∧ ledger.Controls L K 10 9 := by
  have e : pair (W n) = pair (G (2*n)) := by simp [pair,W,G]
  have k := (pair_sharp e (by simp [pair,W]; omega)).2.1
  refine ⟨e,?_,?_,?_,?_,?_,?_,?_,?_,?_,k⟩ <;>
    simp only [Model.d,Model.bill,ledger,build,extra,pair,high,W,G] <;> omega

theorem unbounded (k : Nat) :
    ∃ K L T, pair K = pair L ∧ ledger.B K = ledger.B L ∧
      0 < ledger.h T K ∧ k*ledger.h T K < ledger.h T L ∧
      0 < ledger.bill K K ∧ 9*ledger.bill L K = 10*ledger.bill K K ∧
      ledger.Controls K L 10 9 ∧ ledger.Controls L K 10 9 := by
  let n := 9*k+1
  obtain ⟨e,h,g,_,i,j,_,_,p,z,u,v⟩ := family n (by unfold n; omega)
  refine ⟨W n,G (2*n),W (n+1),?_⟩
  exact ⟨e,h.trans g.symm,by rw [i]; decide,by rw [i,j]; unfold n; omega,p,z,u,v⟩

end MPIResourceCone
