import MPI.ATGScore
import MPI.ATGSeparation
import MPI.MPIResourceCone

/-!
# Exact two-output tests of the G/W resource sector

The finite tensor and matrix assertions below use actual row maps in the
v0.12 Paid language. The mixed rate ledger lives at a different scale:
its two operational inputs are the asymptotic conversion theorems.
-/
set_option autoImplicit false
namespace MPIWireTests
open ATGSeparation MPIResourceCone

variable {R A : Type} [Scalars R] {P : Form A R} {m d : Nat}

/-- Bundle all parallel binary wires on each side into one index of size d. -/
def triangle (d : Nat) (P : Form A R) : Form (Fin d → Fin d → A) R :=
  fun x y z => total d (fun i => total d (fun j => total d (fun k =>
    P (x i j) (y j k) (z k i))))

theorem symmetric (h : rot P=P) (d : Nat) : rot (triangle d P) = triangle d P := by
  have cyc (a b c : A) : P c a b = P a b c :=
    congrFun (congrFun (congrFun h a) b) c
  funext x y z
  unfold rot triangle
  simp only [cyc (x _ _) (y _ _) (z _ _)]
  rw [total_swap (fun i j => total d (fun k => P (x j k) (y k i) (z i j)))]
  apply sumEq
  intro j
  exact total_swap (fun i k => P (x j k) (y k i) (z i j))

theorem rank (h : XRank P m) (d : Nat) : XRank (triangle d P) (d*(d*m)) := by
  exact XRank.sum _ (fun i : Fin d => XRank.sum _ (fun j : Fin d =>
    h.shared (B:=Fin d → Fin d → A) (fun x => x i j)
      (fun k y => y j k) (fun k z => z k i)))

theorem decoder (f : Full P m) (d : Nat) : Full (triangle d P) (d*(d*m)) := by
  obtain ⟨⟨l,r,z,e⟩,⟨o,zero⟩⟩ := f
  obtain ⟨I,outer⟩ := blocks (R:=R) d (d*m)
  obtain ⟨J,inner⟩ := blocks (R:=R) d m
  refine ⟨⟨fun x i j => l (fun a => x (I i (J j a))),
    fun y j k => r (fun a => y (I k (J j a))),
    fun k i => if k=i then z else o,?_⟩, ⟨fun _ _ => o,?_⟩⟩
  · intro x y
    rw [triangle,dot,outer]
    apply sumEq
    intro i
    rw [inner]
    apply sumEq
    intro j
    rw [single_entry i]
    · simp only [if_true,e,dot]
    · intro k h
      rw [if_neg h,zero]
  · intro x y
    simp only [triangle,zero,total_zero]

def tensor (R : Type) [Scalars R] (x : Pack) :=
  triangle (2^x.w) (common R 2 x.g)

theorem dim (x : Pack) : 2^x.w * (2^x.w * 2^x.g) = 2^pair x := by
  rw [← Nat.pow_add,← Nat.pow_add]
  unfold pair
  congr 1
  omega

theorem test {B D : Type} (x : Pack) (T : B → D → R) (b : Nat) :
    PairAt (tensor R x) T b ↔ 0 < b ∧
      ∃ (u : B → Fin (b*2^pair x) → R) (v : D → Fin (b*2^pair x) → R),
      ∀ a c, T a c = dot (u a) (v c) := by
  have a : XRank (tensor R x) (2^pair x) := by
    rw [← dim]; exact rank (common_x ..) _
  have g : Full (tensor R x) (2^pair x) := by
    rw [← dim]; exact decoder (common_full ..) _
  exact pair_iff (symmetric (common_sym ..) _) a g T b

def SameTests (R : Type) [Scalars R] (x y : Pack) : Prop :=
  ∀ (B D : Type) (T : B → D → R) (b : Nat), PairAt (tensor R x) T b ↔ PairAt (tensor R y) T b

theorem equal (R : Type) [Scalars R] {x y : Pack} (h : pair x = pair y) :
    SameTests R x y := by
  intro B D T b
  rw [test,test,h]

/-- The two resources can agree at every finite pair budget,
have unbounded conditional ratios, and realize the global sharp 10/9
on full bills. The third target has positive warm costs for both options. -/
theorem combined (R : Type) [Scalars R] (k : Nat) :
    ∃ K L T, SameTests R K L ∧ ledger.B K = ledger.B L ∧
      0 < ledger.h T K ∧ k*ledger.h T K < ledger.h T L ∧
      0 < ledger.bill K K ∧ 9*ledger.bill L K = 10*ledger.bill K K ∧
      ledger.Controls K L 10 9 ∧ ledger.Controls L K 10 9 := by
  obtain ⟨K,L,T,h,q⟩ := MPIResourceCone.unbounded k
  exact ⟨K,L,T,equal R h,q⟩

end MPIWireTests

namespace MPIWireTests
open ATGSeparation MPIResourceCone

theorem identifies {R : Type} [Scalars R] {x y : Pack} :
    SameTests R x y ↔ pair x = pair y := by
  refine ⟨?_,equal R⟩
  intro s
  have go {a b : Pack} (k : SameTests R a b) : pair a ≤ pair b := by
    have own : PairAt (tensor R a) (@delta (2^pair a) R _) 1 := by
      apply (test _ _ _).mpr
      rw [Nat.one_mul]
      refine ⟨by decide,delta R,delta R,?_⟩
      intro i j
      unfold dot
      rw [pick]
      by_cases hij : i = j
      · simp [hij]
      · simp [delta,hij,Ne.symm hij]
    obtain ⟨_,u,v,e⟩ := (test _ _ _).mp ((k _ _ _ _).mp own)
    have g := ATGScore.identity_rank (u:=u) (v:=v) e
    rw [Nat.one_mul] at g
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp g
  exact Nat.le_antisymm (go s) (go fun _ _ _ _ => (s _ _ _ _).symm)

end MPIWireTests

/-! Vary the common input direction. All stages are separately billed in
multiples of that same ray. The rate denominator is pair r * high r. -/
namespace MPIWireTests
open MPIResourceCone MPIFullCost ATGSeparation

def lo (r x : Pack) := high r * pair x
def hi (r x : Pack) := pair r * high x

def ray (r : Pack) : Model Pack where
  B x := max (lo r x) (hi r x)
  h y x := max (lo r y-lo r x) (hi r y-hi r x)
  self _ := by omega
  ignore _ _ := by omega
  paste _ _ _ := by omega
  cold _ _ := by omega

theorem scaled (r x : Pack) (a : Nat) :
    pair (rep a x) = a*pair x ∧ high (rep a x) = a*high x ∧
    pair (x+rep a r) = pair x + a*pair r ∧ high (x+rep a r) = high x + a*high r := by
  simp only [rep,pair,high,plusG,plusW,Nat.mul_add]
  refine ⟨?_,?_,?_,?_⟩ <;> ac_rfl

theorem cancel (k m x y a : Nat) (h : 0 < k) :
    k*m*y ≤ k*m*x + a*k ↔ m*y - m*x ≤ a := by
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm a,← Nat.mul_add]
  exact ⟨fun g => by have := Nat.le_of_mul_le_mul_left g h; omega,
    fun g => Nat.mul_le_mul_left _ (by omega)⟩

theorem ray_bill {C : Pack → Pack → Prop} (t : Technology C) (r x y : Pack)
    (p : 0 < pair r) (a : Nat) :
    let N := pair r * high r
    (C (rep a r) (rep N y) ↔ (ray r).B y ≤ a) ∧
    (C (rep N x + rep a r) (rep N y) ↔ (ray r).h y x ≤ a) := by
  have q : 0 < high r := by unfold pair at p; unfold high; omega
  let N := pair r * high r
  have f (z : Pack) : N * pair z = pair r * lo r z := Nat.mul_assoc ..
  have g (z : Pack) : N * high z = high r * hi r z := by
    unfold N hi; ac_rfl
  constructor
  · rw [radial t,f,g,Nat.mul_comm a (pair r),Nat.mul_comm a (high r)]
    change _ ↔ max (lo r y) (hi r y) ≤ a
    rw [Nat.max_le]
    exact ⟨fun k => ⟨Nat.le_of_mul_le_mul_left k.1 p,Nat.le_of_mul_le_mul_left k.2 q⟩,
      fun k => ⟨Nat.mul_le_mul_left _ k.1,Nat.mul_le_mul_left _ k.2⟩⟩
  · rw [t.closed_cone,endpoint,(scaled r (rep N x) a).2.2.1,(scaled r (rep N x) a).2.2.2,
        (scaled r x N).1,(scaled r y N).1,(scaled r x N).2.1,(scaled r y N).2.1]
    dsimp only [N]
    rw [cancel _ _ _ _ _ p,Nat.mul_comm (pair r) (high r),cancel _ _ _ _ _ q]
    exact Nat.max_le.symm

/-- Positions of the two spectral valuations in a common interval. -/
theorem bounds (r x : Pack) :
    4*(pair r*pair x) ≤ lo r x ∧ 2*lo r x ≤ 9*(pair r*pair x) ∧
    4*(pair r*pair x) ≤ hi r x ∧ 2*hi r x ≤ 9*(pair r*pair x) := by
  have e (a b : Pack) :
      4*(pair a*pair b) ≤ high a*pair b ∧ 2*(high a*pair b) ≤ 9*(pair a*pair b) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ (by unfold pair high; omega),
      Nat.mul_le_mul_right _ (by unfold pair high; omega)⟩
  have v := e x r
  rw [Nat.mul_comm (pair x) (pair r),Nat.mul_comm (high x) (pair r)] at v
  exact ⟨(e r x).1,(e r x).2,v⟩

theorem ray_equal {x y : Pack} (r : Pack) (e : pair x = pair y)
    (h : (ray r).B y = (ray r).B x) :
    9 * (ray r).d x y ≤ (ray r).B x := by
  have f := bounds r x
  have g := bounds r y
  have a : lo r x = lo r y := by rw [lo,lo,e]
  rw [e] at f
  simp only [Model.d,ray] at *
  omega

theorem ray_positive {x r : Pack} (p : 0 < pair x) (q : 0 < pair r) :
    0 < (ray r).B x := by
  have a := bounds r x
  have h := Nat.mul_pos q p
  change 0 < max (lo r x) (hi r x)
  omega

theorem ray_cap {x y : Pack} (r : Pack) (e : pair x = pair y)
    (p : 0 < pair x) (q : 0 < pair r) :
    (ray r).Controls x y 9 8 := by
  have f := bounds r x
  have g := bounds r y
  have a : lo r x = lo r y := by rw [lo,lo,e]
  rw [e] at f
  rw [(ray r).directed x y (ray_positive p q)]
  simp only [Model.bill,ray]
  omega

theorem all_rays {R : Type} [Scalars R] {x y : Pack} (s : SameTests R x y)
    (r : Pack) (p : 0 < pair x) (q : 0 < pair r) :
    (ray r).Controls x y 9 8 ∧ (ray r).Controls y x 9 8 ∧
    ((ray r).B y = (ray r).B x →
      (ray r).Controls x y 10 9 ∧ (ray r).Controls y x 10 9) := by
  have e := identifies.mp s
  refine ⟨ray_cap r e p q,ray_cap r e.symm (e ▸ p) q,?_⟩
  intro h
  have g := ray_equal r e h
  exact ((ray r).exact x y (ray_positive p q) h _ _).mpr (by omega)

/-- The same pair is sharp in two different directions. On the G ray
the less expensive library wins on its own target. On the W ray the more
capable library wins at equal build cost. -/
theorem both_sharp (R : Type) [Scalars R] :
    let K := W 1
    let L := G 2
    let A := ray (G 1)
    let B := ray (W 1)
    SameTests R K L ∧
    0 < A.B L ∧ A.B K ≠ A.B L ∧ 8*A.bill K L = 9*A.bill L L ∧
    0 < B.B K ∧ B.B K = B.B L ∧ 9*B.bill L K = 10*B.bill K K := by
  exact ⟨equal R (by decide), by decide⟩

end MPIWireTests
