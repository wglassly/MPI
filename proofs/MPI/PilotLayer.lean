import MPI.PilotBand

/-!
# Why a whole layer matters

The comparison works with finite truncations that cover the bill.
The cutoff can depend on the horizon and each source. It does not
enter any constant in the result.
-/
set_option autoImplicit false
namespace Pilot.Layer
open Pilot Pilot.Experiment

def part (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => part x i + x i

theorem front (x : Nat → Nat) (grow : ∀ i, 2*x i ≤ x (i+1)) (j : Nat) :
    part x j ≤ x j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => rw [part]; have g := grow j; omega

theorem back (y : Nat → Nat) (D n : Nat)
    (fall : ∀ i < n, (D+1)*y (i+1) ≤ D*y i) :
    part y n + (D+1)*y n ≤ (D+1)*y 0 := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have r := ih fun i hi => fall i (by omega)
    have f := fall n (by omega)
    rw [Nat.add_mul D 1 (y n), Nat.one_mul] at r
    rw [part]
    omega

/-- x i counts all potential units at depth i. Its recurrence is the
one for d^i * binom(i+b,b), up to a common price multiplier. y i
majorizes the charge at depth j+i with the additional geometric factor.
A constant multiplying y 0 includes the two missing stops. -/
structure Cover (d b j U S : Nat) where
  x : Nat → Nat
  y : Nat → Nat
  n : Nat
  recurrence : ∀ i, (i+1)*x (i+1) = d*(i+1+b)*x i
  tail : ∀ i < n, (d+1)*(j+i+1)*y (i+1) ≤ d*(j+i+1+b)*y i
  start : y 0 ≤ U*x j
  account : S ≤ part x j + part y n

def factor (d U : Nat) := 1+(2*d+2)*U

variable {d b j U S : Nat}

theorem thickness (z : Cover d b j U S) (hd : 2 ≤ d) (hj : 2*d*b ≤ j) :
    S ≤ factor d U * z.x j := by
  have grow (i : Nat) : 2*z.x i ≤ z.x (i+1) := by
    apply Nat.le_of_mul_le_mul_left (c:=i+1) _ (Nat.succ_pos _)
    rw [z.recurrence, ← Nat.mul_assoc, Nat.mul_comm (i+1) 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd (Nat.le_add_right ..))
  have fall (i : Nat) (hi : i < z.n) :
      (2*d+1+1)*z.y (i+1) ≤ (2*d+1)*z.y i := by
    let r := j+i+1
    have a := Nat.mul_le_mul_left 2 (z.tail i hi)
    have v : 2*d*(r+b) ≤ (2*d+1)*r := by
      rw [Nat.mul_add,Nat.add_mul (2*d) 1,Nat.one_mul]
      unfold r
      omega
    apply Nat.le_of_mul_le_mul_left (c:=r) _ (Nat.succ_pos _)
    rw [show 2*d+1+1 = 2*(d+1) by omega]
    exact Nat.le_trans (by apply Nat.le_of_eq; unfold r; ac_rfl)
      (Nat.le_trans a (Nat.le_trans (by apply Nat.le_of_eq; unfold r; ac_rfl)
        (Nat.le_trans (Nat.mul_le_mul_right (z.y i) v)
          (by apply Nat.le_of_eq; ac_rfl))))
  have t := back z.y (2*d+1) z.n fall
  have u := Nat.le_trans (Nat.le_add_right _ _) t
  refine Nat.le_trans z.account ?_
  unfold factor
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  exact Nat.add_le_add (front z.x grow j) (Nat.le_trans u (Nat.mul_le_mul_left _ z.start))

/-- The numerator of the error charge on one band. Raw pricing below
comes before applying a separation or a comparison to total cost. -/
theorem priced {wrong gapNum denominator budget multiplier : Nat}
    (z : Cover d b j U S) (hd : 2 ≤ d) (hj : 2*d*b ≤ j)
    (pos : 0 < denominator) (margin : denominator ≤ 2*gapNum)
    (raw : wrong*z.x j*gapNum ≤ multiplier*budget*denominator) :
    wrong*S ≤ 2*factor d U*multiplier*budget := by
  apply Nat.le_of_mul_le_mul_right _ pos
  have e := Nat.mul_le_mul (Nat.mul_le_mul_left wrong (thickness z hd hj)) margin
  refine Nat.le_trans e ?_
  exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
    (Nat.le_trans (Nat.mul_le_mul_left (2*factor d U) raw) (by apply Nat.le_of_eq; ac_rfl))

#print axioms thickness

def leftDen (d j s : Nat) := (d+1)^(j+s)
def rightDen (d t j s : Nat) := ((d+1)*t)^(j+s)
def rightNum (d t j s a : Nat) := (t-a)^j * (t+d*a)^s

theorem probabilities (d t j s a : Nat) (ha : a ≤ t) :
    rightNum d t j s a ≤ rightDen d t j s ∧
    rightNum d t j s a * ((d+1)*t)^j ≤ rightDen d t j s * (t-a)^j := by
  have h : t+d*a ≤ (d+1)*t := by
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm t]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _
  have g := Nat.pow_le_pow_left h s
  unfold rightDen rightNum
  rw [Nat.pow_add]
  constructor
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left
      (Nat.le_trans (Nat.sub_le t a) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _) g
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g))
      (by apply Nat.le_of_eq; ac_rfl)

variable (E : Experiment)

/-- s = 2 for pairs, s = 1 for blocks. The common denominator of the
early price is D, kept distinct from the alphabet size d. -/
structure Model where
  alphabet : Nat
  many : 2 ≤ alphabet
  order : Nat
  stops : Nat
  stopCount : stops = 1 ∨ stops = 2
  e : Nat
  D : Nat
  positive : 0 < e
  discount : e < D

namespace Model
variable (P : Model)

def jobs₀ (m j : Nat) :=
  P.D * Blocks.hit (leftDen P.alphabet j P.stops) 1 m -
    P.e * leftDen P.alphabet j P.stops ^ m
def jobs₁ (m j a : Nat) :=
  let t := width m
  let v := rightDen P.alphabet t j P.stops
  P.e * v^m - P.D * Blocks.hit v (rightNum P.alphabet t j P.stops a) m

def channel {m a c : Nat} (ha : 2*a ≤ width m) (hc : 2*P.alphabet*a ≤ c) :
    Test.Channel (width m) c :=
  let X := Test.localPair P.alphabet a (width m) (by have := P.many; omega) ha (width_pos m)
  { letters := X.letters
    norm := X.norm
    pos := X.pos
    close := by
      intro x hx
      obtain ⟨l,r⟩ := X.close x hx
      have h := Nat.mul_le_mul_right x.r hc
      unfold Test.near
      omega }

/-- The two prices used below are the true gaps between early and
late work at this layer. No margin, testing bound or asymptotic
comparison is assumed. Each row is the decision at a pilot transcript,
averaged over a uniformly chosen gate from the layer. -/
def Accounting (m j a c U K : Nat) (ha : 2*a ≤ width m)
    (hc : 2*P.alphabet*a ≤ c) : Prop :=
  ∃ (s₀ s₁ : E.Source)
    (z₀ : Cover P.alphabet P.order j U (E.scale m s₀))
    (z₁ : Cover P.alphabet P.order j U (E.scale m s₁)),
    ∀ p : E.Policy m, ∃ (n : Nat) (xs : List Atom), 0 < n ∧
      Test.Decide n (Test.product (Test.letters (P.channel ha hc)) (E.used p)) xs ∧
      miss xs * z₀.x j * P.jobs₀ m j ≤
        K * (mass xs * (E.excess p s₀ + E.gap m s₀)) * leftDen P.alphabet j P.stops ^ m ∧
      waste xs * z₁.x j * P.jobs₁ m j a ≤
        K * (mass xs * (E.excess p s₁ + E.gap m s₁)) *
          rightDen P.alphabet (width m) j P.stops ^ m

/-- For each fixed local displacement, the source family supplies
the primitive gate bills at all levels in the indicated window. -/
def Costs : Prop :=
  ∀ R a : Nat, ∃ U K J m₀ : Nat, ∀ m ≥ m₀, ∀ j ≥ J,
    (P.alphabet+1)^(j+R+2) ≤ m → m < (P.alphabet+1)^(j+R+3) →
    ∀ c (ha : 2*a ≤ width m) (hc : 2*P.alphabet*a ≤ c),
      P.Accounting E m j a c U K ha hc

theorem conflict (raw : P.Costs E) :
    ∃ c₀, ∀ c ≥ c₀, E.Conflict c := by
  let d := P.alphabet
  have hd : 2 ≤ d := P.many
  have hq : 1 < d+1 := by omega
  obtain ⟨R,a,hr,hs,hl⟩ := Band.layers (d:=P.D) hq
  obtain ⟨U,K,J,m₀,bill⟩ := raw R a
  obtain ⟨l,height⟩ := hl (max J (2*d*P.order))
  refine ⟨max (2*d*a) (2*factor d U*K), fun c hc => ?_⟩
  obtain ⟨enough,lim⟩ := Nat.max_le.mp hc
  refine ⟨max m₀ l, fun m hm => ?_⟩
  obtain ⟨h₀,h₁⟩ := Nat.max_le.mp hm
  obtain ⟨ha,j,hj,lo,hi,sz⟩ := height m h₁
  obtain ⟨j₀,j₁⟩ := Nat.max_le.mp hj
  obtain ⟨s₀,s₁,z₀,z₁,trial⟩ := bill m h₀ j j₀ lo hi c ha enough
  let t := width m
  let s := P.stops
  have ht : 0 < t := width_pos m
  have p₀ : 0 < leftDen d j s := Nat.pow_pos (Nat.succ_pos d)
  have p₁ : 0 < rightDen d t j s := Nat.pow_pos (Nat.mul_pos (Nat.succ_pos d) ht)
  have u : leftDen d j s ≤ (d+1)^(j+2)*1 := by
    rw [Nat.mul_one]
    have ds : s ≤ 2 := by unfold s; have := P.stopCount; omega
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_left ds j)
  obtain ⟨v,w⟩ := probabilities d t j s a (by unfold t; omega)
  obtain ⟨hot,cold⟩ := Band.separation hq ht (by unfold t; omega) lo hi hr sz hs
    P.positive P.discount (show 1 ≤ leftDen d j s from p₀) v p₀ p₁ u w
  have margin₀ : leftDen d j s ^ m ≤ 2*P.jobs₀ m j := by
    change leftDen d j s ^ m ≤ 2*(P.D * Blocks.hit (leftDen d j s) 1 m -
      P.e * leftDen d j s ^ m)
    omega
  have margin₁ : rightDen d t j s ^ m ≤ 2*P.jobs₁ m j a := by
    change rightDen d t j s ^ m ≤ 2*(P.e * rightDen d t j s ^ m -
      P.D * Blocks.hit (rightDen d t j s) (rightNum d t j s a) m)
    omega
  refine ⟨s₀,s₁,P.channel ha enough, fun p => ?_⟩
  obtain ⟨n,xs,hn,dec,x,y⟩ := trial p
  have cap : 2*factor d U*K ≤ c+1 := Nat.le_succ_of_le lim
  refine ⟨n,xs,hn,dec,?_,?_⟩
  · have b := priced z₀ hd j₁ (Nat.pow_pos p₀) margin₀ x
    rw [Nat.mul_assoc (c+1)]
    exact Nat.le_trans b (Nat.mul_le_mul_right _ cap)
  · have b := priced z₁ hd j₁ (Nat.pow_pos p₁) margin₁ y
    rw [Nat.mul_assoc (c+1)]
    exact Nat.le_trans b (Nat.mul_le_mul_right _ cap)

/-- End-to-end threshold relative to the finite cost interface.
Neither direction assumes that two laws force different decisions. -/
theorem word_threshold (raw : P.Costs E)
    (supply : ∃ c₀, ∀ c ≥ c₀, E.Regular c ∧ Nonempty (E.BlockPolicy c))
    (N : Nat → Nat) : E.Matches N ↔ SuperSquare N := by
  obtain ⟨u,hu⟩ := P.conflict E raw
  obtain ⟨v,hv⟩ := supply
  obtain ⟨reg,⟨est⟩⟩ := hv (max u v) (Nat.le_max_right ..)
  exact E.uniform_threshold reg est (hu _ (Nat.le_max_left ..)) N

#print axioms word_threshold
end Model

end Pilot.Layer
