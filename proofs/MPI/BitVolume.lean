import Std

/-!
# A calibrated cost for finite protocols with binary channels

Theorems address an interface fixed in advance. They do not identify a
universal machine, or assign a thermodynamic energy to bit transfers.
-/
namespace BitVolume

structure Move where
  width : Nat
  hops : Nat

structure Meter where
  rate : Nat → Nat → Nat
  unit : rate 1 1 = 1
  pack : ∀ a b d, rate (a+b) d = rate a d + rate b d
  route : ∀ a d e, rate a (d+e) = rate a d + rate a e

theorem calibrated (m : Meter) (k d : Nat) : m.rate k d = k * d := by
  have one (n : Nat) : m.rate 1 n = n := by
    induction n with
    | zero =>
      have h := m.route 1 0 0
      simp only [Nat.add_zero] at h
      omega
    | succ n ih =>
      rw [m.route,ih,m.unit]
  induction k with
  | zero =>
    have h := m.pack 0 0 d
    simp only [Nat.add_zero] at h
    rw [Nat.zero_mul]
    omega
  | succ k ih =>
    rw [m.pack,ih,one,Nat.succ_mul]

def volume : List Move → Nat
  | [] => 0
  | e :: es => e.width * e.hops + volume es

/-- Additivity of disjoint uses is explicit. The two local additivity laws
alone would not imply that rates for correlated traffic can be summed. -/
theorem unique_bill (m : Meter) (c : List Move → Nat)
    (ap : ∀ a b, c (a ++ b) = c a + c b)
    (atOne : ∀ e, c [e] = m.rate e.width e.hops)
    (tr : List Move) : c tr = volume tr := by
  induction tr with
  | nil =>
    have h := ap [] []
    simp only [List.nil_append] at h
    unfold volume
    omega
  | cons a t ih =>
    change c ([a] ++ t) = _
    rw [ap,atOne,calibrated,ih]
    rfl

/-! Unit conversion. Each component is an interface class.
Prices may independently be any positive integers. -/
abbrev Flow := Nat → Nat

def bill (q p : Flow) : List Nat → Nat
  | [] => 0
  | i::is => q i * p i + bill q p is

def premium (i k : Nat) : Flow :=
  fun j => if j = i then k + 1 else 1

theorem baseline (q : Flow) (is : List Nat) (i k : Nat)
    (hi : i ∉ is) : bill q (premium i k) is = bill q (fun _ => 1) is := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    have h : j ≠ i := fun e => hi (by simp [e])
    have g : i ∉ js := fun e => hi (List.mem_cons_of_mem _ e)
    rw [bill,bill,ih g]
    simp only [premium, if_neg h]

theorem surcharge (q : Flow) (is : List Nat) (i k : Nat)
    (nd : is.Nodup) (hi : i ∈ is) :
    bill q (premium i k) is = bill q (fun _ => 1) is + q i * k := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp nd
    by_cases e : j = i
    · subst j
      rw [bill,bill,baseline q js i k hne]
      simp [premium,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have hi' : i ∈ js := (List.mem_cons.mp hi).resolve_left (Ne.symm e)
      rw [bill,bill,ih hnd hi']
      simp [premium,e,Nat.add_assoc]

theorem stable_order (q r : Flow) (ports : List Nat) (nd : ports.Nodup) :
    (∀ p : Flow, (∀ i, 0 < p i) → bill q p ports ≤ bill r p ports) ↔
      ∀ i ∈ ports, q i ≤ r i := by
  constructor
  · intro h i hi
    let k := bill r (fun _ => 1) ports + 1
    have pos : ∀ j, 0 < premium i k j := by
      intro j
      unfold premium
      split <;> omega
    have v := h _ pos
    rw [surcharge q ports i k nd hi, surcharge r ports i k nd hi] at v
    by_cases e : q i ≤ r i
    · exact e
    · have f := Nat.mul_le_mul_right k (show r i + 1 ≤ q i by omega)
      rw [Nat.succ_mul] at f
      unfold k at *
      omega
  · intro h p _
    induction ports with
    | nil => exact Nat.le_refl 0
    | cons i is ih =>
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (h i (by simp)))
        (ih (List.nodup_cons.mp nd).2 (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-! Binary block library. A new block concatenates any two existing
blocks. A block can be used as both arguments. Nothing else is free. -/
inductive Library : Nat → List Nat → Prop where
  | seed : Library 0 [1]
  | add {k blocks x y} : Library k blocks → x ∈ blocks → y ∈ blocks →
      Library (k+1) ((x+y)::blocks)

theorem block_bound {k blocks} (h : Library k blocks) :
    ∀ t ∈ blocks, t ≤ 2^k := by
  induction h with
  | seed => simp
  | @add k blocks x y prev hx hy ih =>
    intro t ht
    rw [Nat.pow_succ]
    rcases List.mem_cons.mp ht with e|e
    · have a := ih _ hx
      have b := ih _ hy
      omega
    · have a := ih _ e
      omega

theorem doubling (m : Nat) : ∃ b, Library m b ∧ 2^m ∈ b := by
  induction m with
  | zero => exact ⟨[1],.seed,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨_,.add hb e e,?_⟩
    rw [Nat.pow_succ,Nat.mul_two]
    exact List.mem_cons_self

theorem optimal_doubling (m : Nat) :
    (∃ b, Library m b ∧ 2^m ∈ b) ∧
    ∀ k b, Library k b → 2^m ∈ b → m ≤ k := by
  refine ⟨doubling m,?_⟩
  intro k b h e
  have v := block_bound h _ e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:Nat))).mp v

/-! Accounting and the joint optimum. An acquired library is useful
against a restricted baseline. It cannot undercut an unrestricted optimum
that was allowed to run that very same acquisition and reuse process. -/
namespace Joint

variable {State : Type} (Exec : State → State → List Move → Prop)

def Optimal (x y : State) (cost : Nat) : Prop :=
  (∃ a, Exec x y a ∧ volume a = cost) ∧
  ∀ a, Exec x y a → cost ≤ volume a

theorem volume_append (a b : List Move) : volume (a ++ b) = volume a + volume b := by
  induction a with
  | nil => simp [volume]
  | cons e es h => simp [volume,h,Nat.add_assoc]

/-- Connection costs must already appear in the traces. -/
theorem no_optimum_gain
    (sequence : ∀ {x y z a b}, Exec x y a → Exec y z b → Exec x z (a ++ b))
    {x l y : State} {c : Nat} {learn use : List Move}
    (opt : Optimal Exec x y c) (acq : Exec x l learn) (reuse : Exec l y use) :
    c ≤ volume learn + volume use := by
  simpa only [volume_append] using opt.2 _ (sequence acq reuse)

theorem triangle
    (sequence : ∀ {x y z a b}, Exec x y a → Exec y z b → Exec x z (a ++ b))
    {x l y : State} {a b c : Nat}
    (opt : Optimal Exec x y c) (learn : Optimal Exec x l a) (use : Optimal Exec l y b) :
    c ≤ a + b := by
  obtain ⟨u,hu,eu⟩ := learn.1
  obtain ⟨v,hv,ev⟩ := use.1
  rw [← eu,← ev]
  exact no_optimum_gain Exec sequence opt hu hv

end Joint

#print axioms Joint.no_optimum_gain
#print axioms Joint.triangle
#print axioms calibrated
#print axioms unique_bill
#print axioms stable_order
#print axioms optimal_doubling

/-! Price-free worst-case ratio. We use exact integer cross multiplication.
    Rates p are arbitrary strictly positive integers. Scaling covers positive
    rational rates as well. No probability distribution over prices is used. -/
def scale (k : Nat) (q : Flow) : Flow := fun i => k * q i

theorem scale_bill (k : Nat) (q p : Flow) (s : List Nat) :
    bill (scale k q) p s = k * bill q p s := by
  induction s with
  | nil => simp [bill]
  | cons i is ih => simp only [bill, ih, scale, Nat.mul_add, Nat.mul_assoc]

def Competitive (ports : List Nat) (library : List Flow)
    (a : Flow) (num den : Nat) : Prop :=
  ∀ b ∈ library, ∀ p : Flow, (∀ i, 0 < p i) →
      den * bill a p ports ≤ num * bill b p ports

theorem ratio_test (ports : List Nat) (nd : ports.Nodup)
    (library : List Flow) (a : Flow) (num den : Nat) :
    Competitive ports library a num den ↔
      ∀ b ∈ library, ∀ i ∈ ports, den * a i ≤ num * b i := by
  constructor
  · intro h b hb
    apply (stable_order (scale den a) (scale num b) ports nd).mp
    intro p hp
    rw [scale_bill, scale_bill]
    exact h b hb p hp
  · intro h b hb p hp
    rw [← scale_bill, ← scale_bill]
    exact (stable_order (scale den a) (scale num b) ports nd).mpr (h b hb) p hp

/-! The next two theorems are conditional on the four recorded counts.
    They do not certify the Python meter or the host running it. -/
namespace Sample100
def four (a b c d : Nat) : Flow
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0
def raw := four 28480 4995200 2670880 164832
def two := four 43328 329280 205472 6944
def dyadic := four 45632 239840 171296 1088
def explicitTerms := four 46656 576160 340128 17792
def ports := [0,1,2,3]
def pool := [raw,two,dyadic,explicitTerms]

theorem upper : Competitive ports pool dyadic 713 445 := by
  apply (ratio_test ports (by decide) _ _ _ _).mpr
  simp [pool, ports, dyadic, raw, two, explicitTerms, four]

theorem optimal {a : Flow} {num den : Nat} (ha : a ∈ pool)
    (h : Competitive ports pool a num den) : 713*den ≤ 445*num := by
  have each := (ratio_test ports (by decide) _ _ _ _).mp h
  have channel := each dyadic (by simp [pool]) 3 (by decide)
  have boot := each raw (by simp [pool]) 0 (by decide)
  simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>
    simp [dyadic,raw,two,explicitTerms,four] at channel boot <;> omega

end Sample100

#print axioms ratio_test
#print axioms Sample100.upper
#print axioms Sample100.optimal

end BitVolume
