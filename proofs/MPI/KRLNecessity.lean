import MPI.KRLSeparation
import MPI.EncoderCost
import MPI.Feedback

/-! Removing any one permission while keeping both others.
The key is one bit of the first answer. A snapshot exposes it for one
read during preparation. Later only its underlying coordinates remain.
The selected proof tag is uniform and is revealed after preparation. -/
set_option autoImplicit false
namespace MPI.Necessity
open KRL Finite DiscoveryBound EncoderCost
variable {k r l stable : Bool} {m n q N a b : Nat}

/-- A constant for each tagged proof is preinstalled only through a paid
derivation. After level a has been stored the remaining chain starts at a
and is translated to origin 0. Only the endpoint can be installed online. -/
def suffix (r l : Bool) (d q : Nat) :=
  if l = true ∧ 0 < d then work r d + 1 + q else q * (work r d + 1)

theorem empty (r l : Bool) (q : Nat) :
    Cold r l 0 q q ∧ ∀ c, Cold r l 0 q c → q ≤ c := by
  induction q with
  | zero => exact ⟨.stop, by simp⟩
  | succ j ih =>
    constructor
    · have z : Run r 0 0 := by
        simpa [work] using (run_min r 0).1
      simpa [Nat.add_comm] using Cold.forget z ih.1
    · intro c h
      cases h with
      | keep => omega
      | forget _ t => have := ih.2 _ t; omega

theorem suffix_opt (r l : Bool) (d : Nat) (hq : 2 ≤ q) :
    Cold r l d q (suffix r l d q) ∧ ∀ c, Cold r l d q c → suffix r l d q ≤ c := by
  by_cases h : d = 0
  · subst d
    simpa [suffix, work] using empty r l q
  cases l with
  | false => exact reset d r q
  | true =>
    obtain ⟨j,rfl⟩ : ∃ j, q = j+2 := ⟨q-2,by omega⟩
    have hd : 0 < d := by omega
    rw [suffix,if_pos ⟨rfl,hd⟩]
    exact learn hd r j

/-- Raw coordinates may be probed in any adaptive order. The snapshot is
available online too in the stable control. All prices are one. -/
inductive Key (k stable : Bool) (m : Nat) where
  | snapshot (available : k = true ∨ stable = true)
  | raw (tree : Nat → Tree Bool)
      (correct : ∀ j x, (tree j).run x = parity (List.range m) x)

def Key.reads (p : Key k stable m) (x : Input) (j : Nat) : Nat :=
  match p with
  | .snapshot _ => 1
  | .raw t _ => (t j).reads x

def keyCost (k stable : Bool) (m : Nat) :=
  if k = true ∨ stable = true then 1 else m

theorem key_lower (hm : 0 < m) (p : Key k stable m) (x : Input) (j : Nat) :
    keyCost k stable m ≤ p.reads x j := by
  cases p with
  | snapshot h => simp [keyCost,h,Key.reads]
  | raw t h =>
    have e := (need_all (List.range m) List.nodup_range (t j) id (h j) x).2
    rw [List.length_range] at e
    simp only [Key.reads,keyCost]; split <;> omega

def bestKey (k stable : Bool) (m : Nat) : Key k stable m :=
  if h : k = true ∨ stable = true then .snapshot h
  else .raw (fun _ => scan (List.range m)) (fun _ x => (scan_exact _ x).1)

theorem key_equal (k stable : Bool) (m : Nat) (x : Input) (j : Nat) :
    (bestKey k stable m).reads x j = keyCost k stable m := by
  unfold bestKey keyCost
  split
  · rfl
  · simp [Key.reads,Tree.reads,(scan_exact _ x).2]

/-- A library is fixed before the random tag j. An entry may stop at
any level, including 0 (no preparation) or n (the entire proof).
One solver per tag is allowed after the reveal. -/
structure Library (k r l : Bool) (n q : Nat) where
  height : Nat → Nat
  build : Nat → Nat
  online : Nat → Nat
  cap : ∀ j, height j ≤ n
  permit : ∀ j, k = true ∨ height j = 0
  certified : ∀ j, Run r (height j) (build j)
  served : ∀ j, Cold r l (n-height j) q (online j)

/-- Summing over all N choices clears the uniform denominator. Each build
is paid once per experiment, independently of the selected tag. -/
def Library.sum (p : Library k r l n q) (N : Nat) :=
  N * total (List.range N) p.build + total (List.range N) p.online

def term (r l : Bool) (n q N a : Nat) :=
  N * work r a + suffix r l (n-a) q

theorem library_lower (hq : 2 ≤ q) (p : Library k r l n q)
    (h : ∀ a, a ≤ n → (k = true ∨ a = 0) → b ≤ term r l n q N a) :
    N*b ≤ p.sum N := by
  have h1 : total (List.range N) (fun _ => b) ≤
      total (List.range N) (fun j => N*p.build j + p.online j) := by
    apply mono
    intro j _
    exact Nat.le_trans (h _ (p.cap j) (p.permit j))
      (Nat.add_le_add (Nat.mul_le_mul_left _ ((run_min r _).2 _ (p.certified j)))
        ((suffix_opt r l _ hq).2 _ (p.served j)))
  rw [Feedback.constant,List.length_range,splitSum,scale] at h1
  exact h1

def uniform (r l : Bool) (hq : 2 ≤ q) (ha : a ≤ n) (hk : k = true ∨ a = 0) :
    Library k r l n q where
  height _ := a
  build _ := work r a
  online _ := suffix r l (n-a) q
  cap _ := ha
  permit _ := hk
  certified _ := (run_min r _).1
  served _ := (suffix_opt r l _ hq).1

theorem uniform_cost (r l : Bool) (hq : 2 ≤ q) (ha : a ≤ n)
    (hk : k = true ∨ a = 0) (N : Nat) :
    (uniform r l hq ha hk).sum N = N * term r l n q N a := by
  simp [Library.sum,uniform,Feedback.constant,term,Nat.mul_add]

/-- The first delivery includes the key. A snapshot may guide preparation.
Without a snapshot only the public branch is available before the reveal. -/
structure Policy (k r l stable : Bool) (m n q : Nat) where
  key : Key k stable m
  book : Option Bool → Library k r l n q

def signal (p : Key k stable m) (x : Input) : Option Bool :=
  match p with
  | .snapshot _ => if k then some (parity (List.range m) x) else none
  | .raw _ _ => none

def bill (p : Policy k r l stable m n q) (x : Input) (N : Nat) :=
  total (List.range N) (p.key.reads x) + (p.book (signal p.key x)).sum N

/-- One policy attains the value for every hidden input. Every admissible
policy pays at least this much on *each* input, averaged over the tag. -/
def Optimum (k r l stable : Bool) (m n q N b : Nat) :=
  (∃ p : Policy k r l stable m n q, ∀ x, bill p x N = N*b) ∧
    ∀ (p : Policy k r l stable m n q) x, N*b ≤ bill p x N

theorem assemble (hm : 0 < m) (hq : 2 ≤ q) (ha : a ≤ n) (hk : k = true ∨ a = 0)
    (low : ∀ i, i ≤ n → (k = true ∨ i = 0) → b ≤ term r l n q N i)
    (attain : term r l n q N a = b) (stable : Bool) :
    Optimum k r l stable m n q N (keyCost k stable m + b) := by
  constructor
  · refine ⟨⟨bestKey k stable m,fun _ => uniform r l hq ha hk⟩,?_⟩
    intro x
    have eq : (bestKey k stable m).reads x = fun _ => keyCost k stable m :=
      funext (key_equal k stable m x)
    simp only [bill,eq,Feedback.constant,List.length_range,uniform_cost,
      attain,Nat.mul_add]
  · intro p x
    have h : total (List.range N) (fun _ => keyCost k stable m) ≤
        total (List.range N) (p.key.reads x) := mono (fun j _ => key_lower hm _ _ j)
    rw [Feedback.constant,List.length_range] at h
    rw [Nat.mul_add]
    exact Nat.add_le_add h (library_lower hq _ low)

theorem minimum (f : Nat → Nat) (n : Nat) :
    ∃ a, a ≤ n ∧ ∀ i, i ≤ n → f a ≤ f i := by
  induction n with
  | zero =>
    refine ⟨0,by omega,?_⟩
    intro i hi; simp [show i = 0 by omega]
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := ih
    rcases Nat.le_total (f a) (f (n+1)) with e|e
    · refine ⟨a,by omega,?_⟩
      intro i hi
      by_cases j : i = n+1
      · exact j.symm ▸ e
      · exact h i (by omega)
    · refine ⟨n+1,by omega,?_⟩
      intro i hi
      by_cases j : i = n+1
      · simp [j]
      · exact Nat.le_trans e (h i (by omega))

/-- Exact reduction to a one-dimensional minimum. This covers nonuniform
depth choices and policies that delay or skip installation. -/
theorem formula (hm : 0 < m) (hq : 2 ≤ q) (k r l stable : Bool) (n N : Nat) :
    ∃ a, a ≤ n ∧ (k = true ∨ a = 0) ∧
      (∀ i, i ≤ n → (k = true ∨ i = 0) → term r l n q N a ≤ term r l n q N i) ∧
      Optimum k r l stable m n q N (keyCost k stable m + term r l n q N a) := by
  suffices ∃ a, a ≤ n ∧ (k = true ∨ a = 0) ∧
      ∀ i, i ≤ n → (k = true ∨ i = 0) → term r l n q N a ≤ term r l n q N i by
    obtain ⟨a,ha,hk,h⟩ := this
    exact ⟨a,ha,hk,h,assemble hm hq ha hk h rfl stable⟩
  cases k with
  | false =>
    refine ⟨0,by omega,.inr rfl,?_⟩
    rintro i _ (e|rfl)
    · contradiction
    · exact Nat.le_refl _
  | true =>
    obtain ⟨a,ha,h⟩ := minimum (term r l n q N) n
    exact ⟨a,ha,.inl rfl,fun i hi _ => h i hi⟩

/-- At equal access and prices, the benefit of K in the old one-tag
experiment is at most the cost of a single persistent write. -/
theorem replay (hn : 0 < n) (r : Bool) (j : Nat) :
    ∃ b, KRL.Opt true r true n (j+2) b ∧ KRL.Opt false r true n (j+2) (b+1) := by
  refine ⟨_,prepared n r true (j+2),?_⟩
  rw [Nat.add_right_comm]
  exact learn hn r j

theorem zero_work (r : Bool) : work r 0 = 0 := by simp [work]

theorem term_zero (r l : Bool) (n q N : Nat) :
    term r l n q N 0 = suffix r l n q := by simp [term,zero_work]

theorem suffix_floor (r l : Bool) (d q : Nat) : q ≤ suffix r l d q := by
  unfold suffix
  split
  · omega
  · rw [Nat.mul_add,Nat.mul_one]; omega

theorem work_pos (r : Bool) (ha : 0 < a) : 0 < work r a := by
  have := Nat.lt_two_pow_self (n := a)
  unfold work; split <;> omega

/-- Even granting any positive preparation depth for a single event
per touched tag would give the same lower bound. -/
theorem floor (r l : Bool) (n q N a : Nat) :
    min (suffix r l n q) (N+q) ≤ term r l n q N a := by
  by_cases h : a = 0
  · rw [h,term_zero]; exact Nat.min_le_left ..
  have ge := Nat.mul_le_mul_left N (show 1 ≤ work r a from work_pos r (by omega))
  rw [Nat.mul_one] at ge
  exact Nat.le_trans (Nat.min_le_right ..) (Nat.add_le_add ge (suffix_floor ..))

theorem at_zero (hm : 0 < m) (hq : 2 ≤ q)
    (ok : k = false ∨ suffix r l n q ≤ N+q) (stable : Bool) :
    Optimum k r l stable m n q N (keyCost k stable m + suffix r l n q) := by
  refine assemble hm hq (Nat.zero_le n) (.inr rfl) ?_ (term_zero ..) stable
  intro i _ hi
  rcases ok with h|h
  · have : i = 0 := hi.resolve_left (by simp [h])
    simp [this,term_zero]
  · exact Nat.le_trans (by simp [Nat.min_eq_left h]) (floor r l n q N i)


theorem shared (hn : 0 < n) (q : Nat) :
    suffix true true n q = n+1+q := by simp [suffix,work,hn]

/-- Negative control. When the snapshot persists, preparation cannot
save even one event with at least two tags and both R and L available. -/
theorem stable_control (hm : 0 < m) (hn : 0 < n) (hq : 2 ≤ q)
    (hN : 2 ≤ N) (k : Bool) :
    Optimum k true true true m n q N (1+(n+1+q)) := by
  have h : keyCost k true m = 1 := by simp [keyCost]
  conv => arg 9; lhs; rw [← h]
  refine assemble hm hq (Nat.zero_le n) (.inr rfl) ?_
    ((term_zero true true n q N).trans (shared hn q)) true
  intro i hi _
  have le := Nat.mul_le_mul_right i hN
  unfold term
  change n+1+q ≤ N*i + suffix true true (n-i) q
  by_cases e : i = n
  · have := suffix_floor true true (n-i) q
    omega
  · rw [shared (by omega)]; omega

theorem square (h : 4 ≤ n) : n*n ≤ 2^n := by
  have g := growth (n-4)
  rwa [Nat.sub_add_cancel h] at g

theorem n_le_square (hn : 4 ≤ n) : n+1 ≤ n*n := by
  have := Nat.mul_le_mul_right n hn
  omega

/-- One request law, q=n deliveries, N=n² possible tags, m=n² coordinates.
The third bill includes optimal partial preparation without sharing. -/
theorem bills (hn : 4 ≤ n) :
    ∃ b, Optimum true true true false (n*n) n n (n*n) (2*n+2) ∧
      Optimum false true true false (n*n) n n (n*n) (n*n+2*n+1) ∧
      Optimum true false true false (n*n) n n (n*n) b ∧
      Optimum true true false false (n*n) n n (n*n) (n*n+n+1) ∧
      n*n+n+1 ≤ b := by
  have big := n_le_square hn
  have hm : 0 < n*n := by omega
  have q : 2 ≤ n := by omega
  have sh := shared (n := n) (by omega) n
  obtain ⟨a,_,_,_,opt⟩ := formula hm q true false true false n (n*n)
  refine ⟨_,?_,?_,opt,?_,?_⟩
  · have h := at_zero (k := true) (r := true) (l := true) (n := n) (N := n*n)
      hm q (.inr (by omega)) false
    rw [sh,show keyCost true false (n*n) = 1 by rfl] at h
    rwa [show 2*n+2 = 1+(n+1+n) by omega]
  · have h := at_zero (k := false) (r := true) (l := true) (n := n) (N := n*n)
      hm q (.inl rfl) false
    rw [sh,show keyCost false false (n*n) = n*n by rfl] at h
    rwa [show n*n+2*n+1 = n*n+(n+1+n) by omega]
  · have z : suffix true false n n = n*n+n := by simp [suffix,work,Nat.mul_add]
    have h := at_zero (k := true) (r := true) (l := false) (n := n) (N := n*n)
      hm q (.inr (by omega)) false
    rw [z,show keyCost true false (n*n) = 1 by rfl] at h
    rwa [show n*n+n+1 = 1+(n*n+n) by omega]
  · have hs : n*n+n ≤ suffix false true n n := by
      have := square hn
      simp [suffix,work,show 0 < n by omega]
      omega
    have lb := floor false true n n (n*n) a
    rw [Nat.min_eq_right hs] at lb
    change n*n+n+1 ≤ 1+term false true n n (n*n) a
    omega

/-- The same positive full bill and the same (m,n,q,N) serve all
three strict deletion inequalities. -/
theorem necessity (f : Nat) :
    ∃ n full noK noR noL : Nat, 4 ≤ n ∧ 0 < full ∧
      Optimum true true true false (n*n) n n (n*n) full ∧
      Optimum false true true false (n*n) n n (n*n) noK ∧
      Optimum true false true false (n*n) n n (n*n) noR ∧
      Optimum true true false false (n*n) n n (n*n) noL ∧
      f*full < noK ∧ f*full < noR ∧ f*full < noL := by
  let n := 2*f+4
  have hn : 4 ≤ n := by omega
  obtain ⟨b,c,x,y,z,hb⟩ := bills hn
  refine ⟨n,_,_,b,_,hn,by omega,c,x,y,z,?_⟩
  have h := Nat.mul_le_mul_right (n+1) (show f*2 ≤ n by omega)
  rw [Nat.mul_add n, Nat.mul_one, Nat.mul_assoc f, Nat.mul_add 2 n,Nat.mul_one] at h
  omega

end MPI.Necessity
