import MPI.KnowledgeValue
import MPI.MPIRepresentation

/-!
# Full cost as an exact multiplicative profile
Lean 4.19.0. The first theorem allows unequal build costs. h T K is the
additional cost of T starting with K. The through-interface bill retains
exactly K after the build and charges both stages. All rate statements
also work on commensurable rational ledgers after clearing denominators.
No division by zero and no optimization over an empty target suite.
-/
set_option autoImplicit false

namespace MPIFullCost

structure Model (X : Type) where
  B : X → Nat
  h : X → X → Nat
  self (K : X) : h K K = 0
  ignore (T K : X) : h T K ≤ B T
  paste (T K L : X) : h T L ≤ h K L + h T K
  cold (T K : X) : B T ≤ B K + h T K

namespace Model
variable {X : Type} (M : Model X) (K L T : X) {a b : Nat}

def bill (K T : X) : Nat := M.B K + M.h T K
def d (K L : X) : Nat := max (M.h K L) (M.h L K)

/-- Compare I_K(T)/I_L(T) to a/b by clearing the shared positive benchmark.
For b>0 this states precisely that a/b controls every directed score ratio. -/
def Controls (K L : X) (a b : Nat) : Prop :=
  ∀ T, 0 < M.B T → b * M.bill L T ≤ a * M.bill K T

theorem own : M.bill K K = M.B K := by simp [bill,M.self]

theorem endpoint : M.B K ≤ M.bill L K := M.cold K L

theorem directed (hk : 0 < M.B K) (a b : Nat) :
    M.Controls K L a b ↔ b * M.bill L K ≤ a * M.B K := by
  constructor
  · intro h
    simpa only [M.own] using h K hk
  · intro h T _
    have hab : b ≤ a := Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left b (M.endpoint K L)) h) hk
    have step : M.bill L T ≤ M.bill L K + M.h T K := by
      have := M.paste T K L
      unfold bill
      omega
    refine Nat.le_trans (Nat.mul_le_mul_left b step) ?_
    rw [Nat.mul_add,show M.bill K T = M.B K + M.h T K from rfl,Nat.mul_add a]
    exact Nat.add_le_add h (Nat.mul_le_mul_right _ hab)

/-- This is an attained maximum, not merely an upper bound.
The precise unavoidable surcharge is B_L + h(K|L) - B_K. -/
theorem directed_max (hk : 0 < M.B K) :
    M.Controls K L (M.bill L K) (M.B K) ∧
    M.B K * M.bill L K = M.bill L K * M.bill K K ∧
    M.B K ≤ M.bill L K ∧ M.bill L K ≤ M.B K + M.B L := by
  refine ⟨(M.directed K L hk _ _).mpr (Nat.le_of_eq (Nat.mul_comm ..)),?_,
    M.endpoint K L,?_⟩
  · rw [M.own,Nat.mul_comm]
  · have := M.ignore K L
    unfold bill
    omega

/-- The minimal two-sided constant, with no target enumeration. -/
theorem exact (hk : 0 < M.B K) (eq : M.B L = M.B K) (a b : Nat) :
    (M.Controls K L a b ∧ M.Controls L K a b) ↔
    b * (M.B K + M.d K L) ≤ a * M.B K := by
  rw [M.directed K L hk,M.directed L K (by omega),bill,bill,eq]
  unfold d
  rcases Nat.le_total (M.h K L) (M.h L K) with e|e
  · rw [Nat.max_eq_right e]
    exact ⟨fun h => h.2,fun h => ⟨Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left e _)) h,h⟩⟩
  · rw [Nat.max_eq_left e]
    exact ⟨fun h => h.1,fun h => ⟨h,Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left e _)) h⟩⟩

theorem two (hk : 0 < M.B K) (eq : M.B L = M.B K) :
    M.d K L ≤ M.B K ∧ M.Controls K L 2 1 ∧ M.Controls L K 2 1 := by
  have e : M.d K L ≤ M.B K :=
    Nat.max_le.mpr ⟨M.ignore K L,eq ▸ M.ignore L K⟩
  exact ⟨e,(M.exact K L hk eq 2 1).mpr (by omega)⟩

theorem attained (hk : 0 < M.B K) (eq : M.B L = M.B K) :
    ∃ T, (T=K ∨ T=L) ∧ 0 < M.B T ∧
      ((M.bill K T = M.B K ∧ M.bill L T = M.B K + M.d K L) ∨
       (M.bill L T = M.B K ∧ M.bill K T = M.B K + M.d K L)) := by
  rcases Nat.le_total (M.h K L) (M.h L K) with e|e
  · exact ⟨L,.inr rfl,by omega,.inr ⟨(M.own L).trans eq,by rw [d,Nat.max_eq_right e]; rfl⟩⟩
  · exact ⟨K,.inl rfl,hk,.inl ⟨M.own K,by rw [d,Nat.max_eq_left e,bill,eq]⟩⟩

/-- Pointwise slack equality. When the surcharge is positive, a tie requires
zero completion from K as well as tight transport through K. -/
theorem tight_iff (hk : 0 < M.B K) (hu : M.B K < M.bill L K) :
    M.B K * M.bill L T = M.bill L K * M.bill K T ↔
    M.h T K = 0 ∧ M.h T L = M.h K L := by
  constructor
  · intro e
    have step : M.bill L T ≤ M.bill L K + M.h T K := by
      have := M.paste T K L
      unfold bill
      omega
    have le := Nat.mul_le_mul_left (M.B K) step
    rw [e,show M.bill K T = M.B K + M.h T K from rfl,Nat.mul_add,Nat.mul_add,
        Nat.mul_comm (M.bill L K) (M.B K)] at le
    have z : M.h T K = 0 := by
      by_cases t : M.h T K = 0
      · exact t
      have := Nat.mul_lt_mul_of_pos_right hu (Nat.pos_of_ne_zero t)
      omega
    have q : M.bill K T = M.B K := by rw [bill,z,Nat.add_zero]
    rw [q,Nat.mul_comm (M.bill L K)] at e
    have := Nat.eq_of_mul_eq_mul_left hk e
    exact ⟨z,Nat.add_left_cancel this⟩
  · rintro ⟨z,e⟩
    simp only [bill,z,e,Nat.add_zero,Nat.mul_comm (M.B K)]

end Model

/-! Link the cost inequalities to the calibrated score. The benchmark can
be any common admissible positive reference number at the same target. -/
open MPIRepresentation
open MPIRepresentation.Positive

def pos (a : Nat) (h : 0 < a) : Q := mk ⟨a,1,h,by decide⟩

theorem score_compare {s : Q → Q → Q} (laws : Laws s) (audit : Audit s)
    (sep : s 1 (two Q) ≠ 1) {j x y a b : Nat}
    (hj : 0 < j) (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (jx : j ≤ x) (jy : j ≤ y) :
    pos b hb * s (pos j hj) (pos x hx) ≤ pos a ha * s (pos j hj) (pos y hy)
    ↔ b*y ≤ a*x := by
  have ex : pos j hj ≤ pos x hx := by change j*1 ≤ x*1; simpa
  have ey : pos j hj ≤ pos y hy := by change j*1 ≤ y*1; simpa
  rw [unique_score laws audit sep ex,unique_score laws audit sep ey]
  change b*(j*1)*(1*(1*y)) ≤ a*(j*1)*(1*(1*x)) ↔ _
  simp only [Nat.one_mul,Nat.mul_one]
  rw [Nat.mul_right_comm b,Nat.mul_right_comm a]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hj,Nat.mul_le_mul_right _⟩

theorem score_control {X : Type} (M : Model X) (K L : X)
    {s : Q → Q → Q} (laws : Laws s) (audit : Audit s) (sep : s 1 (two Q) ≠ 1)
    {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    M.Controls K L a b ↔
    ∀ T (ht : 0 < M.B T),
      pos b hb * s (pos _ ht) (pos _ (Nat.lt_of_lt_of_le ht (M.cold T K))) ≤
      pos a ha * s (pos _ ht) (pos _ (Nat.lt_of_lt_of_le ht (M.cold T L))) := by
  unfold Model.Controls
  exact forall_congr' fun T => forall_congr' fun ht =>
    (score_compare laws audit sep ht _ _ ha hb (M.cold T K) (M.cold T L)).symm

/-! Instantiation by the actual proof calculus, including a factor-two witness. -/
open KnowledgeValue
noncomputable def proofs {J : Type} (R : ProofDag.Rules J) : Model (Bundle R) where
  B := price
  h T K := H T K.val
  self := KnowledgeValue.self
  ignore T _ := no_more T (by simp)
  paste T K L := triangle T K L.val
  cold T K := triangle T K []

theorem proof_exact {J : Type} {R : ProofDag.Rules J} (K L : Bundle R)
    (hk : 0 < price K) (eq : price L = price K) (a b : Nat) :
    ((proofs R).Controls K L a b ∧ (proofs R).Controls L K a b) ↔
    b * (price K + dist K L) ≤ a * price K :=
  (proofs R).exact K L hk eq a b

def axRules : ProofDag.Rules Bool := fun ps _ => ps=[]
def single (x : Bool) : Bundle axRules :=
  ⟨[x],1,.line (ps:=[]) (x:=x) (by simp) rfl (.done (by simp))⟩

theorem unitPrice (x : Bool) : price (single x)=1 := by
  have h := (minimum (single x) []).2 1
    (.line (ps:=[]) (x:=x) (by simp) rfl (.done (by simp [single])))
  have k : H (single x) [] ≠ 0 := by
    rw [Ne,zero_iff]
    simp [single]
  unfold price
  omega

theorem sharp_two :
    let K := single true
    let L := single false
    price K = 1 ∧ price L = 1 ∧
    (proofs axRules).bill K K = 1 ∧ (proofs axRules).bill L K = 2 := by
  have lo : H (single true) (single false).val ≠ 0 := by
    rw [Ne,zero_iff]
    simp [single]
  have hi := (proofs axRules).ignore (single true) (single false)
  change H (single true) (single false).val ≤ price (single true) at hi
  rw [unitPrice] at hi
  refine ⟨unitPrice _,unitPrice _,?_,?_⟩
  · exact ((proofs axRules).own _).trans (unitPrice _)
  · change price (single false) + H (single true) (single false).val = 2
    rw [unitPrice]; omega

end MPIFullCost

/-! The inverse conversion rate determines the worst full-cost ratio.
K is the input currency. The two hypotheses about spectra are for
one-step convertibility and for financing the L-to-K deficit only.
No optimum over spectral points needs to be attained. -/
namespace MPIFullCost
variable {X P : Type} (M : Model X) (K L : X) (V : X → P → Nat)

def Recover (a b : Nat) : Prop :=
  ∀ i, a * V K i ≤ b * V L i

theorem recovery_iff (hk : 0 < M.B K) (eq : M.B L = M.B K)
    (forward : M.h L K = 0)
    (finance : ∀ n t : Nat, n*M.h K L ≤ t*M.B K ↔
      ∀ i, n*V K i ≤ n*V L i + t*V K i)
    (a b : Nat) (ab : a ≤ b) :
    (M.Controls K L (b+(b-a)) b ∧ M.Controls L K (b+(b-a)) b) ↔
      Recover K L V a b := by
  rw [M.exact K L hk eq,Model.d,forward,Nat.max_eq_left (Nat.zero_le _),
    Nat.mul_add,Nat.add_mul,Nat.add_le_add_iff_left,finance]
  unfold Recover
  apply forall_congr'
  intro i
  have split : b*V K i = a*V K i + (b-a)*V K i := by
    rw [← Nat.add_mul,Nat.add_sub_of_le ab]
  rw [split,Nat.add_le_add_iff_right]

end MPIFullCost
