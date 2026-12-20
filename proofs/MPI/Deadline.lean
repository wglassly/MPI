import MPI.Robustness

/-!
MPI v0.11. Deadline recovery with a cost floor, then the order argument
for possibly infinite families. For the finite result, replicate worlds
in proportion to their rational masses, keeping identical times on copies.
-/
namespace MPIDeadline
open MPIRobustness

def hits (H : Nat) (xs : List (Option Nat)) : Nat :=
  (xs.map (fun t => if capped H t = H then 1 else 0)).sum

/-- Each run pays c, plus H-c for each run at the cap. -/
theorem mass_bound (H c : Nat) (hc : c ≤ H) (xs : List (Option Nat))
    (floor : ∀ t ∈ xs, c ≤ capped H t) :
    xs.length*c + hits H xs*(H-c) ≤ soft H xs := by
  induction xs with
  | nil => simp [hits,soft]
  | cons t ts ih =>
    have tail := ih (fun v hv => floor v (by simp [hv]))
    have head := floor t (by simp)
    simp only [hits,soft,List.length_cons,List.map_cons,List.sum_cons,
      Nat.add_mul,Nat.one_mul] at tail ⊢
    split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem zero_hits (H : Nat) (xs : List (Option Nat)) (h : hits H xs = 0) :
    hard xs = some (soft H xs) := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [hits,List.map_cons,List.sum_cons] at h
    have tail := ih (by unfold hits; omega)
    have lt : capped H t ≠ H := by
      intro eq
      simp [eq] at h
    cases t with
    | none => simp [capped] at lt
    | some n =>
      have small : n ≤ H := by simp [capped] at lt; omega
      simp [hard,soft,tail,capped,Nat.min_eq_left small]

/-- N is total mass, p is a lower bound on the mass of any nonempty
cap event, and j is the unnormalized optimum. Dividing by N yields
the threshold c + (j/N-c)/(p/N). Equality suffices for the value. -/
theorem recover_at_boundary {A : Type} (runs : A → List (Option Nat))
    (N p H c j : Nat) (hc : c ≤ H)
    (sz : ∀ a, (runs a).length = N)
    (floor : ∀ a t, t ∈ runs a → c ≤ capped H t)
    (mass : ∀ a, hits H (runs a) ≠ 0 → p ≤ hits H (runs a))
    (win : ∃ a, hard (runs a) = some j)
    (opt : ∀ a u, hard (runs a) = some u → j ≤ u)
    (large : j ≤ N*c + p*(H-c)) :
    Minimum (fun a => soft H (runs a)) j := by
  have lb : ∀ a, j ≤ soft H (runs a) := by
    intro a
    by_cases h : hits H (runs a) = 0
    · exact opt a _ (zero_hits H _ h)
    · have b := mass_bound H c hc (runs a) (floor a)
      rw [sz] at b
      exact Nat.le_trans large (Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mass a h)) _) b)
  obtain ⟨a,ha⟩ := win
  exact ⟨⟨a,Nat.le_antisymm (clipping H _ _ ha) (lb a)⟩,lb⟩

private theorem append_nat (x y : List Nat) : (x ++ y).sum = x.sum + y.sum := by
  induction x with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- The all-correct policy spends j on each of N runs. Its rival
fails on p runs and spends c on the other N-p. -/
theorem sharp (p k c H j : Nat) (hc : c ≤ H) (hp : 0 < p)
    (small : (p+k)*c + p*(H-c) < (p+k)*j) :
    soft H (List.replicate p none ++ List.replicate k (some c)) <
    (p+k)*j ∧
    hard (List.replicate p none ++ List.replicate k (some c)) = none := by
  constructor
  · simp only [soft,List.map_append,List.map_replicate,append_nat,
      List.sum_replicate_nat,capped,Nat.min_eq_left hc]
    rw [Nat.add_mul, Nat.mul_sub] at small
    have h := Nat.mul_le_mul_left p hc
    omega
  · cases p with
    | zero => omega
    | succ p => simp [List.replicate_succ,hard]

#print axioms recover_at_boundary
#print axioms sharp
section Recovery
variable {α β : Type}

/-- A finite list admits a common eventual threshold. -/
theorem common_cut (l : List α) (P : α → Nat → Prop)
    (point : ∀ a ∈ l, ∃ n, ∀ h ≥ n, P a h) :
    ∃ n, ∀ h ≥ n, ∀ a ∈ l, P a h := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨x,hx⟩ := point a (by simp)
    obtain ⟨y,hy⟩ := ih (fun b hb => point b (by simp [hb]))
    refine ⟨max x y, ?_⟩
    intro h ge b hb
    rcases List.mem_cons.mp hb with rfl | ht
    · exact hx h (by omega)
    · exact hy h (by omega) b ht

/-- An order form of convergence to j, avoiding real-analysis imports.
Given any strict cut z < j, every competitor is eventually above z,
uniformly over competitors. The upper approximation holds at each horizon.
A finite setup sublevel allows infinitely many worlds and programs. -/
theorem finite_setup_limit [LT β] [LE β] (compare : ∀ x y : β, ¬ x ≤ y → y < x)
    (setup : α → β) (cap : Nat → β) (softCost : α → Nat → β) (j : β)
    (covers : ∀ z, z < j → ∃ l : List α, ∀ a, setup a ≤ z → a ∈ l)
    (grows : ∀ z, z < j → ∃ n, ∀ h ≥ n, z < cap h)
    (paid : ∀ a h z, z < cap h → z < setup a → z < softCost a h)
    (point : ∀ a z, z < j → ∃ n, ∀ h ≥ n, z < softCost a h)
    (upper : ∀ h u, j < u → ∃ a, softCost a h < u) :
    ∀ z u, z < j → j < u → ∃ n, ∀ h ≥ n,
      (∀ a, z < softCost a h) ∧ (∃ a, softCost a h < u) := by
  intro z u hz hu
  obtain ⟨l,hl⟩ := covers z hz
  obtain ⟨s,hs⟩ := grows z hz
  obtain ⟨t,ht⟩ := common_cut l (fun a h => z < softCost a h)
    (fun a _ => point a z hz)
  refine ⟨max s t, ?_⟩
  intro h ge
  refine ⟨?_,upper h u hu⟩
  intro a
  by_cases lo : setup a ≤ z
  · exact ht h (by omega) a (hl a lo)
  · exact paid a h z (hs h (by omega)) (compare _ _ lo)

end Recovery

#print axioms finite_setup_limit
end MPIDeadline
