import Std

/-! Enumerating binary machines with fixed start state, and the
single-step majority bound. Every table gets a vote, including duplicates
of the same language. No equivalence query or size oracle is used. -/
set_option autoImplicit false
namespace MPI.DFA

abbrev Word (d : Nat) := List (Fin d)
abbrev Rule (d : Nat) := Word d → Bool
variable {α β : Type} {s r d : Nat}

/-- All functions on a finite domain, given a list for the codomain. -/
def vectors (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => xs.flatMap fun x => (vectors xs n).map fun f i => Fin.cases x f i

theorem uniform_length (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem size (xs : List α) (n : Nat) : (vectors xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors, Nat.pow_succ, Nat.mul_comm]
    exact uniform_length _ _ _ fun x => by simp [ih]

theorem complete (xs : List α) (h : ∀ a, a ∈ xs) (n : Nat) (f : Fin n → α) :
    f ∈ vectors xs n := by
  induction n with
  | zero =>
    have eq : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [vectors,eq]
  | succ n ih =>
    rw [vectors]
    refine List.mem_flatMap.mpr ⟨f 0,h _,List.mem_map.mpr ⟨fun i => f i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

structure Machine (d s : Nat) where
  step : Fin d → Fin s → Fin s
  accept : Fin s → Bool

def Machine.run (M : Machine d s) (x : Fin s) : Word d → Bool
  | [] => M.accept x
  | a::w => M.run (M.step a x) w

def language (pos : 0 < s) (M : Machine d s) : Rule d := M.run ⟨0,pos⟩

def candidates (d r : Nat) (pos : 0 < r) : List (Rule d) :=
  (vectors (vectors (List.finRange r) r) d).flatMap fun step =>
    (vectors [false,true] r).map fun out => language pos (Machine.mk step out)

theorem count (pos : 0 < r) :
    (candidates d r pos).length = r ^ (d*r) * 2^r := by
  unfold candidates
  rw [uniform_length _ _ (2^r) (by intro x; simp [size])]
  rw [size,size,List.length_finRange,← Nat.pow_mul,Nat.mul_comm r]

theorem member (pos : 0 < r) (M : Machine d r) :
    language pos M ∈ candidates d r pos := by
  have all (a : Fin r) : a ∈ List.finRange r := by
    unfold List.finRange
    exact List.mem_ofFn.mpr ⟨a,rfl⟩
  refine List.mem_flatMap.mpr ⟨M.step,complete _ (complete _ all _) _ _,?_⟩
  exact List.mem_map.mpr ⟨M.accept,complete _ (by intro a; cases a <;> simp) _ _,rfl⟩

/-- Unreachable states pad a smaller target to a larger cap. -/
theorem pad (h : 0 < s) (le : s ≤ r) (M : Machine d s) :
    language h M ∈ candidates d r (by omega) := by
  let up (x : Fin s) : Fin r := ⟨x.val,by omega⟩
  let down (x : Fin r) : Fin s := if e : x.val < s then ⟨x.val,e⟩ else ⟨0,h⟩
  have inv (x : Fin s) : down (up x) = x := by simp [down,up]
  let N : Machine d r := ⟨fun a x => up (M.step a (down x)),fun x => M.accept (down x)⟩
  have eq (w : Word d) (x : Fin s) : N.run (up x) w = M.run x w := by
    induction w generalizing x with
    | nil => simp [Machine.run,N,inv]
    | cons a w ih =>
      rw [Machine.run,Machine.run]
      change N.run (up (M.step a (down (up x)))) w = _
      rw [inv,ih]
  have z : language h M = language (by omega) N :=
    funext fun w => (eq w ⟨0,h⟩).symm
  rw [z]; exact member _ _

def vote (pool : List (Rule d)) (w : Word d) :=
  decide (pool.length < 2 * (pool.filter fun f => f w).length)

def keep (pool : List (Rule d)) (w : Word d) (b : Bool) :=
  pool.filter fun f => f w == b

def loss (p b : Bool) := if p = b then 0 else 1

theorem half {pool : List (Rule d)} {w : Word d} {b : Bool}
    (miss : vote pool w ≠ b) : 2 * (keep pool w b).length ≤ pool.length := by
  have part := (List.filter_append_perm (fun f => f w) pool).length_eq
  rw [List.length_append] at part
  cases b <;> simp [vote,keep] at miss ⊢ <;> omega

theorem survives {pool : List (Rule d)} {f : Rule d} (h : f ∈ pool) (w : Word d) :
    f ∈ keep pool w (f w) := List.mem_filter.mpr ⟨h,by simp⟩

end MPI.DFA
