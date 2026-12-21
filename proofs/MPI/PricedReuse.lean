import MPI.KRLNecessity
import MPI.DFAPrice

/-! Exact composition with a priced observation game. Preparation is
sealed before any private feedback. The same hidden tag indexes both
the observations and the proof requests. No independence between those
two sources of cost is assumed. All finite sums clear the tag denominator. -/
set_option autoImplicit false
namespace MPI.Necessity
open Finite KRL
variable {k r l : Bool} {n q N : Nat} {A : Type}

def MinimumCost (pay : A → Nat) (b : Nat) :=
  (∃ p, pay p = b) ∧ ∀ p, b ≤ pay p

def reuse (k r l : Bool) (n q N a : Nat) :=
  a ≤ n ∧ (k = true ∨ a = 0) ∧
  ∀ i, i ≤ n → (k = true ∨ i = 0) → term r l n q N a ≤ term r l n q N i

/-- This is a reduction over arbitrary library profiles to one common
depth. There is no restriction to symmetric libraries in the lower bound. -/
theorem library_value (hq : 2 ≤ q) (k r l : Bool) (n N : Nat) :
    ∃ a, reuse k r l n q N a ∧
      MinimumCost (fun p : Library k r l n q => p.sum N) (N * term r l n q N a) := by
  obtain ⟨a,ha,hk,h,_⟩ := formula (by decide : 0 < 1) hq k r l false n N
  exact ⟨a,⟨ha,hk,h⟩,⟨uniform r l hq ha hk,uniform_cost _ _ _ _ _ _⟩,
    fun p => library_lower hq p h⟩

/-- For any priced experiment on a uniform hidden tag, the sum of
optimal costs is attainable if the query and proof events are disjoint
and every query policy is compatible with every library profile. -/
theorem compose (hq : 2 ≤ q) (k r l : Bool) (n N : Nat)
    (pay : A → Nat) (C : Nat) (h : MinimumCost pay C) :
    ∃ a, reuse k r l n q N a ∧
      MinimumCost (fun z : A × Library k r l n q => pay z.1 + z.2.sum N)
        (C + N * term r l n q N a) := by
  obtain ⟨a,ha,⟨b,hb⟩,low⟩ := library_value hq k r l n N
  obtain ⟨⟨p,hp⟩,lb⟩ := h
  exact ⟨a,ha,⟨(p,b),by simp only [hp,hb]⟩,
    fun z => Nat.add_le_add (lb z.1) (low z.2)⟩

open DFA DFA.Price
variable {d : Nat} {ws : List (Word d)}

theorem localized_le (c : Cell d) (P F j : Nat) (p : Play d ws) :
    part c P F j p ≤ cost P F (c.truth j) p := by
  induction p with
  | done => exact Nat.le_refl _
  | buy _ _ ih | predict _ _ ih =>
    simp only [part,cost]
    exact Nat.add_le_add (by split <;> omega) (ih _)

def testsBill (c : Cell d) (P F N : Nat) (p : Play d ws) :=
  total (List.range N) fun j => cost P F (c.truth j) p

theorem test_opt (c : Cell d) (P F N : Nat) (need : List Nat) (nd : need.Nodup)
    (sub : need ⊆ List.range N) (tests : ws.map c.test = need.map some) :
    MinimumCost (fun p : Play d ws => testsBill c P F N p)
      (tariff P F N need.length) := by
  constructor
  · obtain ⟨p,h⟩ := attain c P F (List.range N) need List.nodup_range nd sub tests
    rw [List.length_range] at h
    exact ⟨p,h⟩
  · intro p
    have req : requested c ws need := by
      intro i hi
      have hm : some i ∈ ws.map c.test := by
        rw [tests]
        exact List.mem_map.mpr ⟨i,hi,rfl⟩
      exact List.mem_map.mp hm
    have h := digit c P F p (List.range N) need nd List.nodup_range sub req
    rw [List.length_range] at h
    exact Nat.le_trans h (mono fun j _ => localized_le c P F j p)

/-- Any adaptive paid probe is permitted, including probes outside ws.
The tag j is made public for service only after the last prediction. -/
theorem priced_reuse (hq : 2 ≤ q) (k r l : Bool) (n N : Nat)
    (c : Cell d) (P F : Nat) (need : List Nat) (nd : need.Nodup)
    (sub : need ⊆ List.range N) (tests : ws.map c.test = need.map some) :
    ∃ a, reuse k r l n q N a ∧
      MinimumCost (fun z : Play d ws × Library k r l n q =>
        testsBill c P F N z.1 + z.2.sum N)
        (tariff P F N need.length + N * term r l n q N a) := by
  apply compose hq
  exact test_opt c P F N need nd sub tests

/-- Sanity check. A free observation transcript and a single tag reproduce
the cold service bill when no preparation is possible. -/
theorem one_tag (hq : 2 ≤ q) (r l : Bool) (n : Nat) :
    MinimumCost (fun p : Library false r l n q => p.sum 1) (suffix r l n q) := by
  obtain ⟨a,⟨_,ha,_⟩,opt⟩ := library_value hq false r l n 1
  have eq := ha.resolve_left (by decide)
  simpa [eq,term_zero] using opt


/-- Interchanging two phases. The setup can depend only on checked answers,
not on the actual digit, unrequested probes or a hidden control state. -/
abbrev Book (n q : Nat) := Library true true false n q

def after (c : Cell d) (ws : List (Word d)) (N : Nat)
    (B : List Bool → Book n q) :=
  total (List.range N) fun j =>
    let p := B (ws.map (c.truth j))
    total (List.range N) p.build + p.online j

theorem summand {xs : List Nat} (f : Nat → Nat) {j : Nat} (h : j ∈ xs) :
    f j ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [Finite.cons]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    · have := ih e; omega

theorem individual (hq : 2 ≤ q) (p : Book n q) {j : Nat} (hj : j ∈ List.range N) :
    n+q ≤ total (List.range N) p.build + p.online j := by
  have a : p.height j ≤ p.build j := (run_min true _).2 _ (p.certified j)
  have b := summand p.build hj
  have e : q*((n-p.height j)+1) ≤ p.online j :=
    (reset _ true _).2 _ (p.served j)
  have u := Nat.mul_le_mul_right (n-p.height j) (show 1 ≤ q by omega)
  rw [Nat.mul_add,Nat.mul_one] at e
  omega

def focus (n q j : Nat) : Book n q where
  height i := if i=j then n else 0
  build i := if i=j then n else 0
  online i := q*((n-(if i=j then n else 0))+1)
  cap _ := by split <;> omega
  permit _ := .inl rfl
  certified _ := (run_min true _).1
  served _ := (reset _ true _).1

def decode (c : Cell d) : List (Word d) → List Bool → Nat
  | w::tail, b::bs =>
    if c.test w = none ∨ b = false then decode c tail bs else (c.test w).getD 0
  | _, _ => 0

theorem identify (c : Cell d) (j : Nat) (h : some j ∈ ws.map c.test) :
    decode c ws (ws.map (c.truth j)) = j := by
  induction ws with
  | nil => contradiction
  | cons w tail ih =>
    rw [List.map_cons,decode]
    simp only [List.map_cons,List.mem_cons] at h
    cases e : c.test w with
    | none =>
      rw [if_pos (.inl rfl)]
      exact ih (h.resolve_left (by simp [e]))
    | some i =>
      rw [c.local_eq w i e]
      by_cases eq : j = i
      · simp [eq]
      · simp [eq,ih (h.resolve_left (by simp [e,eq]))]

theorem focused (hq : 2 ≤ q) (n : Nat) {j : Nat} (hj : j ∈ List.range N) :
    total (List.range N) (focus n q j).build + (focus n q j).online j = n+q := by
  apply Nat.le_antisymm _ (individual hq _ hj)
  have u := Feedback.one (List.nodup_range (n := N)) (fun i => i=j)
    (fun _ _ a b => a.trans b.symm) n
  simp only [focus,if_true,Nat.sub_self,Nat.zero_add,Nat.mul_one]
  exact Nat.add_le_add_right u _

/-- The two exact prices differ only in which side of the feedback
transcript the library is sealed. The same tests expose the same digit.
The second equality permits *every* function of the checked transcript. -/
theorem timing (hq : 2 ≤ q) (many : q*n ≤ N)
    (c : Cell d) (P F : Nat) (tests : ws.map c.test = (List.range N).map some) :
    MinimumCost (fun z : Play d ws × Book n q =>
      testsBill c P F N z.1 + z.2.sum N)
      (tariff P F N N + N*(q*n+q)) ∧
    MinimumCost (fun z : Play d ws × (List Bool → Book n q) =>
      testsBill c P F N z.1 + after c ws N z.2)
      (tariff P F N N + N*(n+q)) := by
  have t := test_opt c P F N _ List.nodup_range (fun _ x => x) tests
  rw [List.length_range] at t
  obtain ⟨⟨p,hp⟩,lb⟩ := t
  have z : suffix true false n q = q*n+q := by simp [suffix,work,Nat.mul_add]
  constructor
  · constructor
    · refine ⟨(p,uniform true false hq (Nat.zero_le n) (.inl rfl)),?_⟩
      simp only [hp,uniform_cost,term_zero,z]
    · rintro ⟨a,b⟩
      refine Nat.add_le_add (lb a) (library_lower hq b ?_)
      intro i _ _
      have h := floor true false n q N i
      rwa [z,Nat.min_eq_left (by omega)] at h
  · constructor
    · let B := fun bs => focus n q (decode c ws bs)
      refine ⟨(p,B),?_⟩
      have e (j : Nat) (hj : j ∈ List.range N) : B (ws.map (c.truth j)) = focus n q j := by
        have hm : some j ∈ ws.map c.test := by
          rw [tests]
          exact List.mem_map.mpr ⟨j,hj,rfl⟩
        exact congrArg (focus n q) (identify c j hm)
      have eq : after c ws N B = total (List.range N) (fun _ => n+q) := by
        unfold after total
        apply congrArg List.sum
        apply List.map_congr_left
        intro j hj
        simp only [e j hj]
        exact focused hq n hj
      rw [Feedback.constant,List.length_range] at eq
      simp only [hp,eq]
    · rintro ⟨a,b⟩
      refine Nat.add_le_add (lb a) ?_
      have h : total (List.range N) (fun _ => n+q) ≤ after c ws N b :=
        mono fun _ hj => individual hq _ hj
      rwa [Feedback.constant,List.length_range] at h

/-- A concrete equality cell for every tag count. The words are unary,
and the language at tag j accepts precisely the word of length j. -/
def unary : Cell 1 where
  test w := some w.length
  truth j w := decide (j = w.length)
  local_eq w i e := by rw [← Option.some.inj e]; intro j; rfl
  fixed _ e := by contradiction

theorem unary_tests (N : Nat) :
    ((List.range N).map (fun i => List.replicate i (0 : Fin 1))).map unary.test =
      (List.range N).map some := by
  simp [List.map_map,Function.comp_def,unary]

/-- No rounding or guessed warm library in the numerical comparison. -/
theorem example16 :
    Optimum true false true false 256 16 16 256 7953 := by
  have h : ∀ i : Fin 17, 7952 ≤ term false true 16 16 256 i.val := by decide
  exact assemble (m := 256) (n := 16) (q := 16) (N := 256)
    (a := 4) (b := 7952) (by decide) (by decide) (by decide) (.inl rfl)
    (fun i hi _ => h ⟨i,by omega⟩) (by decide) false

end MPI.Necessity
