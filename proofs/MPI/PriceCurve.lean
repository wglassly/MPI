import MPI.Residual
import MPI.DFAPrice

/-! Finite price curves. A row (w,z) contributes w * min(price,z).
Stream and target denominators are cleared outside the curve. -/
set_option autoImplicit false
namespace MPI.PriceCurve
open MPI.Finite

abbrev Rows := List (Nat × Nat)
def value (rows : Rows) (p : Nat) := total rows fun x => x.1 * min p x.2
def tailMass (rows : Rows) (p : Nat) := total rows fun x => if p < x.2 then x.1 else 0

theorem marginal (rows : Rows) (p : Nat) :
    value rows (p+1) = value rows p + tailMass rows p := by
  unfold value tailMass
  rw [← splitSum]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  split
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.mul_succ]
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.add_zero]

theorem response (xs ys : Rows) :
    (∀ p, value xs p = value ys p) ↔ (∀ p, tailMass xs p = tailMass ys p) := by
  constructor
  · intro h p
    have e := h (p+1)
    rw [marginal,marginal,h p] at e
    exact Nat.add_left_cancel e
  · intro h p
    induction p with
    | zero =>
      have z (rs : Rows) : value rs 0 = 0 := by
        unfold value
        induction rs <;> simp_all
      rw [z,z]
    | succ p ih => rw [marginal,marginal,h p,ih]

theorem combine (xs ys : Rows) (p : Nat) :
    value (xs ++ ys) p = value xs p + value ys p := by
  unfold value
  induction xs <;> simp_all [Nat.add_assoc]

variable {ι σ α : Type}
def grammarRows (is : List ι) (ss : List σ) (a : σ → ι → Bool) (w : ι → Nat) : Rows :=
  is.map fun i => (w i, hits ss a i)

theorem grammar_value (is : List ι) (ss : List σ) (a : σ → ι → Bool) (w : ι → Nat) (r : Nat) :
    value (grammarRows is ss a w) r = total is (fun i => min r (hits ss a i) * w i) := by
  simp [grammarRows,value,total,Function.comp_def,Nat.mul_comm]

/-- Supports weighted work, including the per-index penalty for a wrong early decision. -/
theorem work (is : List ι) (ss : List σ) (a : σ → ι → Bool) (r : Nat)
    (w b : ι → Nat) (q : σ → ι → Nat) (B : Nat) (Q : σ → Nat)
    (hb : total is b ≤ B) (hq : ∀ s ∈ ss, total is (q s) ≤ Q s)
    (h : ∀ i ∈ is, ∀ s ∈ ss, a s i → w i ≤ b i + q s i) :
    value (grammarRows is ss a w) r +
      total is (fun i => penalty r (hits ss a i) (w i) (b i)) ≤ r * B + total ss Q := by
  rw [grammar_value,← splitSum]
  exact ledger is ss a r w b q B Q hb hq h

open MPI.Code in
theorem grammar [DecidableEq ι] {q H D : Nat} {xs : List α}
    (is : List ι) (ss : List σ) (G : ProductLaw q)
    (val : ι → α → Fin q) (g : ι → α → Nat) (u : α → Nat)
    (words : σ → List (List ι)) (v : σ → α → Nat) (b : α → Nat) (r : Nat)
    (hq : 1 < q) (hd : 0 < D) (full : xs.length = q^is.length)
    (early : Replies q H b (Setup xs.length D H is ss G val g u words v) xs 0 1) :
    xs.length * value (grammarRows is ss (fun s => active (words s)) (fun _ => 1)) r ≤
      r * total xs b + total ss (fun s => total xs (v s)) +
      xs.length * total ss (fun s => residual [] (words s)) := by
  rw [grammar_value]
  simp only [Nat.mul_one]
  exact grammar_converse is ss G val g u words v b r hq hd full early

open MPI.DFA MPI.DFA.Price
def digitRows (P : Nat) : Nat → Nat → Rows
  | _, 0 => []
  | n, t+1 => if n ≤ 1 then [] else (1,n*P) :: digitRows P (n-1) t

theorem digit_value (P F n t : Nat) :
    value (digitRows P n t) F = tariff P F n t := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [digitRows,tariff]
    split
    · rfl
    · unfold value at *
      rw [cons,Nat.one_mul,Nat.min_comm F,ih]

variable {d : Nat} {ws : List (Word d)}
theorem digit_lower (c : Cell d) (P F : Nat) (p : Play d ws)
    (live need : List Nat) (dn : need.Nodup) (dl : live.Nodup)
    (incl : need ⊆ live) (req : requested c ws need) :
    value (digitRows P live.length need.length) F ≤ total live (fun a => part c P F a p) := by
  rw [digit_value]
  exact digit c P F p live need dn dl incl req

theorem digit_upper (c : Cell d) (P F : Nat) (live need : List Nat)
    (dl : live.Nodup) (dn : need.Nodup) (incl : need ⊆ live)
    (test : ws.map c.test = need.map some) :
    ∃ p : Play d ws, total live (fun a => cost P F (c.truth a) p) =
      value (digitRows P live.length need.length) F := by
  rw [digit_value]
  exact attain c P F live need dl dn incl test

/-- The optimizing strategy can correlate the two parts. For each fixed
other input one needs only a conditional lower bound on the part charged
to this channel. Counts on the product space charge each event once. -/
theorem mixed (xs : List α) (ys : List σ) (g d : Rows) (r f slack : Nat)
    (a b : α → σ → Nat)
    (ha : ∀ y ∈ ys, value g r ≤ total xs (fun x => a x y) + slack)
    (hb : ∀ x ∈ xs, value d f ≤ total ys (b x)) :
    ys.length * value g r + xs.length * value d f ≤
      total xs (fun x => total ys (fun y => a x y + b x y)) + ys.length * slack := by
  have copies {β : Type} (l : List β) (n : Nat) : total l (fun _ => n) = l.length * n := by
    induction l <;> simp_all only [nil,cons,List.length_nil,List.length_cons,
      Nat.zero_mul,Nat.succ_mul,Nat.add_comm]
  have ga := mono ha
  have db := mono hb
  rw [copies,splitSum,copies,swap] at ga
  rw [copies] at db
  simp only [splitSum]
  change ys.length * value g r ≤ total xs (fun x => total ys (a x)) + ys.length * slack at ga
  omega
end MPI.PriceCurve

/-! Inverse on the whole nonnegative integer grid. The affine supporting
lines are the costs of policies that minimize at the indicated prices.
No finite price cutoff is assumed. -/
namespace MPI.PriceCurve
open MPI.Finite

def increment (f : Nat → Nat) (p : Nat) := f (p+1) - f p

/-- A marginal drop at z has weight Δf(z-1)-Δf(z). -/
def drops (f : Nat → Nat) : Nat → Rows
  | 0 => []
  | n+1 => (increment f n - increment f (n+1), n+1) :: drops f n

private theorem minimumAt (g : Nat → Nat) :
    ∃ n, ∀ p, g n ≤ g p := by
  have aux : ∀ k, (∃ i, g i = k) → ∃ n, ∀ p, g n ≤ g p := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨i, hi⟩
      by_cases h : ∃ j, g j < k
      · obtain ⟨j,hj⟩ := h
        exact ih (g j) hj ⟨j,rfl⟩
      · refine ⟨i,fun j => ?_⟩
        exact hi ▸ Nat.le_of_not_gt (fun hj => h ⟨j, hj⟩)
  exact aux (g 0) ⟨0,rfl⟩

private theorem tail_drops (f : Nat → Nat)
    (h : ∀ p, increment f (p+1) ≤ increment f p) (n p : Nat) :
    tailMass (drops f n) p + increment f n = increment f (min p n) := by
  induction n with
  | zero => simp [drops,tailMass]
  | succ n ih =>
    rw [drops]
    unfold tailMass at ih ⊢
    rw [cons]
    dsimp only
    split
    · rename_i hp
      rw [Nat.min_eq_left (by omega : p ≤ n)] at ih
      rw [Nat.min_eq_left (by omega : p ≤ n+1)]
      have := h n
      omega
    · rename_i hp
      rw [Nat.min_eq_right (by omega : n ≤ p)] at ih
      rw [Nat.min_eq_right (by omega : n+1 ≤ p)]
      omega

/-- Every nondecreasing discretely concave natural-valued function
has a finite capped-sum representation plus its affine part. -/
theorem discrete_representation (f : Nat → Nat)
    (inc : ∀ p, f p ≤ f (p+1))
    (dec : ∀ p, increment f (p+1) ≤ increment f p) :
    ∃ b rs, ∀ p, f p = f 0 + b*p + value rs p := by
  obtain ⟨n,hn⟩ := minimumAt (increment f)
  have stable (k : Nat) : increment f (n+k) = increment f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact Nat.le_antisymm (Nat.le_trans (dec (n+k)) (Nat.le_of_eq ih)) (hn _)
  refine ⟨increment f n,drops f n,?_⟩
  intro p
  induction p with
  | zero =>
    have z (rs : Rows) : value rs 0 = 0 := by
      unfold value
      induction rs <;> simp_all
    simp [z]
  | succ p ih =>
    have eq : increment f (min p n) = increment f p := by
      by_cases hp : p ≤ n
      · rw [Nat.min_eq_left hp]
      · rw [Nat.min_eq_right (by omega)]
        have hs := stable (p-n)
        rw [Nat.add_sub_of_le (by omega : n ≤ p)] at hs
        exact hs.symm
    have ht := tail_drops f dec n p
    rw [eq] at ht
    have next : f (p+1) = f p + increment f p := by
      unfold increment
      have := inc p
      omega
    rw [next,ih,marginal,Nat.mul_succ]
    omega

theorem fixed_law (f : Nat → Nat)
    (support : ∀ p, ∃ a b : Nat, f p = a+b*p ∧ ∀ q, f q ≤ a+b*q) :
    ∃ b rs, ∀ p, f p = f 0 + b*p + value rs p := by
  apply discrete_representation
  · intro p
    obtain ⟨a,b,e,h⟩ := support (p+1)
    rw [Nat.mul_succ] at e
    have := h p
    omega
  · intro p
    obtain ⟨a,b,e,h⟩ := support (p+1)
    have l := h p
    have r := h (p+1+1)
    rw [Nat.mul_succ,Nat.mul_succ] at r
    rw [Nat.mul_succ] at e
    unfold increment
    omega

/-- The witnesses may form an infinite family. The hypothesis on V
is the minimax step, supplied separately at each grid price. -/
theorem envelope {W : Type} (D : W → Nat → Nat) (V : Nat → Nat)
    (support : ∀ ν p, ∃ a b : Nat, D ν p = a+b*p ∧ ∀ q, D ν q ≤ a+b*q)
    (sharp : ∀ p, (∀ ν, D ν p ≤ V p) ∧ ∃ ν, V p = D ν p) :
    ∃ (b : W → Nat) (rs : W → Rows),
    (∀ ν p, D ν p = D ν 0 + b ν*p + value (rs ν) p) ∧
    ∀ p, (∀ ν, D ν 0 + b ν*p + value (rs ν) p ≤ V p) ∧
      ∃ ν, V p = D ν 0 + b ν*p + value (rs ν) p := by
  let ex (ν : W) := fixed_law (D ν) (support ν)
  let b (ν : W) := Classical.choose (ex ν)
  let rs (ν : W) := Classical.choose (Classical.choose_spec (ex ν))
  have form (ν : W) (p : Nat) : D ν p = D ν 0 + b ν*p + value (rs ν) p :=
    Classical.choose_spec (Classical.choose_spec (ex ν)) p
  refine ⟨b,rs,form,fun p => ⟨?_,?_⟩⟩
  · intro ν
    rw [← form]
    exact (sharp p).1 ν
  · obtain ⟨ν,hν⟩ := (sharp p).2
    exact ⟨ν,hν.trans (form ν p)⟩

/-- Separate resource constraints. The allocation d is in units of
weight, so partial units are encoded by clearing common denominators. -/
theorem split_resources {ι : Type} (is : List ι) (w z d : ι → Nat)
    (B R slack : Nat) (hd : ∀ i ∈ is, d i ≤ w i)
    (hb : total is d ≤ B) (hr : total is (fun i => z i * (w i - d i)) ≤ R + slack) :
    ∀ x, total is (fun i => w i * min x (z i)) ≤ x*B + R + slack := by
  intro x
  calc
    _ ≤ total is (fun i => x*d i + z i*(w i-d i)) := by
      apply mono
      intro i hi
      have eq : w i = d i + (w i - d i) := by have := hd i hi; omega
      calc
        _ = min x (z i)*d i + min x (z i)*(w i-d i) := by
          rw [← Nat.mul_add, ← eq, Nat.mul_comm]
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_left ..))
          (Nat.mul_le_mul_right _ (Nat.min_le_right ..))
    _ ≤ _ := by
      rw [splitSum,scale,Nat.add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) hr

/-- In the two-world example take k of N copies of world two.
The cost of the first policy is N for every witness, so the splits
range from (2N,0) to (0,2N) in units of two. -/
theorem attribution (N k : Nat) (hk : k ≤ N) :
    let tested := (N-k)*1 + k*3
    let best := (N-k)*1 + k*1
    best = N ∧ best ≤ tested ∧
    3*N-tested = 2*(N-k) ∧ tested-best = 2*k := by
  dsimp
  omega

end MPI.PriceCurve
