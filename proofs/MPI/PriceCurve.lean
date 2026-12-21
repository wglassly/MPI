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
