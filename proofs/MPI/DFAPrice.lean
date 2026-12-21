import MPI.DFALower

/-! Price-sensitive converse for one hidden digit. The other digits,
other side information and the learner tape are fixed. Each word tests
at most one equality with this digit. A successful prediction is free.
Every charged event here is localized to the digit it touches. -/
set_option autoImplicit false
namespace MPI.DFA.Price
open MPI.Finite
variable {d : Nat} {ws : List (Word d)}

structure Cell (d : Nat) where
  test : Word d → Option Nat
  truth : Nat → Rule d
  local_eq : ∀ w i, test w = some i → ∀ a, truth a w = decide (a = i)
  fixed : ∀ w, test w = none → ∀ a, truth a w = truth 0 w

def part (c : Cell d) (P F a : Nat) : {ws : List (Word d)} → Play d ws → Nat
  | _, .done => 0
  | _, .buy w more =>
    (if (c.test w).isSome then P else 0) + part c P F a (more (c.truth a w))
  | w::_, .predict b more =>
    (if (c.test w).isSome then F * loss b (c.truth a w) else 0) +
      part c P F a (more (c.truth a w))

def requested (c : Cell d) (ws : List (Word d)) (need : List Nat) :=
  ∀ i ∈ need, ∃ w ∈ ws, c.test w = some i

/-- Total Bayes cost over all live values, before dividing by their count. -/
def tariff (P F : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | n, t+1 => if n ≤ 1 then 0 else min (n*P) F + tariff P F (n-1) t

theorem longer (P F t n : Nat) : tariff P F n t ≤ tariff P F n (t+1) := by
  induction t generalizing n with
  | zero => simp [tariff]
  | succ t ih =>
    conv => rhs; rw [tariff]
    conv => lhs; rw [tariff]
    split
    · exact Nat.le_refl _
    · exact Nat.add_le_add_left (ih (n-1)) _

theorem first_half (P F t n h : Nat) (pos : 0 < h) (ht : t+h ≤ n) :
    t * min (h*P) F ≤ tariff P F n t := by
  induction t generalizing n with
  | zero => simp [tariff]
  | succ t ih =>
    rw [tariff,if_neg (by omega),Nat.succ_mul,Nat.add_comm]
    have le := Nat.mul_le_mul_right P (show h ≤ n by omega)
    exact Nat.add_le_add (by omega) (ih (n-1) (by omega))

private theorem erase_sum (live : List Nat) (i : Nat) (hit : i ∈ live) (f : Nat → Nat) :
    total live f = f i + total (live.erase i) f := by
  suffices ∀ xs ys : List Nat, xs.Perm ys → total xs f = total ys f from
    this _ _ (List.perm_cons_erase hit)
  intro xs ys eq
  induction eq with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [cons]; omega
  | trans _ _ l r => exact l.trans r

private theorem advance (c : Cell d) (w : Word d) (tail : List (Word d))
    (live need : List Nat) (dn : need.Nodup) (dl : live.Nodup) (incl : need ⊆ live)
    (req : requested c (w::tail) need) (P F : Nat)
    (now : Bool → Nat) (after : Bool → Nat → Nat)
    (fee : ∀ i, c.test w = some i → 1 < live.length →
      min (live.length*P) F ≤ now true + (live.length-1)*now false)
    (rest : ∀ b xs ys, ys.Nodup → xs.Nodup → ys ⊆ xs → requested c tail ys →
      tariff P F xs.length ys.length ≤ total xs (after b)) :
    tariff P F live.length need.length ≤ total live (fun a => now (c.truth a w) + after (c.truth a w) a) := by
  by_cases z : need.length = 0
  · simp [z,tariff]
  by_cases large : live.length ≤ 1
  · cases a : need.length <;> simp [tariff,large]
  by_cases touched : ∃ i ∈ live, c.test w = some i
  · obtain ⟨i,hi,e⟩ := touched
    have stay (a : Nat) (ha : a ∈ live.erase i) : c.truth a w = false := by
      have ne : a ≠ i := fun eq => dl.not_mem_erase (eq ▸ ha)
      simp [c.local_eq w i e,ne]
    have next := rest false (live.erase i) (need.erase i) (dn.erase _) (dl.erase _)
      (by
        intro a ha
        have ne : a ≠ i := fun eq => dn.not_mem_erase (eq ▸ ha)
        exact (List.mem_erase_of_ne ne).mpr (incl (List.mem_of_mem_erase ha)))
      (by
        intro a ha
        obtain ⟨v,hv,f⟩ := req a (List.mem_of_mem_erase ha)
        refine ⟨v, (List.mem_cons.mp hv).resolve_left ?_, f⟩
        intro eq
        subst v
        have eq' := Option.some.inj (f.symm.trans e)
        exact dn.not_mem_erase (eq' ▸ ha))
    have shrink : tariff P F live.length need.length ≤
        min (live.length*P) F + tariff P F (live.erase i).length (need.erase i).length := by
      rw [List.length_erase_of_mem hi,List.length_erase]
      cases n : need.length with
      | zero => omega
      | succ t =>
        conv => lhs; rw [tariff,if_neg large]
        apply Nat.add_le_add_left
        split
        · exact Nat.le_refl _
        · exact longer ..
    have other : total (live.erase i) (fun x => now false + after false x) ≤
        total (live.erase i) (fun x => now (c.truth x w) + after (c.truth x w) x) :=
      mono fun x hx => by rw [stay x hx]; exact Nat.le_refl _
    rw [splitSum,Decoder.constant] at other
    rw [erase_sum live i hi,c.local_eq w i e i,decide_eq_true rfl]
    rw [List.length_erase_of_mem hi] at other
    have := fee i e (by omega)
    omega
  · have no (a : Nat) (ha : a ∈ live) : c.test w ≠ some a :=
      fun e => touched ⟨a,ha,e⟩
    have r : requested c tail need := by
      intro a ha
      obtain ⟨v,hv,e⟩ := req a ha
      exact ⟨v,(List.mem_cons.mp hv).resolve_left (fun eq => no _ (incl ha) (eq ▸ e)),e⟩
    have same : ∃ b, ∀ a ∈ live, c.truth a w = b := by
      cases e : c.test w with
      | none => exact ⟨_,fun a _ => c.fixed w e a⟩
      | some i =>
        refine ⟨false,?_⟩
        intro a ha
        have ne : a ≠ i := fun eq => no a ha (eq.symm ▸ e)
        simp [c.local_eq w i e, ne]
    obtain ⟨b,hb⟩ := same
    exact Nat.le_trans (rest b _ _ dn dl incl r) (mono fun a ha => by
      rw [hb a ha]; exact Nat.le_add_left ..)

theorem digit (c : Cell d) (P F : Nat) (p : Play d ws)
    (live need : List Nat) (dn : need.Nodup) (dl : live.Nodup)
    (incl : need ⊆ live) (req : requested c ws need) :
    tariff P F live.length need.length ≤ total live (fun a => part c P F a p) := by
  induction p generalizing live need with
  | done =>
    have e : need = [] := by
      cases need with
      | nil => rfl
      | cons i is => obtain ⟨_,v,_⟩ := req i (by simp); simp at v
    simp [tariff,e]
  | @buy ws w more ih =>
    simp only [part]
    exact advance c w ws live need dn dl incl
      (fun i hi => by
        obtain ⟨v,hv,e⟩ := req i hi
        exact ⟨v,List.mem_cons_of_mem _ hv,e⟩)
      P F (fun _ => if (c.test w).isSome then P else 0)
      (fun b a => part c P F a (more b)) (fun i e _ => by
        simp only [e,Option.isSome_some,if_true]
        have z : live.length * P = P + (live.length-1)*P := by
          conv => lhs; rw [show live.length = live.length-1+1 by omega,Nat.succ_mul]
          omega
        omega) ih
  | @predict w ws b more ih =>
    simp only [part]
    exact advance c w ws live need dn dl incl req P F
      (fun z => if (c.test w).isSome then F * loss b z else 0)
      (fun z a => part c P F a (more z)) (fun i e pos => by
        have a := Nat.mul_le_mul_right F (show 1 ≤ live.length-1 by omega)
        cases b <;> simp [e,loss] <;> omega) ih

/-- With b uniform values and t ≤ floor(b/2) required tests, conditioning
on all other digits leaves at least t min(floor(b/2) P,F) total cost. -/
theorem digit_price (c : Cell d) (P F b t : Nat) (hb : 2 ≤ b) (ht : t ≤ b/2)
    (p : Play d ws) (req : requested c ws (List.range t)) :
    t * min (b/2*P) F ≤ total (List.range b) (fun a => part c P F a p) := by
  have m := digit c P F p (List.range b) (List.range t)
    List.nodup_range List.nodup_range (by
      intro a ha; simp only [List.mem_range] at *; omega) req
  rw [List.length_range,List.length_range] at m
  exact Nat.le_trans (first_half _ _ _ _ _ (by omega) (by omega)) m

/-- Once the digit is known, its remaining predictions cost nothing. -/
def known (f : Rule d) : (words : List (Word d)) → Play d words
  | [] => .done
  | w::tail => .predict (f w) fun _ => known f tail

theorem free (P F : Nat) (f : Rule d) (words : List (Word d)) :
    cost P F f (known f words) = 0 := by
  induction words <;> simp_all [known,cost,loss]

def action {w : Word d} (buy : Bool) (next : Bool → Play d ws) : Play d (w::ws) :=
  if buy then .buy w (fun a => .predict a fun _ => next a)
  else .predict false next

theorem action_cost (w : Word d) (P F : Nat) (f : Rule d) (buy : Bool)
    (next : Bool → Play d ws) :
    cost P F f (action (w:=w) buy next) =
      (if buy then P else if f w then F else 0) + cost P F f (next (f w)) := by
  cases buy <;> cases h : f w <;> simp [action,cost,h,loss]

/-- Matching strategy for t distinct requests on a single uniform digit.
The upper bound pays all probes, while the converse permits probes anywhere. -/
theorem attain (c : Cell d) (P F : Nat) (live need : List Nat) (dl : live.Nodup)
    (dn : need.Nodup) (incl : need ⊆ live)
    (test : ws.map c.test = need.map some) :
    ∃ p : Play d ws, total live (fun a => cost P F (c.truth a) p) =
      tariff P F live.length need.length := by
  induction ws generalizing live need with
  | nil =>
    have e : need = [] := by simpa using test.symm
    exact ⟨.done,by simp [cost,Decoder.constant,e,tariff]⟩
  | cons w ws ih =>
    cases need with
    | nil => simp at test
    | cons i need =>
      obtain ⟨e,tail⟩ := List.cons.inj test
      obtain ⟨distinct,nd⟩ := List.nodup_cons.mp dn
      have hi := incl (List.mem_cons_self (a:=i) (l:=need))
      have untested (a : Nat) (ha : a ∈ live.erase i) : c.truth a w = false := by
        have ne : a ≠ i := fun eq => dl.not_mem_erase (eq ▸ ha)
        simp [c.local_eq w i e,ne]
      by_cases last : live.length ≤ 1
      · refine ⟨known (c.truth i) _,?_⟩
        have z : live.erase i = [] :=
          List.length_eq_zero_iff.mp (by rw [List.length_erase_of_mem hi]; omega)
        rw [erase_sum live i hi,z,free,List.length_cons,tariff,if_pos last]
        rfl
      obtain ⟨rest,bill⟩ := ih (live.erase i) need (dl.erase _) nd (by
        intro a ha
        have ne : a ≠ i := fun eq => distinct (eq ▸ ha)
        exact (List.mem_erase_of_ne ne).mpr (incl (List.mem_cons_of_mem _ ha))) tail
      let buy := decide (live.length * P ≤ F)
      let more (b : Bool) := if b then known (c.truth i) ws else rest
      refine ⟨action buy more,?_⟩
      have eq : total (live.erase i) (fun a => cost P F (c.truth a) (action (w:=w) buy more)) =
          total (live.erase i) (fun a => (if buy then P else 0) + cost P F (c.truth a) rest) := by
        apply Nat.le_antisymm <;> apply mono <;> intro a ha <;>
          simp [action_cost,untested a ha,more]
      rw [erase_sum live i hi,eq,splitSum,Decoder.constant,bill,
          List.length_erase_of_mem hi, action_cost,c.local_eq w i e i,decide_eq_true rfl,
          List.length_cons,tariff,if_neg last]
      have z : live.length * P = (live.length-1)*P + P := by
        conv => lhs; rw [show live.length = live.length-1+1 by omega,Nat.succ_mul]
      by_cases b : live.length * P ≤ F <;> simp [more,free,buy,b] <;> omega

end MPI.DFA.Price
