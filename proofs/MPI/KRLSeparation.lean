import MPI.ProofDag

/-! Three interventions in one inference system. The endpoint is a reusable
lemma. Each public request has its own delivery event. A cold run can install
the endpoint only after deriving it, at a price of one additional event. -/
namespace MPI.KRL
open ProofDag
set_option autoImplicit false

/-- Two premise slots, the same judgment. The rule is fixed for both
representations. Only the ability to point twice to one derivation changes. -/
inductive Rule : Rules Nat where
  | step (i : Nat) : Rule [i,i] (i+1)

inductive Unfolded : Nat → Nat → Prop where
  | source : Unfolded 0 0
  | step {i a b} : Unfolded i a → Unfolded i b → Unfolded (i+1) (a+b+1)

def Run (share : Bool) (n c : Nat) : Prop :=
  if share then Seq Rule [0] [n] c else Unfolded n c

def work (share : Bool) (n : Nat) := if share then n else 2^n-1

variable {n q b : Nat} {r l : Bool}

theorem tree_size (h : Unfolded n b) : b+1 = 2^n := by
  induction h with
  | source => rfl
  | step _ _ ha hb => rw [Nat.pow_succ]; omega

theorem expand (n : Nat) : Unfolded n (2^n-1) := by
  induction n with
  | zero => exact .source
  | succ n ih =>
    have := Nat.two_pow_pos n
    rw [show 2^(n+1)-1 = (2^n-1)+(2^n-1)+1 by rw [Nat.pow_succ]; omega]
    exact .step ih ih

theorem chain (a t : Nat) (Γ : List Nat) (h : a ∈ Γ) :
    Seq Rule Γ [a+t] t := by
  induction t generalizing Γ a with
  | zero => exact .done (by simpa using h)
  | succ t ih =>
    refine .line (ps := [a,a]) (by simpa using h) (.step a) ?_
    rw [show a + (t+1) = a+1+t by omega]
    exact ih _ _ (by simp)

theorem reach {Γ goals : List Nat} (h : Seq Rule Γ goals b)
    (a : Nat) (ha : ∀ i ∈ Γ, i ≤ a) : ∀ i ∈ goals, i ≤ a+b := by
  induction h generalizing a with
  | done sub => exact fun i hi => ha i (sub hi)
  | line sub rule _ ih =>
    cases rule with
    | step j =>
      have hj := ha j (sub (by simp))
      rw [show a + (_ + 1) = a+1+_ from Nat.add_right_comm a _ 1]
      apply ih
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hm
      · omega
      · exact Nat.le.step (ha _ hm)

theorem run_min (r : Bool) (n : Nat) :
    Run r n (work r n) ∧ ∀ c, Run r n c → work r n ≤ c := by
  cases r
  · refine ⟨expand n,?_⟩
    intro c h
    have := tree_size (n := n) (b := c) h
    simp only [work,Bool.false_eq_true,if_false]
    omega
  · constructor
    · simpa [work,Run] using chain 0 n [0] (by simp)
    · intro c h
      simpa [work] using reach (Γ := [0]) (goals := [n]) (b := c) h 0 (by simp) n (by simp)

/-- The warm suffix costs one delivery per request. Keep is optional and
can be delayed. Forget discards all derived judgments after this request. -/
inductive Cold (r l : Bool) (n : Nat) : Nat → Nat → Prop where
  | stop : Cold r l n 0 0
  | forget {q c b} : Run r n c → Cold r l n q b →
      Cold r l n (q+1) (c+1+b)
  | keep {q c} : l = true → Run r n c →
      Cold r l n (q+1) (c+2+q)

def Bill (k r l : Bool) (n q b : Nat) : Prop :=
  if k then Run r n (b-q) ∧ q ≤ b else Cold r l n q b

def Opt (k r l : Bool) (n q x : Nat) :=
  Bill k r l n q x ∧ ∀ b, Bill k r l n q b → x ≤ b

theorem reset (n : Nat) (r : Bool) (q : Nat) :
    Opt false r false n q (q * (work r n + 1)) := by
  simp only [Opt, Bill, Bool.false_eq_true, if_false]
  induction q with
  | zero => exact ⟨by simpa using (Cold.stop (r := r) (l := false) (n := n)), by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm (q * _) (work r n + 1)]
    refine ⟨.forget (run_min r n).1 ih.1, ?_⟩
    intro b h
    cases h with
    | keep e => contradiction
    | forget a t => exact Nat.add_le_add (Nat.add_le_add_right ((run_min r n).2 _ a) 1) (ih.2 _ t)

theorem prepared (n : Nat) (r l : Bool) (q : Nat) :
    Opt true r l n q (work r n + q) := by
  simp only [Opt, Bill, if_true, Nat.add_sub_cancel]
  refine ⟨⟨(run_min r n).1, by omega⟩, ?_⟩
  rintro b ⟨h,hq⟩
  have := (run_min r n).2 _ h
  omega

theorem base (h : Cold r l n (q+1) b) :
    work r n + (q+1) ≤ b := by
  induction q generalizing b with
  | zero =>
    cases h with
    | keep _ a | forget a _ => have := (run_min r n).2 _ a; omega
  | succ q ih =>
    cases h with
    | keep _ a => have := (run_min r n).2 _ a; omega
    | forget a t => have := ih t; omega

theorem learn (hn : 0 < n) (r : Bool) (q : Nat) :
    Opt false r true n (q+2) (work r n + 1 + (q+2)) := by
  simp only [Opt, Bill, Bool.false_eq_true, if_false]
  constructor
  · rw [show work r n + 1 + (q+2) = work r n + 2 + (q+1) by omega]
    exact .keep rfl (run_min r n).1
  · intro b h
    cases h with
    | keep _ a => have := (run_min r n).2 _ a; omega
    | forget a t =>
      have := base t
      have hc := (run_min r n).2 _ a
      have hp : 0 < work r n := by
        have := Nat.lt_two_pow_self (n := n)
        unfold work; split <;> omega
      omega

theorem growth (j : Nat) : (j+4)*(j+4) ≤ 2^(j+4) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+4 = j+4+1 by omega,Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    have := Nat.mul_le_mul_right (j+4) (show 4 ≤ j+4 by omega)
    omega

/-- One horizon and one task. All bills include delivery and setup.
For every requested factor there is a single simultaneous witness. -/
theorem separation (f : Nat) :
    ∃ n q a k r l : Nat, 0 < k ∧ 0 < r ∧ 0 < l ∧
      Opt false false false n q a ∧ Opt true false false n q k ∧
      Opt false true false n q r ∧ Opt false false true n q l ∧
      f*k < a ∧ f*r < a ∧ f*l < a := by
  let n := 2*f+4
  have hn : 0 < n := by omega
  have hp : n < 2^n := Nat.lt_two_pow_self
  refine ⟨n,n,n*(2^n-1+1),2^n-1+n,n*(n+1),2^n-1+1+n,by omega,
    Nat.mul_pos hn (by omega),by omega,reset n false n,prepared n false false n,
    reset n true n,learn hn false (2*f+2),?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ 2^n by omega)]
  have a : f*(2^n+n) < n*2^n := by
    calc
      _ ≤ f*(2*2^n) := Nat.mul_le_mul_left f (by omega)
      _ < _ := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have b : f*(n+1) < 2^n := by
    have lt := Nat.mul_lt_mul_of_pos_right (show f*2 < n by omega) hn
    have g : n*n ≤ 2^n := growth (2*f)
    have e := Nat.mul_le_mul_left f (show n+1 ≤ 2*n by omega)
    rw [← Nat.mul_assoc] at e
    omega
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_left f (by omega)) a,?_,a⟩
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left b hn

end MPI.KRL
