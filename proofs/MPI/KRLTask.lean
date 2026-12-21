import MPI.KRLWork

/-! One numerical task. The judge sees only the answer and charges one
unit per gate, test, write and service delivery. No certificate is required. -/
set_option autoImplicit false
namespace MPI.KRLCompiler.Machine

def big (n : Nat) := 2^(n*n)
def pilot (n u : Nat) : Nat → Nat := fun _ => big n * u
def demand (u v : Nat) : Nat → Nat := fun i => if i = 0 then u else v
def goal (n u v : Nat) := big n * u + 2^n * v

/-- Budget remaining after each answer can be chosen freely. No dependence
on a permission mask, wire labels or the program's route to its answer. -/
def Deliver (f : Block Nat) (x : Nat → Nat) (y : Nat) : Nat → Mem Nat → Nat → Prop
  | 0, _, _ => True
  | j+1, s, b =>
    let r := f (fresh x) (reset s)
    r.answer.val = y ∧ ∃ z, cost r + 1 + z ≤ b ∧ Deliver f x y j r.state z

def Fits (n b : Nat) (p : Model Nat) :=
  ∀ u v : Nat, 0 < u → 0 < v →
    let k := p.prep (fresh (pilot n u)) (blank add)
    ∃ z, cost k + z ≤ b ∧ Deliver p.serve (demand u v) (goal n u v) n k.state z

def Feasible {P : Type} (f : P → Block Nat) (a : Rights) (n b : Nat) :=
  Achievable add f a (Fits n b)

def Optimal {P : Type} (f : P → Block Nat) (a : Rights) (n b : Nat) :=
  Feasible f a n b ∧ ∀ z, Feasible f a n z → b ≤ z

theorem same_optimum (a : Rights) (n b : Nat) :
    Optimal (execute add) a n b ↔ Optimal (realize add) a n b := by
  simp only [Optimal,Feasible,complete]

def allOn : Rights := ⟨true,true,true⟩
def prepare : Net := .gate (.input 0) (.tmp 0) (.seal 0 [(0,1)])
def grow : Nat → Nat → Pin → Net
  | 0, d, a => .gate a (.cell 0) (.seal d [(1,d)])
  | j+1, d, a => .gate a a (grow j (d+1) (.tmp d))

def fast (n : Nat) : Controller Net :=
  ⟨prepare,.fork (.cell 1) (.gate (.cell 1) (.tmp 0) (.seal 1 []))
    (grow n 1 (.input 1))⟩

theorem growing (n d : Nat) (a : Pin) (x s t : Mem Nat) :
    let r := eval add x s (grow n d a) d t
    cost r = n+2 ∧ r.answer.val = (s 0).val + 2^n * (read x s t a).val ∧
      (r.state 1).val = r.answer.val := by
  induction n generalizing d a t with
  | zero =>
    simp [grow,eval,record,combine,add,cost,values,flush,put,read,Nat.add_comm]
  | succ n ih =>
    let u := read x s t a
    let t' := put t d (combine add d u u)
    have he : (read x s t' (.tmp d)).val = 2 * u.val := by
      simp [read,t',put,combine,add,Nat.two_mul]
    have h := ih (d+1) (.tmp d) t'
    dsimp only at h
    rw [he,← Nat.mul_assoc,← Nat.pow_succ] at h
    simp only [grow,eval]
    exact ⟨by
      change (eval add x s (grow n (d+1) (.tmp d)) (d+1) t').work.length + 1 +
        (eval add x s (grow n (d+1) (.tmp d)) (d+1) t').writes.length = n+1+2
      unfold cost at h
      omega,h.2⟩

theorem warm (n y : Nat) (x : Nat → Nat) (hy : 0 < y) (j : Nat)
    (s : Mem Nat) (hs : (s 1).val = y) :
    Deliver (realize add (fast n).serve) x y j s (3*j) := by
  induction j generalizing s with
  | zero => trivial
  | succ j ih =>
    have e : add.test (read (fresh x) (reset s) (blank add) (.cell 1)).val = true := by
      change decide ((s 1).val ≠ 0) = true
      simp [hs,Nat.ne_of_gt hy]
    rw [Deliver]
    simp only [fast,realize,eval,e,if_true]
    refine ⟨?_,3*j,?_,ih (reset s) hs⟩
    · change (s 1).val + 0 = y
      omega
    · change 2 + 1 + 3*j ≤ 3*(j+1)
      omega

theorem fast_bound (n : Nat) (hn : 0 < n) :
    Feasible (realize add) allOn n (4*n+3) := by
  refine ⟨fast n,by simp [Legal,permits,allOn],?_⟩
  intro u v hu hv
  let k := realize add prepare (fresh (pilot n u)) (blank add)
  have h0 : (reset k.state 0).val = big n * u := rfl
  have h1 : add.test (read (fresh (demand u v)) (reset k.state) (blank add) (.cell 1)).val =
      false := rfl
  have hy : 0 < goal n u v := Nat.add_pos_left (Nat.mul_pos (Nat.two_pow_pos _) hu) _
  refine ⟨4*n+1,?_,?_⟩
  · change 2 + (4*n+1) ≤ 4*n+3
    omega
  change Deliver (realize add (fast n).serve) (demand u v) (goal n u v) n k.state _
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  conv => arg 4; rw [hj]
  rw [Deliver]
  let x := fresh (demand u v)
  let r := eval add x (reset k.state) (grow n 1 (.input 1)) 1 (blank add)
  have hr : cost r = n+2 ∧ r.answer.val = goal n u v ∧ (r.state 1).val = r.answer.val := by
    have h := growing n 1 (.input 1) x (reset k.state) (blank add)
    dsimp only at h
    rw [h0] at h
    exact h
  have eq : realize add (fast n).serve x (reset k.state) =
      record (.test (reset k.state 1)) r := by
    simp only [realize,fast,eval,x,h1,if_false]
    rfl
  rw [show fresh (demand u v) = x from rfl,eq]
  refine ⟨hr.2.1,3*j,?_,warm n _ _ hy j r.state (hr.2.2.trans hr.2.1)⟩
  simp only [cost,record,List.length_cons] at *
  omega

/-- An intentionally slow but legal program even with all three rights
removed. It folds a list of requests into one accumulator, used once. -/
def accumulate : List Nat → Nat → Net
  | [], d => .seal d []
  | i::is, d => .gate (.tmp d) (.input i) (accumulate is (d+1))

theorem fold_cost (is : List Nat) (x : Nat → Nat) (s t : Mem Nat) (d : Nat)
    (ht : (t d).tag = d) :
    let r := eval add (fresh x) s (accumulate is d) (d+1) t
    r.answer.val = (t d).val + (is.map x).sum ∧ r.writes = [] ∧
      cost r = is.length ∧ (uses r).Nodup ∧ ∀ j ∈ uses r, d ≤ j := by
  induction is generalizing d t with
  | nil =>
    by_cases h : d = 0
    · subst d; simp [accumulate,eval,cost,uses,use,ht,values]
    · simp [accumulate,eval,cost,uses,use,ht,h,values]
  | cons i is ih =>
    let u := t d
    let v := fresh x i
    let t' := put t (d+1) (combine add (d+1) u v)
    let r := eval add (fresh x) s (accumulate is (d+1)) (d+1+1) t'
    have he : t' (d+1) = combine add (d+1) u v := by simp [t',put]
    obtain ⟨eq,hw,hc,hn,hb⟩ := ih t' (d+1) (by rw [he]; rfl)
    rw [he] at eq
    change r.answer.val = (t d).val + x i + (is.map x).sum at eq
    change r.answer.val = _ ∧ r.writes = [] ∧ cost (record (.gate u v) r) = _ ∧
      (uses (record (.gate u v) r)).Nodup ∧ ∀ j ∈ uses (record (.gate u v) r), d ≤ j
    refine ⟨by simp [eq,Nat.add_assoc],hw,?_,?_⟩
    · change r.work.length + 1 + r.writes.length = is.length+1
      change r.work.length + r.writes.length = is.length at hc
      omega
    · rw [uses_gate]
      have hv : use v = [] := rfl
      rw [hv,List.append_nil]
      have hu : u.tag = d := ht
      change (uses r).Nodup at hn
      change ∀ j ∈ uses r, d+1 ≤ j at hb
      by_cases e : d = 0
      · simp [use,hu,e,hn]
      · simp only [use,hu,if_neg e,List.cons_append,List.nil_append,List.nodup_cons]
        refine ⟨⟨fun h => by have := hb d h; omega,hn⟩,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact Nat.le_refl _
        · have := hb j hj; omega

def terms (n : Nat) := List.replicate (big n) 0 ++ List.replicate (2^n) 1
def slow (n : Nat) : Controller Net := ⟨.seal 0 [],accumulate (terms n) 0⟩

theorem total_inputs (n u v : Nat) :
    ((terms n).map (demand u v)).sum = goal n u v := by
  have sum (j : Nat) (a b : Nat) :
      (List.replicate a j ++ List.replicate b v).sum = a*j + b*v := by
    induction a with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,Nat.zero_mul,Nat.zero_add]
      induction b with
      | zero => simp
      | succ b ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
    | succ a ih =>
      rw [List.replicate_succ,List.cons_append,List.sum_cons,ih,Nat.succ_mul]
      omega
  simpa [terms,goal,demand,List.map_replicate] using sum u (big n) (2^n)

theorem slow_bound (a : Rights) (n : Nat) :
    Feasible (realize add) a n (n*((terms n).length+1)) := by
  have h (x : Nat → Nat) (s : Mem Nat) := fold_cost (terms n) x (reset s) (blank add) 0 rfl
  refine ⟨slow n,⟨fun _ => ⟨fun _ => rfl,fun _ => by
    simp [semantics,slow,realize,eval,uses,use,blank,fresh,values]⟩,
    fun x s => ⟨fun _ => (h x s).2.1, fun _ => (h x s).2.2.2.1⟩⟩,?_⟩
  intro u v _ _
  have aux (j : Nat) (s : Mem Nat) :
      Deliver (realize add (slow n).serve) (demand u v) (goal n u v) j s
        (j*((terms n).length+1)) := by
    induction j generalizing s with
    | zero => trivial
    | succ j ih =>
      have e := h (demand u v) s
      dsimp only at e
      rw [total_inputs] at e
      rw [Deliver]
      refine ⟨?_,_,?_,ih _⟩
      · exact (e.1.trans (Nat.zero_add _))
      · rw [Nat.succ_mul,Nat.add_comm _ ((terms n).length+1)]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_eq e.2.2.1) 1) _
  exact ⟨_,by change 0 + _ ≤ _; simp,aux n _⟩

end MPI.KRLCompiler.Machine
