import MPI.DFAVote

/-! A concrete binary-output selector and shift decoder. Heap labels are
one-based here. The final machine is indexed by Fin (3*2^k - 1). -/
set_option autoImplicit false
namespace MPI.DFA.Decoder
abbrev Tape := Nat → Bool
variable {d k : Nat}

def states (k : Nat) := 3 * 2^k - 1
def bits (d k : Nat) := 2^k * d * k

theorem pos (k : Nat) : 0 < states k := by
  have := Nat.pow_pos (n:=k) (show 0 < 2 by decide)
  unfold states; omega

def read (t : Tape) : Option Nat → Bool
  | none => false
  | some i => t i

def pack (t : Tape) (base : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 2*pack t (base+1) j + (if t base then 1 else 0)

theorem fits (t : Tape) (base k : Nat) : pack t base k < 2^k := by
  induction k generalizing base with
  | zero => simp [pack]
  | succ j ih =>
    have := ih (base+1)
    rw [pack,Nat.pow_succ]; split <;> omega

def addr (k i : Nat) (a : Fin d) := k * (d*i + a.val)

/-- Selector nodes are 1..n-1, leaves n..2n-1, decoder registers 2n..3n-1. -/
def next (k : Nat) (t : Tape) (v : Nat) (a : Fin d) : Nat :=
  let n := 2^k
  if v < n then
    if a.val < 2 then 2*v+a.val else 2*n
  else if v < 2*n then 2*n + pack t (addr k (v-n) a) k
  else 2*n + (if a.val = 0 then (v-2*n)/2 else 0)

theorem closed (t : Tape) (a : Fin d) {v : Nat} (lo : 1 ≤ v) (hi : v < 3*2^k) :
    1 ≤ next k t v a ∧ next k t v a < 3*2^k := by
  have := fits t (addr k (v-2^k) a) k
  have p := Nat.pow_pos (n:=k) (show 0 < 2 by decide)
  unfold next; dsimp only; split <;> split <;> try split
  all_goals omega

def label (k v : Nat) : Bool := decide (2*2^k ≤ v ∧ (v-2*2^k)%2 = 1)

def machine (d k : Nat) (t : Tape) : Machine d (states k) where
  step a x := ⟨next k t (x.val+1) a - 1,by
    have hx := x.isLt
    unfold states at hx ⊢
    have := closed (k:=k) t a (v:=x.val+1) (by omega) (by omega)
    omega⟩
  accept x := label k (x.val+1)

def sim (k : Nat) (t : Tape) (v : Nat) : Word d → Bool
  | [] => label k v
  | a::w => sim k t (next k t v a) w

theorem real (t : Tape) (x : Fin (states k)) (w : Word d) :
    (machine d k t).run x w = sim k t (x.val+1) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [Machine.run,sim,ih]
    have hx := x.isLt
    unfold states at hx
    have h := closed (k:=k) t a (v:=x.val+1) (by omega) (by omega)
    simp [machine,Nat.sub_add_cancel h.1]

theorem zero (t : Tape) (w : Word d) :
    sim k t (2*2^k) w = false := by
  induction w with
  | nil => simp [sim,label]
  | cons a w ih =>
    have e : next k t (2*2^k) a = 2*2^k := by
      unfold next; dsimp only; split <;> try split <;> try split
      all_goals omega
    rw [sim,e,ih]

def zeros (w : Word d) := w.all fun a => a.val == 0

theorem shift (t : Tape) (base j : Nat) (w : Word d) :
    sim k t (2*2^k + pack t base j) w =
      if zeros w ∧ w.length < j then t (base+w.length) else false := by
  induction w generalizing base j with
  | nil =>
    cases j with
    | zero => simp [sim,label,pack,zeros]
    | succ j =>
      simp only [sim,label,zeros,List.all_nil,List.length_nil, Nat.add_zero]
      cases h : t base <;> simp [pack,h] <;> omega
  | cons a w ih =>
    have e (v : Nat) : next k t (2*2^k+v) a =
        2*2^k + (if a.val = 0 then v/2 else 0) := by
      unfold next; dsimp only; split
      · omega
      · split
        · omega
        · rw [show 2*2^k+v-2*2^k = v by omega]
    rw [sim,e]
    by_cases ha : a.val = 0
    · cases j with
      | zero => simp [ha,pack,zero]
      | succ j =>
        have p : pack t base (j+1) / 2 = pack t (base+1) j := by
          rw [pack]; split <;> omega
        rw [if_pos ha,p,ih]
        simp [zeros,ha,Nat.add_assoc,Nat.add_comm 1]
    · simp [ha,zero,zeros]

/-- Every word, including an arbitrary membership probe, routes to one
fixed bit address or to a constant. The routing does not depend on t. -/
def route (k v : Nat) : Word d → Option Nat
  | [] => none
  | a::w =>
    if v < 2^k then
      if a.val < 2 then route k (2*v+a.val) w else none
    else if zeros w ∧ w.length < k then some (addr k (v-2^k) a + w.length) else none

theorem factor (t : Tape) (w : Word d) (v : Nat) (hv : v < 2*2^k) :
    sim k t v w = read t (route k v w) := by
  induction w generalizing v with
  | nil => simp [sim,route,read,label,Nat.not_le_of_gt hv]
  | cons a w ih =>
    rw [sim,route]
    unfold next
    dsimp only
    split
    · split
      · exact ih _ (by omega)
      · exact zero t w
    · rw [shift]; split <;> rfl

def probe (k : Nat) (w : Word d) := route k 1 w

theorem one_bit (t : Tape) (w : Word d) :
    language (pos k) (machine d k t) w = read t (probe k w) := by
  unfold language probe
  rw [real]
  exact factor t w 1 (by have := Nat.pow_pos (n:=k) (show 0 < 2 by decide); omega)


/-- A depth-j binary selector suffix, most significant letter first. -/
def path (hd : 2 ≤ d) : Nat → Nat → Word d
  | 0, _ => []
  | j+1, i => path hd j (i/2) ++ [⟨i%2,by omega⟩]

theorem path_length (hd : 2 ≤ d) (j i : Nat) : (path hd j i).length = j := by
  induction j generalizing i <;> simp [path, *]

theorem reach (hd : 2 ≤ d) (j i : Nat) (hj : j ≤ k) (hi : i < 2^j) (w : Word d) :
    probe k (path hd j i ++ w) = route k (2^j+i) w := by
  induction j generalizing i w with
  | zero =>
    have z : i = 0 := by simp at hi; omega
    simp [path,probe,z]
  | succ j ih =>
    rw [Nat.pow_succ] at hi
    have h : i / 2 < 2^j := by omega
    have step : 2^j + i/2 < 2^k := by
      have a := Nat.pow_le_pow_right (show 0 < 2 by decide) hj
      rw [Nat.pow_succ] at a; omega
    rw [path,List.append_assoc,ih _ (by omega) h]
    simp only [List.cons_append,List.nil_append,route,if_pos step]
    rw [if_pos (show i%2 < 2 by omega),Nat.pow_succ]
    congr 1; omega

def witness (hd : 2 ≤ d) (k z : Nat) : Word d :=
  path hd k (z/k/d) ++ ⟨(z/k)%d,Nat.mod_lt _ (by omega)⟩ ::
    List.replicate (z%k) ⟨0,by omega⟩

theorem witness_reads (hd : 2 ≤ d) (hk : 0 < k) {z : Nat} (hz : z < bits d k) :
    probe k (witness hd k z) = some z := by
  have hi : z/k/d < 2^k :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr ((Nat.div_lt_iff_lt_mul hk).mpr hz)
  have h (l : Nat) : zeros (List.replicate l (⟨0,by omega⟩ : Fin d)) := by
    induction l <;> simp_all [zeros,List.replicate_succ]
  unfold witness
  rw [reach hd k _ (Nat.le_refl k) hi,route,if_neg (Nat.not_lt.mpr (Nat.le_add_right ..))]
  simp only [h,List.length_replicate,Nat.mod_lt z hk,and_self,if_true,addr]
  rw [Nat.add_sub_cancel_left, Nat.div_add_mod,Nat.div_add_mod]

theorem witness_length (hd : 2 ≤ d) (hk : 0 < k) (z : Nat) :
    (witness hd k z).length ≤ 2*k := by
  simp only [witness,List.length_append,path_length,List.length_cons,List.length_replicate]
  have := Nat.mod_lt z hk
  omega

end MPI.DFA.Decoder
