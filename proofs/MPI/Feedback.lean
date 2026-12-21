import MPI.FinitePrice

/-! Local verification and paid probes. For lower bounds we relax the game:
the tree may check any word, even outside the stream, and postpone delivery.
Upper bounds check only the current word, in order, and know its answer
immediately. Prices are integral after multiplication by a common denominator. -/
namespace MPI.Feedback
open MPI.Finite
set_option autoImplicit false
variable {X I : Type}

inductive Tree (X : Type) where
  | leaf (answer : X → Bool)
  | node (x : X) (guess : Option Bool) (next : Bool → Tree X)

def fee (u v : Nat) : Option Bool → Bool → Nat
  | none, _ => u
  | some b, a => if a = b then v else v + u

def out (f : X → Bool) : Tree X → X → Bool
  | .leaf a => a
  | .node x _ k => out f (k (f x))

def cost (u v : Nat) (f : X → Bool) : Tree X → Nat
  | .leaf _ => 0
  | .node x g k => fee u v g (f x) + cost u v f (k (f x))

def Exact (C : (X → Bool) → Prop) (xs : List X) (t : Tree X) :=
  ∀ f, C f → ∀ x ∈ xs, out f t x = f x

theorem constant (xs : List X) (a : Nat) :
    total xs (fun _ => a) = xs.length * a := by
  induction xs <;> simp_all [Nat.succ_mul, Nat.add_comm]

theorem total_append (xs ys : List X) (f : X → Nat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem mapping (xs : List X) (g : X → I) (f : I → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by simp [total, Function.comp_def]

theorem one {xs : List I} (h : xs.Nodup) (p : I → Prop) [DecidablePred p]
    (uniq : ∀ i j, p i → p j → i = j) (a : Nat) :
    total xs (fun i => if p i then a else 0) ≤ a := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp h
    rw [cons]
    split
    · rename_i hp
      have z := mono (xs := xs) (f := fun j => if p j then a else 0)
        (g := fun _ => 0) (by
          intro j hj
          have hn : ¬ p j := fun e => hi ((uniq i j hp e).symm ▸ hj)
          simp [hn])
      rw [constant,Nat.mul_zero] at z
      omega
    · simpa using ih ht

variable [DecidableEq I]

def part (u v : Nat) (addr : X → Option I) (i : I) (f : X → Bool) : Tree X → Nat
  | .leaf _ => 0
  | .node x g k => (if addr x = some i then fee u v g (f x) else 0) +
      part u v addr i f (k (f x))

theorem budget {is : List I} (h : is.Nodup) (u v : Nat) (addr : X → Option I)
    (f : X → Bool) (t : Tree X) :
    total is (fun i => part u v addr i f t) ≤ cost u v f t := by
  induction t with
  | leaf => simp [part, constant, cost]
  | node x g k ih =>
    simp only [part, cost, splitSum]
    exact Nat.add_le_add (one h _ (fun _ _ a b => Option.some.inj (a.symm.trans b)) _) (ih _)

theorem distinguish {u v : Nat} {addr : X → Option I} {i : I} {f g : X → Bool}
    (locality : ∀ x, f x ≠ g x → addr x = some i) (t : Tree X) (x : X)
    (diff : out f t x ≠ out g t x) (hv : v ≤ u) :
    v ≤ part u v addr i f t ∧
    u ≤ part u v addr i f t + part u v addr i g t := by
  induction t with
  | leaf => exact False.elim (diff rfl)
  | node y p k ih =>
    simp only [out] at diff
    simp only [part]
    by_cases e : f y = g y
    · rw [e] at diff
      have := ih _ diff
      rw [e]
      omega
    · rw [if_pos (locality y e), if_pos (locality y e)]
      cases p with
      | none => simp only [fee]; omega
      | some b => simp only [fee]; split <;> split <;> first | omega | simp_all

variable {C : (X → Bool) → Prop} {xs : List X} {t : Tree X} {u v : Nat}
omit [DecidableEq I] in
theorem star [DecidableEq X] (nd : xs.Nodup) (ok : Exact C xs t)
    (z : C (fun _ => false)) (singles : ∀ x ∈ xs, C (fun y => decide (y = x)))
    (hv : v ≤ u) : xs.length * v ≤ cost u v (fun _ => false) t := by
  rw [← constant]
  refine Nat.le_trans (mono ?_) (budget nd u v some (fun _ => false) t)
  intro x hx
  let g := fun y => decide (y = x)
  have diff : out (fun _ => false) t x ≠ out g t x := by
    rw [ok _ z x hx, ok _ (singles x hx) x hx]; simp [g]
  exact (distinguish (addr := some) (i := x)
    (by intro y h; simp [g] at h; simp [h]) t x diff hv).1

def flip (i : I) (a : I → Bool) : I → Bool := fun j => if j = i then !(a j) else a j

def cube : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i::is => cube is ++ (cube is).map (flip i)

theorem cube_pos (is : List I) : 0 < (cube is).length := by
  induction is <;> simp [cube] <;> omega

theorem symmetry {is : List I} {i : I} (hi : i ∈ is) (f : (I → Bool) → Nat) :
    total (cube is) (fun a => f (flip i a)) = total (cube is) f := by
  induction is generalizing f with
  | nil => contradiction
  | cons j js ih =>
    simp only [cube,total_append,mapping]
    by_cases h : i = j
    · subst j
      have inv (a : I → Bool) : flip i (flip i a) = a := by
        funext k; by_cases e : k = i <;> simp [flip,e]
      simp only [inv,Nat.add_comm]
    · have hm := (List.mem_cons.mp hi).resolve_left h
      have comm (a : I → Bool) : flip i (flip j a) = flip j (flip i a) := by
        funext k; by_cases e : k = i <;> simp [flip,e,h]
      simp only [comm,ih hm f,ih hm (fun a => f (flip j a))]

/-- Summing over every bit flip counts no purchase or failure twice.
The same cube is used for every deterministic seed. -/
theorem probe_bound {is : List I} (nd : is.Nodup) (ok : Exact C xs t)
    (F : (I → Bool) → X → Bool) (hc : ∀ a, C (F a))
    (addr : X → Option I)
    (locality : ∀ i a x, F a x ≠ F (flip i a) x → addr x = some i)
    (readout : ∀ i ∈ is, ∃ x ∈ xs, ∀ a, F a x = a i)
    (hv : v ≤ u) :
    is.length * ((cube is).length * u) ≤
      2 * total (cube is) (fun a => cost u v (F a) t) := by
  let b := fun i a => part u v addr i (F a) t
  have each (i : I) (hi : i ∈ is) :
      (cube is).length * u ≤ 2 * total (cube is) (b i) := by
    obtain ⟨x,hx,h⟩ := readout i hi
    rw [← constant, Nat.two_mul]
    conv => rhs; rhs; rw [← symmetry hi (b i)]
    rw [← splitSum]
    apply mono
    intro a _
    apply (distinguish (locality i a) t x _ hv).2
    rw [ok _ (hc a) x hx,ok _ (hc _) x hx,h,h]
    simp [flip]
  rw [← constant is]
  refine Nat.le_trans (mono each) ?_
  rw [scale,swap is (cube is) b]
  exact Nat.mul_le_mul_left _ (mono fun _ _ => budget nd _ _ _ _ _)

/-- Average over a finite random tape with arbitrary rational weights
(repeat seeds). The hard target is fixed before the tape is drawn. -/
theorem hard_target {A : Type} {as : List A} (pos : 0 < as.length)
    (ts : List (Tree X)) (F : A → X → Bool) (b u v : Nat)
    (h : ∀ t ∈ ts, as.length * b ≤ 2 * total as (fun a => cost u v (F a) t)) :
    ∃ a ∈ as, ts.length * b ≤ 2 * total ts (fun t => cost u v (F a) t) := by
  apply Classical.byContradiction
  intro no
  have ub : total as (fun a => 2 * total ts (fun t => cost u v (F a) t) + 1) ≤
      total as (fun _ => ts.length * b) := by
    apply mono
    intro a ha
    exact Nat.lt_of_not_le fun e => no ⟨a,ha,e⟩
  have lb := mono h
  rw [splitSum,scale,swap as ts (fun a t => cost u v (F a) t),constant,constant] at ub
  rw [constant,scale,Nat.mul_left_comm ts.length as.length b] at lb
  omega

def side (hs : List (X → Bool)) (x : X) (b : Bool) :=
  hs.filter fun f => f x == b

def guess (hs : List (X → Bool)) (x : X) :=
  decide ((side hs x false).length ≤ (side hs x true).length)

theorem half (hs : List (X → Bool)) (x : X) (b : Bool) (e : b ≠ guess hs x) :
    2 * (side hs x b).length ≤ hs.length := by
  have z : (side hs x true).length + (side hs x false).length = hs.length := by
    simpa [side] using (List.filter_append_perm (fun f => f x) hs).length_eq
  cases b <;> simp [guess] at e <;> omega

def vote : List X → List (X → Bool) → Tree X
  | [], hs => .leaf (hs.headD (fun _ => false))
  | x::xs, hs => .node x (some (guess hs x)) fun b => vote xs (side hs x b)

def errors (f : X → Bool) : List X → List (X → Bool) → Nat
  | [], _ => 0
  | x::xs, hs => (if f x = guess hs x then 0 else 1) + errors f xs (side hs x (f x))

theorem vote_ok {f : X → Bool} {hs : List (X → Bool)} (h : f ∈ hs) (xs : List X) :
    out f (vote xs hs) ∈ hs ∧ (∀ x ∈ xs, out f (vote xs hs) x = f x) ∧
    2 ^ errors f xs hs ≤ hs.length ∧
    cost u v f (vote xs hs) = xs.length * v + errors f xs hs * u := by
  induction xs generalizing hs with
  | nil => cases hs with
    | nil => contradiction
    | cons => simp [vote,out,errors,cost]
  | cons x xs ih =>
    have hm : f ∈ side hs x (f x) := by simp [side,h]
    obtain ⟨ha,hb,hc,hd⟩ := ih hm
    obtain ⟨he,hf⟩ := List.mem_filter.mp ha
    simp only [vote,out,errors,cost,fee,List.length_cons,Nat.succ_mul,hd]
    refine ⟨he, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact eq_of_beq hf
      · exact hb y hy
    · split
      · rw [Nat.zero_add]
        exact Nat.le_trans hc (List.length_filter_le ..)
      · rename_i e
        rw [Nat.pow_add,Nat.pow_one]
        exact Nat.le_trans (Nat.mul_le_mul_left 2 hc) (half _ _ _ e)
    · split <;> simp [Nat.add_mul] <;> omega

/-- Always buying is the second endpoint of the upper envelope. -/
def buy [DecidableEq X] : List X → Tree X
  | [] => .leaf (fun _ => false)
  | x::xs => .node x none fun b => fill x b (buy xs)
where
  fill (x : X) (b : Bool) : Tree X → Tree X
    | .leaf a => .leaf fun y => if y = x then b else a y
    | .node y p k => .node y p fun c => fill x b (k c)

theorem fill_ok [DecidableEq X] (x : X) (f : X → Bool) (t : Tree X) :
    cost u v f (buy.fill x (f x) t) = cost u v f t ∧
    ∀ y, out f (buy.fill x (f x) t) y = if y = x then f x else out f t y := by
  induction t with
  | leaf => simp [buy.fill,cost,out]
  | node y p k ih => simp [buy.fill,cost,out,(ih (f y)).1,(ih (f y)).2,and_self,forall_const]

theorem buy_ok [DecidableEq X] (xs : List X) (f : X → Bool) :
    cost u v f (buy xs) = xs.length * u ∧ ∀ x ∈ xs, out f (buy xs) x = f x := by
  induction xs with
  | nil => simp [buy,cost]
  | cons x xs ih =>
    simp only [buy,cost,fee,out,(fill_ok (u := u) (v := v) x f (buy xs)).1,
      (fill_ok (u := u) (v := v) x f (buy xs)).2,ih.1,List.length_cons,Nat.succ_mul]
    refine ⟨Nat.add_comm ..,?_⟩
    intro y hy
    split
    · next e => rw [e]
    · next e => exact ih.2 _ ((List.mem_cons.mp hy).resolve_left e)

end MPI.Feedback
