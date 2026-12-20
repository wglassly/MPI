import Std

/-!
# Ordered sums and the minimum number of induction steps

Independent of Mathlib.  A tree is a plane binary sum.  An empty tree is
used in restrictions.  A normalized tree has no empty child.  A valid
n-variable sum uses each label in [0,n) exactly once.  The relation
`One` below checks both branches of one induction using an explicit
object-language reduction relation.  No associativity or commutativity
rules are admitted.
-/
namespace PAInduction
open Classical
noncomputable section

private theorem congrArg₂ {A B C : Type} (f : A → B → C) {a a' b b'}
    (e : a = a') (h : b = b') : f a b = f a' b' := by rw [e,h]

inductive Tree where
  | nil
  | leaf (i : Nat)
  | fork (a b : Tree)
  deriving DecidableEq, Repr

open Tree
abbrev Mask := Nat → Prop
def all : Mask := fun _ => True
def off (x : Nat) : Mask := fun i => i ≠ x
def ins (x : Nat) (P : Mask) : Mask := fun i => P i ∨ i = x

def joinT : Tree → Tree → Tree
  | nil, b => b
  | a, nil => a
  | a, b => fork a b

@[simp] theorem nil_left (t) : joinT nil t = t := by cases t <;> rfl
@[simp] theorem nil_right (t) : joinT t nil = t := by cases t <;> rfl

theorem fork_eq {a b} (ha : a ≠ nil) (hb : b ≠ nil) :
    joinT a b = fork a b := by cases a <;> cases b <;> simp_all [joinT]

def cut (P : Mask) : Tree → Tree
  | nil => nil
  | leaf x => if P x then leaf x else nil
  | fork a b => joinT (cut P a) (cut P b)

@[simp] theorem cut_join (P a b) :
    cut P (joinT a b) = joinT (cut P a) (cut P b) := by
  cases a <;> cases b <;> first | rfl | simp only [cut, nil_left, nil_right]

theorem cut_cut (P Q : Mask) (t) :
    cut P (cut Q t) = cut (fun i => P i ∧ Q i) t := by
  induction t with
  | nil => rfl
  | leaf x => by_cases h : Q x <;> simp [cut, h]
  | fork a b ha hb => simp only [cut, cut_join, ha, hb]

theorem weaker {P Q : Mask} (sub : ∀ i, P i → Q i) (t) :
    cut P (cut Q t) = cut P t := by
  rw [cut_cut]
  have e : (fun i => P i ∧ Q i) = P := by
    funext i
    exact propext ⟨And.left, fun h => ⟨h, sub i h⟩⟩
  rw [e]

theorem restrictEq {P Q : Mask} (sub : ∀ i, P i → Q i)
    {t u} (eq : cut Q t = cut Q u) : cut P t = cut P u := by
  rw [← weaker sub t, eq, weaker sub]

def count (x : Nat) : Tree → Nat
  | nil => 0
  | leaf y => if x = y then 1 else 0
  | fork a b => count x a + count x b

@[simp] theorem count_join (x a b) :
    count x (joinT a b) = count x a + count x b := by
  cases a <;> cases b <;> simp [joinT, count]

theorem visible {P : Mask} {x} (hx : P x) (t) :
    count x (cut P t) = count x t := by
  induction t with
  | nil => rfl
  | leaf y =>
    by_cases h : x = y
    · subst y; simp [cut, hx]
    · by_cases hy : P y <;> simp [cut, count, hy, h]
  | fork a b ha hb => simp only [cut, count_join, count, ha, hb]

def Valid (n : Nat) (t : Tree) :=
  cut all t = t ∧ ∀ i, count i t = if i < n then 1 else 0

/- If two partial trees agree on their common labels, they can be
   amalgamated.  This is what makes a deletion into a genuine relocation. -/
def Glue (P Q : Mask) (t u : Tree) :=
  ∃ z, cut P z = cut P t ∧ cut Q z = cut Q u

theorem swapGlue {P Q t u} (h : Glue Q P u t) : Glue P Q t u := by
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨z,hz',hz⟩

theorem graftLeft {P Q : Mask} {a b u : Tree}
    (ha : cut Q a = nil) (h : Glue P Q b u) : Glue P Q (fork a b) u := by
  obtain ⟨z, h₁,h₂⟩ := h
  exact ⟨fork a z, by simp only [cut, h₁], by simp only [cut, ha, nil_left, h₂]⟩

theorem graftRight {P Q : Mask} {a b u : Tree}
    (hb : cut Q b = nil) (h : Glue P Q a u) : Glue P Q (fork a b) u := by
  obtain ⟨z, h₁,h₂⟩ := h
  exact ⟨fork z b, by simp only [cut, h₁], by simp only [cut, hb, nil_right, h₂]⟩

theorem amalgamate (P Q : Mask) (t u : Tree)
    (h : cut Q t = cut P u) : Glue P Q t u := by
  induction t generalizing u with
  | nil => exact ⟨u, h.symm, rfl⟩
  | leaf x =>
    by_cases hx : Q x
    · have hx' : cut P u = leaf x := by simpa [cut, hx] using h.symm
      clear h
      induction u with
      | nil => contradiction
      | leaf y =>
        by_cases hy : P y
        · simp [cut,hy] at hx'
          subst y
          exact ⟨leaf x,rfl,rfl⟩
        · simp [cut,hy] at hx'
      | fork c d hc hd =>
        by_cases ec : cut P c = nil
        · exact swapGlue (graftLeft ec (swapGlue (hd (by simpa [cut,ec] using hx'))))
        by_cases ed : cut P d = nil
        · exact swapGlue (graftRight ed (swapGlue (hc (by simpa [cut,ed] using hx'))))
        simp only [cut, fork_eq ec ed] at hx'
        contradiction
    · have hu : cut P u = nil := by simpa [cut,hx] using h.symm
      exact ⟨fork (leaf x) u, by simp [cut,hu], by simp [cut,hx]⟩
  | fork a b ha hb =>
    by_cases ea : cut Q a = nil
    · exact graftLeft ea (hb u (by simpa [cut,ea] using h))
    by_cases eb : cut Q b = nil
    · exact graftRight eb (ha u (by simpa [cut,eb] using h))
    rw [cut, fork_eq ea eb] at h
    induction u with
    | nil => contradiction
    | leaf y => by_cases hy : P y <;> simp [cut,hy] at h
    | fork c d hc hd =>
      by_cases ec : cut P c = nil
      · exact swapGlue (graftLeft ec (swapGlue (hd (by simpa [cut,ec] using h))))
      by_cases ed : cut P d = nil
      · exact swapGlue (graftRight ed (swapGlue (hc (by simpa [cut,ed] using h))))
      rw [cut, fork_eq ec ed] at h
      obtain ⟨hac,hbd⟩ := Tree.fork.inj h
      obtain ⟨l,pl,ql⟩ := ha c hac
      obtain ⟨r,pr,qr⟩ := hb d hbd
      exact ⟨fork l r, by simp only [cut,pl,pr], by simp only [cut,ql,qr]⟩

theorem insert_agreement {n x : Nat} {P : Mask} {t u}
    (ht : Valid n t) (hu : Valid n u) (h : cut P t = cut P u) :
    ∃ z, Valid n z ∧ cut (off x) z = cut (off x) t ∧
        cut (ins x P) z = cut (ins x P) u := by
  have hcommon : cut (ins x P) (cut (off x) t) =
      cut (off x) (cut (ins x P) u) := by
    rw [cut_cut, cut_cut]
    have m : (fun i => off x i ∧ ins x P i) =
        (fun i => ins x P i ∧ off x i) := by funext i; exact propext and_comm
    rw [m]
    exact restrictEq (fun i hi => hi.1.resolve_right hi.2) h
  obtain ⟨z,hz,hz'⟩ := amalgamate (off x) (ins x P) _ _ hcommon
  rw [weaker (fun i e => e)] at hz
  rw [weaker (fun i e => e)] at hz'
  let w := cut all z
  have hw : cut (off x) w = cut (off x) t :=
    (weaker (P:=off x) (Q:=all) (fun _ _ => True.intro) z).trans hz
  have hw' : cut (ins x P) w = cut (ins x P) u :=
    (weaker (P:=ins x P) (Q:=all) (fun _ _ => True.intro) z).trans hz'
  refine ⟨w, ⟨weaker (fun _ e => e) z, ?_⟩, hw, hw'⟩
  intro i
  by_cases hi : i = x
  · have a : ins x P i := Or.inr hi
    rw [← visible a w, hw', visible a, hu.2]
  · have a : off x i := hi
    rw [← visible a w, hw, visible a, ht.2]

/- The actual branch language.  A hypothesis parameter is absent in the
   base branch, and a single rigid equation in the successor branch. -/
inductive Expr where
  | zero
  | var (x : Nat)
  | succ (t : Expr)
  | add (a b : Expr)
  deriving Repr

def term (f : Nat → Expr) : Tree → Expr
  | nil => .zero
  | leaf x => f x
  | fork a b => .add (term f a) (term f b)

def raw := term Expr.var
def base (x : Nat) := term (fun i => if i = x then .zero else .var i)
def step (x : Nat) := term (fun i => if i = x then .succ (.var i) else .var i)

abbrev Hyp := Option (Expr × Expr)
inductive Red (ih : Hyp) : Expr → Expr → Prop where
  | refl (a) : Red ih a a
  | trans {a b c} : Red ih a b → Red ih b c → Red ih a c
  | zL (a) : Red ih (.add .zero a) a
  | zR (a) : Red ih (.add a .zero) a
  | sL (a b) : Red ih (.add (.succ a) b) (.succ (.add a b))
  | sR (a b) : Red ih (.add a (.succ b)) (.succ (.add a b))
  | congrS {a b} : Red ih a b → Red ih (.succ a) (.succ b)
  | congrA {a b c d} : Red ih a c → Red ih b d → Red ih (.add a b) (.add c d)
  | useIH {a b} : ih = some (a,b) → Red ih a b

def common (ih : Hyp) (a b : Expr) := ∃ z, Red ih a z ∧ Red ih b z

def One (n : Nat) (t u : Tree) : Prop :=
  ∃ x, x < n ∧ common none (base x t) (base x u) ∧
    common (some (raw t,raw u)) (step x t) (step x u)

def shadow : Expr → Tree
  | .zero => nil
  | .var i => leaf i
  | .succ a => shadow a
  | .add a b => joinT (shadow a) (shadow b)

theorem preserves {ih a b} (r : Red ih a b) (h : ih = none) :
    shadow a = shadow b := by
  induction r with
  | refl _ => rfl
  | trans _ _ ha hb => exact ha.trans hb
  | zL _ => simp [shadow]
  | zR a => simp [shadow]
  | sL _ _ => rfl
  | sR _ _ => rfl
  | congrS _ ha => exact ha
  | congrA _ _ ha hb => exact congrArg₂ joinT ha hb
  | useIH e => rw [h] at e; contradiction

theorem base_shadow (x t) : shadow (base x t) = cut (off x) t := by
  induction t with
  | nil => rfl
  | leaf i => by_cases h : i = x <;> simp [base,term,cut,off,h,shadow]
  | fork a b ha hb => exact congrArg₂ joinT ha hb

theorem base_red (x t) : Red none (base x t) (raw (cut (off x) t)) := by
  induction t with
  | nil => exact .refl _
  | leaf i =>
    by_cases h : i = x <;> simp [base,raw,term,cut,off,h] <;> exact .refl _
  | fork a b ha hb =>
    apply Red.trans (Red.congrA ha hb)
    rw [cut]
    cases cut (off x) a <;> cases cut (off x) b
    all_goals first | exact .zL _ | exact .zR _ | exact .refl _

theorem noX {x t} (h : count x t = 0) : step x t = raw t := by
  induction t with
  | nil => rfl
  | leaf i =>
    simp [count] at h
    simp [step,raw,term,Ne.symm h]
  | fork a b ha hb =>
    rw [count] at h
    exact congrArg₂ Expr.add (ha (by omega)) (hb (by omega))

theorem step_red {x t} (ih : Hyp) (h : count x t = 1) :
    Red ih (step x t) (.succ (raw t)) := by
  induction t with
  | nil => contradiction
  | leaf i =>
    simp [count] at h
    subst i
    simp [step,raw,term]
    exact .refl _
  | fork a b ha hb =>
    rw [count] at h
    change Red ih (.add (step x a) (step x b)) (.succ (.add (raw a) (raw b)))
    by_cases h₁ : count x a = 0
    · rw [noX h₁]
      exact .trans (.congrA (.refl _) (hb (by omega))) (.sR _ _)
    · have h₂ : count x b = 0 := by omega
      rw [noX h₂]
      exact .trans (.congrA (ha (by omega)) (.refl _)) (.sL _ _)

theorem one_iff {n t u} (ht : Valid n t) (hu : Valid n u) :
    One n t u ↔ ∃ x, x < n ∧ cut (off x) t = cut (off x) u := by
  constructor
  · rintro ⟨x,hx,⟨z,a,b⟩,_⟩
    exact ⟨x,hx,by rw [← base_shadow, ← base_shadow, preserves a rfl, preserves b rfl]⟩
  · rintro ⟨x,hx,e⟩
    refine ⟨x,hx,⟨_,base_red x t,by rw [e]; exact base_red x u⟩,
      ⟨.succ (raw u),?_,step_red _ (by rw [hu.2,if_pos hx])⟩⟩
    exact .trans (step_red _ (by rw [ht.2, if_pos hx])) (.congrS (.useIH rfl))

def size (P : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => size P n + if P n then 1 else 0

theorem bound (P : Mask) (n) : size P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n h => rw [size]; split <;> omega

theorem remove_ineq (P : Mask) (x n : Nat) :
    size P n ≤ size (fun i => P i ∧ off x i) n + 1 := by
  induction n with
  | zero => simp [size]
  | succ n h =>
    rw [size, size]
    by_cases e : n = x
    · have same (m : Nat) (hm : m ≤ x) :
          size (fun i => P i ∧ off x i) m = size P m := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [size, size, ih (by omega)]
          have hm' : off x m := by unfold off; omega
          simp [hm']
      rw [same n (by omega)]
      split <;> omega
    · have en : off x n := e
      simp only [en,and_true]
      omega

theorem insert_size {P : Mask} {x n} (hx : x < n) (h : ¬P x) :
    size (ins x P) n = size P n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [size,size]
    by_cases e : n = x
    · have same (m : Nat) (hm : m ≤ x) : size (ins x P) m = size P m := by
        induction m with
        | zero => rfl
        | succ m k =>
          rw [size, size, k (by omega)]
          have ne : m ≠ x := by omega
          simp [ins,ne]
      rw [same n (by omega), e]
      simp [ins,h]
    · rw [ih (by omega)]
      simp only [ins,e,or_false]
      omega

theorem hole {P : Mask} {n} (h : size P n < n) :
    ∃ i, i < n ∧ ¬P i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : P n
    · rw [size, if_pos e] at h
      obtain ⟨x,hx,k⟩ := ih (by omega)
      exact ⟨x,by omega,k⟩
    · exact ⟨n,by omega,e⟩

theorem full {P : Mask} {n} (h : size P n = n) :
    ∀ i, i < n → P i := by
  intro i hi
  apply Classical.byContradiction
  intro hn
  have a := insert_size hi hn
  have b := bound (ins i P) n
  omega

theorem uncut_aux {P : Mask} {t}
    (h : ∀ i, count i t > 0 → P i) : cut P t = cut all t := by
  induction t with
  | nil => rfl
  | leaf i => simp [cut, all, h i (by simp [count])]
  | fork a b ha hb =>
    have sa : ∀ i, count i a > 0 → P i := by
      intro i hi; exact h i (by rw [count]; omega)
    have sb : ∀ i, count i b > 0 → P i := by
      intro i hi; exact h i (by rw [count]; omega)
    rw [cut,cut,ha sa,hb sb]

theorem uncut {n t P} (ht : Valid n t) (h : size P n = n) : cut P t = t := by
  apply Eq.trans _ ht.1
  apply uncut_aux
  intro i hi
  rw [ht.2] at hi
  exact full h i (by split at hi <;> omega)

inductive Path (n : Nat) : Tree → Tree → Nat → Prop where
  | stop {t} : Valid n t → Path n t t 0
  | next {t u v k} : Valid n t → One n t u → Path n u v k → Path n t v (k+1)

theorem Path.source {n t u k} (p : Path n t u k) : Valid n t := by
  cases p with
  | stop h => exact h
  | next h _ _ => exact h

theorem lower {n t u k} (p : Path n t u k) :
    ∃ P, cut P t = cut P u ∧ n ≤ size P n + k := by
  induction p with
  | stop ht =>
    have h : size all n = n := by
      clear ht
      induction n with
      | zero => rfl
      | succ i ih => simp [size,all,ih]
    exact ⟨all,rfl,by omega⟩
  | @next t u v k ht e p ih =>
    obtain ⟨P,hp,hs⟩ := ih
    obtain ⟨x,_,eq⟩ := (one_iff ht p.source).mp e
    refine ⟨fun i => P i ∧ off x i, ?_, by have := remove_ineq P x n; omega⟩
    exact (restrictEq (fun i h => h.2) eq).trans (restrictEq (fun i h => h.1) hp)

theorem upper {n t u} (ht : Valid n t) (hu : Valid n u) {P : Mask}
    (e : cut P t = cut P u) : Path n t u (n - size P n) := by
  generalize hd : n - size P n = d
  induction d generalizing t P with
  | zero =>
    have h : size P n = n := by have := bound P n; omega
    rw [uncut ht h,uncut hu h] at e
    subst u
    exact .stop ht
  | succ d ih =>
    obtain ⟨x,hx,h⟩ := hole (P:=P) (n:=n) (by omega)
    obtain ⟨z,hz,ex,ez⟩ := insert_agreement (x:=x) ht hu e
    refine .next ht ((one_iff ht hz).mpr ⟨x,hx,ex.symm⟩) ?_
    apply ih hz ez
    rw [insert_size hx h]
    omega

/-- Witness and extremal property of a largest common induced leaf set. -/
def Largest (n : Nat) (t u : Tree) (m : Nat) :=
  (∃ P, cut P t = cut P u ∧ size P n = m) ∧
    ∀ Q, cut Q t = cut Q u → size Q n ≤ m

theorem largest_exists (n : Nat) (t u : Tree) : ∃ m, Largest n t u m := by
  let empty : Mask := fun _ => False
  have emp (w) : cut empty w = nil := by
    induction w with
    | nil => rfl
    | leaf i => simp [cut,empty]
    | fork a b ha hb => simp [cut,ha,hb]
  have aux (k : Nat) (h : ∀ P, cut P t = cut P u → size P n ≤ k) :
      ∃ m, Largest n t u m := by
    induction k with
    | zero =>
      have e : cut empty t = cut empty u := by rw [emp,emp]
      exact ⟨0,⟨empty,e,Nat.eq_zero_of_le_zero (h empty e)⟩,h⟩
    | succ k ih =>
      by_cases e : ∃ P, cut P t = cut P u ∧ size P n = k+1
      · exact ⟨k+1,e,h⟩
      apply ih
      intro P hp
      have b := h P hp
      have hn : size P n ≠ k+1 := fun eq => e ⟨P,hp,eq⟩
      omega
  exact aux n (fun P _ => bound P n)

def M (n : Nat) (t u : Tree) := Classical.choose (largest_exists n t u)

def Shortest (n : Nat) (t u : Tree) (d : Nat) :=
  Path n t u d ∧ ∀ k, Path n t u k → d ≤ k

/-- Full existence and minimality, for every size. -/
theorem distance_formula {n t u} (ht : Valid n t) (hu : Valid n u) :
    Shortest n t u (n - M n t u) := by
  have hm : Largest n t u (M n t u) := Classical.choose_spec (largest_exists n t u)
  obtain ⟨P,hp,ep⟩ := hm.1
  constructor
  · rw [← ep]; exact upper ht hu hp
  · intro k proof
    obtain ⟨Q,hq,l⟩ := lower proof
    have b := hm.2 Q hq
    omega

#print axioms PAInduction.one_iff
#print axioms PAInduction.distance_formula

end
end PAInduction
