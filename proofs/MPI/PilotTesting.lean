import MPI.PilotMoments

/-!
# Two close sources observed through independent samples

Each raw ticket has two nonnegative counts. The only one-symbol input
is pointwise relative closeness. We construct the second-moment witness,
tensor it, and allow a different randomized action at every terminal.
-/
set_option autoImplicit false
namespace Pilot.Test
open Pilot

structure Pair where
  l : Nat
  r : Nat

def near (t h : Nat) (p : Pair) :=
  t*p.l ≤ t*p.r + h*p.r ∧ t*p.r ≤ t*p.l + h*p.r

def witness (t h : Nat) (p : Pair) :=
  2*(t*t)*p.l + (h*h)*p.r - (t*t)*p.r

private theorem delta (a b c : Nat) (h : a ≤ b+c) (g : b ≤ a+c) :
    a*a + b*b ≤ 2*a*b + c*c := by
  have aux (x y : Nat) (hy : y ≤ c) : x*x + (x+y)*(x+y) ≤ 2*x*(x+y) + c*c := by
    have s := Nat.mul_le_mul hy hy
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm y x,Nat.two_mul]
    omega
  rcases Nat.le_total a b with ha | hb
  · obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le ha
    subst b
    exact aux a y (by omega)
  · obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le hb
    subst a
    rw [Nat.add_comm, Nat.mul_assoc, Nat.mul_comm (b+y) b, ← Nat.mul_assoc]
    exact aux b y (by omega)

theorem witness_raw {t h : Nat} {p : Pair} (hp : near t h p) :
    t*t*p.l*p.l + t*t*p.r*p.r ≤ (2*(t*t)*p.l + h*h*p.r)*p.r := by
  rw [Nat.add_mul]
  have z := delta (t*p.l) (t*p.r) (h*p.r) hp.1 hp.2
  exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
    (Nat.le_trans z (by apply Nat.le_of_eq; ac_rfl))

theorem witness_eq {t h : Nat} {p : Pair} (hp : near t h p) :
    witness t h p + t*t*p.r = 2*(t*t)*p.l + h*h*p.r := by
  unfold witness
  apply Nat.sub_add_cancel
  by_cases e : p.r = 0
  · rw [e,Nat.mul_zero]
    exact Nat.zero_le _
  · have raw := witness_raw hp
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left ..) raw)
      (Nat.pos_of_ne_zero e)

def symbol (t h : Nat) (p : Pair) : Atom :=
  ⟨t*t*p.l, t*t*p.r, witness t h p, false⟩

def ok (x : Atom) := x.left*x.left ≤ x.witness*x.right

theorem symbol_ok {t h : Nat} {p : Pair} (hp : near t h p) : ok (symbol t h p) := by
  have a : t*t*p.l*p.l ≤ witness t h p*p.r := by
    unfold witness
    rw [Nat.sub_mul]
    have z := witness_raw hp
    omega
  change t*t*p.l*(t*t*p.l) ≤ witness t h p*(t*t*p.r)
  exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
    (Nat.le_trans (Nat.mul_le_mul_left (t*t) a) (by apply Nat.le_of_eq; ac_rfl))

structure Channel (t h : Nat) where
  letters : List Pair
  norm : total letters Pair.l = total letters Pair.r
  pos : 0 < total letters Pair.l
  close : ∀ p ∈ letters, near t h p

def letters {t h : Nat} (C : Channel t h) := C.letters.map (symbol t h)

theorem symbol_mass {t h : Nat} (ps : List Pair) :
    mass (ps.map (symbol t h)) = t*t*total ps Pair.l := by
  induction ps with
  | nil => simp [mass,total]
  | cons p ps ih =>
    simp only [mass,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.mul_add,ih]
    rfl

theorem symbol_moment {t h : Nat} (ps : List Pair)
    (close : ∀ p ∈ ps, near t h p) :
    moment (ps.map (symbol t h)) + t*t*total ps Pair.r =
      2*(t*t)*total ps Pair.l + h*h*total ps Pair.r := by
  induction ps with
  | nil => simp [moment,total]
  | cons p ps ih =>
    have r := ih fun y hy => close y (List.mem_cons_of_mem _ hy)
    have e := witness_eq (close p (by simp))
    simp only [moment,total,List.map_cons,List.sum_cons, Nat.mul_add,symbol] at r ⊢
    omega

theorem one_step {t h : Nat} (C : Channel t h) :
    t*t*moment (letters C) ≤ (t*t+h*h)*mass (letters C) := by
  have e := symbol_moment C.letters C.close
  rw [← C.norm, Nat.mul_assoc 2] at e
  unfold letters
  rw [symbol_mass]
  have g : moment (C.letters.map (symbol t h)) = (t*t+h*h)*total C.letters Pair.l := by
    rw [Nat.add_mul]; omega
  rw [g]
  apply Nat.le_of_eq
  ac_rfl

def pair (a b : Atom) : Atom :=
  ⟨a.left*b.left, a.right*b.right, a.witness*b.witness, false⟩

def tensor (xs ys : List Atom) := xs.flatMap fun x => ys.map (pair x)
def product (xs : List Atom) : Nat → List Atom
  | 0 => [⟨1,1,1,false⟩]
  | n+1 => tensor xs (product xs n)

theorem total_app {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_assoc]

theorem tensor_sum (xs ys : List Atom) (f : Atom → Nat)
    (hf : ∀ x y, f (pair x y) = f x * f y) :
    total (tensor xs ys) f = total xs f * total ys f := by
  have row (x : Atom) (zs : List Atom) :
      total (zs.map (pair x)) f = f x * total zs f := by
    induction zs with
    | nil => simp [total]
    | cons z zs ih =>
      simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,hf,Nat.mul_add]
  induction xs with
  | nil => simp [total,tensor]
  | cons x xs ih =>
    rw [show tensor (x::xs) ys = ys.map (pair x) ++ tensor xs ys by rfl, total_app,
      row,ih,show total (x::xs) f = f x + total xs f by simp [total],Nat.add_mul]

theorem tensor_ok {xs ys : List Atom} (a : ∀ x ∈ xs, ok x) (b : ∀ y ∈ ys, ok y) :
    ∀ z ∈ tensor xs ys, ok z := by
  intro z hz
  obtain ⟨x,hx,hxy⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxy
  have h := Nat.mul_le_mul (a x hx) (b y hy)
  unfold ok pair
  exact Nat.le_trans (by apply Nat.le_of_eq; dsimp; ac_rfl)
    (Nat.le_trans h (by apply Nat.le_of_eq; dsimp; ac_rfl))

variable {t h : Nat}

theorem product_ok (C : Channel t h) (n : Nat) :
    ∀ x ∈ product (letters C) n, ok x := by
  induction n with
  | zero =>
    intro x hx
    simp [product] at hx
    subst x
    exact Nat.le_refl _
  | succ n ih =>
    apply tensor_ok _ ih
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact symbol_ok (C.close p hp)

theorem product_pos (C : Channel t h) (n : Nat) (ht : 0 < t) :
    0 < mass (product (letters C) n) := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    unfold mass
    rw [product,tensor_sum _ _ _ (by intros; rfl)]
    have a : 0 < mass (letters C) := by
      unfold letters
      rw [symbol_mass]
      exact Nat.mul_pos (Nat.mul_pos ht ht) C.pos
    exact Nat.mul_pos a ih

theorem scaled {a c n u v : Nat} (hprod : ProductBound a c n u v) (d : Nat) :
    ProductBound a c n (d*u) (d*v) := by
  induction hprod with
  | zero _ _ e => exact .zero _ _ (Nat.mul_le_mul_left _ e)
  | next _ st ih =>
    exact .next ih (Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
      (Nat.le_trans (Nat.mul_le_mul_left d st) (by apply Nat.le_of_eq; ac_rfl)))

theorem product_moment (C : Channel t h) (n : Nat) :
    ProductBound (t*t) (h*h) n (mass (product (letters C) n))
      (moment (product (letters C) n)) := by
  induction n with
  | zero => exact .zero _ _ (Nat.le_refl _)
  | succ n ih =>
    unfold mass moment
    rw [product,tensor_sum _ _ _ (by intros; rfl),tensor_sum _ _ _ (by intros; rfl)]
    apply ProductBound.next (scaled ih (mass (letters C)))
    change t*t*(moment (letters C) * moment (product (letters C) n)) ≤
      (t*t+h*h)*(mass (letters C)*_)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc (t*t+h*h)]
    exact Nat.mul_le_mul_right _ (one_step C)

/-- Arbitrary terminal randomization with denominator d. The early
fraction can vary for every full transcript, including copies with
identical numerical probabilities. -/
inductive Decide (d : Nat) : List Atom → List Atom → Prop
  | nil : Decide d [] []
  | split {xs ys : List Atom} (x : Atom) (e l : Nat) (partition : e+l=d)
      (next : Decide d xs ys) :
      Decide d (x::xs)
        (⟨e*x.left,e*x.right,e*x.witness,true⟩ ::
         ⟨l*x.left,l*x.right,l*x.witness,false⟩ :: ys)

theorem decide_ok {d : Nat} {xs ys : List Atom} (rule : Decide d xs ys)
    (hxs : ∀ x ∈ xs, ok x) : ∀ y ∈ ys, ok y := by
  induction rule with
  | nil => simp
  | split x e l _ _ ih =>
    have hx := hxs x (by simp)
    have mul (k : Nat) (b : Bool) :
        ok ⟨k*x.left,k*x.right,k*x.witness,b⟩ := by
      simp only [ok]
      exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
        (Nat.le_trans (Nat.mul_le_mul_left (k*k) hx) (by apply Nat.le_of_eq; ac_rfl))
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | htail
    · exact mul _ _
    · exact mul _ _
    · exact ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) y htail

theorem decide_sums {d : Nat} {xs ys : List Atom} (rule : Decide d xs ys) :
    mass ys = d*mass xs ∧ moment ys = d*moment xs := by
  induction rule with
  | nil => simp [mass,moment,total]
  | split x e l h _ ih =>
    simp only [mass,moment,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_add d x.witness, ih.1, ih.2, ← h]
    simp only [Nat.add_mul, Nat.add_assoc, and_self]

/-- Uniform base law on d letters and stop. The alternative removes
a tickets from each letter and transfers their total to stop. -/
def localPair (d a t : Nat) (hd : 0 < d) (ha : 2*a ≤ t) (ht : 0 < t) :
    Channel t (2*d*a) where
  letters := ⟨t,t+d*a⟩ :: List.replicate d ⟨t,t-a⟩
  norm := by
    have rep (f : Pair → Nat) (v : Pair) (i : Nat) :
        total (List.replicate i v) f = i*f v := by
      induction i with
      | zero => simp [total]
      | succ i ih =>
        simp only [List.replicate_succ,total,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih,Nat.succ_mul,Nat.add_comm]
    change t+total (List.replicate d _) Pair.l =
      t+d*a+total (List.replicate d _) Pair.r
    rw [rep,rep]
    change t+d*t=t+d*a+d*(t-a)
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le (by omega)]
  pos := by
    change 0 < t + _
    omega
  close := by
    intro p hp
    rcases List.mem_cons.mp hp with e | e
    · subst p
      simp only [near]
      have u : t*(d*a) ≤ 2*d*a*(t+d*a) := by
        rw [Nat.mul_comm t, Nat.mul_assoc 2 d a, Nat.mul_assoc 2]
        have g := Nat.mul_le_mul_left (d*a) (Nat.le_add_right t (d*a))
        omega
      rw [Nat.mul_add t t]
      omega
    · have z := (List.mem_replicate.mp e).2
      subst p
      simp only [near]
      have low : t*a ≤ 2*d*a*(t-a) := by
        have v : t ≤ 2*d*(t-a) := by
          have r := Nat.le_mul_of_pos_left (t-a) hd
          rw [Nat.mul_assoc]
          omega
        exact Nat.le_trans (Nat.mul_le_mul_right a v) (by apply Nat.le_of_eq; ac_rfl)
      have w := Nat.mul_le_mul_left t (Nat.sub_le t a)
      rw [Nat.mul_sub] at w ⊢
      omega

#print axioms product_moment

end Pilot.Test
