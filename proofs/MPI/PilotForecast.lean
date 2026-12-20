import MPI.PilotMoments

/-!
# Forecasting a word from independent blocks of symbol pilots

The code works with integer multiplicities. A symbol with a favorable
and b unfavorable tickets has probability a/(a+b). One coordinate of a
word receives k fresh observations. The list semantics enumerates all
observations and is used only in the proof. A solver only needs counts.
-/

set_option autoImplicit false
namespace Pilot.Blocks
open Pilot

def add (xs : List Nat) (f : Nat → Nat) := total xs f

theorem plus (xs : List Nat) (f g : Nat → Nat) :
    add xs (fun x => f x + g x) = add xs f + add xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [add,total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem times (xs : List Nat) (c : Nat) (f : Nat → Nat) :
    add xs (fun x => c * f x) = c * add xs f := by
  induction xs with
  | nil => simp [add,total]
  | cons x xs ih =>
    simp only [add,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.mul_add, ih]

theorem same (xs : List Nat) (c : Nat) :
    add xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [add,total]
  | cons x xs ih =>
    simp only [add,total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [Nat.succ_mul,ih,Nat.add_comm]

theorem app (xs ys : List Nat) (f : Nat → Nat) :
    add (xs++ys) f = add xs f + add ys f := by
  induction xs with
  | nil => simp [add,total]
  | cons x xs ih =>
    simp only [List.cons_append,add,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_assoc]

theorem map_add (xs : List Nat) (f g : Nat → Nat) :
    add (xs.map f) g = add xs (fun x => g (f x)) := by
  simp [add,total,List.map_map,Function.comp_def]

def copies (n : Nat) (xs : List Nat) := (List.replicate n xs).flatten

theorem copies_add (n : Nat) (xs : List Nat) (f : Nat → Nat) :
    add (copies n xs) f = n * add xs f := by
  induction n with
  | zero => simp [copies,add,total]
  | succ n ih =>
    rw [show copies (n+1) xs = xs ++ copies n xs by
      simp [copies,List.replicate_succ],app,ih,Nat.succ_mul,Nat.add_comm]

structure Letter where
  a : Nat
  b : Nat
  live : 0 < a

def count (s : Letter) : Nat → List Nat
  | 0 => [0]
  | k+1 => copies s.a ((count s k).map Nat.succ) ++ copies s.b (count s k)

theorem length_count (s : Letter) (k : Nat) :
    (count s k).length = (s.a+s.b)^k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    have h : ∀ n xs, (copies n xs).length = n*xs.length := by
      intro n xs
      have u := copies_add n xs (fun _ => 1)
      rw [same,same,Nat.mul_one,Nat.mul_one] at u
      exact u
    rw [count, List.length_append,h,h,List.length_map,ih,← Nat.add_mul,
      Nat.pow_succ,Nat.mul_comm]

theorem linear (s : Letter) (k : Nat) :
    (s.a+s.b)*add (count s k) id = k*s.a*(count s k).length := by
  induction k with
  | zero => simp [count,add,total]
  | succ k ih =>
    let xs := count s k
    have e : add (xs.map Nat.succ) id = add xs id + xs.length := by
      rw [map_add]
      simpa using (plus xs id (fun _ => 1)).trans
        (congrArg (fun w => add xs id + w) (same xs 1))
    have len : (count s (k+1)).length = (s.a+s.b)*xs.length := by
      unfold xs
      rw [length_count,length_count,Nat.pow_succ,Nat.mul_comm]
    rw [len,count,app,copies_add,copies_add]
    change (s.a+s.b)*(s.a*add (xs.map Nat.succ) id + s.b*add xs id) = _
    rw [e,Nat.mul_add s.a, Nat.add_right_comm, ← Nat.add_mul,
        show (s.a+s.b)*add xs id = k*s.a*xs.length from ih,Nat.succ_mul]
    simp only [Nat.mul_add,Nat.add_mul]
    ac_rfl

def sqr (x : Nat) := x*x
theorem quadratic (s : Letter) (k : Nat) :
    (s.a+s.b)*(s.a+s.b)*add (count s k) sqr =
      (k*s.a)*(k*s.a+s.b)*(count s k).length := by
  induction k with
  | zero => simp [count,add,total,sqr]
  | succ k ih =>
    let xs := count s k
    let d := s.a+s.b
    let v := k*s.a
    have e : add (xs.map Nat.succ) sqr = add xs sqr + 2*add xs id + xs.length := by
      rw [map_add,show (fun x => sqr x.succ) =
            (fun x => sqr x + 2*id x + 1) by
              funext x; simp only [sqr,Nat.succ_mul,Nat.mul_succ,id]; omega,
          plus,plus,times,same,Nat.mul_one]
    have len : (count s (k+1)).length = d*xs.length := by
      unfold xs d
      rw [length_count,length_count,Nat.pow_succ,Nat.mul_comm]
    have lin : d*add xs id = v*xs.length := linear s k
    have quad : d*d*add xs sqr = v*(v+s.b)*xs.length := ih
    rw [len,count,app,copies_add,copies_add,Nat.succ_mul]
    change d*d*(s.a*add (xs.map Nat.succ) sqr + s.b*add xs sqr) =
      (v+s.a)*(v+s.a+s.b)*(d*xs.length)
    rw [e]
    calc
      _ = d*(d*d*add xs sqr) + 2*s.a*d*(d*add xs id) + d*d*s.a*xs.length := by
        unfold d
        simp only [Nat.add_mul,Nat.mul_add]
        ac_rfl
      _ = _ := by
        rw [lin,quad]
        unfold d
        simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]
        ac_rfl

def values (s : Letter) (k : Nat) :=
  (count s k).map (fun i => (s.a+s.b)*i)

def prod (xs ys : List Nat) := xs.flatMap fun x => ys.map (x * ·)
def samples (k : Nat) : List Letter → List Nat
  | [] => [1]
  | s::ss => prod (values s k) (samples k ss)
def target (k : Nat) : List Letter → Nat
  | [] => 1
  | s::ss => k*s.a*target k ss

theorem prod_len (xs ys : List Nat) : (prod xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    rw [show prod (x::xs) ys = ys.map (x * ·) ++ prod xs ys by rfl,
      List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem multiplicative (xs ys : List Nat) (f : Nat → Nat)
    (hf : ∀ x y, f (x*y) = f x * f y) :
    add (prod xs ys) f = add xs f * add ys f := by
  induction xs with
  | nil => simp [prod,add,total]
  | cons x xs ih =>
    rw [show prod (x::xs) ys = ys.map (x * ·) ++ prod xs ys by rfl,app,ih,map_add,
      show (fun y => f (x*y)) = (fun y => f x * f y) from funext (hf x),times,
      show add (x::xs) f = f x + add xs f by simp [add,total],Nat.add_mul]

theorem unbiased (k : Nat) (ss : List Letter) :
    add (samples k ss) id = (samples k ss).length * target k ss := by
  induction ss with
  | nil => simp [samples,add,total,target]
  | cons s ss ih =>
    rw [samples,target,multiplicative _ _ id (by intros; rfl),ih,prod_len]
    have e : add (values s k) id = k*s.a*(values s k).length := by
      unfold values
      rw [map_add,List.length_map]
      change add (count s k) (fun x => (s.a+s.b)*id x) = _
      rw [times, linear]
    rw [e]
    ac_rfl

theorem second (s : Letter) (k : Nat) :
    add (values s k) sqr = k*s.a*(k*s.a+s.b)*(values s k).length := by
  unfold values
  rw [map_add,List.length_map]
  rw [show (fun i => sqr ((s.a+s.b)*i)) =
      (fun i => ((s.a+s.b)*(s.a+s.b))*sqr i) by
        funext i; unfold sqr; ac_rfl, times, quadratic]

def base (k : Nat) (ss : List Letter) :=
  (samples k ss).length * sqr (target k ss)

/-- The single-position condition is A*b ≤ k*a for a/(a+b).
The block estimator uses fresh pilots per position, never per word. -/
theorem word_moment (k A : Nat) (ss : List Letter)
    (floor : ∀ s ∈ ss, A*s.b ≤ k*s.a) :
    A^ss.length * add (samples k ss) sqr ≤ (A+1)^ss.length * base k ss := by
  induction ss with
  | nil => simp [samples,base,target,add,total,sqr]
  | cons s ss ih =>
    have h := ih (fun x hx => floor x (List.mem_cons_of_mem _ hx))
    have one : A*(k*s.a+s.b) ≤ (A+1)*(k*s.a) := by
      rw [Nat.mul_add,Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (floor s (by simp)) _
    have z := Nat.mul_le_mul one h
    rw [samples,multiplicative _ _ sqr (by intros; unfold sqr; ac_rfl),second,
      List.length_cons,Nat.pow_succ,Nat.pow_succ]
    have e := Nat.mul_le_mul_left (k*s.a*(values s k).length) z
    unfold base at e ⊢
    rw [samples,prod_len,target]
    unfold sqr at e ⊢
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl) (Nat.le_trans e
      (by apply Nat.le_of_eq; ac_rfl))

def diff (u v : Nat) := u-v + (v-u)

theorem diff_eq (u v : Nat) :
    sqr (diff u v) + 2*v*u = sqr u + sqr v := by
  have one (a b : Nat) : sqr (diff a (a+b)) + 2*(a+b)*a =
      sqr a + sqr (a+b) := by
    rw [show diff a (a+b) = b by unfold diff; omega]
    simp only [sqr, Nat.two_mul, Nat.add_mul,Nat.mul_add]
    ac_rfl
  rcases Nat.le_total u v with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact one _ _
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show diff (v+d) v = diff v (v+d) by unfold diff; omega,
      Nat.mul_assoc, Nat.mul_comm v (v+d), ← Nat.mul_assoc, Nat.add_comm (sqr (v+d))]
    exact one _ _

def variance (k : Nat) (ss : List Letter) :=
  add (samples k ss) (fun x => sqr (diff x (target k ss)))

theorem variance_eq (k : Nat) (ss : List Letter) :
    variance k ss + base k ss = add (samples k ss) sqr := by
  let z := target k ss
  let xs := samples k ss
  have e : add xs (fun x => sqr (diff x z) + 2*z*id x) =
      add xs (fun x => sqr x + sqr z) := by
    apply congrArg (add xs)
    funext x
    exact diff_eq x z
  rw [plus,plus,times,same,show add xs id = xs.length*z from unbiased k ss,
    show 2*z*(xs.length*z) = 2*(xs.length*sqr z) by unfold sqr; ac_rfl] at e
  change add xs (fun x => sqr (diff x z)) + xs.length*sqr z = add xs sqr
  omega

theorem var_bound {k A q : Nat} (ss : List Letter)
    (floor : ∀ s ∈ ss, A*s.b ≤ k*s.a)
    (enough : (1+q*q)*ss.length ≤ A) :
    q*q*variance k ss ≤ base k ss := by
  by_cases empty : ss.length = 0
  · have eq := List.length_eq_zero_iff.mp empty
    subst ss
    simp [variance, samples, target, add, total, diff, sqr]
  rw [Nat.add_mul,Nat.one_mul] at enough
  have hlen : ss.length ≤ A := by omega
  have p : 0 < A := by omega
  have h := word_moment k A ss floor
  rw [← variance_eq] at h
  have z := Nat.le_trans (Nat.mul_le_mul_left (A-ss.length) h)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (reserve _ _ hlen))
  have red : (A-ss.length)*(variance k ss + base k ss) ≤ A*base k ss := by
    apply Nat.le_of_mul_le_mul_left (c:=A^ss.length) _ (Nat.pow_pos p)
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl) (Nat.le_trans z
      (by apply Nat.le_of_eq; ac_rfl))
  rw [Nat.mul_add,Nat.sub_mul _ _ (base k ss)] at red
  have hmul := Nat.mul_le_mul_right (base k ss) hlen
  have r : (A-ss.length)*variance k ss ≤ ss.length*base k ss := by omega
  apply Nat.le_of_mul_le_mul_left (c:=ss.length) _ (Nat.pos_of_ne_zero empty)
  rw [← Nat.mul_assoc, Nat.mul_comm ss.length]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) r

theorem add_mono {f g : Nat → Nat} (xs : List Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : add xs f ≤ add xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have H := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact Nat.add_le_add (h x (by simp)) H

/-- An L¹ relative-error estimate for a product of empirical
frequencies. The N pilot symbols are shared across jobs. -/
theorem forecast {k A q : Nat} (ss : List Letter)
    (floor : ∀ s ∈ ss, A*s.b ≤ k*s.a)
    (enough : (1+q*q)*ss.length ≤ A)
    (pos : 0 < target k ss) :
    q*add (samples k ss) (fun x => diff x (target k ss)) ≤
      (samples k ss).length*target k ss := by
  let xs := samples k ss
  let z := target k ss
  have h : add xs (fun x => 2*q*z*diff x z) ≤
      add xs (fun x => q*q*sqr (diff x z) + sqr z) := by
    apply add_mono
    intro x _
    unfold sqr
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
      (Nat.le_trans (sq (q*diff x z) z) (by apply Nat.le_of_eq; ac_rfl))
  rw [times,plus,times,same] at h
  have hv : q*q*add xs (fun x => sqr (diff x z)) ≤ xs.length*sqr z :=
    var_bound ss floor enough
  apply Nat.le_of_mul_le_mul_left (c:=2*z) _ (Nat.mul_pos (by decide) pos)
  refine Nat.le_trans (by apply Nat.le_of_eq; unfold xs z; ac_rfl :
    2*z*(q*add (samples k ss) (fun x => diff x (target k ss))) ≤
    2*q*z*add xs (fun x => diff x z)) ?_
  have h' : 2*q*z*add xs (fun x => diff x z) ≤ 2*(xs.length*sqr z) := by omega
  exact Nat.le_trans h' (by apply Nat.le_of_eq; unfold sqr xs z; ac_rfl)

def den (k : Nat) : List Letter → Nat
  | [] => 1
  | s::ss => k*(s.a+s.b)*den k ss

theorem target_pos {k : Nat} (hk : 0 < k) (ss : List Letter) :
    0 < target k ss := by
  induction ss with
  | nil => exact Nat.zero_lt_one
  | cons s ss ih => exact Nat.mul_pos (Nat.mul_pos hk s.live) ih

theorem target_le (k : Nat) (ss : List Letter) : target k ss ≤ den k ss := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih => exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) ih

theorem copies_mem {x n : Nat} {xs : List Nat} (h : x ∈ copies n xs) : x ∈ xs := by
  obtain ⟨ys,hy,hx⟩ := List.mem_flatten.mp h
  have e := (List.mem_replicate.mp hy).2
  exact e ▸ hx

theorem count_le {x : Nat} (s : Letter) (k : Nat) (h : x ∈ count s k) : x ≤ k := by
  induction k generalizing x with
  | zero => simp [count] at h; omega
  | succ k ih =>
    rw [count] at h
    rcases List.mem_append.mp h with l | r
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (copies_mem l)
      exact Nat.succ_le_succ (ih hi)
    · exact Nat.le_succ_of_le (ih (copies_mem r))

theorem estimate_le (k : Nat) (ss : List Letter) {x : Nat} (hx : x ∈ samples k ss) :
    x ≤ den k ss := by
  induction ss generalizing x with
  | nil => simp [samples] at hx; simp [den,hx]
  | cons s ss ih =>
    obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    rw [den,Nat.mul_comm k]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (count_le s k hr)) (ih hj)

/-- The integer numerator of 1 - (1-x/D)^m. -/
def hit (D x m : Nat) := D^m - (D-x)^m

theorem hit_next {D x : Nat} (hx : x ≤ D) (m : Nat) :
    hit D x (m+1) = x*D^m + (D-x)*hit D x m := by
  have h : (D-x)*D^m ≤ D*D^m := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have j := Nat.mul_le_mul_left (D-x) (Nat.pow_le_pow_left (Nat.sub_le D x) m)
  have e : x*D^m + (D-x)*D^m = D*D^m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hx]
  unfold hit
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (D^m),
    Nat.mul_comm ((D-x)^m),Nat.mul_sub]
  omega

theorem hit_mono {D x y : Nat} (h : x ≤ y) (m : Nat) : hit D x m ≤ hit D y m :=
  Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left h D) m) _

theorem shape {D x y : Nat} (h : x ≤ y) (hy : y ≤ D) (m : Nat) :
    x*hit D y m ≤ y*hit D x m := by
  induction m with
  | zero => simp [hit]
  | succ m ih =>
    rw [hit_next hy,hit_next (Nat.le_trans h hy),Nat.mul_add,Nat.mul_add,
      show x*(y*D^m)=y*(x*D^m) by ac_rfl]
    apply Nat.add_le_add_left
    exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
      (Nat.le_trans (Nat.mul_le_mul (Nat.sub_le_sub_left h D) ih)
        (by apply Nat.le_of_eq; ac_rfl))

def best (e d D m x : Nat) := min (e*D^m) (d*hit D x m)
def chooseCost (e d D m x y : Nat) :=
  if e*D^m < d*hit D y m then e*D^m else d*hit D x m

theorem sensitivity {D x y : Nat} (m : Nat) (hx : x ≤ D) (hy : y ≤ D) :
    x*diff (hit D x m) (hit D y m) ≤ diff y x * hit D x m := by
  rcases Nat.le_total x y with h | h
  · have a := hit_mono (D:=D) h m
    have b := shape h hy m
    unfold diff
    rw [Nat.sub_eq_zero_of_le a, Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.add_zero,
      Nat.mul_sub,Nat.sub_mul]
    omega
  · have a := hit_mono (D:=D) h m
    have b := shape h hx m
    unfold diff
    rw [Nat.sub_eq_zero_of_le a,Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.zero_add,
      Nat.mul_sub,Nat.sub_mul]
    omega

theorem threshold_loss {D x y e d r : Nat} (m : Nat) (hx : x ≤ D) (hy : y ≤ D)
    (hr : 0 < r) (factor : d ≤ r*e) :
    x*(chooseCost e d D m x y - best e d D m x) ≤ diff y x * (r*best e d D m x) := by
  have core : chooseCost e d D m x y - best e d D m x ≤ d*diff (hit D x m) (hit D y m) := by
    unfold chooseCost best diff
    rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]
    split <;> omega
  have h : d*hit D x m ≤ r*best e d D m x := by
    unfold best
    rcases Nat.le_total (e*D^m) (d*hit D x m) with a | a
    · rw [Nat.min_eq_left a, ← Nat.mul_assoc]
      exact Nat.mul_le_mul factor (Nat.sub_le ..)
    · rw [Nat.min_eq_right a]
      exact Nat.le_mul_of_pos_left _ hr
  calc
    _ ≤ _ := Nat.mul_le_mul_left x core
    _ = d*(x*diff (hit D x m) (hit D y m)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left d (sensitivity m hx hy)
    _ = diff y x * (d*hit D x m) := by ac_rfl
    _ ≤ diff y x * (r*best e d D m x) := Nat.mul_le_mul_left _ h

def excess (k e d m : Nat) (ss : List Letter) (y : Nat) :=
  chooseCost e d (den k ss) m (target k ss) y - best e d (den k ss) m (target k ss)

/-- Expected excess on one word, or on two words concatenated with both
stop symbols retained. No independence assumption across jobs. -/
theorem regret {k e d q A r : Nat} (m : Nat) (ss : List Letter)
    (hk : 0 < k) (hr : 0 < r) (factor : d ≤ r*e)
    (floor : ∀ s ∈ ss, A*s.b ≤ k*s.a)
    (enough : (1+q*q)*ss.length ≤ A) :
    q * add (samples k ss) (excess k e d m ss) ≤
      (samples k ss).length * (r * best e d (den k ss) m (target k ss)) := by
  let x := target k ss
  let xs := samples k ss
  let z := r * best e d (den k ss) m x
  have bound : add xs (fun y => x * excess k e d m ss y) ≤
      add xs (fun y => z * diff y x) := by
    apply add_mono
    intro y hy
    rw [Nat.mul_comm z]
    exact threshold_loss m (target_le k ss) (estimate_le k ss hy) hr factor
  rw [times,times] at bound
  have t : 0 < x := target_pos hk ss
  have f : q*add xs (fun y => diff y x) ≤ xs.length*x := forecast ss floor enough t
  change q*add xs (excess k e d m ss) ≤ xs.length*z
  apply Nat.le_of_mul_le_mul_left _ t
  rw [show x*(q*add xs (excess k e d m ss)) = q*(x*add xs (excess k e d m ss)) by ac_rfl]
  refine Nat.le_trans (Nat.mul_le_mul_left _ bound) ?_
  exact Nat.le_trans (by apply Nat.le_of_eq; ac_rfl)
    (Nat.le_trans (Nat.mul_le_mul_left z f) (by apply Nat.le_of_eq; ac_rfl))

#print axioms regret

end Pilot.Blocks
