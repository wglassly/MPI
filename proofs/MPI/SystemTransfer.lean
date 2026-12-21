import MPI.FinitePrice

/-! Systems have their own types of admissible policies. A translation
chooses a policy once for the entire family of hidden instances.
Costs use a common denominator and exclude any compulsory floor. -/
set_option autoImplicit false
namespace MPI.SystemTransfer
open MPI.Finite
variable {A B C I E F : Type}

def Sim (u : A → I → Nat) (v : B → I → Nat) (a : Nat) :=
  ∃ tr : A → B, ∀ x i, v (tr x) i ≤ a * u x i

def EquivCost (u : A → I → Nat) (v : B → I → Nat) :=
  ∃ a b, 0 < a ∧ 0 < b ∧ Sim u v a ∧ Sim v u b

variable {u : A → I → Nat} {v : B → I → Nat} {w : C → I → Nat} {a b : Nat}

theorem compose (h : Sim u v a) (k : Sim v w b) : Sim u w (b*a) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨g ∘ f, fun x i => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (hg _ _) (Nat.mul_le_mul_left b (hf _ _))

theorem refl (u : A → I → Nat) : EquivCost u u := by
  have h : Sim u u 1 := ⟨id,by simp⟩
  exact ⟨1,1,by decide,by decide,h,h⟩

theorem symm (h : EquivCost u v) : EquivCost v u := by
  obtain ⟨r,s,hr,hs,p,q⟩ := h
  exact ⟨s,r,hs,hr,q,p⟩

theorem trans (h : EquivCost u v) (k : EquivCost v w) : EquivCost u w := by
  obtain ⟨r,s,hr,hs,p,q⟩ := h
  obtain ⟨t,z,ht,hz,f,g⟩ := k
  exact ⟨_,_,Nat.mul_pos ht hr,Nat.mul_pos hs hz,compose p f,compose g q⟩

/-- A pathwise bound lifts if each translated trace can be charged
to the expanded source events, including setup. -/
theorem event (x : A → I → List E) (y : B → I → List F)
    (c : E → Nat) (d : F → Nat) (tr : A → B) (block : E → List F)
    (fits : ∀ p i, total (y (tr p) i) d ≤ total (x p i) (fun e => total (block e) d))
    (each : ∀ e, total (block e) d ≤ a * c e) :
    Sim (fun p i => total (x p i) c) (fun p i => total (y p i) d) a := by
  refine ⟨tr,fun p i => ?_⟩
  rw [← scale]
  exact Nat.le_trans (fits p i) (mono fun e _ => each e)

def Best (c : A → I → Nat) (i : I) (n : Nat) :=
  (∃ x, c x i = n) ∧ ∀ x, n ≤ c x i

theorem optimum {i : I} {m n : Nat} (h : Sim u v a)
    (hu : Best u i m) (hv : Best v i n) : n ≤ a*m := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨x,rfl⟩ := hu.1
  exact Nat.le_trans (hv.2 _) (hf x i)

/-- The same forward translator works for every instance, even when
the comparison policy giving the oracle bill depends on the instance.
a/b and c/d are rational upper simulation factors. -/
theorem matching {c d k t : Nat} (f : A → B) (g : B → A)
    (forward : ∀ x i, b * v (f x) i ≤ a * u x i)
    (back : ∀ y i, d * u (g y) i ≤ c * v y i)
    (U V : I → Nat) (best : ∀ i, Best u i (U i)) (other : ∀ i, Best v i (V i))
    (x : A) (near : ∀ i, k * u x i ≤ t * U i) (i : I) :
    b*d*k * v (f x) i ≤ a*c*t * V i := by
  obtain ⟨y,hy⟩ := (other i).1
  have low : d * U i ≤ c * V i := by
    rw [← hy]
    exact Nat.le_trans (Nat.mul_le_mul_left d ((best i).2 _)) (back y i)
  calc
    _ = d*k * (b*v (f x) i) := by ac_rfl
    _ ≤ d*k * (a*u x i) := Nat.mul_le_mul_left _ (forward x i)
    _ = d*a * (k*u x i) := by ac_rfl
    _ ≤ d*a * (t*U i) := Nat.mul_le_mul_left _ (near i)
    _ = a*t * (d*U i) := by ac_rfl
    _ ≤ a*t * (c*V i) := Nat.mul_le_mul_left _ low
    _ = _ := by ac_rfl

/-- Constant event distortion can destroy uniform oracle matching
even with just two possible policies and two hidden sources. -/
def flat (_ _ : Bool) := 1
def varied (x i : Bool) := if x = i then 1 else 2

theorem counterexample :
    EquivCost flat varied ∧ (∀ i, Best flat i 1 ∧ Best varied i 1) ∧
    (∃ x, ∀ i, flat x i = 1) ∧ (∀ x, ∃ i, varied x i = 2) := by
  refine ⟨⟨2,1,by decide,by decide,⟨id,?_⟩,⟨id,?_⟩⟩,?_,⟨true,fun _ => rfl⟩,?_⟩
  · intro x i; cases x <;> cases i <;> decide
  · intro x i; cases x <;> cases i <;> decide
  · intro i
    exact ⟨⟨⟨i,rfl⟩,fun _ => Nat.le_refl _⟩,
      ⟨⟨i,by simp [varied]⟩,by intro x; unfold varied; split <;> decide⟩⟩
  · intro x; exact ⟨!x,by cases x <;> decide⟩
end MPI.SystemTransfer
