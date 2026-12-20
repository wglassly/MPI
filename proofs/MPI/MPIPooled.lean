import MPI.MPIWireTests

/-!
# Radial contraction with pooling across the build and the continuation

The two stages preserve their aggregate direction only. The prefix outputs
exactly K. Purchases can be split across stages. No hidden residual assets.
Fourfold replication below clears the denominators of a constructive split.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace MPIPooled
open MPIResourceCone MPIWireTests

def Split (C : Pack → Pack → Prop) (k t s : Pack) : Prop :=
  ∃ u v, u+v = rep 4 s ∧ C u (rep 4 k) ∧ C (rep 4 k+v) (rep 4 t)

def needs (k t s : Pack) : Prop :=
  pair k ≤ pair s ∧ high k ≤ high s ∧ pair t ≤ pair s ∧ high t ≤ high s ∧
  k.g + 2*high t ≤ 9*pair s ∧ k.w + 4*pair t ≤ high s

variable {C : Pack → Pack → Prop} {r k l t s : Pack}

theorem split_iff (tech : Technology C) (k t s : Pack) :
    Split C k t s ↔ needs k t s := by
  constructor
  · rintro ⟨u,v,e,f,g⟩
    have a := congrArg Pack.g e
    have b := congrArg Pack.w e
    have i := tech.necessary f
    have j := tech.necessary g
    simp only [needs,endpoint,pair,high,plusG,plusW,rep] at a b i j ⊢
    omega
  · intro h
    by_cases e : s.w ≤ k.w
    · let u : Pack := ⟨high k - 9*s.w,4*s.w⟩
      let v : Pack := ⟨high s - high k,0⟩
      refine ⟨u,v,?_,tech.sufficient ?_,tech.sufficient ?_⟩
      · simp only [rep,u,v,plusMk,Pack.mk.injEq]
        unfold needs pair high at *; omega
      · simp only [needs,u,endpoint,pair,high,rep] at h ⊢
        omega
      · simp only [needs,v,endpoint,pair,high,rep,plusG,plusW] at h ⊢
        omega
    · let z := max (4*k.w) (4*s.w - 2*(pair s-pair k))
      let u : Pack := ⟨4*pair k-2*z,z⟩
      let v : Pack := ⟨4*s.g-(4*pair k-2*z),4*s.w-z⟩
      refine ⟨u,v,?_,tech.sufficient ?_,tech.sufficient ?_⟩
      · simp only [rep,u,v,plusMk,Pack.mk.injEq,z]
        unfold needs pair high at *; omega
      · simp only [needs,u,z,endpoint,pair,high,rep] at h ⊢
        omega
      · simp only [needs,v,z,endpoint,pair,high,rep,plusG,plusW] at h ⊢
        omega

/-- Units of 1/(9 pair(r) high(r)). Two of the six tests are cross terms. -/
def cost (r k t : Pack) : Nat :=
  max (max (9*lo r k) (9*hi r k)) (max (max (9*lo r t) (9*hi r t))
    (max (high r*(k.g+2*high t)) (9*(pair r*(k.w+4*pair t)))))

def scaleN (r : Pack) := 9*pair r*high r

theorem split_cut (tech : Technology C) (r k t : Pack) (a b : Nat) :
    Split C (rep b k) (rep b t) (rep a r) ↔
    b*pair k ≤ a*pair r ∧ b*high k ≤ a*high r ∧ b*pair t ≤ a*pair r ∧
    b*high t ≤ a*high r ∧ b*(k.g+2*high t) ≤ 9*(a*pair r) ∧
    b*(k.w+4*pair t) ≤ a*high r := by
  rw [split_iff tech,needs,(scaled r k b).1,(scaled r k b).2.1,
      (scaled r t b).1,(scaled r t b).2.1,(scaled r r a).1,(scaled r r a).2.1]
  have eq (v c : Nat) : (rep b k).g + c*(b*v) = b*(k.g+c*v) := by
    simp only [rep,Nat.mul_add]; ac_rfl
  have ew (v c : Nat) : (rep b k).w + c*(b*v) = b*(k.w+c*v) := by
    simp only [rep,Nat.mul_add]; ac_rfl
  rw [eq,ew]

theorem mult_le (c : Nat) (h : 0 < c) (a b : Nat) : c*a ≤ c*b ↔ a ≤ b :=
  ⟨fun e => Nat.le_of_mul_le_mul_left e h,Nat.mul_le_mul_left _⟩

theorem cutA (r : Pack) (p : 0 < high r) (v a : Nat) :
    scaleN r * v ≤ a*pair r ↔ 9*(high r*v) ≤ a := by
  have q : 0 < pair r := by unfold high at p; unfold pair; omega
  rw [show scaleN r * v = pair r * (9*(high r*v)) by unfold scaleN; ac_rfl,
      Nat.mul_comm a,mult_le _ q]

theorem cutB (r : Pack) (q : 0 < pair r) (v a : Nat) :
    scaleN r * v ≤ a*high r ↔ 9*(pair r*v) ≤ a := by
  have p : 0 < high r := by unfold pair at q; unfold high; omega
  rw [show scaleN r * v = high r * (9*(pair r*v)) by unfold scaleN; ac_rfl,
      Nat.mul_comm a,mult_le _ p]

/-- An objective derived from actual splits in the operative preorder. -/
theorem cost_iff (tech : Technology C) (r k t : Pack) (q : 0 < pair r) (a : Nat) :
    Split C (rep (scaleN r) k) (rep (scaleN r) t) (rep a r) ↔ cost r k t ≤ a := by
  have p : 0 < high r := by unfold pair at q; unfold high; omega
  rw [split_cut tech,cutA r p,cutB r q,cutA r p,cutB r q,cutB r q,
    show 9*(a*pair r) = a*(9*pair r) by ac_rfl,
    show scaleN r*(k.g+2*high t) = (9*pair r)*(high r*(k.g+2*high t)) by
      unfold scaleN; ac_rfl,
    Nat.mul_comm a (9*pair r),mult_le _ (by omega)]
  unfold cost lo hi
  omega

theorem expand_lo (r x : Pack) :
    lo r x = 4*(pair r*pair x) + r.w*pair x := by
  rw [lo,show high r=4*pair r+r.w by unfold high pair; omega,
    Nat.add_mul,Nat.mul_assoc]

theorem expand_hi (r x : Pack) :
    hi r x = 4*(pair r*pair x) + pair r*x.w := by
  rw [hi,show high x=4*pair x+x.w by unfold high pair; omega,
    Nat.mul_add,Nat.mul_left_comm (pair r) 4]

theorem funded (q : 0 < pair r) (e : pair k = pair l) (d : l.w < k.w)
    (h : (ray r).B k = (ray r).B l) : hi r k ≤ lo r k ∧ hi r l ≤ lo r l := by
  have a : lo r k = lo r l := by rw [lo,lo,e]
  have b : hi r l < hi r k := by
    rw [expand_hi,expand_hi,e]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left d q) _
  change max (lo r k) (hi r k) = max (lo r l) (hi r l) at h
  omega

theorem reduced (u : hi r k ≤ lo r k) (t : Pack) :
    cost r k t = max (max (9*lo r k) (max (9*lo r t) (9*hi r t)))
      (high r*k.g + 2*(high r*high t)) := by
  have i : pair r*(k.w+4*pair t) ≤ max (lo r k) (lo r t) := by
    rw [Nat.mul_add,Nat.mul_left_comm (pair r) 4,expand_lo,expand_lo]
    rw [expand_hi,expand_lo] at u
    rcases Nat.le_total (pair k) (pair t) with a|a
    · have := Nat.mul_le_mul_left r.w a
      omega
    · have := Nat.mul_le_mul_left (pair r) a
      omega
  rw [cost,Nat.mul_add (high r) k.g,Nat.mul_left_comm (high r) 2]
  omega

theorem base (u : hi r k ≤ lo r k) :
    cost r k k = 9*lo r k := by
  rw [reduced u,← Nat.mul_left_comm (high r) 2,← Nat.mul_add,
      show k.g+2*high k=9*pair k by unfold high pair; omega,
      Nat.mul_left_comm (high r) 9,← lo]
  omega

theorem profile (u : hi r k ≤ lo r k) (v : hi r l ≤ lo r l)
    (e : pair k = pair l) (d : l.w ≤ k.w) (t : Pack) :
    cost r k t ≤ cost r l t ∧
    cost r l t ≤ cost r k t + 2*(high r*(k.w-l.w)) ∧
    cost r l k = 9*lo r k + 2*(high r*(k.w-l.w)) := by
  have a : lo r l = lo r k := by rw [lo,lo,e]
  have b : high r*l.g = high r*k.g + 2*(high r*(k.w-l.w)) := by
    rw [show l.g = k.g+2*(k.w-l.w) by unfold pair at e; omega,
        Nat.mul_add,Nat.mul_left_comm (high r) 2]
  have c : high r*k.g + 2*(high r*high k) = 9*lo r k := by
    rw [← Nat.mul_left_comm (high r) 2,← Nat.mul_add,
      show k.g+2*high k=9*pair k by unfold high pair; omega,
      Nat.mul_left_comm (high r) 9,← lo]
  rw [reduced u,reduced v,reduced v,a,b]
  omega

/-- Equal pair tests and equal build costs. Order the two libraries by
triangle count. The extremal pooled ratio is 1+2*(k.w-l.w)/(9*pair k).
The endpoint t=k realizes equality. -/
theorem pooled_max (q : 0 < pair r) (e : pair k = pair l) (d : l.w ≤ k.w)
    (h : (ray r).B k = (ray r).B l) :
    let b := 9*pair k
    let a := b + 2*(k.w-l.w)
    (∀ t, cost r k t ≤ cost r l t ∧ b * cost r l t ≤ a * cost r k t) ∧
    b * cost r l k = a * cost r k k ∧ 9*a ≤ 10*b := by
  dsimp only
  have cap : 9*(9*pair k+2*(k.w-l.w)) ≤ 10*(9*pair k) := by unfold pair; omega
  rcases Nat.eq_or_lt_of_le d with f | f
  · have g : k = l := by
      cases k; cases l; simp only [pair,Pack.mk.injEq] at e f ⊢; omega
    subst l
    simp; omega
  obtain ⟨u,v⟩ := funded q e f h
  have eq : 9*lo r k = 9*pair k*high r := by unfold lo; ac_rfl
  have cross : 9*pair k*(2*(high r*(k.w-l.w))) = 2*(k.w-l.w)*(9*lo r k) := by
    rw [eq]; ac_rfl
  refine ⟨?_,?_,cap⟩
  · intro t
    obtain ⟨a,b,_⟩ := profile u v e d t
    have lower : 9*lo r k ≤ cost r k t := by rw [reduced u]; omega
    have step := Nat.mul_le_mul_left (9*pair k) b
    rw [Nat.mul_add,cross] at step
    rw [Nat.add_mul]
    exact ⟨a,Nat.le_trans step (Nat.add_le_add_left
      (Nat.mul_le_mul_left (2*(k.w-l.w)) lower) _)⟩
  · rw [(profile u v e d k).2.2,base u,Nat.mul_add,cross,Nat.add_mul]

theorem pooling_changes_answer :
    let r : Pack := ⟨2,1⟩
    let k := r
    let l := G 4
    let m := ray r
    pair k = pair l ∧ m.B k = m.B l ∧
    0 < m.bill k k ∧ 17*m.bill l k = 18*m.bill k k ∧
    0 < cost r k k ∧ 18*cost r l k = 19*cost r k k := by decide

end MPIPooled
