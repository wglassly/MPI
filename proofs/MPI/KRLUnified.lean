import MPI.KRLTask
import MPI.KRLNecessity

/-! One controller class, one workload, one meter. The only numerical fact
used from the earlier certificate experiment is n² ≤ 2^n for n ≥ 4. -/
set_option autoImplicit false
namespace MPI.KRLCompiler.Machine

private theorem least (P : Nat → Prop) (b : Nat) (h : P b) :
    ∃ z, P z ∧ ∀ i, P i → z ≤ i := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases e : ∃ i, i < b ∧ P i
    · obtain ⟨i,hi,hp⟩ := e
      exact ih i hi hp
    · exact ⟨b,h,fun i hp => Nat.le_of_not_gt fun hi => e ⟨i,hi,hp⟩⟩

theorem attained (a : Rights) (n : Nat) :
    ∃ b, Optimal (realize add) a n b ∧ Optimal (execute add) a n b := by
  obtain ⟨b,h⟩ := least (Feasible (realize add) a n) _ (slow_bound a n)
  exact ⟨b,h,(same_optimum ..).mpr h⟩

private theorem unit_input (m : Nat) : Raw m (fresh (demand 1 1)) := by
  refine ⟨fun i => ?_,fun _ => rfl⟩
  simpa [fresh,demand] using (Nat.mod_le 1 m)

private theorem unit_goal {n : Nat} (hn : 4 ≤ n) :
    goal n 1 1 % big n = 2^n := by
  have h : n < n*n := MPI.Necessity.n_le_square hn
  have e : 2^n < big n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h
  simp only [goal,Nat.mul_one,Nat.add_mod_left,Nat.mod_eq_of_lt e]

private theorem frozen_rounds (q : Net) {n : Nat} (hn : 4 ≤ n)
    (hl : ∀ x s, (realize add q (fresh x) (reset s)).writes = [])
    (j : Nat) (s : Mem Nat) (z : Nat) (hs : Small (big n) 0 (reset s))
    (h : Deliver (realize add q) (demand 1 1) (goal n 1 1) j s z) :
    j*(n+1) ≤ z := by
  induction j generalizing s z with
  | zero => simp
  | succ j ih =>
    rw [Deliver] at h
    obtain ⟨he,b,hb,hr⟩ := h
    have eq := frozen q _ _ (hl (demand 1 1) s)
    rw [eq] at hr
    have h1 := ih (reset s) b hs hr
    have h2 := power_bound q _ (reset s) (big n) n (unit_input _).1
      (fun i => Nat.le.step (hs i)) (by rw [he,unit_goal hn]; exact Nat.le_refl _)
    rw [Nat.succ_mul]
    omega

/-- The lower bounds hold for every feasible budget, including programs
that branch, prepare arbitrary intermediate sums or issue many stores. -/
theorem deletion_bounds {a : Rights} {n b : Nat} (hn : 4 ≤ n)
    (h : Feasible (realize add) a n b) :
    0 < b ∧ (a.k = false → n*n ≤ b) ∧ (a.r = false → 2^n ≤ 2*b) ∧
      (a.l = false → n*(n+1) ≤ b) := by
  obtain ⟨p,legal,ok⟩ := h
  let k := realize add p.prep (fresh (pilot n 1)) (blank add)
  let r := realize add p.serve (fresh (demand 1 1)) (reset k.state)
  obtain ⟨z,hz,h⟩ := ok 1 1 (by decide) (by decide)
  change cost k + z ≤ b at hz
  change Deliver (realize add p.serve) (demand 1 1) (goal n 1 1) n k.state z at h
  have hs : Small (big n) 0 (reset k.state) :=
    preparation p.prep _ _ (by simp [Small,fresh,pilot])
  have head : r.answer.val = goal n 1 1 ∧ cost r + 1 ≤ z := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    conv at h => arg 4; rw [hj]
    rw [Deliver] at h
    obtain ⟨he,w,hw,_⟩ := h
    exact ⟨he,Nat.le_trans (Nat.le_add_right _ w) hw⟩
  refine ⟨by omega,?_,?_,?_⟩
  · intro hk
    have hw : k.writes = [] := (legal.1 (pilot n 1)).1 hk
    have e : k.state = blank add := frozen _ _ _ hw
    have blankState : Small 0 1 (reset k.state) := by
      rw [e]; simp [Small,blank,reset,fresh,add]
    have lb : n*n ≤ cost r := power_bound p.serve _ _ 0 (n*n) (unit_input 0).1
      blankState (by
        change 2^(n*n) ≤ r.answer.val % 0
        rw [head.1]
        simp [goal,big])
    omega
  · intro hr
    have nd : (uses r).Nodup := (legal.2 (demand 1 1) k.state).2 hr
    have raw : Raw (big n) (reset k.state) :=
      ⟨fun i => Nat.le.step (hs i),fun _ => rfl⟩
    have lb : r.answer.val % big n ≤ 2 * cost r :=
      no_share p.serve _ _ _ (unit_input _) raw nd
    rw [head.1,unit_goal hn] at lb
    omega
  · intro hl
    have lb := frozen_rounds p.serve hn (fun x s => (legal.2 x s).1 hl) n k.state z hs h
    omega

theorem proper {a : Rights} {n b : Nat} (hn : 4 ≤ n) (ha : a ≠ allOn)
    (h : Feasible (realize add) a n b) : n*n ≤ 2*b := by
  obtain ⟨_,hk,hr,hl⟩ := deletion_bounds hn h
  have square := MPI.Necessity.square hn
  rw [Nat.mul_add,Nat.mul_one] at hl
  have missing : a.k = false ∨ a.r = false ∨ a.l = false := by
    cases a with
    | mk k r l => cases k <;> cases r <;> cases l <;> simp_all [allOn]
  rcases missing with e|e|e
  · have := hk e; omega
  · exact Nat.le_trans square (hr e)
  · have := hl e; omega

/-- All seven proper masks fail simultaneously on the same workload.
Both independently executed machine languages have the very same optima.
The factor and task size are chosen before the rights or controller. -/
theorem unified (f : Nat) :
    ∃ n j : Nat, n = 12*(f+1) ∧ 0 < j ∧ j ≤ 4*n+3 ∧
      Optimal (execute add) allOn n j ∧ Optimal (realize add) allOn n j ∧
      ∀ a : Rights,
        (∀ spec, Achievable add (execute add) a spec ↔ Achievable add (realize add) a spec) ∧
        ∃ b, Optimal (execute add) a n b ∧ Optimal (realize add) a n b ∧
          (a ≠ allOn → f*j < b) := by
  let n := 12*(f+1)
  have hn : 4 ≤ n := by unfold n; omega
  obtain ⟨j,hj,hc⟩ := attained allOn n
  have pos := (deletion_bounds hn hj.1).1
  have upper := hj.2 _ (fast_bound n (by omega))
  refine ⟨n,j,rfl,pos,upper,hc,hj,?_⟩
  intro a
  obtain ⟨b,hb,hd⟩ := attained a n
  refine ⟨complete add a,b,hd,hb,?_⟩
  intro ha
  have lo := proper hn ha hb.1
  have hi := Nat.mul_le_mul_left f (show j ≤ 5*n by omega)
  rw [← Nat.mul_assoc] at hi
  have gap := Nat.mul_le_mul_right n (show 2*(f*5)+1 ≤ n by unfold n; omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at gap
  omega

/-- Quantification over masks is external to the definition of success. -/
theorem budget_iff (f : Nat) (hf : 0 < f) :
    ∃ n j, 0 < j ∧ Optimal (execute add) allOn n j ∧
      ∀ a, (Feasible (execute add) a n (f*j) ↔ a = allOn) ∧
           (Feasible (realize add) a n (f*j) ↔ a = allOn) := by
  obtain ⟨n,j,_,pos,_,hc,_,hs⟩ := unified f
  refine ⟨n,j,pos,hc,?_⟩
  intro a
  obtain ⟨_,b,hb,_,gap⟩ := hs a
  have eq : Feasible (execute add) a n (f*j) ↔ a = allOn := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro ne
      exact Nat.not_lt_of_ge (hb.2 _ h) (gap ne)
    · rintro rfl
      obtain ⟨p,hp,ok⟩ := hc.1
      refine ⟨p,hp,?_⟩
      intro u v hu hv
      obtain ⟨z,hz,h⟩ := ok u v hu hv
      exact ⟨z,Nat.le_trans hz (Nat.le_mul_of_pos_left j hf),h⟩
  exact ⟨eq,(complete add a (Fits n (f*j))).symm.trans eq⟩

end MPI.KRLCompiler.Machine
