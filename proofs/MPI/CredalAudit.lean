import MPI.Robustness

/-!
MPI v0.11. The discrete threshold test and the five-panel certificates.
The input costs and Peano coefficients are cross-checked in scripts/check.py.
-/
namespace MPICredalAudit
open MPIRobustness

def total (r w : List Int) : Int := (List.zipWith (· * ·) r w).sum

/-- The reference mass has already been multiplied into the two
cost rows. A target fraction p/q becomes a signed gap per panel. -/
def gap (p q : Int) (a b : List Int) :=
  List.zipWith (fun x y => q*y - p*x) a b

private theorem gap_total (p q : Int) (a b w : List Int) (len : a.length = b.length) :
    total (gap p q a b) w = q * total b w - p * total a w := by
  induction a generalizing b w with
  | nil => cases b <;> simp_all [gap,total]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      cases w with
      | nil => simp [gap,total]
      | cons u us =>
        have tail := ih ys us (by simpa using len)
        unfold total gap at *
        simp only [List.zipWith_cons_cons,List.sum_cons,tail,Int.sub_mul,
          Int.mul_add,Int.mul_assoc]
        omega

private theorem reach_iff (lo hi : Int) (xs : List Int) (z : Int) :
    Reach lo hi xs z ↔ ∃ w : List Int, w.length = xs.length ∧
      (∀ u ∈ w, lo ≤ u ∧ u ≤ hi) ∧ total xs w = z := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],rfl,by simp,rfl⟩
    | @cons x u z xs hl hh _ ih =>
      obtain ⟨w,hw,b,eq⟩ := ih
      exact ⟨u::w, by simp [hw], by simp [hl,hh]; exact b,
        by unfold total at *; simp [eq,Int.mul_comm x u]⟩
  · rintro ⟨w,len,b,rfl⟩
    induction xs generalizing w with
    | nil => cases w with
      | nil => exact .nil
      | cons => simp at len
    | cons x xs ih =>
      cases w with
      | nil => simp at len
      | cons u us =>
        have head := b u (by simp)
        have tail := ih us (by simpa using len) (fun t ht => b t (by simp [ht]))
        have step := Reach.cons (x := x) head.1 head.2 tail
        simpa [total,Int.mul_comm x u] using step

/-- Exact score test for a fixed rival on integer data. With integral
endpoints and a positive denominator, this also decides all rational
intermediate weights by rescaling or by the endpoint argument. -/
theorem score_test (a b : List Int) (len : a.length = b.length)
    (p q lo hi : Int) (lh : lo ≤ hi) :
    (∀ w : List Int, w.length = a.length → (∀ u ∈ w, lo ≤ u ∧ u ≤ hi) →
      p * total a w ≤ q * total b w) ↔ 0 ≤ worst lo hi (gap p q a b) := by
  have gl : (gap p q a b).length = a.length := by simp [gap,len]
  rw [← box_exact lo hi lh]
  constructor
  · intro h z hz
    obtain ⟨w,hw,bw,rfl⟩ := (reach_iff _ _ _ _).mp hz
    rw [gap_total p q a b w len]
    exact Int.sub_nonneg_of_le (h w (hw.trans gl) bw)
  · intro h w hw bw
    have r := (reach_iff lo hi (gap p q a b) _).mpr
      ⟨w, hw.trans gl.symm,bw,rfl⟩
    have g := h _ r
    rw [gap_total p q a b w len] at g
    omega

/-- Positive price rescaling at a single panel preserves all threshold
tests there. Apply at each panel to obtain unrestricted invariance. -/
theorem column_scale (x y p q s : Int) (pos : 0 < s) :
    p*(s*x) ≤ q*(s*y) ↔ p*x ≤ q*y := by
  rw [Int.mul_left_comm p s x,Int.mul_left_comm q s y]
  exact ⟨fun h => Int.le_of_mul_le_mul_left h pos,
    fun h => Int.mul_le_mul_of_nonneg_left h (by omega)⟩

/-- Splitting a column of mass u + v into two copies leaves the
minimum signed gap unchanged. Here d is the unweighted signed gap of
that column, and both masses are positive. Iterate for more copies. -/
theorem split_panel (lo hi d u v : Int) (hu : 0 < u) (hv : 0 < v)
    (before after : List Int) :
    worst lo hi (before ++ ((u+v)*d :: after)) =
    worst lo hi (before ++ (u*d :: v*d :: after)) := by
  induction before with
  | cons a xs ih =>
    simp only [List.cons_append, worst, ih]
  | nil =>
    simp only [List.nil_append, worst]
    by_cases neg : d < 0
    · have a := Int.mul_neg_of_pos_of_neg hu neg
      have b := Int.mul_neg_of_pos_of_neg hv neg
      have c := Int.mul_neg_of_pos_of_neg (Int.add_pos hu hv) neg
      simp only [if_pos a, if_pos b, if_pos c]
      rw [Int.add_mul,Int.mul_add,Int.add_assoc]
    · have a := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ d by omega)
      have b := Int.mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ d by omega)
      have c := Int.mul_nonneg (show 0 ≤ u+v by omega) (show 0 ≤ d by omega)
      simp only [if_neg (show ¬u*d < 0 by omega), if_neg (show ¬v*d < 0 by omega),
        if_neg (show ¬(u+v)*d < 0 by omega)]
      rw [Int.add_mul,Int.mul_add,Int.add_assoc]

#print axioms split_panel
#print axioms score_test
#print axioms column_scale

/-- At equal weights every other policy pays at least 7709. -/
theorem leave_out_floor : ∀ r ∈ costs, r ≠ integrated → 7709 ≤ r.sum := by
  simp only [costs, List.forall_mem_cons]
  decide +kernel

/-- The uniform law is admissible. The best *other* uniform score is
strictly below even the unrestricted floor for 111. -/
theorem strict_separation :
    175 * integrated.sum + (139 : Int) = 171 * 7709 ∧
    (∀ r ∈ costs, r ≠ integrated → 175 * integrated.sum < 171 * r.sum) := by
  have h : 175 * integrated.sum + (139 : Int) = 171 * 7709 := by decide +kernel
  refine ⟨h, ?_⟩
  intro r hr ne
  have := leave_out_floor r hr ne
  omega

/-- No cap on the weight ratio is needed for this lower bound. -/
theorem reweight {a b w : List Int}
    (len : a.length = b.length) (nonneg : ∀ t ∈ w, 0 ≤ t)
    (pt : ∀ v ∈ List.zip a b, 171*v.1 ≤ 175*v.2) :
    171*total a w ≤ 175*total b w := by
  induction a generalizing b w with
  | nil =>
    cases b <;> simp_all [total]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      cases w with
      | nil => simp [total]
      | cons u us =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        have head := pt (x,y) (by simp)
        have tail := ih (b:=ys) (w:=us) len (fun t ht => nonneg t (by simp [ht]))
          (fun v hv => pt v (by simp [hv]))
        have h := Int.mul_le_mul_of_nonneg_right head (nonneg u (by simp))
        change (171*x)*u ≤ (175*y)*u at h
        rw [Int.mul_assoc, Int.mul_assoc] at h
        unfold total at *
        simp only [List.zipWith_cons_cons, List.sum_cons, Int.mul_add]
        exact Int.add_le_add h tail

/-- The first line certifies the lower bound for 111 against all rivals
and all admissible weights. The second line exhibits one witness against
each rival. Denominators are positive on nonzero weights on these panels. -/
theorem uniform_maximin (W : List Int → Prop)
    (one : W [1,1,1,1,1]) (nonneg : ∀ w, W w → ∀ t ∈ w, 0 ≤ t) :
    (∀ w, W w → ∀ r ∈ costs, 171*total integrated w ≤ 175*total r w) ∧
    (∀ r ∈ costs, r ≠ integrated →
      ∃ w, W w ∧ 175*total integrated w < 171*total r w) := by
  constructor
  · intro w hw r hr
    apply reweight (widths.1.trans (widths.2 r hr).symm) (nonneg w hw)
    exact (panel_floor 171 175 (by decide)).mpr (by decide) r hr
  · intro r hr ne
    refine ⟨[1,1,1,1,1], one, ?_⟩
    have eq : ∀ v ∈ costs, total v [1,1,1,1,1] = v.sum := by
      simp only [costs, List.forall_mem_cons]
      decide +kernel
    rw [eq r hr, eq integrated (by simp [costs])]
    exact strict_separation.2 r hr ne

def effects (v : List Int) : List Int :=
  match v with
  | [e,l,r,rl,k,kl,kr,f] =>
    [f-rl, f-kl, f-kr, kr-k-r+e, kl-k-l+e, rl-r-l+e, f-kr-kl-rl+k+r+l-e]
  | _ => []

theorem signed_contrasts :
    effects gains = [177,1012,1952,-488,-1977,-686,434] ∧
    (5424 - (177+1012+1952) : Int) = 488+1977+686-2*434 := by decide +kernel

/-- m draws with uniform marginals. Each value is 90 times the expected
cost. Program order is 000, 001, ..., 111. Only one private setup is paid. -/
def grid (m : Nat) : List Nat :=
  [4140*m, 540+2934*m, 90+2025*m, 630+1863*m, 360+3258*m,
   810+2916*m, 450+1917*m, 900+1899*m]

theorem peano_crossing (m : Nat) (pos : 0 < m) :
    let best := if m ≤ 3 then 90+2025*m else 630+1863*m
    best ∈ grid m ∧ (∀ c ∈ grid m, best ≤ c) ∧
    (90+2025*m < 630+1863*m ↔ m ≤ 3) ∧
    (630+1863*m < 90+2025*m ↔ 4 ≤ m) := by
  simp [grid]
  split <;> omega

#print axioms uniform_maximin
#print axioms signed_contrasts
#print axioms peano_crossing
end MPICredalAudit
