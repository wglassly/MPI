import MPI.KnowledgeSelection

/-! Two additive components suffice for the calibration theorem.
Only the algebra of an ordered field used below is specified. In particular,
there is no continuity, monotonicity of the score, or power-law assumption. -/

set_option autoImplicit false
namespace MPI.Calibration

class Prices (R : Type) [LE R] [LT R] [Add R] [Sub R] [Mul R] [OfNat R 0]
    [OfNat R 1] extends KnowledgeSelection.Scale R where
  unit (x : R) : x * 1 = x
  assocM (x y z : R) : x * y * z = x * (y*z)
  commM (x y : R) : x * y = y*x
  dist (x y z : R) : x * (y-z) = x*y - x*z
  cancelM {x y z : R} : x ≠ 0 → x*y = x*z → y = z
  posM {x y : R} : 0 < x → 0 < y → 0 < x*y
  monoM {x y z : R} : 0 < x → y ≤ z → x*y ≤ x*z
  posLE {x y : R} : 0 < x → x ≤ y → 0 < y

open KnowledgeSelection.Scale Prices
variable {R : Type} [LE R] [LT R] [Add R] [Sub R] [Mul R] [OfNat R 0]
  [OfNat R 1] [Prices R]

structure Rules (s : R → R → R) : Prop where
  full : ∀ x, 0 < x → s x x = 1
  scale : ∀ a x y, 0 < a → 0 < x → x ≤ y → s (a*x) (a*y) = s x y
  chain : ∀ x y z, 0 < x → x ≤ y → y ≤ z → s x z = s x y * s y z
  pool : ∀ x y u v, 0 < x → x ≤ y → 0 < u → u ≤ v →
    (y+v) * s (x+u) (y+v) = y * s x y + v * s u v

theorem calibrated {s : R → R → R} (h : Rules s)
    (nontrivial : ∃ a b, 0 < a ∧ a ≤ b ∧ s a b ≠ 1)
    {x y : R} (hx : 0 < x) (xy : x ≤ y) : y * s x y = x := by
  obtain ⟨a,b,ha,ab,diff⟩ := nontrivial
  have hax := posM ha hx
  have hb := posLE ha ab
  have hbx := posM hb hx
  have i : a*x ≤ b*x := by rw [commM a, commM b]; exact monoM hx ab
  have j := monoM hb xy
  have eq := (h.pool _ _ _ _ hax (trans i j) hbx (refl _)).symm
  rw [comm (b*y) (b*x), h.pool _ _ _ _ hax i hbx j, h.full _ hbx, unit,
    h.chain _ _ _ hax i j, h.scale _ _ _ hb hx xy] at eq
  have sc : s (a*x) (b*x) = s a b := by
    rw [commM a x,commM b x]; exact h.scale _ _ _ hx ha ab
  rw [sc,commM (s a b),← assocM] at eq
  have ne : s a b - 1 ≠ 0 := fun k => diff (subZero.mp k)
  have f : (s a b - 1) * (b*y*s x y) = (s a b - 1) * (b*x) := by
    rw [commM,commM _ (b*x),dist,dist,unit,unit]
    apply subEq.mpr
    apply anti
    · apply (shift _ _ (b*x)).mp
      rw [eq,assoc,comm (b*y*s x y),← assoc,cancel]
      exact refl _
    · apply (shift _ _ (b*x)).mp
      rw [eq,assoc,comm (b*y*s x y),← assoc,cancel]
      exact refl _
  have g := cancelM ne f
  rw [assocM] at g
  exact cancelM (fun e => (strict.mp hb) (by rw [e]; exact refl _)) g

end MPI.Calibration
