import MPI.MPIFullCost

/-!
# Identifying a bill from a restricted menu

Natural costs. A source has a known build cost B. Only the directed public
conversion table is fixed. No closure under taking copies is assumed.
The extension below is a certificate at the level of cost profiles.
-/
set_option autoImplicit false
namespace TestMenu
open MPIFullCost
variable {X : Type} (M : Model X) (B : Nat) (f : X → Nat)

/-- Discarding, building from scratch and continuing through a public output. -/
structure Profile : Prop where
  ignore (T : X) : f T ≤ M.B T
  cold (T : X) : M.B T ≤ B + f T
  paste (T Q : X) : f T ≤ f Q + M.h T Q

theorem actual (K : X) : Profile M (M.B K) (fun T => M.h T K) :=
  ⟨fun T => M.ignore T K, fun T => M.cold T K, fun T Q => M.paste T Q K⟩

variable (seen : X → Prop) (T : X) (z : Nat)

/-- Each public observation supplies one upper and one lower restriction.
The direction of h matters even when the two setup bills agree. -/
def Fits : Prop :=
  z ≤ M.B T ∧ M.B T ≤ B + z ∧
  ∀ Q, seen Q → f Q ≤ z + M.h Q T ∧ z ≤ f Q + M.h T Q

def clamp (Y : X) : Nat :=
  max (z - M.h T Y) (min (f Y) (z + M.h Y T))

theorem clamp_profile (hf : Profile M B f) (top : z ≤ M.B T)
    (bot : M.B T ≤ B + z) : Profile M B (clamp M f T z) := by
  constructor
  · intro Y
    have := hf.ignore Y
    have := M.cold T Y
    unfold clamp
    omega
  · intro Y
    have := hf.cold Y
    have := M.cold Y T
    unfold clamp
    omega
  · intro Y Q
    have := hf.paste Y Q
    have := M.paste T Y Q
    have := M.paste Y Q T
    unfold clamp
    omega

/-- Starting with any compatible completion, insert the proposed bill.
This works for an infinite menu and includes either endpoint. -/
theorem identified_iff (hf : Profile M B f) :
    (∃ g, Profile M B g ∧ (∀ Q, seen Q → g Q = f Q) ∧ g T = z) ↔
      Fits M B f seen T z := by
  constructor
  · rintro ⟨g,hg,eq,rfl⟩
    refine ⟨hg.ignore T,hg.cold T,?_⟩
    intro Q hq
    rw [← eq Q hq]
    exact ⟨hg.paste Q T,hg.paste T Q⟩
  · rintro ⟨top,bot,h⟩
    refine ⟨clamp M f T z,clamp_profile M B f T z hf top bot,?_,?_⟩
    · intro Q hq
      have := h Q hq
      unfold clamp
      omega
    · unfold clamp
      rw [M.self]
      omega

/-- A test recovered from the target for free gives a common floor.
A return path of length u caps the extra bill. -/
theorem witness {g : X → Nat} (hf : Profile M B f) (hg : Profile M B g)
    (Q : X) (tie : f Q = g Q) (back : M.h Q T = 0) :
    f Q ≤ f T ∧ f Q ≤ g T ∧
    max (f T) (g T) ≤ min (f T) (g T) + M.h T Q := by
  have := hf.paste Q T
  have := hg.paste Q T
  have := hf.paste T Q
  have := hg.paste T Q
  omega

end TestMenu
