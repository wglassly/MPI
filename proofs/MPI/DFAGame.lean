import MPI.DFADecoder
import MPI.FinitePrice

/-! Finite interaction trees for a fixed stream. A learner may even know
the entire request list in advance. Only responses depend on the target.
One tape of learner randomness fixes one tree. -/
set_option autoImplicit false
namespace MPI.DFA
open MPI.Finite Decoder
variable {d k : Nat} {ws : List (Word d)}

inductive Play (d : Nat) : List (Word d) → Type where
  | done : Play d []
  | buy {ws} (q : Word d) (next : Bool → Play d ws) : Play d ws
  | predict {w ws} (b : Bool) (next : Bool → Play d ws) : Play d (w::ws)

/-- The mandatory verification cost is separate. All pre-stream and
off-stream probes cost P. Failures cost F. -/
def cost (P F : Nat) (f : Rule d) : {ws : List (Word d)} → Play d ws → Nat
  | _, .done => 0
  | _, .buy q more => P + cost P F f (more (f q))
  | w::_, .predict b more => F * loss b (f w) + cost P F f (more (f w))

namespace Decoder

def flip (z : Nat) (t : Tape) : Tape := fun i => if i = z then !t i else t i

theorem commute (z i : Nat) (t : Tape) : flip i (flip z t) = flip z (flip i t) := by
  funext y; unfold flip
  by_cases e : i = z
  · subst i; rfl
  · split <;> split <;> first | rfl | omega

def point (k z : Nat) (w : Word d) (n : Nat) :=
  if probe k w = some z then n else 0

/-- Charge each event only to its routed address. -/
def share (k z P F : Nat) (t : Tape) : {ws : List (Word d)} → Play d ws → Nat
  | _, .done => 0
  | _, .buy q more =>
    point k z q P + share k z P F t (more (read t (probe k q)))
  | w::_, .predict b more =>
    let a := read t (probe k w)
    point k z w (F * loss b a) + share k z P F t (more a)

def seen (k z : Nat) (ws : List (Word d)) :=
  ∃ w ∈ ws, probe k w = some z

theorem outside (t : Tape) {z : Nat} {a : Option Nat} (h : a ≠ some z) :
    read (flip z t) a = read t a := by
  cases a with
  | none => rfl
  | some i => simp [read,flip,show i ≠ z from fun e => h (congrArg some e)]

theorem pair (k z P F : Nat) (t : Tape) (p : Play d ws) (h : seen k z ws) :
    min (2*P) F ≤ share k z P F t p + share k z P F (flip z t) p := by
  induction p with
  | done => simp [seen] at h
  | buy w next ih =>
    rw [share,share]
    by_cases e : probe k w = some z
    · simp only [point,if_pos e]; omega
    · rw [outside t e]
      have := ih (read t (probe k w)) h
      omega
  | @predict w ws b next ih =>
    rw [share,share]
    by_cases e : probe k w = some z
    · cases b <;> cases u : t z <;> simp [point,e,flip,read,u,loss] <;> omega
    · have tail : seen k z ws := by
        obtain ⟨x,hx,ex⟩ := h
        exact ⟨x,(List.mem_cons.mp hx).resolve_left (fun a => e (a ▸ ex)),ex⟩
      rw [outside t e]
      have := ih (read t (probe k w)) tail
      omega

theorem disjoint (k : Nat) (ids : List Nat) (h : ids.Nodup) (w : Word d) (n : Nat) :
    total ids (fun z => point k z w n) ≤ n := by
  cases e : probe k w with
  | none =>
    clear h
    induction ids <;> simp_all [point]
  | some i =>
    suffices total ids (fun z => point k z w n) = (if i ∈ ids then n else 0) by
      rw [this]; split <;> omega
    induction ids with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp h
      rw [cons,ih b]
      by_cases z : i = x
      · subst i; simp [point,e,a]
      · simp [point,e,z]

def target (d k : Nat) (t : Tape) := language (pos k) (machine d k t)

theorem ledger (k P F : Nat) (ids : List Nat) (h : ids.Nodup) (t : Tape)
    (p : Play d ws) :
    total ids (fun z => share k z P F t p) ≤ cost P F (target d k t) p := by
  have eval (w : Word d) : target d k t w = read t (probe k w) := one_bit t w
  induction p with
  | done =>
    clear h
    induction ids <;> simp_all [share,cost]
  | buy q more ih =>
    simp only [share,splitSum,cost,eval]
    exact Nat.add_le_add (disjoint k ids h q _) (ih _)
  | @predict w ws b more ih =>
    simp only [share,splitSum,cost,eval]
    exact Nat.add_le_add (disjoint k ids h w _) (ih _)

end Decoder
end MPI.DFA
