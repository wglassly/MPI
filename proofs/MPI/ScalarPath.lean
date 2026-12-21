import MPI.GateCut

/-! Symbolic execution on a common domain of assignments. The operation
at each scalar gate is arbitrary but fixed on the path. Branch tests have
already been resolved when choosing the path. -/
set_option autoImplicit false
namespace MPI.Cut
open MPI.Finite

variable {Ω R : Type}
abbrev Cell (Ω R : Type) := Ω → R
abbrev Store (Ω R : Type) := Cell Ω R → Prop

/-- A coordinate variation changes no other cell. Only its action on the
input wires and the required outputs matters to this reduction. -/
def dep (vary : Nat → Ω → Ω → Prop) (f : Cell Ω R) (i : Nat) :=
  ∃ x y, vary i x y ∧ f x ≠ f y

structure Problem (L : Layout) (Ω R : Type) where
  vary : Nat → Ω → Ω → Prop
  target : Nat → Cell Ω R
  different : ∀ i j, target i = target j → i = j
  exposed : ∀ e, dep vary (target e) = support L e
  raw : Store Ω R
  localInput : ∀ f, raw f → start (dep vary f)
  fresh : ∀ e, ¬raw (target e)

def combine (op : R → R → R) (f g : Cell Ω R) : Cell Ω R :=
  fun x => op (f x) (g x)

theorem binary (vary : Nat → Ω → Ω → Prop) (op : R → R → R) (f g : Cell Ω R) :
    ∀ i, dep vary (combine op f g) i → dep vary f i ∨ dep vary g i := by
  rintro i ⟨x,y,h,ne⟩
  by_cases a : f x = f y
  · right
    refine ⟨x,y,h,?_⟩
    intro b
    exact ne (by simp [combine,a,b])
  · exact .inl ⟨x,y,h,a⟩

/-- Unbounded memory, with reuse of every previously computed value. -/
inductive Path : Store Ω R → Store Ω R → Nat → Prop where
  | done (S : Store Ω R) : Path S S 0
  | gate {S T : Store Ω R} {f g : Cell Ω R} {n : Nat}
      (op : R → R → R) (left : S f) (right : S g)
      (rest : Path (fun v => S v ∨ v = combine op f g) T n) : Path S T (n+1)

variable {L : Layout} (P : Problem L Ω R)

def tracks (S : Store Ω R) (W : Pool) (o : List Nat) :=
  (∀ f, S f → W (dep P.vary f)) ∧ (∀ i, S (P.target i) → i ∈ o)

/-- Mark every computed score including speculative outputs. -/
theorem trace {S T : Store Ω R} {n : Nat} {W : Pool} {o : List Nat}
    (t : Path S T n) (h : tracks P S W o) :
    ∃ V os, Run L W V os n ∧ tracks P T V (os++o) := by
  induction t generalizing W o with
  | done => exact ⟨_,[],.done _,h⟩
  | @gate S T f g n op left right _ ih =>
    let w := combine op f g
    have choice : ∃ e : Option Nat, ∀ i, e = some i ↔ P.target i = w := by
      by_cases b : ∃ j, P.target j = w
      · obtain ⟨j,hj⟩ := b
        exact ⟨some j,fun i => ⟨fun a => by cases a; exact hj,
          fun hi => congrArg some (P.different j i (hj.trans hi.symm))⟩⟩
      · exact ⟨none,fun i => ⟨fun a => (by cases a),fun hi => (b ⟨i,hi⟩).elim⟩⟩
    obtain ⟨e,mark⟩ := choice
    have next : tracks P (fun v => S v ∨ v = w) (put W (dep P.vary w)) (o++e.toList) := by
      constructor
      · rintro v (hv|rfl)
        · exact .inl (h.1 v hv)
        · exact .inr rfl
      · rintro i (hi|hi)
        · exact List.mem_append.mpr (.inl (h.2 i hi))
        · exact List.mem_append.mpr (.inr (by simp [(mark i).mpr hi]))
    obtain ⟨V,os,r,k⟩ := ih next
    refine ⟨V,e.toList++os, .gate (h.1 _ left) (h.1 _ right) (binary _ op f g) ?_ r, k.1,?_⟩
    · intro j hj
      change dep P.vary w = _
      rw [← (mark j).mp hj,P.exposed]
    · intro j hj
      have u := k.2 j hj
      simp only [List.mem_append] at u ⊢
      rcases u with h'|h'|h'
      · exact .inl (.inr h')
      · exact .inr h'
      · exact .inl (.inl h')

/-- No gate tags or dependency sets are supplied by the competing path. -/
theorem scalar_regret {σ : Type} {S : Store Ω R} {B : Nat} (early : Path P.raw S B) :
    ∃ b : Key → Nat, ∀ (xs : List Key), xs.Nodup →
    ∀ (ss : List σ) (ds : σ → List Nat) (r : Nat) (Q : σ → Nat),
    (∀ s ∈ ss, ∃ T, Path S T (Q s) ∧ ∀ i ∈ ds s, T (P.target i)) →
    total xs (fun i => min r (hits ss (fun s => demanded L (ds s)) i) * price L i +
      penalty r (hits ss (fun s => demanded L (ds s)) i) (price L i) (b i))
      ≤ r * B + total ss Q := by
  have init : tracks P P.raw start [] :=
    ⟨P.localInput,fun i h => (P.fresh i h).elim⟩
  obtain ⟨W,o,t,h⟩ := trace P early init
  rw [List.append_nil] at h
  obtain ⟨b,z⟩ := finite_regret (σ:=σ) B t
  refine ⟨b,?_⟩
  intro xs hx ss ds r Q late
  apply z xs hx ss ds r Q
  intro s hs
  obtain ⟨T,path,out⟩ := late s hs
  obtain ⟨V,os,run,track⟩ := trace P path h
  exact ⟨V,os,run,fun {i} hi => track.2 i (out i hi)⟩

end MPI.Cut
