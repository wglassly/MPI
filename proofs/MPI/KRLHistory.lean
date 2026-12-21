import MPI.KRLCompleteness

/-! Observable behavior without a prescribed internal state.
Histories are newest first. A residual specifies the next answer after
every possible continuation, including the empty one. -/
set_option autoImplicit false
namespace MPI.KRLCompiler.History

abbrev Future := List Bank → Bank → Bool
abbrev Policy := Bank → Future

def residual (F : Policy) (p : Bank) (h : List Bank) : Future :=
  fun more x => F p (more ++ h) x

def FiniteFutures (F : Policy) : Prop :=
  ∃ rs : List Future, ∀ p h, residual F p h ∈ rs

/-- A uniform bound on which input coordinates can make a difference,
now or at any future request. No persistence or machine model is specified. -/
def Observes (F : Policy) (js : List Nat) : Prop :=
  (∀ p q, Agree js p q → residual F p [] = residual F q []) ∧
  ∀ p h x y, Agree js x y →
    F p h x = F p h y ∧ residual F p (x::h) = residual F p (y::h)

def after (step : Bank → Bank → Result) (s : Bank) : List Bank → Bank
  | [] => s
  | x::h => (step x (after step s h)).state

def state (q : Controller Net) (p : Bank) :=
  after (realize q.serve) (realize q.prep p zero).state

def answers (q : Controller Net) : Policy :=
  fun p h x => (realize q.serve x (state q p h)).answer

def continuation (q : Net) (s : Bank) : Future :=
  fun more x => (realize q x (after (realize q) s more)).answer

theorem residual_eq (q : Controller Net) (p : Bank) (h : List Bank) :
    residual (answers q) p h = continuation q.serve (state q p h) := by
  have eq (more : List Bank) :
      state q p (more ++ h) = after (realize q.serve) (state q p h) more := by
    induction more with
    | nil => rfl
    | cons x xs ih =>
      change (realize q.serve x (state q p (xs ++ h))).state = _
      rw [ih]; rfl
  funext more x
  simp only [residual,answers,eq,continuation]

theorem same (q : Net) (js : List Nat) (hj : footprint q ⊆ js)
    (s t : Bank) (hs : Agree js s t) : continuation q s = continuation q t := by
  have law := (locality q js hj 1 zero).2
  funext more x
  have ha : Agree js (after (realize q) s more) (after (realize q) t more) := by
    induction more with
    | nil => exact hs
    | cons a _ ih => exact (law a _ a _ (fun _ _ => rfl) ih).2
  exact (law x _ x _ (fun _ _ => rfl) ha).1

def masks : List Nat → List Bank
  | [] => [zero]
  | i::js => (masks js).map (fun s => put s i true) ++ (masks js).map (fun s => put s i false)

theorem masks_mem (js : List Nat) (s : Bank) : mask js s ∈ masks js := by
  induction js with
  | nil =>
    have e : mask [] s = zero := by funext i; simp [mask,zero]
    simp [masks,e]
  | cons i js ih =>
    rw [mask_cons,masks,List.mem_append]
    cases s i
    · exact Or.inr (List.mem_map_of_mem ih)
    · exact Or.inl (List.mem_map_of_mem ih)

theorem masks_length (js : List Nat) : (masks js).length = 2 ^ js.length := by
  induction js with
  | nil => rfl
  | cons i js ih => simp [masks,ih,Nat.pow_succ,Nat.mul_two]

theorem capacity (q : Controller Net) :
    ∃ rs : List Future, rs.length = 2 ^ (footprint q.serve).length ∧
      ∀ p h, residual (answers q) p h ∈ rs := by
  let js := footprint q.serve
  refine ⟨(masks js).map (continuation q.serve),by rw [List.length_map,masks_length],?_⟩
  intro p h
  rw [residual_eq]
  apply List.mem_map.mpr
  refine ⟨_,masks_mem js (state q p h),same _ js (fun _ m => m) _ _ ?_⟩
  intro i hi; simp [mask,hi]

theorem observation (q : Controller Net) : ∃ js, Observes (answers q) js := by
  let js := footprint q.prep ++ footprint q.serve
  have hp : footprint q.prep ⊆ js := List.subset_append_left _ _
  have hs : footprint q.serve ⊆ js := List.subset_append_right _ _
  refine ⟨js,?_,?_⟩
  · intro p t h
    rw [residual_eq,residual_eq]
    exact same _ js hs _ _ ((locality _ _ hp 1 zero).2 p zero t zero h (fun _ _ => rfl)).2
  · intro p h x y hi
    have law := (locality _ _ hs 1 zero).2 x (state q p h) y (state q p h) hi (fun _ _ => rfl)
    rw [residual_eq,residual_eq]
    exact ⟨law.1,same _ js hs _ _ law.2⟩

/- One bit for each entry of a finite list of possible futures.
Equality tests here are used in an existence proof at synthesis time. -/
open Classical in
noncomputable def encode (rs : List Future) (r : Future) : Bank :=
  fun i => decide (rs[i]? = some r)

open Classical in
noncomputable def decodeState (rs : List Future) (s : Bank) : Future :=
  if h : ∃ r, Agree (List.range rs.length) s (encode rs r) then
    h.choose
  else fun _ _ => false

theorem decode_encode (rs : List Future) (r : Future) (hr : r ∈ rs)
    (s : Bank) (hs : Agree (List.range rs.length) s (encode rs r)) :
    decodeState rs s = r := by
  have h : ∃ v, Agree (List.range rs.length) s (encode rs v) := ⟨r,hs⟩
  rw [decodeState,dif_pos h]
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hr
  have e := (h.choose_spec i (List.mem_range.mpr hi)).symm.trans (hs i (List.mem_range.mpr hi))
  simp [encode,List.getElem?_eq_getElem hi,he] at e
  exact e.symm

theorem masked (js : List Nat) (s : Bank) : Agree js (mask js s) s := by
  intro i hi; simp [mask,hi]

/-- Tabulation implements the desired transition on masked observations,
with no constraint on its specification outside the active coordinates. -/
theorem synth (js : List Nat) (f : Transition) :
    ∃ q, ∀ x s, (realize q x s).answer = (f (mask js x) (mask js s)).1 ∧
      Agree js (realize q x s).state (f (mask js x) (mask js s)).2 := by
  let g : Transition := fun x s =>
    let z := f (mask js x) (mask js s)
    (z.1,fun i => if i ∈ js then z.2 i else s i)
  have eq {a b} (h : Agree js a b) : mask js a = mask js b := by
    funext i
    by_cases hi : i ∈ js
    · simp [mask,hi,h i hi]
    · simp [mask,hi]
  have hl : LocalOn js g := by
    constructor
    · intro x s i hi; simp [g,hi]
    · intro x s y t hx hs
      constructor
      · simp [g,eq hx,eq hs]
      · intro i hi; simp [g,eq hx,eq hs,hi]
  obtain ⟨q,hq⟩ := (finite_support_iff g).mp ⟨js,hl⟩
  refine ⟨q,fun x s => ?_⟩
  have e := congrFun (congrFun hq x) s
  refine ⟨congrArg Prod.fst e,fun i hi => ?_⟩
  have ee := congrArg (fun a => a.2 i) e
  simpa only [effect,g,if_pos hi] using ee

def advance (r : Future) (x : Bank) : Future := fun more y => r (more ++ [x]) y

theorem next_residual (F : Policy) (p : Bank) (h : List Bank) (x : Bank) :
    advance (residual F p h) x = residual F p (x::h) := by
  funext more y
  simp [advance,residual,List.append_assoc]

theorem construct (F : Policy) (finite : FiniteFutures F) (obs : ∃ js, Observes F js) :
    ∃ q, answers q = F := by
  obtain ⟨rs,hr⟩ := finite
  obtain ⟨is,ho⟩ := obs
  let js := is ++ List.range rs.length
  have hi (x : Bank) : Agree is (mask js x) x :=
    fun i m => masked js x i (List.mem_append_left _ m)
  obtain ⟨prep,hp⟩ := synth js (fun x _ => (false,encode rs (residual F x [])))
  obtain ⟨serve,hs⟩ := synth js (fun x s =>
    let r := decodeState rs s
    (r [] x,encode rs (advance r x)))
  let q : Controller Net := ⟨prep,serve⟩
  have dec (p : Bank) (h : List Bank) (s : Bank)
      (ha : Agree js s (encode rs (residual F p h))) :
      decodeState rs (mask js s) = residual F p h := by
    apply decode_encode rs _ (hr p h)
    intro i m
    have hm : i ∈ js := List.mem_append_right _ m
    exact (masked js s i hm).trans (ha i hm)
  have inv (p : Bank) (h : List Bank) :
      decodeState rs (mask js (state q p h)) = residual F p h := by
    induction h with
    | nil =>
      apply dec
      have he : Agree js (realize prep p zero).state
          (encode rs (residual F (mask js p) [])) := (hp p zero).2
      rw [ho.1 _ _ (hi p)] at he
      exact he
    | cons x h ih =>
      apply dec
      have he : Agree js (realize serve x (state q p h)).state
          (encode rs (advance (decodeState rs (mask js (state q p h))) (mask js x))) :=
        (hs x (state q p h)).2
      rw [ih,next_residual,(ho.2 p h _ _ (hi x)).2] at he
      exact he
  refine ⟨q,?_⟩
  funext p h x
  have he : (realize serve x (state q p h)).answer =
      decodeState rs (mask js (state q p h)) [] (mask js x) := (hs x (state q p h)).1
  rw [inv] at he
  exact he.trans (ho.2 p h _ _ (hi x)).1

/-- A criterion using only the external input/output function on histories.
The same controller must realize every history of every finite length. -/
theorem history_iff (F : Policy) :
    (∃ q, answers q = F) ↔ FiniteFutures F ∧ ∃ js, Observes F js := by
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨rs,_,h⟩ := capacity q
    exact ⟨⟨rs,h⟩,observation q⟩
  · exact fun h => construct F h.1 h.2


/-- The external policy alone determines deliveries even when the next
observation is chosen in response to earlier deliveries. -/
def interact (F : Policy) (p : Bank) (env : List Bool → Bank) :
    Nat → List Bank → List Bool → List Bool
  | 0, _, _ => []
  | n+1, h, past =>
    let x := env past
    let b := F p h x
    b :: interact F p env n (x::h) (b::past)

theorem rounds_eq (q : Controller Net) (p : Bank) (env : List Bool → Bank)
    (n : Nat) (h : List Bank) (past : List Bool) :
    (rounds (realize q.serve) env n past (state q p h)).map Result.answer =
      interact (answers q) p env n h past := by
  induction n generalizing h past with
  | zero => rfl
  | succ n ih =>
    rw [rounds,interact,List.map_cons]
    exact congrArg (List.cons (answers q p h (env past)))
      (ih (env past::h) (answers q p h (env past)::past))

theorem adaptive (F : Policy) (finite : FiniteFutures F) (obs : ∃ js, Observes F js) :
    ∃ q, ∀ e : Scenario, (target q e).tail.map Result.answer =
      interact F e.pilot e.feedback e.horizon [] [] := by
  obtain ⟨q,rfl⟩ := construct F finite obs
  exact ⟨q,fun e => rounds_eq q e.pilot e.feedback e.horizon [] []⟩

end MPI.KRLCompiler.History
