import MPI.KRLCompiler

/-!
A behavioral criterion independent of either programming language.
Only the returned bit and the state transition enter the criterion.
-/
set_option autoImplicit false
namespace MPI.KRLCompiler

abbrev Transition := Bank → Bank → Bool × Bank
def effect (f : Bank → Bank → Result) : Transition := fun x s =>
  ((f x s).answer, (f x s).state)

def Agree (js : List Nat) (x y : Bank) := ∀ i ∈ js, x i = y i
def LocalOn (js : List Nat) (F : Transition) : Prop :=
  (∀ x s i, i ∉ js → (F x s).2 i = s i) ∧
  ∀ x s y t, Agree js x y → Agree js s t →
    (F x s).1 = (F y t).1 ∧ Agree js (F x s).2 (F y t).2

def addr : Pin → List Nat
  | .tmp _ => []
  | .input i | .cell i => [i]

def footprint : Net → List Nat
  | .seal _ ws => ws.map Prod.fst
  | .gate a b q => addr a ++ (addr b ++ footprint q)
  | .fork a y n => addr a ++ (footprint y ++ footprint n)

theorem read_agree {js : List Nat} {x s y t : Bank} (r : Bank) (a : Pin)
    (ha : addr a ⊆ js) (hx : Agree js x y) (hs : Agree js s t) :
    read x s r a = read y t r a := by
  cases a with
  | tmp => rfl
  | input i => exact hx i (ha (by simp [addr]))
  | cell i => exact hs i (ha (by simp [addr]))

theorem flush_outside (s r : Bank) (ws : Writes) (i : Nat) (h : i ∉ ws.map Prod.fst) :
    flush s r ws i = s i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    rw [List.map_cons,List.mem_cons,not_or] at h
    simp only [flush,put,if_neg h.1,ih h.2]

theorem flush_agree (s t r : Bank) (ws : Writes) (i : Nat) (h : s i = t i) :
    flush s r ws i = flush t r ws i := by
  induction ws with
  | nil => exact h
  | cons w ws ih => cases w; simp only [flush,put,ih]

theorem locality (q : Net) (js : List Nat) (h : footprint q ⊆ js) (d : Nat) (r : Bank) :
    LocalOn js (effect (fun x s => eval x s q d r)) := by
  induction q generalizing d r with
  | «seal» k ws =>
    exact ⟨fun _ _ i hi => flush_outside _ _ ws i (fun m => hi (h m)),
      fun _ _ _ _ _ hs => ⟨rfl,fun i hi => flush_agree _ _ r ws i (hs i hi)⟩⟩
  | gate a b q ih =>
    simp only [footprint,List.append_subset] at h
    constructor
    · intro x s i hi
      exact (ih h.2.2 (d+1) (put r d (!(read x s r a && read x s r b)))).1 x s i hi
    · intro x s y t hx hs
      simp only [effect,eval,record,read_agree r a h.1 hx hs,read_agree r b h.2.1 hx hs]
      exact (ih h.2.2 (d+1) (put r d (!(read y t r a && read y t r b)))).2 x s y t hx hs
  | fork a yes no iy ino =>
    simp only [footprint,List.append_subset] at h
    constructor
    · intro x s i hi
      simp only [effect,eval,record]
      split
      · exact (iy h.2.1 d r).1 x s i hi
      · exact (ino h.2.2 d r).1 x s i hi
    · intro x s y t hx hs
      simp only [effect,eval,record,read_agree r a h.1 hx hs]
      split
      · exact (iy h.2.1 d r).2 x s y t hx hs
      · exact (ino h.2.2 d r).2 x s y t hx hs

def mask (js : List Nat) (x : Bank) : Bank := fun i => if i ∈ js then x i else false

theorem mask_cons (i : Nat) (js : List Nat) (x : Bank) :
    mask (i::js) x = put (mask js x) i (x i) := by
  funext j
  by_cases e : j = i <;> simp [mask,put,e]

/-- Build all four continuations at each index, before any observation. -/
def scan : List Nat → (Bank → Bank → Net) → Net
  | [], k => k zero zero
  | i::js, k =>
    let next := fun u v => scan js (fun x s => k (put x i u) (put s i v))
    .fork (.input i) (.fork (.cell i) (next true true) (next true false))
      (.fork (.cell i) (next false true) (next false false))

def measures (r : Result) := (r.answer,r.state,r.writes.length,r.work.length)

theorem scan_correct (js : List Nat) (k : Bank → Bank → Net) (x s : Bank) :
    let r := realize (k (mask js x) (mask js s)) x s
    measures (realize (scan js k) x s) =
      (r.answer,r.state,r.writes.length,r.work.length + 2 * js.length) := by
  induction js generalizing k with
  | nil =>
    have he : ∀ t, mask [] t = zero := by intro t; funext i; simp [mask,zero]
    simp [he,scan,measures]
  | cons i js ih =>
    have hi := ih (fun a b => k (put a i (x i)) (put b i (s i)))
    cases e : x i <;> cases f : s i <;>
      simp [measures,realize,scan,eval,read,record,mask_cons,e,f,Nat.mul_add,
        ← Nat.add_assoc] at hi ⊢ <;> exact hi

def wire (b : Bool) : Nat := if b then 1 else 0
def routes (js : List Nat) (v : Bank) : Writes := js.map fun i => (i,wire (v i))
def leaf (js : List Nat) (v : Bool × Bank) : Net :=
  .gate (.tmp 0) (.tmp 0) (.seal (wire v.1) (routes js v.2))

def table (js : List Nat) (F : Transition) := scan js (fun x s => leaf js (F x s))

theorem decode (v : Bool) : put zero 1 true (wire v) = v := by cases v <;> rfl

theorem route_correct (js : List Nat) (v s : Bank) (i : Nat) :
    flush s (put zero 1 true) (routes js v) i = if i ∈ js then v i else s i := by
  induction js with
  | nil => simp [routes,flush]
  | cons j js ih =>
    change put (flush s (put zero 1 true) (routes js v)) j
      (put zero 1 true (wire (v j))) i = _
    rw [decode]
    by_cases h : i = j <;> simp [put,h] at ih ⊢ <;> exact ih

def leaves : Net → Nat
  | .seal _ _ => 1
  | .gate _ _ q => leaves q
  | .fork _ y n => leaves y + leaves n

theorem scan_size (js : List Nat) (k : Bank → Bank → Net)
    (h : ∀ x s, leaves (k x s) = 1) : leaves (scan js k) = 4 ^ js.length := by
  induction js generalizing k with
  | nil => simp [scan,h]
  | cons i js ih =>
    have aux (u v : Bool) := ih (fun x s => k (put x i u) (put s i v))
      (fun _ _ => h _ _)
    simp only [scan,leaves,aux,List.length_cons,Nat.pow_succ]
    omega

theorem table_size (js : List Nat) (F : Transition) :
    leaves (table js F) = 4 ^ js.length := scan_size js _ (fun _ _ => rfl)

theorem table_correct (js : List Nat) (F : Transition) (h : LocalOn js F) (x s : Bank) :
    measures (realize (table js F) x s) =
      ((F x s).1, (F x s).2, js.length, 1 + 2 * js.length) := by
  have agree (b : Bank) : Agree js (mask js b) b := by intro i hi; simp [mask,hi]
  obtain ⟨ha,hs⟩ := h.2 _ _ _ _ (agree x) (agree s)
  unfold table
  rw [scan_correct]
  let v := F (mask js x) (mask js s)
  have eq : flush s (put zero 1 true) (routes js v.2) = (F x s).2 := by
    funext i
    rw [route_correct]
    split
    · exact hs i (by assumption)
    · exact (h.1 x s i (by assumption)).symm
  change (put zero 1 true (wire v.1), flush s (put zero 1 true) (routes js v.2),
    (values (put zero 1 true) (routes js v.2)).length, 1 + 2 * js.length) = _
  rw [decode,eq]
  simp only [values,routes,List.length_map,Prod.mk.injEq,true_and,and_true]
  exact ha

/-- No program, prices or commitment operators occur in LocalOn. -/
theorem finite_support_iff (F : Transition) :
    (∃ js, LocalOn js F) ↔ ∃ q, effect (realize q) = F := by
  constructor
  · rintro ⟨js,h⟩
    refine ⟨table js F, ?_⟩
    funext x s
    have he := table_correct js F h x s
    have e := congrArg (fun v => (v.1,v.2.1)) he
    exact e
  · rintro ⟨q,rfl⟩
    exact ⟨footprint q,locality q _ (fun _ h => h) 1 zero⟩

theorem mutable_iff (F : Transition) :
    (∃ js, LocalOn js F) ↔ ∃ c, effect (execute c) = F := by
  rw [finite_support_iff]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨lower q 1,congrArg effect (funext fun x => funext (reverse_correct q x))⟩
  · rintro ⟨c,rfl⟩
    exact ⟨compile c,congrArg effect (funext fun x => funext (compile_correct c x))⟩

end MPI.KRLCompiler
