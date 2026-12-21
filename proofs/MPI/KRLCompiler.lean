import Std

/-!
A mutable Boolean register program and a single-assignment network with
boundary-only commits. A block is one preparation or one service round.
The two semantics are independent. The network never consults a mutable
library. The compiler implements read-after-write by changing wire names.
-/
set_option autoImplicit false
namespace MPI.KRLCompiler

abbrev Bank := Nat → Bool
def zero : Bank := fun _ => false
def put {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

inductive Pin where
  | input (i : Nat)
  | cell (i : Nat)
  | tmp (i : Nat)
  deriving DecidableEq, Repr

def read (x s t : Bank) : Pin → Bool
  | .input i => x i
  | .cell i => s i
  | .tmp i => t i

inductive Event where
  | nand (a b : Bool)
  | test (a : Bool)
  deriving DecidableEq, Repr

abbrev Log := List (Nat × Bool)
abbrev Writes := List (Nat × Nat)

/-- The meter retains both ordered projections. The write projection
is newest first. Neither projection is an input to later blocks. -/
structure Result where
  answer : Bool
  state : Bank
  work : List Event
  writes : Log

def record (e : Event) (r : Result) := {r with work := e :: r.work}
def logged (i : Nat) (v : Bool) (r : Result) := {r with writes := r.writes ++ [(i,v)]}

/-- Independent source syntax. A gate may overwrite either operand.
A store changes memory immediately, including for the very next test. -/
inductive Code where
  | out (k : Nat)
  | nand (dst : Nat) (a b : Pin) (next : Code)
  | test (p : Pin) (yes no : Code)
  | store (addr k : Nat) (next : Code)

def run (x : Bank) : Code → Bank → Bank → Result
  | .out k, s, t => ⟨t k, s, [], []⟩
  | .nand i a b q, s, t =>
    let u := read x s t a
    let v := read x s t b
    record (.nand u v) (run x q s (put t i (!(u && v))))
  | .test a y n, s, t =>
    let u := read x s t a
    record (.test u) (if u then run x y s t else run x n s t)
  | .store i k q, s, t => logged i (t k) (run x q (put s i (t k)) t)

/-- Target syntax. Gates produce consecutive fresh wires starting at one.
Wire zero and all not-yet-defined names have value false. A leaf only
routes earlier results to the output and the write ports. -/
inductive Net where
  | seal (wire : Nat) (writes : Writes)
  | gate (a b : Pin) (next : Net)
  | fork (p : Pin) (yes no : Net)

def flush (s t : Bank) : Writes → Bank
  | [] => s
  | (i,k)::ws => put (flush s t ws) i (t k)

def values (t : Bank) (ws : Writes) : Log := ws.map fun w => (w.1,t w.2)

def eval (x s : Bank) : Net → Nat → Bank → Result
  | .seal k ws, _, t => ⟨t k, flush s t ws, [], values t ws⟩
  | .gate a b q, d, t =>
    let u := read x s t a
    let v := read x s t b
    record (.nand u v) (eval x s q (d+1) (put t d (!(u && v))))
  | .fork a y n, d, t =>
    let u := read x s t a
    record (.test u) (if u then eval x s y d t else eval x s n d t)

/-- Symbolic environment only. No inputs, prices or world are available
to the compiler. An old cell is used exactly when no pending store hits. -/
def resolve (i : Nat) : Writes → Pin
  | [] => .cell i
  | (j,k)::ws => if i = j then .tmp k else resolve i ws

abbrev Names := Nat → Nat
def rename (ρ : Names) (ws : Writes) : Pin → Pin
  | .tmp k => .tmp (ρ k)
  | .cell i => resolve i ws
  | .input i => .input i

def emit : Code → Nat → Names → Writes → Net
  | .out k, _, ρ, ws => .seal (ρ k) ws
  | .store i k q, d, ρ, ws => emit q d ρ ((i,ρ k)::ws)
  | .nand i a b q, d, ρ, ws =>
    .gate (rename ρ ws a) (rename ρ ws b) (emit q (d+1) (put ρ i d) ws)
  | .test a y n, d, ρ, ws =>
    .fork (rename ρ ws a) (emit y d ρ ws) (emit n d ρ ws)

def compile (c : Code) := emit c 1 (fun _ => 0) []

theorem forwarding (x s t : Bank) (ws : Writes) (i : Nat) :
    read x s t (resolve i ws) = flush s t ws i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨j,k⟩
    by_cases e : i = j
    · simp [resolve,flush,put,e,read]
    · simpa only [resolve,flush,put,if_neg e] using ih

theorem renamed (x s t : Bank) (ρ : Names) (ws : Writes) (a : Pin) :
    read x s t (rename ρ ws a) = read x (flush s t ws) (t ∘ ρ) a := by
  cases a with
  | cell i => exact forwarding x s t ws i
  | _ => rfl

def bounded (ws : Writes) (d : Nat) := ∀ w ∈ ws, w.2 < d

theorem freeze (s t : Bank) (ws : Writes) (d : Nat) (v : Bool) (h : bounded ws d) :
    flush s (put t d v) ws = flush s t ws ∧ values (put t d v) ws = values t ws := by
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨i,k⟩ := w
    have lt : k < d := h (i,k) (by simp)
    have e : put t d v k = t k := if_neg (Nat.ne_of_lt lt)
    obtain ⟨a,b⟩ := ih fun w hw => h w (by simp [hw])
    simp only [flush,a,e,values,List.map_cons]
    unfold values at b
    rw [b]
    trivial

def prior (log : Log) (r : Result) := {r with writes := r.writes ++ log}

/-- One invariant simultaneously handles destructive scratch assignment,
mutable reads, the recorded order of duplicate writes and the final state. -/
theorem emit_correct (x s : Bank) (c : Code) (d : Nat) (ρ : Names)
    (ws : Writes) (t : Bank) (hρ : ∀ i, ρ i < d) (hw : bounded ws d) :
    eval x s (emit c d ρ ws) d t =
      prior (values t ws) (run x c (flush s t ws) (t ∘ ρ)) := by
  induction c generalizing d ρ ws t with
  | out k => rfl
  | store i k q ih =>
    have hp : bounded ((i,ρ k)::ws) d := by
      intro w hm
      rcases List.mem_cons.mp hm with e|e
      · subst w; exact hρ k
      · exact hw w e
    rw [emit,ih _ _ _ _ hρ hp]
    simp [run,flush,values,prior,logged,List.append_assoc]
  | test a y n iy ino =>
    simp only [emit,eval,renamed,run]
    split <;> first | rw [iy d ρ ws t hρ hw]; rfl | rw [ino d ρ ws t hρ hw]; rfl
  | nand i a b q ih =>
    let v := !((read x (flush s t ws) (t ∘ ρ) a) && (read x (flush s t ws) (t ∘ ρ) b))
    have hr : ∀ j, put ρ i d j < d+1 := by
      intro j; unfold put; split <;> first | omega | exact Nat.le.step (hρ _)
    have hp : bounded ws (d+1) := fun w hm => Nat.le.step (hw w hm)
    have update : put t d v ∘ put ρ i d = put (t ∘ ρ) i v := by
      funext j
      by_cases e : j = i <;> simp [put,e,Nat.ne_of_lt (hρ j)]
    obtain ⟨a1,a2⟩ := freeze s t ws d v hw
    simp only [emit,eval,renamed]
    rw [ih _ _ _ (put t d v) hr hp,update,a1,a2]
    rfl

def execute (c : Code) (x s : Bank) := run x c s zero
def realize (q : Net) (x s : Bank) := eval x s q 1 zero

theorem compile_correct (c : Code) (x s : Bank) :
    realize (compile c) x s = execute c x s := by
  unfold realize compile
  rw [emit_correct _ _ _ _ _ _ _ (fun _ => by decide) (by simp [bounded])]
  simp [prior,values,flush,execute,zero,Function.comp_def]
  rfl

/-- Execute the oldest write first. Intermediate writes stay private. -/
def stores (q : Code) : Writes → Code
  | [] => q
  | (i,k)::ws => stores (.store i k q) ws

theorem stores_correct (x s t : Bank) (q : Code) (ws : Writes) :
    run x (stores q ws) s t = prior (values t ws) (run x q (flush s t ws) t) := by
  induction ws generalizing q with
  | nil => simp [stores,prior,values,flush]
  | cons w ws ih =>
    obtain ⟨i,k⟩ := w
    rw [stores,ih]
    simp [run,values,flush,prior,logged,List.append_assoc]

def lower : Net → Nat → Code
  | .seal k ws, _ => stores (.out k) ws
  | .gate a b q, d => .nand d a b (lower q (d+1))
  | .fork a y n, d => .test a (lower y d) (lower n d)

theorem lower_correct (x s : Bank) (q : Net) (d : Nat) (t : Bank) :
    run x (lower q d) s t = eval x s q d t := by
  induction q generalizing d t with
  | «seal» k ws => rw [lower, stores_correct]; rfl
  | gate a b q ih => simp only [lower,run,eval,ih]
  | fork a y n iy ino => simp only [lower,run,eval,iy,ino]

theorem reverse_correct (q : Net) (x s : Bank) :
    execute (lower q 1) x s = realize q x s := lower_correct x s q 1 zero

end MPI.KRLCompiler
