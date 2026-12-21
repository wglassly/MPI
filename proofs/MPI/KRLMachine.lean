import MPI.KRLCompleteness

/-! The same Code, Net, register renaming and translators as KRLCompiler.
The binary gate and test are parameters. Gate identities are instrumentation,
inaccessible to both programs. A persistent read within the block sees the
original identity. Only crossing a block boundary clears identities. -/
set_option autoImplicit false
namespace MPI.KRLCompiler.Machine

structure Algebra (V : Type) where
  blank : V
  op : V → V → V
  test : V → Bool

variable {V : Type}

structure Word (V : Type) where
  val : V
  tag : Nat

abbrev Mem (V : Type) := Nat → Word V
def fresh (x : Nat → V) : Mem V := fun i => ⟨x i,0⟩
def blank (A : Algebra V) : Mem V := fresh (fun _ => A.blank)
def reset (s : Mem V) : Mem V := fresh (fun i => (s i).val)

def read (x s t : Mem V) : Pin → Word V
  | .input i => x i
  | .cell i => s i
  | .tmp i => t i

inductive Action (V : Type) where
  | gate (u v : Word V)
  | test (u : Word V)

abbrev Log (V : Type) := List (Nat × Word V)
structure Report (V : Type) where
  answer : Word V
  state : Mem V
  work : List (Action V)
  writes : Log V

def record (e : Action V) (r : Report V) := {r with work := e :: r.work}
def logged (i : Nat) (v : Word V) (r : Report V) :=
  {r with writes := r.writes ++ [(i,v)]}

def combine (A : Algebra V) (d : Nat) (u v : Word V) : Word V :=
  ⟨A.op u.val v.val,d⟩

def run (A : Algebra V) (x : Mem V) : Code → Nat → Mem V → Mem V → Report V
  | .out k, _, s, t => ⟨t k,s,[],[]⟩
  | .nand i a b q, d, s, t =>
    let u := read x s t a
    let v := read x s t b
    record (.gate u v) (run A x q (d+1) s (put t i (combine A d u v)))
  | .test a y n, d, s, t =>
    let u := read x s t a
    record (.test u) (if A.test u.val then run A x y d s t else run A x n d s t)
  | .store i k q, d, s, t => logged i (t k) (run A x q d (put s i (t k)) t)

def flush (s t : Mem V) : Writes → Mem V
  | [] => s
  | (i,k)::ws => put (flush s t ws) i (t k)

def values (t : Mem V) (ws : Writes) : Log V := ws.map fun w => (w.1,t w.2)

def eval (A : Algebra V) (x s : Mem V) : Net → Nat → Mem V → Report V
  | .seal k ws, _, t => ⟨t k,flush s t ws,[],values t ws⟩
  | .gate a b q, d, t =>
    let u := read x s t a
    let v := read x s t b
    record (.gate u v) (eval A x s q (d+1) (put t d (combine A d u v)))
  | .fork a y n, d, t =>
    let u := read x s t a
    record (.test u) (if A.test u.val then eval A x s y d t else eval A x s n d t)

theorem forwarding (x s t : Mem V) (ws : Writes) (i : Nat) :
    read x s t (resolve i ws) = flush s t ws i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨j,k⟩
    by_cases e : i = j
    · simp [resolve,flush,put,e,read]
    · simpa only [resolve,flush,put,if_neg e] using ih

theorem renamed (x s t : Mem V) (ρ : Names) (ws : Writes) (a : Pin) :
    read x s t (rename ρ ws a) = read x (flush s t ws) (t ∘ ρ) a := by
  cases a with
  | cell i => exact forwarding x s t ws i
  | _ => rfl

theorem freeze (s t : Mem V) (ws : Writes) (d : Nat) (v : Word V) (h : bounded ws d) :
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

def prior (log : Log V) (r : Report V) := {r with writes := r.writes ++ log}

variable (A : Algebra V)

/-- One invariant simultaneously handles destructive scratch assignment,
mutable reads, the recorded order of duplicate writes and the final state. -/
theorem emit_correct (x s : Mem V) (c : Code) (d : Nat) (ρ : Names)
    (ws : Writes) (t : Mem V) (hρ : ∀ i, ρ i < d) (hw : bounded ws d) :
    eval A x s (emit c d ρ ws) d t =
      prior (values t ws) (run A x c d (flush s t ws) (t ∘ ρ)) := by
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
    let v := combine A d (read x (flush s t ws) (t ∘ ρ) a) (read x (flush s t ws) (t ∘ ρ) b)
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

def execute (c : Code) (x s : Mem V) := run A x c 1 s (blank A)
def realize (q : Net) (x s : Mem V) := eval A x s q 1 (blank A)

theorem compile_correct (c : Code) (x s : Mem V) :
    realize A (compile c) x s = execute A c x s := by
  unfold realize compile
  rw [emit_correct A _ _ _ _ _ _ _ (fun _ => by decide) (by simp [bounded])]
  simp [prior,values,flush,execute,blank,fresh,Function.comp_def]
  rfl

theorem stores_correct (d : Nat) (x s t : Mem V) (q : Code) (ws : Writes) :
    run A x (stores q ws) d s t = prior (values t ws) (run A x q d (flush s t ws) t) := by
  induction ws generalizing q with
  | nil => simp [stores,prior,values,flush]
  | cons w ws ih =>
    obtain ⟨i,k⟩ := w
    rw [stores,ih]
    simp [run,values,flush,prior,logged,List.append_assoc]

theorem lower_correct (x s : Mem V) (q : Net) (d : Nat) (t : Mem V) :
    run A x (lower q d) d s t = eval A x s q d t := by
  induction q generalizing d t with
  | «seal» k ws => rw [lower, stores_correct]; rfl
  | gate a b q ih => simp only [lower,run,eval,ih]
  | fork a y n iy ino => simp only [lower,run,eval,iy,ino]

theorem reverse_correct (q : Net) (x s : Mem V) :
    execute A (lower q 1) x s = realize A q x s := lower_correct A x s q 1 (blank A)

def use (w : Word V) : List Nat := if w.tag = 0 then [] else [w.tag]
def deps : Action V → List Nat
  | .gate a b => use a ++ use b
  | .test a => use a

/-- One use per premise, observation, returned result and routed write.
Inputs, the entry snapshot and blank wires have tag zero. -/
def uses (r : Report V) :=
  r.work.flatMap deps ++ (use r.answer ++ r.writes.flatMap (fun w => use w.2))

theorem uses_gate (u v : Word V) (r : Report V) :
    uses (record (.gate u v) r) = (use u ++ use v) ++ uses r := by
  simp [uses,record,deps,List.append_assoc]

theorem uses_test (u : Word V) (r : Report V) :
    uses (record (.test u) r) = use u ++ uses r := by
  simp [uses,record,deps,List.append_assoc]

structure Rights where
  k : Bool
  r : Bool
  l : Bool

abbrev Block (V : Type) := Mem V → Mem V → Report V
abbrev Model (V : Type) := Controller (Block V)
def permits (write share : Bool) (r : Report V) :=
  (write = false → r.writes = []) ∧ (share = false → (uses r).Nodup)

def Legal (a : Rights) (p : Model V) :=
  (∀ x, permits a.k a.r (p.prep (fresh x) (blank A))) ∧
  (∀ x s, permits a.l a.r (p.serve (fresh x) (reset s)))

def semantics {P : Type} (f : P → Block V) (p : Controller P) : Model V :=
  ⟨f p.prep,f p.serve⟩

theorem forward (p : Controller Code) :
    semantics (realize A) (translate compile p) = semantics (execute A) p := by
  have h (c : Code) : realize A (compile c) = execute A c :=
    funext fun x => funext (compile_correct A c x)
  simp [semantics,translate,h]

theorem backward (p : Controller Net) :
    semantics (execute A) (translate back p) = semantics (realize A) p := by
  have h (q : Net) : execute A (back q) = realize A q :=
    funext fun x => funext (reverse_correct A q x)
  simp [semantics,translate,h]

def Achievable {P : Type} (f : P → Block V) (a : Rights) (spec : Model V → Prop) :=
  ∃ p : Controller P, Legal A a (semantics f p) ∧ spec (semantics f p)

/-- The translators do not depend on the mask, specification or price.
The specification can evaluate both meanings on arbitrarily many inputs. -/
theorem complete (a : Rights) (spec : Model V → Prop) :
    Achievable A (execute A) a spec ↔ Achievable A (realize A) a spec := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨translate compile p,by rwa [forward]⟩
  · rintro ⟨p,h⟩
    exact ⟨translate back p,by rwa [backward]⟩

end MPI.KRLCompiler.Machine
