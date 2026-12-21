import MPI.KRLWork

/-! Semantic block criterion for the very same additive machine.
A form is a row of a nonnegative integer matrix in unary coordinates.
Its indices are input or incoming-state coordinates, never scratch names. -/
set_option autoImplicit false
namespace MPI.KRLCompiler.Machine

abbrev Data := Nat → Nat
abbrev Form := List (Bool × Nat)
abbrev MapStep := Data → Data → Nat × Data
def scalar (x s : Data) (i : Bool × Nat) := if i.1 then x i.2 else s i.2
def lin (x s : Data) (f : Form) := (f.map (scalar x s)).sum
def signs (x : Data) : Bank := fun i => add.test (x i)
def vec (s : Mem Nat) : Data := fun i => (s i).val
def view (r : Report Nat) := (r.answer.val,vec r.state)
def transition (f : Block Nat) : MapStep := fun x s => view (f (fresh x) (fresh s))

/-- Fix finitely many zero tests on the inputs and the old state. In
each resulting region the answer and updated coordinates are linear.
All other coordinates are left alone. -/
def Piecewise (T : MapStep) :=
  ∃ (js : List Nat) (rows : Bank → Bank → Form × (Nat → Form)), ∀ x s,
    let z := rows (mask js (signs x)) (mask js (signs s))
    T x s = (lin x s z.1,fun i => if i ∈ js then lin x s (z.2 i) else s i)

def symbols (a b : Bank) : Algebra Form :=
  ⟨[],List.append,fun w => w.any (fun i => if i.1 then a i.2 else b i.2)⟩

theorem linear_add (x s : Data) (a b : Form) :
    lin x s (a ++ b) = lin x s a + lin x s b := by
  induction a with
  | nil => simp [lin]
  | cons i a ih => simp [lin,Nat.add_assoc] at ih ⊢; exact ih

def tracks (x s : Data) (a b : Bank) (v : Word Nat) (w : Word Form) :=
  v.val = lin x s w.val ∧ add.test v.val = (symbols a b).test w.val

def basis (b : Bool) : Mem Form := fresh fun i => [(b,i)]

theorem track_step {x s : Data} {a b : Bank} {u v : Word Nat} {w z : Word Form}
    (d : Nat) (h : tracks x s a b u w) (k : tracks x s a b v z) :
    tracks x s a b (combine add d u v) (combine (symbols a b) d w z) := by
  constructor
  · change u.val + v.val = lin x s (w.val ++ z.val)
    rw [linear_add,h.1,k.1]
  · have e : add.test (u.val + v.val) = (add.test u.val || add.test v.val) := by
      simp [add,Nat.add_eq_zero_iff]
    change add.test (u.val + v.val) = (symbols a b).test (w.val ++ z.val)
    rw [e,h.2,k.2]
    simp [symbols]

theorem track_read {js : List Nat} {x s : Data} {t : Mem Nat} {u : Mem Form}
    (p : Pin) (h : addr p ⊆ js)
    (ht : ∀ i, tracks x s (mask js (signs x)) (mask js (signs s)) (t i) (u i)) :
    tracks x s (mask js (signs x)) (mask js (signs s))
      (read (fresh x) (fresh s) t p) (read (basis true) (basis false) u p) := by
  cases p with
  | tmp => apply ht
  | input i | cell i =>
    have hi : i ∈ js := h (by simp [addr])
    simp [tracks,read,basis,fresh,lin,scalar,mask,hi,symbols,signs]

theorem track_eval (q : Net) (js : List Nat) (inc : footprint q ⊆ js)
    (x s : Data) (d : Nat) (t : Mem Nat) (u : Mem Form)
    (ht : ∀ i, tracks x s (mask js (signs x)) (mask js (signs s)) (t i) (u i)) :
    let A := symbols (mask js (signs x)) (mask js (signs s))
    let r := eval add (fresh x) (fresh s) q d t
    let z := eval A (basis true) (basis false) q d u
    view r = (lin x s z.answer.val,fun i => if i ∈ js then lin x s (z.state i).val else s i) := by
  induction q generalizing d t u with
  | «seal» k ws =>
    apply Prod.ext (ht k).1
    funext i
    change (flush (fresh s) t ws i).val =
      if i ∈ js then lin x s (flush (basis false) u ws i).val else s i
    induction ws with
    | nil => simp [flush,basis,fresh,lin,scalar]
    | cons w ws ih =>
      obtain ⟨j,v⟩ := w
      have hj : j ∈ js := inc (by simp [footprint])
      by_cases e : i = j
      · simp [e,flush,put,hj,(ht v).1]
      · simpa only [flush,put,if_neg e] using ih (fun _ m => inc (List.mem_cons_of_mem _ m))
  | gate p r q ih =>
    simp only [footprint,List.append_subset] at inc
    have step := track_step d (track_read p inc.1 ht) (track_read r inc.2.1 ht)
    simp only [eval,view,record]
    apply ih inc.2.2 (d+1)
    intro i
    by_cases e : i = d
    · simpa only [put,e,if_true] using step
    · simpa only [put,if_neg e] using ht i
  | fork p y n iy ino =>
    simp only [footprint,List.append_subset] at inc
    simp only [eval,view,record,(track_read p inc.1 ht).2]
    split
    · exact iy inc.2.1 d t u ht
    · exact ino inc.2.2 d t u ht

theorem linear_regions (q : Net) : Piecewise (transition (realize add q)) := by
  refine ⟨footprint q,fun a b =>
    let z := realize (symbols a b) q (basis true) (basis false)
    (z.answer.val,fun i => (z.state i).val),?_⟩
  intro x s
  exact track_eval q _ (fun _ h => h) x s 1 (blank add) (blank _) (fun _ => ⟨rfl,rfl⟩)

def port (i : Bool × Nat) : Pin := if i.1 then .input i.2 else .cell i.2

/-- Continue with the next free wire and the wire holding the sum. -/
def row : Form → Nat → Nat → (Nat → Nat → Net) → Net
  | [], d, k, f => f d k
  | i::is, d, k, f => .gate (.tmp k) (port i) (row is (d+1) d f)

theorem row_ok (w : Form) (d k : Nat) (x s : Data) (t : Mem Nat) (f : Nat → Nat → Net) (hk : k < d) :
    ∃ d' k' t', d ≤ d' ∧ k' < d' ∧ (∀ i, i < d → t' i = t i) ∧
      (t' k').val = (t k).val + lin x s w ∧
      view (eval add (fresh x) (fresh s) (row w d k f) d t) =
        view (eval add (fresh x) (fresh s) (f d' k') d' t') := by
  induction w generalizing d k t with
  | nil => exact ⟨d,k,t,by omega,hk,fun _ _ => rfl,rfl,rfl⟩
  | cons i is ih =>
    let v := read (fresh x) (fresh s) t (port i)
    let u := put t d (combine add d (t k) v)
    have hv : v.val = scalar x s i := by
      simp only [v,scalar,port]; split <;> rfl
    have hu : (u d).val = (t k).val + scalar x s i := by
      simp [u,put,combine,add,hv]
    obtain ⟨e,j,r,le,hj,old,sum,eq⟩ := ih (d+1) d u (by omega)
    refine ⟨e,j,r,by omega,hj,?_,?_,eq⟩
    · intro l hl
      rw [old l (by omega)]
      simp [u,put,Nat.ne_of_lt hl]
    · rw [sum,hu]
      simp [lin,Nat.add_assoc]

def composeRows (f : Form) (g : Nat → Form) : List Nat → Nat → Writes → Net
  | [], d, ws => row f d 0 (fun _ k => .seal k ws)
  | i::is, d, ws =>
    row (g i) d 0 (fun d' k => composeRows f g is d' ((i,k)::ws))

theorem flush_equal (s r t : Mem Nat) (ws : Writes) (d : Nat) (h : bounded ws d)
    (old : ∀ i, i < d → r i = t i) : flush s r ws = flush s t ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨a,j⟩
    have hj : j < d := h (a,j) (by simp)
    simp only [flush,old j hj,ih (fun v m => h v (by simp [m]))]

theorem rows_ok (f : Form) (g : Nat → Form) (js : List Nat) (x s : Data)
    (d : Nat) (ws : Writes) (t : Mem Nat) (hd : 0 < d) (h : bounded ws d)
    (ht : (t 0).val = 0) :
    view (eval add (fresh x) (fresh s) (composeRows f g js d ws) d t) =
      (lin x s f,fun i => if i ∈ js then lin x s (g i) else (flush (fresh s) t ws i).val) := by
  induction js generalizing d ws t with
  | nil =>
    rw [composeRows]
    obtain ⟨e,k,r,_,_,old,sum,eq⟩ := row_ok f d 0 x s t (fun _ k => .seal k ws) hd
    rw [eq]
    have same := flush_equal (fresh s) r t ws d h old
    simp [view,eval,vec,same,sum,ht]
    rfl
  | cons i is ih =>
    rw [composeRows]
    obtain ⟨e,k,r,le,hk,old,sum,eq⟩ := row_ok (g i) d 0 x s t
      (fun d' k => composeRows f g is d' ((i,k)::ws)) hd
    rw [eq]
    have hnew : bounded ((i,k)::ws) e := by
      intro w m
      rcases List.mem_cons.mp m with rfl|m
      · exact hk
      · exact Nat.lt_of_lt_of_le (h w m) le
    rw [ih e _ r (by omega) hnew (by rw [old 0 hd,ht])]
    have same := flush_equal (fresh s) r t ws d h old
    congr 1
    funext j
    by_cases m : j ∈ is <;> by_cases hji : j = i <;>
      simp [flush,put,same,sum,ht,hji,m] at *

theorem scan_signs (js : List Nat) (x s : Data) (k : Bank → Bank → Net) :
    transition (realize add (scan js k)) x s =
      transition (realize add (k (mask js (signs x)) (mask js (signs s)))) x s := by
  induction js generalizing k with
  | nil =>
    have z (b : Bank) : mask [] b = zero := by funext i; simp [mask,zero]
    simp [scan,z]
  | cons i js ih =>
    have h := ih (fun a b => k (put a i (signs x i)) (put b i (signs s i)))
    cases e : add.test (x i) <;> cases g : add.test (s i) <;>
      simp only [transition,realize,view,scan,mask_cons,signs,eval,record,
        read,fresh,e,g,Bool.false_eq_true,if_false,if_true] at h ⊢ <;> exact h

theorem forms_iff (T : MapStep) :
    Piecewise T ↔ ∃ q, transition (realize add q) = T := by
  constructor
  · rintro ⟨js,f,h⟩
    let k := fun a b => composeRows (f a b).1 (f a b).2 js 1 []
    refine ⟨scan js k,?_⟩
    funext x s
    rw [scan_signs,h]
    let z := f (mask js (signs x)) (mask js (signs s))
    exact rows_ok z.1 z.2 js x s 1 [] (blank add) (by decide) (by simp [bounded]) rfl
  · rintro ⟨q,rfl⟩
    exact linear_regions q

abbrev Response := Data → List Data → Data → Nat

/-- An external criterion. At initialization and extension the scalar
features of a history and the delivered response obey finite systems of
piecewise homogeneous linear identities. No network or prices occur. -/
def LinearFeatures (F : Response) :=
  ∃ (z : Data → List Data → Data) (I P : MapStep),
    Piecewise I ∧ Piecewise P ∧
    (∀ p, z p [] = (I p (fun _ => 0)).2) ∧
    ∀ p h x, (F p h x,z p (x::h)) = P x (z p h)

def memory (b : Model Nat) (p : Data) : List Data → Data
  | [] => (transition b.prep p (fun _ => 0)).2
  | x::h => (transition b.serve x (memory b p h)).2

def response (b : Model Nat) : Response := fun p h x =>
  (transition b.serve x (memory b p h)).1

theorem history_iff (F : Response) :
    LinearFeatures F ↔ ∃ q, response (semantics (realize add) q) = F := by
  constructor
  · rintro ⟨z,I,P,hI,hP,init,step⟩
    obtain ⟨a,rfl⟩ := (forms_iff I).mp hI
    obtain ⟨b,rfl⟩ := (forms_iff P).mp hP
    let q : Controller Net := ⟨a,b⟩
    let c := semantics (realize add) q
    have eq (p : Data) (h : List Data) : memory c p h = z p h := by
      induction h with
      | nil => exact (init p).symm
      | cons x h ih =>
        rw [memory,ih]
        exact (congrArg Prod.snd (step p h x)).symm
    refine ⟨q,?_⟩
    funext p h x
    change (transition c.serve x (memory c p h)).1 = _
    rw [eq]
    exact (congrArg Prod.fst (step p h x)).symm
  · rintro ⟨q,rfl⟩
    exact ⟨memory (semantics (realize add) q),_,_,linear_regions q.prep,linear_regions q.serve,
      fun _ => rfl,fun _ _ _ => rfl⟩

theorem mutable_history (F : Response) :
    LinearFeatures F ↔ ∃ p, response (semantics (execute add) p) = F := by
  rw [history_iff]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨translate back q,by rw [backward]⟩
  · rintro ⟨p,rfl⟩
    exact ⟨translate compile p,by rw [forward]⟩

end MPI.KRLCompiler.Machine
