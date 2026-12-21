import MPI.KRLForms
import MPI.KRLUnified

/-! Relate the history criterion to the metered task, and check that
erasing gate identities at Boolean NAND recovers the original evaluator. -/
set_option autoImplicit false
namespace MPI.KRLCompiler.Machine

theorem finite_features {F : Response} (h : LinearFeatures F) :
    ∃ (z : Data → List Data → Data) (I P : MapStep) (js : List Nat),
    Piecewise I ∧ Piecewise P ∧
    (∀ p, z p [] = (I p (fun _ => 0)).2) ∧
    (∀ p h x, (F p h x,z p (x::h)) = P x (z p h)) ∧
    ∀ p h i, i ∉ js → z p h i = 0 := by
  obtain ⟨z,I,P,hi,hp,init,step⟩ := h
  obtain ⟨is,f,eq⟩ := hi
  obtain ⟨ks,g,ee⟩ := hp
  refine ⟨z,I,P,is ++ ks,⟨is,f,eq⟩,⟨ks,g,ee⟩,init,step,?_⟩
  intro p h i hn
  simp only [List.mem_append,not_or] at hn
  induction h with
  | nil => simp only [init,eq,if_neg hn.1]
  | cons x h ih =>
    have e := congrArg Prod.snd (step p h x)
    simp only [ee] at e
    rw [e]
    exact (if_neg hn.2).trans ih

def charges (f : Block Nat) (x : Data) : Nat → Mem Nat → Nat
  | 0, _ => 0
  | j+1, s =>
    let r := f (fresh x) (reset s)
    cost r + 1 + charges f x j r.state

def Correct (F : Response) (n : Nat) :=
  ∀ u v : Nat, 0 < u → 0 < v → ∀ i, i < n →
    F (pilot n u) (List.replicate i (demand u v)) (demand u v) = goal n u v

def price (m : Model Nat) (n u v : Nat) :=
  let k := m.prep (fresh (pilot n u)) (blank add)
  cost k + charges m.serve (demand u v) n k.state

theorem ledger (m : Model Nat) (p x : Data) (y j b : Nat) (h : List Data)
    (s : Mem Nat) (hs : vec s = memory m p h) :
    Deliver m.serve x y j s b ↔
      (∀ i, i < j → response m p (List.replicate i x ++ h) x = y) ∧
      charges m.serve x j s ≤ b := by
  induction j generalizing b h s with
  | zero => simp [Deliver,charges]
  | succ j ih =>
    let r := m.serve (fresh x) (reset s)
    have hm : vec r.state = memory m p (x::h) := by rw [memory,← hs]; rfl
    have now : response m p h x = r.answer.val := by rw [response,← hs]; rfl
    have rep (i : Nat) : List.replicate (i+1) x ++ h = List.replicate i x ++ x::h := by
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [Deliver,charges]
    constructor
    · rintro ⟨he,z,hz,hd⟩
      obtain ⟨ans,le⟩ := (ih z _ _ hm).mp hd
      refine ⟨?_,Nat.le_trans (Nat.add_le_add_left le _) hz⟩
      intro i hi
      cases i with
      | zero => simpa using now.trans he
      | succ i => rw [rep]; exact ans i (by omega)
    · rintro ⟨ha,hb⟩
      refine ⟨now.symm.trans (by simpa using ha 0 (by omega)),
        charges m.serve x j r.state,hb,(ih _ _ _ hm).mpr ⟨?_,Nat.le_refl _⟩⟩
      intro i hi
      rw [← rep]
      exact ha _ (by omega)

theorem fits_iff (m : Model Nat) (n b : Nat) :
    Fits n b m ↔ Correct (response m) n ∧
      ∀ u v, 0 < u → 0 < v → price m n u v ≤ b := by
  have e (u v z : Nat) := ledger m (pilot n u) (demand u v) (goal n u v) n z []
    (m.prep (fresh (pilot n u)) (blank add)).state rfl
  simp only [List.append_nil] at e
  constructor
  · intro h
    constructor
    · intro u v hu hv
      obtain ⟨z,_,hd⟩ := h u v hu hv
      exact ((e u v z).mp hd).1
    · intro u v hu hv
      obtain ⟨z,hz,hd⟩ := h u v hu hv
      exact Nat.le_trans (Nat.add_le_add_left ((e u v z).mp hd).2 _) hz
  · rintro ⟨ok,h⟩ u v hu hv
    exact ⟨_,h u v hu hv,(e u v _).mpr ⟨ok u v hu hv,Nat.le_refl _⟩⟩

def boolean : Algebra Bool := ⟨false,fun a b => !(a && b),id⟩
def bits (s : Mem Bool) : Bank := fun i => (s i).val
def forgetAction : Action Bool → Event
  | .gate u v => .nand u.val v.val
  | .test u => .test u.val

def erase (r : Report Bool) : Result :=
  ⟨r.answer.val,bits r.state,r.work.map forgetAction,r.writes.map (fun w => (w.1,w.2.val))⟩

theorem read_bits (x s t : Mem Bool) (a : Pin) :
    (read x s t a).val = KRLCompiler.read (bits x) (bits s) (bits t) a := by cases a <;> rfl

theorem put_bits (s : Mem Bool) (i : Nat) (u : Word Bool) :
    bits (put s i u) = put (bits s) i u.val := by
  funext j; by_cases h : j = i <;> simp [bits,put,h]

theorem erase_eval (q : Net) (x s t : Mem Bool) (d : Nat) :
    erase (eval boolean x s q d t) = KRLCompiler.eval (bits x) (bits s) q d (bits t) := by
  induction q generalizing t d with
  | «seal» k ws =>
    have e : bits (flush s t ws) = KRLCompiler.flush (bits s) (bits t) ws := by
      induction ws with
      | nil => rfl
      | cons w ws ih => cases w; rw [flush,put_bits,ih]; rfl
    simp [erase,eval,KRLCompiler.eval,e,values,KRLCompiler.values,Function.comp_def,bits]
  | gate a b q ih =>
    have h := ih (put t d (combine boolean d (read x s t a) (read x s t b))) (d+1)
    rw [put_bits] at h
    simp only [eval,KRLCompiler.eval]
    change KRLCompiler.record (.nand (read x s t a).val (read x s t b).val)
      (erase (eval boolean x s q _ _)) = _
    rw [h]
    simp only [combine,boolean,read_bits]
  | fork a y n iy ino =>
    simp only [eval,KRLCompiler.eval]
    change KRLCompiler.record (.test (read x s t a).val)
      (erase (if (read x s t a).val then eval boolean x s y d t else eval boolean x s n d t)) = _
    rw [read_bits]
    split <;> simp only [iy,ino]

theorem original_network (q : Net) (x s : Bank) :
    erase (realize boolean q (fresh x) (fresh s)) = KRLCompiler.realize q x s :=
  erase_eval q _ _ _ _

theorem original_program (c : Code) (x s : Bank) :
    erase (execute boolean c (fresh x) (fresh s)) = KRLCompiler.execute c x s := by
  rw [← compile_correct,original_network,KRLCompiler.compile_correct]

end MPI.KRLCompiler.Machine
