import MPI.FinitePrice

/-! Note 02. A wire is described by its semantic raw dependencies. The trace
retains every earlier wire. A marked gate has exactly the support of its score.
Each gate produces one charge, even when it merely fills unused slack. -/
set_option autoImplicit false
namespace MPI.Cut
open MPI.Finite

inductive Key | block (i : Nat) | score (e : Nat) deriving DecidableEq
open Key
abbrev Wire := Nat → Prop
abbrev Pool := Wire → Prop

structure Layout where
  raw : Nat → List Nat
  owner : Nat → Nat
  ends : Nat → List Nat
  distinct : ∀ i, (raw i).Nodup
  owned : ∀ i x, x ∈ raw i → owner x = i

variable (L : Layout)
def support (e : Nat) (x : Nat) := ∃ i ∈ L.ends e, x ∈ L.raw i
def price : Key → Nat
  | block i => (L.raw i).length - 2
  | score _ => 1

-- The log uses block x for a death of raw scalar x, before aggregation.
def key : Key → Key
  | block x => block (L.owner x)
  | score e => score e

def num (p : List Key) (i : Key) := (p.filter fun t => key L t == i).length
@[simp] theorem num_cons (p : List Key) (t i : Key) :
    num L (t::p) i = num L p i + if key L t = i then 1 else 0 := by
  simp only [num, List.filter_cons, beq_iff_eq]
  split <;> simp

theorem num_append (a b : List Key) (i : Key) :
    num L (a++b) i = num L a i + num L b i := by simp [num]

theorem budget (xs p : List Key) (hx : xs.Nodup) :
    total xs (num L p) ≤ p.length := by
  have one (k : Key) : total xs (fun i => if k = i then 1 else 0) ≤ 1 := by
    suffices total xs (fun i => if k = i then 1 else 0) = (if k ∈ xs then 1 else 0) by
      rw [this]; split <;> decide
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨h,hs⟩ := List.nodup_cons.mp hx
      by_cases u : k = x
      · subst x; simp [ih hs,h]
      · simp [ih hs,u]
  induction p with
  | nil =>
    clear one hx
    induction xs with
    | nil => simp
    | cons i xs ih => rw [cons]; change 0 + _ ≤ _; rwa [Nat.zero_add]
  | cons t p ih =>
    have e : num L (t::p) = fun i => num L p i + if key L t = i then 1 else 0 :=
      funext (num_cons L p t)
    rw [e, splitSum]
    exact Nat.add_le_add ih (one _)

private theorem size {s t : List Key} (d : s.Nodup) (h : s ⊆ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    obtain ⟨u,v⟩ := List.cons_subset.mp h
    have z : s ⊆ t.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (v hy)
    have i := ih b z
    rw [List.length_erase_of_mem u] at i
    have j := List.length_pos_of_mem u
    rw [List.length_cons]; omega

private theorem inject (xs : List Nat) (h : xs.Nodup) : (xs.map block).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    simp [a,ih b]

def live (p : List Key) (x : Nat) :=
  block x ∉ p ∧ ∀ e, score e ∈ p → ¬ support L e x

def safe (p : List Key) (W : Pool) :=
  (∀ u, W u → ∃ a, ∀ x, u x → live L p x → x = a) ∧
  (∀ e, score e ∈ p → ∀ i ∈ L.ends e, price L (block i) ≤ num L p (block i))

def put (W : Pool) (w : Wire) : Pool := fun u => W u ∨ u = w
def start : Pool := fun u => ∃ a, ∀ x, u x → x = a
theorem initial : safe L [] start := by
  refine ⟨?_, by simp⟩
  rintro u ⟨a,h⟩
  exact ⟨a, fun x hx _ => h x hx⟩

variable {L} {W : Pool} {p : List Key}

theorem step (h : safe L p W) {u v w : Wire} (hu : W u) (hv : W v)
    (dep : ∀ x, w x → u x ∨ v x) (e : Option Nat)
    (mark : ∀ j, e = some j → w = support L j) :
    ∃ t, safe L (t::p) (put W w) ∧ ∀ j, e = some j → t = score j := by
  obtain ⟨a,ha⟩ := h.1 u hu
  obtain ⟨b,hb⟩ := h.1 v hv
  have old (t : Key) (x : Nat) (hx : live L (t::p) x) : live L p x :=
    ⟨fun z => hx.1 (List.mem_cons_of_mem _ z), fun j z => hx.2 j (List.mem_cons_of_mem _ z)⟩
  have keep (t : Key) (y : Wire) (hy : W y) :
      ∃ c, ∀ x, y x → live L (t::p) x → x = c := by
    obtain ⟨c,hc⟩ := h.1 y hy
    exact ⟨c,fun x hx hl => hc x hx (old _ _ hl)⟩
  have grow (t : Key) (j : Nat) (z : score j ∈ p) (i : Nat) (hi : i ∈ L.ends j) :
      price L (block i) ≤ num L (t::p) (block i) := by
    rw [num_cons]; exact Nat.le_trans (h.2 j z i hi) (Nat.le_add_right ..)
  cases e with
  | none =>
    refine ⟨block a, ⟨?_,?_⟩,by simp⟩
    · rintro y (hy|rfl)
      · exact keep _ _ hy
      refine ⟨b,fun x hx hl => ?_⟩
      rcases dep x hx with l|r
      · exact False.elim (hl.1 (by simp [ha x l (old _ _ hl)]))
      · exact hb x r (old _ _ hl)
    · intro j hj; exact grow _ j (by simpa using hj)
  | some j =>
    have eq := mark j rfl
    subst w
    refine ⟨score j, ⟨?_,?_⟩,by simp⟩
    · rintro y (hy|rfl)
      · exact keep _ _ hy
      exact ⟨0, fun x hx hl => False.elim (hl.2 j (by simp) hx)⟩
    · intro f hf i hi
      rcases List.mem_cons.mp hf with hfj|seen
      · cases hfj
        by_cases earlier : ∃ g, score g ∈ p ∧ i ∈ L.ends g
        · obtain ⟨g,hg,hi'⟩ := earlier
          exact grow _ _ hg _ hi'
        have sub : (L.raw i).map block ⊆ (block a :: block b ::
            p.filter (fun t => key L t == block i)) := by
          intro t ht
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
          by_cases dead : block x ∈ p
          · simp [dead,key,L.owned i x hx]
          have hl : live L p x := by
            refine ⟨dead,?_⟩
            rintro g hg ⟨k,hk,hx'⟩
            have z := (L.owned i x hx).symm.trans (L.owned k x hx')
            exact earlier ⟨g,hg,z.symm ▸ hk⟩
          rcases dep x ⟨i,hi,hx⟩ with l|r
          · simp [ha x l hl]
          · simp [hb x r hl]
        have bound := size (inject _ (L.distinct i)) sub
        rw [List.length_map, List.length_cons,List.length_cons] at bound
        rw [num_cons]; simp only [price,num]; omega
      · exact grow _ _ seen _ hi


/-- A path emits the list of score names it has made available. Gates may
also be unmarked. Copies, constant wires and reuses require no extra nodes. -/
inductive Run (L : Layout) : Pool → Pool → List Nat → Nat → Prop where
  | done (U : Pool) : Run L U U [] 0
  | gate {U V : Pool} {u v w : Wire} {e : Option Nat} {out : List Nat} {n : Nat}
      (left : U u) (right : U v) (dep : ∀ x, w x → u x ∨ v x)
      (mark : ∀ j, e = some j → w = support L j)
      (tail : Run L (put U w) V out n) : Run L U V (e.toList ++ out) (n+1)

theorem cut {V : Pool} {o : List Nat} {n : Nat} (r : Run L W V o n)
    (h : safe L p W) :
    ∃ q : List Key, q.length = n ∧ safe L (q++p) V ∧ ∀ j ∈ o, score j ∈ q := by
  induction r generalizing p with
  | done => exact ⟨[], rfl,h,by simp⟩
  | @gate U V u v w e out n hu hv hd hm _ ih =>
    obtain ⟨t,hs,he⟩ := step h hu hv hd e hm
    obtain ⟨q,hq,hv',ho⟩ := ih hs
    refine ⟨q++[t],by simp [hq],by simpa using hv',?_⟩
    intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · have z : e = some j := by simpa using hj
      simp [he j z]
    · simp [ho j hj]

def demanded (L : Layout) (ds : List Nat) : Key → Bool
  | score j => ds.contains j
  | block i => ds.any fun e => (L.ends e).contains i

/-- The early charges can be fixed before choosing *any* future law.
The same choices work for both sides of the pilot test. -/
theorem finite_regret {σ : Type} (B : Nat) {o : List Nat} (early : Run L start W o B) :
    ∃ b : Key → Nat, ∀ (xs : List Key), xs.Nodup →
    ∀ (ss : List σ) (ds : σ → List Nat) (r : Nat) (Q : σ → Nat),
    (∀ s ∈ ss, ∃ V os, Run L W V os (Q s) ∧ ds s ⊆ os ++ o) →
    total xs (fun i => min r (hits ss (fun s => demanded L (ds s)) i) * price L i +
      penalty r (hits ss (fun s => demanded L (ds s)) i) (price L i) (b i))
      ≤ r * B + total ss Q := by
  classical
  obtain ⟨p,hp,hs,he⟩ := cut early (initial L)
  rw [List.append_nil] at hs
  refine ⟨num L p, ?_⟩
  intro xs hx ss ds r Q late
  have each (s : σ) : ∃ q : List Key, s ∈ ss →
      q.length = Q s ∧ (∀ i, demanded L (ds s) i → price L i ≤ num L (q++p) i) := by
    by_cases z : s ∈ ss
    · obtain ⟨V,os,run,sub⟩ := late s z
      obtain ⟨q,hq,safe',ho⟩ := cut run hs
      have marked (j : Nat) (hj : j ∈ ds s) : score j ∈ q++p :=
        List.mem_append.mpr ((List.mem_append.mp (sub hj)).imp (ho j) (he j))
      refine ⟨q,fun _ => ⟨hq,?_⟩⟩
      rintro (i|j) h
      · simp only [demanded, List.any_eq_true, List.contains_iff] at h
        obtain ⟨j,hj,hi⟩ := h
        exact safe'.2 j (marked j hj) i hi
      · have hj := marked j (by simpa [demanded] using h)
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hj,by simp [key]⟩)
    · exact ⟨[], fun h => (z h).elim⟩
  let q s := Classical.choose (each s)
  have hq (s : σ) := Classical.choose_spec (each s)
  refine ledger xs ss _ r _ (num L p) (fun s => num L (q s)) B Q
    (Nat.le_trans (budget L xs p hx) (Nat.le_of_eq hp)) (fun s h =>
      Nat.le_trans (budget L xs (q s) hx) (Nat.le_of_eq (hq s h).1)) ?_
  intro i _ s h a
  rw [Nat.add_comm, ← num_append]
  exact (hq s h).2 i a

/-- The Note 02 finite converse. One common preparation, arbitrary subsequent
paths. Requested pairs can be available earlier than their first delivery. -/
theorem finite_converse {σ : Type} (xs : List Key) (hx : xs.Nodup)
    (ss : List σ) (ds : σ → List Nat) (r B : Nat) (Q : σ → Nat)
    {o : List Nat} (early : Run L start W o B)
    (late : ∀ s ∈ ss, ∃ V os, Run L W V os (Q s) ∧ ds s ⊆ os ++ o) :
    total xs (fun i => min r (hits ss (fun s => demanded L (ds s)) i) * price L i)
      ≤ r * B + total ss Q := by
  obtain ⟨_,h⟩ := finite_regret (σ:=σ) B early
  exact Nat.le_trans (mono fun _ _ => Nat.le_add_right _ _) (h xs hx ss ds r Q late)

end MPI.Cut
