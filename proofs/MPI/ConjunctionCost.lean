import Std

/-!
Classical natural deduction with shared lines. A line records its local
assumptions and one conclusion. Hypotheses, weakening and references to
earlier lines are free. Every inference costs one. No schematic reuse of a
derived formula by substitution, no primitive rule for permuting a conjunction.

We check lower bounds by modifying the truth condition of one conjunction.
Every proof omitting the corresponding rule instance remains sound for this
modified evaluation. For upper bounds a second checker builds an actual
sequence of projections and pairings and finally discharges the hypothesis.
-/
namespace ConjunctionCost

inductive F where
  | var : Nat → F
  | bot : F
  | imp : F → F → F
  | pair : F → F → F
  deriving DecidableEq, Repr

inductive Tag where
  | left : F → F → Tag
  | right : F → F → Tag
  | join : F → F → Tag
  | other : Tag
  deriving DecidableEq, Repr

abbrev Ctx := List F
abbrev Book := List (Ctx × F)

def Have (b : Book) (g : Ctx) (x : F) : Prop :=
  x ∈ g ∨ ∃ d, (d,x) ∈ b ∧ d ⊆ g

inductive Step (b : Book) (g : Ctx) : Tag → F → Prop where
  | left {x y} : Have b g (.pair x y) → Step b g (.left x y) x
  | right {x y} : Have b g (.pair x y) → Step b g (.right x y) y
  | join {x y} : Have b g x → Have b g y → Step b g (.join x y) (.pair x y)
  | introI {x y} : Have b (x::g) y → Step b g .other (.imp x y)
  | mp {x y} : Have b g (.imp x y) → Have b g x → Step b g .other y
  | absurd {x} : Have b g .bot → Step b g .other x
  | raa {x} : Have b ((.imp x .bot)::g) .bot → Step b g .other x

/-- Each occurrence in the log is one paid line. -/
inductive Run : Book → List Tag → Book → Prop where
  | done {b} : Run b [] b
  | more {b e g t x ts} : Step b g t x →
      Run ((g,x)::b) ts e → Run b (t::ts) e

def Proves (x : F) (ts : List Tag) := ∃ b, Run [] ts b ∧ Have b [] x

def ExactCost (x : F) (n : Nat) :=
  (∃ ts, Proves x ts ∧ ts.length = n) ∧ ∀ ts, Proves x ts → n ≤ ts.length

/-- Marker atom used to refute a missing projection. -/
def first : F → Nat
  | .var i => i
  | .bot => 0
  | .imp x _ | .pair x _ => first x

def atom (t : Tag) (i : Nat) : Bool :=
  match t with
  | .left x _ => decide (first x ≠ i)
  | .right _ y => decide (first y ≠ i)
  | _ => true

/-- All connectives behave classically except at the selected instance.
With tag 'other' we only test that some non-pair inference is necessary. -/
def ev (t : Tag) : F → Bool
  | .var i => atom t i
  | .bot => false
  | .imp x y => if t = .other then false else (!ev t x || ev t y)
  | .pair x y =>
    if t = .join x y then false
    else if t = .left x y then ev t y
    else if t = .right x y then ev t x
    else (ev t x && ev t y)

def Holds (t : Tag) (g : Ctx) := ∀ x ∈ g, ev t x = true

def Sound (t : Tag) (b : Book) :=
  ∀ g x, (g,x) ∈ b → Holds t g → ev t x = true

variable {b e : Book} {t u : Tag} {x y : F} {g : Ctx} {ts : List Tag}

theorem Have.sound (h : Have b g x) (hb : Sound t b) (hg : Holds t g) :
    ev t x = true := by
  rcases h with mem | ⟨d,mem,sub⟩
  · exact hg _ mem
  · exact hb d x mem (fun a ha => hg _ (sub ha))

theorem Holds.add (hg : Holds t g) (hx : ev t x = true) : Holds t (x::g) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hx
  · exact hg _ ha

theorem Step.sound (h : Step b g u x) (hne : t ≠ u)
    (hb : Sound t b) (hg : Holds t g) : ev t x = true := by
  cases h with
  | left h =>
    have v := h.sound hb hg
    simp only [ev,if_neg hne] at v
    split at v
    · contradiction
    · split at v
      · exact v
      · exact (Bool.and_eq_true _ _).mp v |>.1
  | right h =>
    have v := h.sound hb hg
    simp only [ev,if_neg hne] at v
    split at v
    · contradiction
    · split at v
      · exact v
      · exact (Bool.and_eq_true _ _).mp v |>.2
  | join h k => simp [ev,hne,h.sound hb hg,k.sound hb hg]
  | @introI a c h =>
    cases hval : ev t a with
    | false => simp [ev,hne,hval]
    | true => simp [ev,hne,hval,h.sound hb (hg.add hval)]
  | mp h k =>
    have v := h.sound hb hg
    simpa [ev,hne,k.sound hb hg] using v
  | absurd h => exact Bool.false_ne_true (h.sound hb hg) |>.elim
  | raa h =>
    cases hval : ev t x with
    | true => rfl
    | false =>
      have z : ev t (.imp x .bot) = true := by simp [ev,hne,hval]
      exact Bool.false_ne_true (h.sound hb (hg.add z)) |>.elim

theorem Run.sound (h : Run b ts e) (missing : t ∉ ts) (hb : Sound t b) :
    Sound t e := by
  induction h with
  | done => exact hb
  | @more b e g u x ts s _ ih =>
    have m : t ≠ u ∧ t ∉ ts := by simpa using missing
    apply ih m.2
    intro d y hy hd
    rcases List.mem_cons.mp hy with eq | old
    · cases eq
      exact s.sound m.1 hb hd
    · exact hb d y old hd

theorem required (h : Proves x ts) (bad : ev t x = false) : t ∈ ts := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨e,r,q⟩ := h
  have hv := q.sound (r.sound hn (by simp [Sound])) (by simp [Holds])
  simp [bad] at hv

private theorem length_le {a b : List Tag} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp nd
    have hz : z ∈ b := sub (by simp)
    have rest : zs ⊆ b.erase z := by
      intro k hk
      have ne : k ≠ z := by intro e; subst k; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hk))
    have cut := ih hn rest
    rw [List.length_erase_of_mem hz] at cut
    have pos : b.length > 0 := by cases b <;> simp_all
    rw [List.length_cons]
    omega

theorem lower {tags : List Tag} (nd : tags.Nodup)
    (w : ∀ t ∈ tags, ev t x = false) (p : Proves x ts) :
    tags.length ≤ ts.length := by
  apply length_le nd
  intro a ha
  exact required p (w a ha)

/- A constructive upper bound. Each non-final line has context [src]. -/
def seen (src : F) (b : Book) (x : F) :=
  decide (x = src ∨ ([src],x) ∈ b)

theorem seen_have {src : F} (h : seen src b x = true) : Have b [src] x := by
  rcases of_decide_eq_true h with rfl | mem
  · exact Or.inl (by simp)
  · exact Or.inr ⟨_,mem,List.Subset.refl _⟩

def nextLine (src : F) (b : Book) : Tag → Option F
  | .left a c => if seen src b (.pair a c) then some a else none
  | .right a c => if seen src b (.pair a c) then some c else none
  | .join a c => if seen src b a && seen src b c then some (.pair a c) else none
  | .other => none

theorem next_sound {src : F} (h : nextLine src b t = some x) : Step b [src] t x := by
  cases t with
  | left a c =>
    simp [nextLine] at h
    obtain ⟨v,rfl⟩ := h
    exact .left (seen_have v)
  | right a c =>
    simp [nextLine] at h
    obtain ⟨v,rfl⟩ := h
    exact .right (seen_have v)
  | join a c =>
    simp [nextLine] at h
    obtain ⟨⟨v,w⟩,rfl⟩ := h
    exact .join (seen_have v) (seen_have w)
  | other => contradiction

def replay (src dst : F) : Book → List Tag → Bool
  | b, [] => seen src b dst
  | b, t::qs =>
    match nextLine src b t with
    | none => false
    | some f => replay src dst (([src],f)::b) qs

theorem replay_sound (h : replay x y b ts = true) :
    ∃ e, Run b (ts ++ [Tag.other]) e ∧ Have e [] (.imp x y) := by
  induction ts generalizing b with
  | nil =>
    have s : Step b [] .other (.imp x y) := .introI (seen_have h)
    exact ⟨_,.more s .done,Or.inr ⟨[],by simp, List.Subset.refl _⟩⟩
  | cons t qs ih =>
    rw [replay] at h
    split at h
    · contradiction
    · rename_i a he
      obtain ⟨e,r,p⟩ := ih h
      exact ⟨e,.more (next_sound he) r,p⟩

def check (x y : F) (ts : List Tag) : Bool :=
  replay x y [] ts && decide (ts ++ [Tag.other]).Nodup &&
    (ts ++ [Tag.other]).all (fun t => !(ev t (.imp x y)))

theorem check_exact (h : check x y ts = true) :
    ExactCost (.imp x y) (ts.length + 1) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at h
  refine ⟨⟨ts ++ [Tag.other],replay_sound h.1.1,by simp⟩,?_⟩
  intro qs p
  simpa using lower h.1.2 h.2 p

/- Algorithm for read-once conjunctions. A candidate is accepted only
if BOTH the proof and all its lower-bound witnesses pass the checker. -/
def inside (x : F) : F → Bool
  | .pair a b => decide (x = .pair a b) || inside x a || inside x b
  | z => decide (x = z)

def takeApart (dst : F) : F → List Tag
  | .pair a b =>
    if inside (.pair a b) dst then []
    else [.left a b, .right a b] ++ takeApart dst a ++ takeApart dst b
  | _ => []

def putTogether (src : F) : F → List Tag
  | .pair a b =>
    if inside (.pair a b) src then []
    else putTogether src a ++ putTogether src b ++ [.join a b]
  | _ => []

def plan (src dst : F) := takeApart dst src ++ putTogether src dst

def cert (src dst : F) (n : Nat) : Bool :=
  let tags := plan src dst
  decide (tags.length + 1 = n) && check src dst tags

theorem certified {n : Nat} (h : cert x y n = true) : ExactCost (.imp x y) n := by
  obtain ⟨e,v⟩ := Bool.and_eq_true _ _ |>.mp h
  have hh : (plan x y).length + 1 = n := of_decide_eq_true e
  exact hh ▸ check_exact v

def spine : List Nat → F
  | [] => .bot
  | [i] => .var i
  | i::j::is => .pair (.var i) (spine (j::is))

def asc (n : Nat) := spine (List.range n)
def desc (n : Nat) := spine (List.range n).reverse

theorem easy (a : F) : ExactCost (.imp a a) 1 := by
  constructor
  · exact ⟨[Tag.other], replay_sound (x:=a) (y:=a) (b:=[]) (ts:=[])
      (by simp [replay, seen]),rfl⟩
  · intro log h
    have mem : Tag.other ∈ log := required h (by simp [ev])
    cases log <;> simp_all

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem swap_two : ExactCost (.imp (asc 2) (desc 2)) 4 :=
  certified (by decide +kernel)

theorem common_block :
    ExactCost (.imp (asc 5) (spine [1,0,2,3,4])) 7 :=
  certified (by decide +kernel)

theorem reverse_eight : ExactCost (.imp (asc 8) (desc 8)) 22 :=
  certified (by decide +kernel)

#print axioms Step.sound
#print axioms Run.sound
#print axioms required
#print axioms lower
#print axioms replay_sound
#print axioms check_exact
#print axioms certified
#print axioms easy
#print axioms swap_two
#print axioms common_block
#print axioms reverse_eight

/- Even with repeated atoms and arbitrary auxiliary formulas, the conjunction
tags of a closed proof suffice to reach the destination from the source.
The semantic argument below does not normalize the original proof. -/
def pureF : F → Bool
  | .var _ => true
  | .pair a c => pureF a && pureF c
  | _ => false

inductive Reach (src : F) (log : List Tag) : F → Prop where
  | start : Reach src log src
  | left {a c} : Tag.left a c ∈ log → Reach src log (.pair a c) → Reach src log a
  | right {a c} : Tag.right a c ∈ log → Reach src log (.pair a c) → Reach src log c
  | join {a c} : Tag.join a c ∈ log → Reach src log a → Reach src log c →
      Reach src log (.pair a c)

def val (src : F) (log : List Tag) : F → Prop
  | .var i => Reach src log (.var i)
  | .bot => False
  | .imp a c => val src log a → val src log c
  | .pair a c => if pureF (.pair a c) then Reach src log (.pair a c)
                  else val src log a ∧ val src log c

variable {src dst : F} {log : List Tag}

theorem val_pure (h : pureF x = true) :
    val src log x ↔ Reach src log x := by
  cases x <;> simp_all [val,pureF]

def TrueOn (src : F) (log : List Tag) (ctx : Ctx) :=
  ∀ f ∈ ctx, val src log f
def Valid (src : F) (log : List Tag) (bk : Book) :=
  ∀ ctx f, (ctx,f) ∈ bk → TrueOn src log ctx → val src log f

theorem Have.valid (h : Have b g x) (hb : Valid src log b) (hg : TrueOn src log g) :
    val src log x := by
  rcases h with mem | ⟨d,mem,sub⟩
  · exact hg _ mem
  · exact hb _ _ mem (fun a ha => hg _ (sub ha))

theorem TrueOn.add (hg : TrueOn src log g) (hx : val src log x) :
    TrueOn src log (x::g) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hx
  · exact hg _ ha

theorem Step.valid (h : Step b g t x) (ht : t ∈ log)
    (hb : Valid src log b) (hg : TrueOn src log g) : val src log x := by
  cases h with
  | left h =>
    have v := h.valid hb hg
    rw [val] at v
    split at v
    · rename_i he
      exact (val_pure (Bool.and_eq_true _ _ |>.mp he).1).mpr (.left ht v)
    · exact v.1
  | right h =>
    have v := h.valid hb hg
    rw [val] at v
    split at v
    · rename_i he
      exact (val_pure (Bool.and_eq_true _ _ |>.mp he).2).mpr (.right ht v)
    · exact v.2
  | join h k =>
    rw [val]
    split
    · rename_i he
      have p := Bool.and_eq_true _ _ |>.mp he
      exact .join ht ((val_pure p.1).mp (h.valid hb hg)) ((val_pure p.2).mp (k.valid hb hg))
    · exact ⟨h.valid hb hg,k.valid hb hg⟩
  | introI h => rw [val]; exact fun z => h.valid hb (hg.add z)
  | mp h k =>
    have v := h.valid hb hg
    rw [val] at v
    exact v (k.valid hb hg)
  | absurd h => exact False.elim (h.valid hb hg)
  | raa h =>
    apply Classical.byContradiction
    intro hn
    exact h.valid hb (hg.add (by rw [val]; exact hn))

theorem Run.valid (h : Run b ts e) (sub : ts ⊆ log) (hb : Valid src log b) :
    Valid src log e := by
  induction h with
  | done => exact hb
  | @more b e g u x ts s _ ih =>
    apply ih (fun {_} h => sub (List.mem_cons_of_mem _ h))
    intro d y hy hd
    rcases List.mem_cons.mp hy with eq | old
    · cases eq
      exact s.valid (sub (by simp)) hb hd
    · exact hb d y old hd

theorem projection_closure (hp : pureF src = true) (hq : pureF dst = true)
    (proof : Proves (.imp src dst) log) :
    Tag.other ∈ log ∧ Reach src log dst := by
  refine ⟨required proof (by simp [ev]),?_⟩
  obtain ⟨b,r,h⟩ := proof
  have hv : Valid src log b := r.valid (List.Subset.refl _) (by simp [Valid])
  have v := h.valid hv (by simp [TrueOn])
  rw [val, val_pure hp, val_pure hq] at v
  exact v .start

#print axioms projection_closure

/- An unbounded family. Both sides have the same right comb shape, with
only the very last two atoms interchanged. There are k+2 atoms. -/
namespace LastSwap

def a : Nat → F
  | 0 => .pair (.var 0) (.var 1)
  | k+1 => .pair (.var (k+2)) (a k)

def c : Nat → F
  | 0 => .pair (.var 1) (.var 0)
  | k+1 => .pair (.var (k+2)) (c k)

def L (k : Nat) := Tag.left (.var (k+2)) (a k)
def R (k : Nat) := Tag.right (.var (k+2)) (a k)
def J (k : Nat) := Tag.join (.var (k+2)) (c k)

def tags : Nat → List Tag
  | 0 => [.left (.var 0) (.var 1), .right (.var 0) (.var 1), .join (.var 1) (.var 0)]
  | k+1 => L k :: R k :: (tags k ++ [J k])

theorem length_tags (k : Nat) : (tags k).length = 3*k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tags,ih]; omega

theorem book_sub (r : Run b ts e) : b ⊆ e := by
  induction r with
  | done => exact List.Subset.refl _
  | more _ _ ih => exact fun {_} h => ih (List.mem_cons_of_mem _ h)

theorem cat {d : Book} (p : Run b ts e) (q : Run e log d) : Run b (ts++log) d := by
  induction p with
  | done => exact q
  | more s _ ih => exact .more s (ih q)

theorem build (k : Nat) (h : Have b g (a k)) :
    ∃ d, Run b (tags k) d ∧ Have d g (c k) := by
  induction k generalizing b with
  | zero =>
    let x := F.var 0
    let y := F.var 1
    let b' : Book := (g,x)::b
    let b'' : Book := (g,y)::b'
    have s : Step b g (.left x y) x := .left h
    have hh : Have b' g (a 0) := by
      rcases h with u|⟨v,m,sub⟩
      · exact .inl u
      · exact .inr ⟨v,List.mem_cons_of_mem _ m,sub⟩
    have t : Step b' g (.right x y) y := .right hh
    have j : Step b'' g (.join y x) (c 0) :=
      .join (.inr ⟨g,by simp [b''],List.Subset.refl _⟩)
            (.inr ⟨g,by simp [b'',b'],List.Subset.refl _⟩)
    exact ⟨_,.more s (.more t (.more j .done)),.inr ⟨g,by simp,List.Subset.refl _⟩⟩
  | succ k ih =>
    let x := F.var (k+2)
    let b' : Book := (g,x)::b
    let b'' : Book := (g,a k)::b'
    have s : Step b g (L k) x := .left h
    have hh : Have b' g (a (k+1)) := by
      rcases h with u|⟨v,m,sub⟩
      · exact .inl u
      · exact .inr ⟨v,List.mem_cons_of_mem _ m,sub⟩
    have t : Step b' g (R k) (a k) := .right hh
    obtain ⟨d,r,u⟩ := ih (b:=b'') (.inr ⟨g,by simp [b''],List.Subset.refl _⟩)
    have hx : Have d g x :=
      .inr ⟨g,book_sub r (by simp [b'',b']),List.Subset.refl _⟩
    have j : Step d g (J k) (c (k+1)) := .join hx u
    exact ⟨_,.more s (.more t (cat r (.more j .done))),
      .inr ⟨g,by simp,List.Subset.refl _⟩⟩

theorem upper (k : Nat) : Proves (.imp (a k) (c k)) (tags k ++ [Tag.other]) := by
  obtain ⟨d,r,h⟩ := build k (b:=[]) (g:=[a k]) (.inl (by simp))
  have s : Step d [] .other (.imp (a k) (c k)) := .introI h
  exact ⟨_,cat r (.more s .done),.inr ⟨[],by simp,List.Subset.refl _⟩⟩

def level : Tag → Nat
  | .left x _ | .right x _ | .join x _ => first x
  | .other => 0

theorem low {k : Nat} (h : t ∈ tags k) :
    level t < k+2 ∧ (∀ i, k+2 ≤ i → atom t i = true) ∧ t ≠ .other := by
  induction k with
  | zero =>
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [atom,first,level] <;> omega
  | succ k ih =>
    simp only [tags,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | h | rfl
    · simp [L,atom,first,level]; omega
    · cases k <;> simp [R,atom,first,level,a] <;> omega
    · obtain ⟨v,u,z⟩ := ih h
      exact ⟨by omega,fun i hi => u i (by omega),z⟩
    · simp [J,atom,first,level]

theorem fresh_append {l : List Tag} (nd : l.Nodup) (h : t ∉ l) :
    (l ++ [t]).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp at h nd
    simp [nd.1,Ne.symm h.1,ih nd.2 h.2]

theorem nodup (k : Nat) : (tags k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hl : L k ∉ tags k := fun h => Nat.lt_irrefl _ (low h).1
    have hr : R k ∉ tags k := fun h => Nat.lt_irrefl _ (low h).1
    have hj : J k ∉ tags k := fun h => Nat.lt_irrefl _ (low h).1
    rw [tags]
    simp only [List.nodup_cons,List.mem_cons,List.mem_append,List.mem_singleton,
      hl,hr,false_or]
    have rest : (tags k ++ [J k]).Nodup := by
      exact fresh_append ih hj
    exact ⟨by simp [L,R,J],by simp [R,J],rest⟩

theorem proper (i : Nat) : a i ≠ c i := by
  induction i with
  | zero => decide
  | succ i ih => simp [a,c,ih]

theorem regular {i : Nat} (u : F) (ne : level t ≠ i) :
    ev t (.pair (.var i) u) = (atom t i && ev t u) := by
  have m : t ≠ .left (.var i) u := by intro he; subst t; exact ne rfl
  have n : t ≠ .right (.var i) u := by intro he; subst t; exact ne rfl
  have p : t ≠ .join (.var i) u := by intro he; subst t; exact ne rfl
  simp [ev,m,n,p]

theorem high (i : Nat) (h : i+2 ≤ level t) :
    (ev t (a i) = true ↔ ∀ j, j<i+2 → atom t j = true) ∧
    (ev t (c i) = true ↔ ∀ j, j<i+2 → atom t j = true) := by
  induction i with
  | zero =>
    rw [a,c,regular _ (by omega),regular _ (by omega)]
    simp only [ev,Bool.and_eq_true]
    have h0 : (∀ j, j<0+2 → atom t j = true) ↔
        atom t 0 = true ∧ atom t 1 = true := by
      constructor
      · exact fun z => ⟨z 0 (by decide),z 1 (by decide)⟩
      · intro z j hj
        have : j=0 ∨ j=1 := by omega
        rcases this with rfl|rfl
        · exact z.1
        · exact z.2
    rw [h0]
    exact ⟨Iff.rfl,and_comm⟩
  | succ i ih =>
    rw [a,c,regular _ (by omega),regular _ (by omega)]
    obtain ⟨ia,ic⟩ := ih (by omega)
    rw [Bool.and_eq_true,Bool.and_eq_true,ia,ic]
    apply and_self_iff.mpr
    constructor
    · intro z j hj
      by_cases he : j = i+2
      · exact he.symm ▸ z.1
      · exact z.2 j (by omega)
    · intro z
      exact ⟨z _ (by omega), fun j hj => z j (by omega)⟩

theorem bad {k : Nat} (h : t ∈ tags k) : ev t (a k) = true ∧ ev t (c k) = false := by
  induction k with
  | zero =>
    simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide
  | succ k ih =>
    simp only [tags,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | h | rfl
    · have hL := (high (t:=L k) k (Nat.le_refl _)).1.mpr
        (fun j hj => by simp [L,atom,first]; omega)
      simp only [a,c,ev] at hL ⊢
      simp [L,proper,atom,first] at hL ⊢
      exact hL
    · have f : first (a k) < k+2 := by cases k <;> simp [a,first]
      have hR : ev (R k) (c k) = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        have hu := (high (t:=R k) k (Nat.le_refl _)).2.mp he _ f
        simp [R,atom] at hu
      rw [a,c]
      simp [ev,R,proper,atom,first,show first (a k) ≠ k+2 by omega] at hR ⊢
      exact hR
    · obtain ⟨v,u,_⟩ := low h
      rw [a,c,regular _ (by omega),regular _ (by omega),u _ (by omega)]
      simpa using ih h
    · have hJ := (high (t:=J k) k (Nat.le_refl _)).1.mpr
        (fun j _ => by simp [J,atom])
      rw [a,c]
      simp [ev,J,proper,Ne.symm (proper k),atom] at hJ ⊢
      exact hJ

/-- A genuine closed-form optimum for every k, including proofs that
use classical reductio ad absurdum, cuts through implications, and DAG sharing. -/
theorem exact_last (k : Nat) : ExactCost (.imp (a k) (c k)) (3*k+4) := by
  have size : (tags k ++ [Tag.other]).length = 3*k+4 := by simp [length_tags]
  refine ⟨⟨_,upper k,size⟩,?_⟩
  intro qs proof
  rw [← size]
  have fresh : Tag.other ∉ tags k := fun h => (low h).2.2 rfl
  apply lower (fresh_append (nodup k) fresh) _ proof
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · obtain ⟨va,vc⟩ := bad h
    simp [ev,va,vc]
  · have he := List.mem_singleton.mp h
    simp [he,ev]

#print axioms exact_last
end LastSwap
end ConjunctionCost
