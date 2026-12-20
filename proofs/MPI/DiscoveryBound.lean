import Std

/-!
# Discovery under a test-time read budget

Training labels are bits. A fixed target is the XOR of k distinct labels.
Every frozen bit is computed before the test by a Boolean circuit of
fan-in at most two and depth at most d. A decision tree makes at most q
adaptive single-bit reads. For q * 2^d < k every deterministic tree is
correct on exactly half of the uniformly enumerated label vectors.

A gate expression unfolds a circuit into a tree: sharing is unrestricted.
The decision tree may even request different expressions at every node.
No limit on the total number of frozen bits is needed for the lower bound.
For example the target may be a path or an odd cycle.
The reduction of a geometric task to independent labels and a parity
target is a separate modeling step, outside this file.
-/

namespace DiscoveryBound

abbrev Input := Nat → Bool

def write (i : Nat) (b : Bool) (x : Input) : Input :=
  fun j => if j = i then b else x j

def flip (i : Nat) (x : Input) : Input := write i (!(x i)) x

theorem flip_same (i : Nat) (x : Input) : flip i x i = !(x i) := by
  simp [flip, write]

theorem flip_other {i j : Nat} (ne : j ≠ i) (x : Input) :
    flip i x j = x j := by simp [flip, write, ne]

theorem flip_write (i : Nat) (b : Bool) (x : Input) :
    flip i (write i b x) = write i (!b) x := by
  funext j
  by_cases e : j = i <;> simp [flip, write, e]

theorem flip_write_other {i j : Nat} (ne : j ≠ i) (b : Bool) (x : Input) :
    flip i (write j b x) = write j b (flip i x) := by
  funext k
  by_cases e : k = i
  · subst k; simp [flip, write, Ne.symm ne]
  by_cases f : k = j <;> simp [flip, write, e, f, ne]

def parity : List Nat → Input → Bool
  | [], _ => false
  | j::js, x => (x j) ^^ (parity js x)

theorem parity_same {i : Nat} {s : List Nat} (notin : i ∉ s) (x : Input) :
    parity s (flip i x) = parity s x := by
  induction s with
  | nil => rfl
  | cons j js ih =>
    have ne : j ≠ i := by intro e; apply notin; simp [e]
    have hn : i ∉ js := fun h => notin (List.mem_cons_of_mem _ h)
    rw [parity, parity, flip_other ne, ih hn]

theorem parity_switch {i : Nat} {s : List Nat} (nd : s.Nodup) (mem : i ∈ s)
    (x : Input) : parity s (flip i x) = !(parity s x) := by
  induction s with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq | h
    · subst j
      rw [parity, parity, flip_same, parity_same hn, Bool.not_xor]
    · have ne : j ≠ i := by intro e; subst j; contradiction
      rw [parity, parity, flip_other ne, ih hnd h, Bool.xor_not]

/-- A path-dependent untouched coordinate exists. Duplicate uses count
against the upper bound but do not need to be identified. -/
theorem missing {s seen : List Nat} (nd : s.Nodup) (few : seen.length < s.length) :
    ∃ i ∈ s, i ∉ seen := by
  induction s generalizing seen with
  | nil => simp at few
  | cons j js ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    by_cases mem : j ∈ seen
    · have hpos := List.length_pos_of_mem mem
      have lt : (seen.erase j).length < js.length := by
        rw [List.length_erase_of_mem mem]
        rw [List.length_cons] at few
        omega
      obtain ⟨i,h,hu⟩ := ih hnd lt
      have ne : i ≠ j := fun e => hn (e ▸ h)
      exact ⟨i,List.mem_cons_of_mem _ h,fun hi => hu ((List.mem_erase_of_ne ne).mpr hi)⟩
    · exact ⟨j,by simp,mem⟩

inductive Gate where
  | bit (i : Nat)
  | const (a : Bool)
  | combine (op : Bool → Bool → Bool) (l r : Gate)

def Gate.depth : Gate → Nat
  | .bit _ | .const _ => 0
  | .combine _ a b => max a.depth b.depth + 1

def Gate.val : Gate → Input → Bool
  | .bit i, x => x i
  | .const b, _ => b
  | .combine f a b, x => f (a.val x) (b.val x)

def Gate.uses : Gate → List Nat
  | .bit i => [i]
  | .const _ => []
  | .combine _ a b => a.uses ++ b.uses

theorem Gate.sizeBound (g : Gate) (d : Nat) (hd : g.depth ≤ d) :
    g.uses.length ≤ 2 ^ d := by
  induction g generalizing d with
  | bit => simpa [uses] using Nat.two_pow_pos d
  | const => simp [uses]
  | combine f a b ha hb =>
    rw [depth] at hd
    cases d with
    | zero => omega
    | succ d =>
      have left := ha d (by omega)
      have right := hb d (by omega)
      rw [uses,List.length_append,Nat.pow_succ]; omega

theorem Gate.unaffected (g : Gate) {i : Nat} (hu : i ∉ g.uses) (x : Input) :
    g.val (flip i x) = g.val x := by
  induction g with
  | bit j =>
    have ne : j ≠ i := by intro e; apply hu; simp [uses,e]
    exact flip_other ne x
  | const => rfl
  | combine f a b ha hb =>
    simp only [uses, List.mem_append, not_or] at hu
    rw [val,val,ha hu.1,hb hu.2]

/-- Each branch is free to choose the next address and to stop early. -/
inductive Reader (d : Nat) : Nat → Type where
  | answer {q} (b : Bool) : Reader d q
  | ask {q} (g : Gate) (bounded : g.depth ≤ d)
      (zero one : Reader d q) : Reader d (q+1)

def Reader.run {d : Nat} : {q : Nat} → Reader d q → Input → Bool
  | _, .answer b, _ => b
  | _, .ask g _ a b, x => if g.val x then b.run x else a.run x

/-- Sum over all settings of the listed coordinates. Other bits are fixed
by x. With List.range n each n-bit vector appears once. -/
def tally : List Nat → (Input → Nat) → Input → Nat
  | [], f, x => f x
  | i::is, f, x => tally is (fun y => f (write i false y) + f (write i true y)) x

theorem tally_flip {i : Nat} {s : List Nat} (mem : i ∈ s) (f : Input → Nat) (x : Input) :
    tally s (fun y => f (flip i y)) x = tally s f x := by
  induction s generalizing f with
  | nil => contradiction
  | cons j js ih =>
    rw [tally,tally]
    by_cases ne : j = i
    · subst j
      apply congrArg (fun k => tally js k x)
      funext y
      simp [flip_write,Nat.add_comm]
    · have inTail := (List.mem_cons.mp mem).resolve_left (Ne.symm ne)
      simp only [flip_write_other ne]
      exact ih inTail (fun y => f (write j false y) + f (write j true y))

theorem tally_add (s : List Nat) (f g : Input → Nat) (x : Input) :
    tally s (fun y => f y + g y) x = tally s f x + tally s g x := by
  induction s generalizing f g with
  | nil => rfl
  | cons j js ih =>
    rw [tally,tally,tally,← ih]
    apply congrArg (fun k => tally js k x)
    funext y
    omega

theorem tally_const (s : List Nat) (k : Nat) (x : Input) :
    tally s (fun _ => k) x = 2^s.length * k := by
  induction s generalizing k with
  | nil => simp [tally]
  | cons i is ih =>
    rw [tally,ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]


abbrev Mask := Input → Bool

def Stable (active : Mask) (seen : List Nat) :=
  ∀ i, i ∉ seen → ∀ x, active (flip i x) = active x

def branch (active : Mask) (g : Gate) (b : Bool) : Mask :=
  fun x => active x && (g.val x == b)

theorem Stable.branching {active : Mask} {seen : List Nat} (h : Stable active seen)
    (g : Gate) (b : Bool) : Stable (branch active g b) (seen ++ g.uses) := by
  intro i hi x
  simp only [List.mem_append, not_or] at hi
  unfold branch
  rw [h i hi.1 x,g.unaffected hi.2 x]

def score (s : List Nat) (active : Mask) (out : Input → Bool)
    (win : Bool) (x : Input) : Nat :=
  if active x then (if (out x == parity s x) = win then 1 else 0) else 0

theorem splitScore {d q} (s : List Nat) (active : Mask) (g : Gate) (hg : g.depth ≤ d)
    (l r : Reader d q) (win : Bool) :
    score s active (Reader.ask g hg l r).run win =
    fun x => score s (branch active g false) l.run win x +
      score s (branch active g true) r.run win x := by
  funext x
  cases he : g.val x <;> simp [score,branch,Reader.run,he]

/-- Branch-local form. In particular the omitted bit need not be the
same on different branches. -/
theorem balanced_aux {d q} (reader : Reader d q) {s sample : List Nat}
    (nd : s.Nodup) (sub : s ⊆ sample)
    (active : Mask) (seen : List Nat) (stable : Stable active seen)
    (bound : seen.length + q * 2^d < s.length) (x : Input) :
    tally sample (score s active reader.run true) x =
    tally sample (score s active reader.run false) x := by
  induction reader generalizing active seen with
  | answer b =>
    obtain ⟨i,hi,free⟩ := missing (seen := seen) nd (by omega)
    change tally sample (score s active (fun _ => b) true) x =
      tally sample (score s active (fun _ => b) false) x
    rw [← tally_flip (sub hi) (score s active (fun _ => b) false)]
    apply congrArg (fun k => tally sample k x)
    funext y
    simp only [score,Reader.run,stable i free,parity_switch nd hi]
    cases b <;> cases parity s y <;> simp
  | @ask q g hg l r ih₀ ih₁ =>
    have enough : (seen ++ g.uses).length + q * 2^d < s.length := by
      have gate := g.sizeBound d hg
      rw [List.length_append]
      rw [Nat.succ_mul] at bound
      omega
    rw [splitScore,splitScore,tally_add,tally_add]
    rw [ih₀ _ _ (stable.branching g false) enough,
        ih₁ _ _ (stable.branching g true) enough]

/-- Exactly half of all 2^sample.length assignments are correct.
Use sample = List.range n for an n-bit data vector. -/
theorem half {d q : Nat} (reader : Reader d q) {s sample : List Nat}
    (nd : s.Nodup) (sub : s ⊆ sample)
    (small : q * 2^d < s.length) (x : Input) :
    2 * tally sample (fun y => if reader.run y = parity s y then 1 else 0) x
      = 2 ^ sample.length := by
  let active : Mask := fun _ => true
  have equal := balanced_aux reader nd sub active []
    (by intro i hi y; rfl) (by simpa using small) x
  have sum : (fun y => score s active reader.run true y +
      score s active reader.run false y) = (fun _ => 1) := by
    funext y
    by_cases h : reader.run y = parity s y <;> simp [active,score,h]
  have eq : score s active reader.run true =
      fun y => if reader.run y = parity s y then 1 else 0 := by
    funext y
    simp [score,active]
  rw [← eq,Nat.two_mul]
  calc
    _ = tally sample (score s active reader.run true) x +
          tally sample (score s active reader.run false) x := by rw [equal]
    _ = _ := by rw [← tally_add,sum,tally_const,Nat.mul_one]

theorem uniform_half {d q n : Nat} (reader : Reader d q) {s : List Nat}
    (nd : s.Nodup) (rangeBound : ∀ i ∈ s, i < n) (small : q * 2^d < s.length)
    (x : Input) :
    2 * tally (List.range n) (fun y => if reader.run y = parity s y then 1 else 0) x
      = 2 ^ n := by
  have h := half (sample:=List.range n) reader nd
      (fun {_} h => List.mem_range.mpr (rangeBound _ h)) small x
  rwa [List.length_range] at h

/-- Any reader exactly predicting this target on all label vectors must
pay at least the width of its parity support. -/
theorem necessary {d q : Nat} (reader : Reader d q) {s : List Nat}
    (nd : s.Nodup) (allCorrect : ∀ y, reader.run y = parity s y) :
    s.length ≤ q * 2^d := by
  apply Nat.le_of_not_gt
  intro small
  have h := half (sample:=s) reader nd (fun {_} h => h) small (fun _ => false)
  simp only [allCorrect, if_true] at h
  rw [tally_const,Nat.mul_one] at h
  have hpos := Nat.two_pow_pos s.length
  omega

/-! Matching construction for a fixed parity target. Divide its support
into chunks of size at most 2^d, compute the XOR of each chunk before
freezing, then read at most q chunk bits and accumulate their XOR. -/

theorem parity_append (a b : List Nat) (x : Input) :
    parity (a ++ b) x = (parity a x ^^ parity b x) := by
  induction a with
  | nil => simp [parity]
  | cons i is ih => simp only [List.cons_append,parity,ih,Bool.xor_assoc]

theorem parity_parts (s : List Nat) (n : Nat) (x : Input) :
    parity s x = (parity (s.take n) x ^^ parity (s.drop n) x) := by
  rw [← parity_append,List.take_append_drop]

theorem gate_for (s : List Nat) (d : Nat) (small : s.length ≤ 2^d) :
    ∃ g : Gate, g.depth ≤ d ∧ ∀ x, g.val x = parity s x := by
  induction d generalizing s with
  | zero =>
    cases s with
    | nil => exact ⟨.const false, by simp [Gate.depth], fun _ => rfl⟩
    | cons i l =>
      cases l with
      | nil => exact ⟨.bit i, by simp [Gate.depth], by simp [Gate.val,parity]⟩
      | cons j l => simp at small
  | succ d ih =>
    rw [Nat.pow_succ] at small
    obtain ⟨a,ha,ea⟩ := ih (s.take (2^d)) (by rw [List.length_take]; omega)
    obtain ⟨b,hb,eb⟩ := ih (s.drop (2^d)) (by rw [List.length_drop]; omega)
    refine ⟨.combine Bool.xor a b, by rw [Gate.depth]; omega,?_⟩
    intro x
    rw [Gate.val,ea,eb]
    exact (parity_parts s (2^d) x).symm

theorem reader_for (s : List Nat) (d q : Nat) (small : s.length ≤ q * 2^d)
    (acc : Bool) :
    ∃ reader : Reader d q, ∀ x, reader.run x = (acc ^^ parity s x) := by
  induction q generalizing s acc with
  | zero =>
    have e : s = [] := List.length_eq_zero_iff.mp (by simpa using small)
    subst s
    exact ⟨.answer acc, by simp [Reader.run,parity]⟩
  | succ q ih =>
    rw [Nat.succ_mul] at small
    have rest : (s.drop (2^d)).length ≤ q * 2^d := by rw [List.length_drop]; omega
    obtain ⟨g,hg,eg⟩ := gate_for (s.take (2^d)) d (by rw [List.length_take]; omega)
    obtain ⟨l,el⟩ := ih _ rest (acc ^^ false)
    obtain ⟨r,er⟩ := ih _ rest (acc ^^ true)
    refine ⟨.ask g hg l r, ?_⟩
    intro x
    rw [Reader.run,eg,parity_parts s (2^d) x,← Bool.xor_assoc]
    cases parity (s.take (2^d)) x <;> simp [el,er]

theorem exact_iff (s : List Nat) (nd : s.Nodup) (d q : Nat) :
    (∃ reader : Reader d q, ∀ x, reader.run x = parity s x) ↔
    s.length ≤ q * 2^d := by
  constructor
  · rintro ⟨r,h⟩
    exact necessary r nd h
  · intro h
    obtain ⟨r,e⟩ := reader_for s d q h false
    exact ⟨r, fun x => by rw [e,Bool.false_xor]⟩

#print axioms DiscoveryBound.exact_iff

#print axioms DiscoveryBound.Gate.sizeBound
#print axioms DiscoveryBound.uniform_half
#print axioms DiscoveryBound.necessary

end DiscoveryBound
