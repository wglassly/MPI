import MPI.MPIReusable

/-!
# Attaining the persistent learning bound at every horizon
Two devices of capacity k+d and an optional shared library. Each device
has an unlimited set of labels, some historical and some public. Its rank
is the smaller of the number of distinct labels and its capacity.
The companion note realizes these ranks by polynomial interpolation.
Here we verify the axioms, all public low-order tests, the costs and
the exact extremizers in the rank model. No external mathematical library.
-/
set_option autoImplicit false
namespace MPIReusable.Example

inductive Device | common | a | b deriving DecidableEq
inductive Obs
  | shared (i : Nat) | oldA (i : Nat) | oldB (i : Nat)
  | askA (i : Nat) | askB (i : Nat)
  deriving DecidableEq

open Obs
def side : Obs → Device
  | shared _ => .common
  | oldA _ | askA _ => .a
  | oldB _ | askB _ => .b

def isJob : Obs → Prop
  | askA _ | askB _ => True
  | _ => False

def Public (S : List Obs) := ∀ q ∈ S, isJob q

def unique (s : Device) : List Obs → List Obs
  | [] => []
  | q::S => if side q = s ∧ q ∉ S then q::unique s S else unique s S

def count (s : Device) (S : List Obs) := (unique s S).length

variable {S T : List Obs} {s : Device} {q : Obs}

theorem mem (q : Obs) (s : Device) (S : List Obs) :
    q ∈ unique s S ↔ q ∈ S ∧ side q = s := by
  induction S with
  | nil => simp [unique]
  | cons x S ih =>
    rw [unique]
    by_cases e : q = x
    · subst x
      by_cases a : side q = s <;> by_cases b : q ∈ S <;> simp [a,b,ih]
    · split <;> simp [e,ih]

theorem distinct (s : Device) (S : List Obs) : (unique s S).Nodup := by
  induction S with
  | nil => simp [unique]
  | cons x S ih =>
    rw [unique]; split
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun a => h.2 ((mem ..).mp a).1,ih⟩
    · exact ih

theorem size (d : S.Nodup) (h : S ⊆ T) : S.length ≤ T.length := by
  induction S generalizing T with
  | nil => simp
  | cons x S ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    obtain ⟨u,v⟩ := List.cons_subset.mp h
    have z : S ⊆ T.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (v hy)
    have i := ih b z
    rw [List.length_erase_of_mem u] at i
    have j : 0 < T.length := List.length_pos_of_mem u
    rw [List.length_cons]; omega

theorem mono (s : Device) (h : S ⊆ T) : count s S ≤ count s T := by
  apply size (distinct ..)
  intro x h'
  obtain ⟨p,r⟩ := (mem ..).mp h'
  exact (mem ..).mpr ⟨h p,r⟩

theorem bounded (s : Device) (S : List Obs) : count s S ≤ S.length :=
  size (distinct ..) (fun {_} h => ((mem ..).mp h).1)

theorem count_cons (s : Device) (q : Obs) (S : List Obs) :
    count s (q::S) = if side q = s ∧ q ∉ S then count s S+1 else count s S := by
  unfold count
  rw [unique]; split <;> simp

def r (cap : Nat) (S : List Obs) :=
  count .common S + min cap (count .a S) + min cap (count .b S)

theorem rmono (cap : Nat) (h : S ⊆ T) : r cap S ≤ r cap T := by
  have p := mono .a h
  have u := mono .b h
  have t := mono .common h
  unfold r; omega

theorem unit (cap : Nat) (q : Obs) (S : List Obs) :
    r cap (q::S) ≤ r cap S + 1 := by
  by_cases e : q ∈ S
  · have h := rmono cap (List.cons_subset.mpr ⟨e,List.Subset.refl S⟩)
    omega
  cases a : side q <;> simp [r,count_cons,a,e] <;> omega

theorem keep (cap : Nat) (h : S ⊆ T) (e : r cap (q::S) = r cap S) :
    r cap (q::T) = r cap T := by
  by_cases w : q ∈ T
  · exact Nat.le_antisymm (rmono cap (List.cons_subset.mpr ⟨w,List.Subset.refl T⟩))
      (rmono cap (by simp))
  have v : q ∉ S := fun i => w (h i)
  have p := mono .a h
  have u := mono .b h
  cases a : side q <;> simp [r,count_cons,a,v,w] at e ⊢ <;> omega

def model (cap : Nat) : Rank Obs where
  r := r cap
  zero := by simp [r,count,unique]
  mono := rmono cap
  unit := unit cap
  keep := keep cap

theorem add (s : Device) (h : ∀ q ∈ S, q ∉ T) :
    count s (S++T) = count s S + count s T := by
  induction S with
  | nil => simp [count,unique]
  | cons x S ih =>
    have a := h x (by simp)
    have b := ih (fun q i => h q (by simp [i]))
    rw [List.cons_append,count_cons,count_cons,b]
    simp only [List.mem_append,a,or_false]
    split <;> omega

def block (f : Nat → Obs) : Nat → List Obs
  | 0 => []
  | n+1 => f n :: block f n

theorem block_len (f : Nat → Obs) (n : Nat) : (block f n).length = n := by
  induction n <;> simp_all [block]

theorem block_mem (f : Nat → Obs) (n : Nat) (q : Obs) :
    q ∈ block f n ↔ ∃ i, i < n ∧ f i = q := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,u,v⟩)
      · exact ⟨n,by omega,h.symm⟩
      · exact ⟨i,by omega,v⟩
    · rintro ⟨i,u,v⟩
      by_cases e : i=n
      · subst i; exact .inl v.symm
      · exact .inr ⟨i,by omega,v⟩

theorem block_count (f : Nat → Obs) (u : Device)
    (inj : ∀ i j, f i = f j → i=j) (fixed : ∀ i, side (f i) = u)
    (s : Device) (n : Nat) : count s (block f n) = if u=s then n else 0 := by
  induction n with
  | zero => simp [block,count,unique]
  | succ n ih =>
    have a : f n ∉ block f n := by
      intro h
      obtain ⟨i,v,w⟩ := (block_mem ..).mp h
      have := inj i n w
      omega
    rw [block,count_cons,fixed,ih]
    split <;> simp_all

theorem shared_count (s : Device) (n : Nat) :
    count s (block shared n) = if Device.common=s then n else 0 :=
  block_count shared .common (by simp) (fun _ => rfl) s n

theorem first_count (s : Device) (n : Nat) :
    count s (block oldA n) = if Device.a=s then n else 0 :=
  block_count oldA .a (by simp) (fun _ => rfl) s n

theorem second_count (s : Device) (n : Nat) :
    count s (block oldB n) = if Device.b=s then n else 0 :=
  block_count oldB .b (by simp) (fun _ => rfl) s n

theorem jobs_count (s : Device) (n : Nat) :
    count s (block askA n) = if Device.a=s then n else 0 :=
  block_count askA .a (by simp) (fun _ => rfl) s n

def K (b d : Nat) := block shared b ++ block oldA d
def L (b d : Nat) := block shared b ++ block oldB d

theorem countK (b d : Nat) (s : Device) :
    count s (K b d) = (if Device.common=s then b else 0) + (if Device.a=s then d else 0) := by
  have v : ∀ q ∈ block shared b, q ∉ block oldA d := by
    intro q h
    obtain ⟨i,_,rfl⟩ := (block_mem ..).mp h
    simp [block_mem]
  rw [K,add s v,shared_count,first_count]

theorem countL (b d : Nat) (s : Device) :
    count s (L b d) = (if Device.common=s then b else 0) + (if Device.b=s then d else 0) := by
  have v : ∀ q ∈ block shared b, q ∉ block oldB d := by
    intro q h
    obtain ⟨i,_,rfl⟩ := (block_mem ..).mp h
    simp [block_mem]
  rw [L,add s v,shared_count,second_count]

theorem builds (b d k : Nat) :
    (model (k+d)).r (K b d) = b+d ∧ (model (k+d)).r (L b d) = b+d := by
  simp [model,r,countK,countL]

theorem distance (b d k : Nat) : (model (k+d)).dist (K b d) (L b d) = d := by
  let R := model (k+d)
  obtain ⟨a,z⟩ := builds b d k
  have u := (model (k+d)).copy_price (K:=K b d) (L:=L b d) (z.trans a.symm)
  have i (s : Device) : count s (K b d ++ L b d) =
      (if Device.common=s then b else 0) + (if Device.a=s then d else 0) +
      (if Device.b=s then d else 0) := by
    have e : ∀ q ∈ K b d, q ∉ block oldB d := by
      intro q g
      simp only [K,List.mem_append,block_mem] at g
      rcases g with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;> simp [block_mem]
    have t : count s (K b d ++ L b d) = count s (K b d ++ block oldB d) := by
      apply Nat.le_antisymm <;> apply mono
      · simp [K,L]
      · exact List.append_subset.mpr ⟨List.subset_append_left ..,
          List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)⟩
    rw [t,add s e,countK,second_count]
  have v : R.r (K b d ++ L b d) = b+d+d := by simp [R,model,r,i]
  unfold R at v
  omega

theorem costs (b d k : Nat) (p : Public S) :
    (model (k+d)).need (K b d) S = min k (count .a S) + min (k+d) (count .b S) ∧
    (model (k+d)).need (L b d) S = min (k+d) (count .a S) + min k (count .b S) := by
  have u : ∀ q ∈ S, q ∉ K b d := by
    intro q h
    have := p q h
    cases q <;> simp_all [isJob,K,block_mem]
  have v : ∀ q ∈ S, q ∉ L b d := by
    intro q h
    have := p q h
    cases q <;> simp_all [isJob,L,block_mem]
  have z : count .common S = 0 := by
    have e : unique .common S = [] := by
      cases a : unique .common S with
      | nil => rfl
      | cons x t =>
        have m : x ∈ unique .common S := by rw [a]; simp
        obtain ⟨g,j⟩ := (mem ..).mp m
        have := p x g
        cases x <;> simp_all [isJob,side]
    simp [count,e]
  simp [Rank.need,model,r,add _ u,add _ v,countK,countL,z] <;> omega

theorem short (b d k : Nat) (p : Public S) (u : S.length ≤ k) :
    (model (k+d)).need (K b d) S = (model (k+d)).need (L b d) S := by
  have h := costs b d k p
  have a := bounded .a S
  have z := bounded .b S
  omega

theorem local_tests (b d k : Nat) (p : Public S) :
    (model (k+d)).Agree (K b d) (L b d) S k :=
  fun _ h v => short b d k (fun q i => p q (h i)) v

theorem public_block (n : Nat) : Public (block askA n) := by
  intro q h
  obtain ⟨i,_,rfl⟩ := (block_mem ..).mp h
  trivial

theorem workload (b d k n : Nat) :
    let R := model (k+d)
    let S := block askA n
    R.need (K b d) S = min k n ∧ R.need (L b d) S = min (k+d) n := by
  simpa [jobs_count] using costs b d k (public_block n)

/-- One fixed model and one nested family of streams work at all horizons.
b counts the shared facts. Use b=B-d for any desired B ≥ d. -/
theorem sharp (b d k n c : Nat) :
    let R := model (k+d)
    let S := block askA n
    let base := b+d+c*n+k
    let gap := min d (n-k)
    R.r (K b d) = b+d ∧ R.r (L b d) = b+d ∧ R.dist (K b d) (L b d) = d ∧
    (∀ Q, Public Q → R.Agree (K b d) (L b d) Q k) ∧
    S.length = n ∧ Public S ∧
    R.bill (K b d) S c = b+d+c*n+min k n ∧
    R.bill (L b d) S c = b+d+c*n+min (k+d) n ∧
    base * R.bill (L b d) S c = (base+gap) * R.bill (K b d) S c := by
  dsimp only
  obtain ⟨a,z⟩ := builds b d k
  obtain ⟨u,v⟩ := workload b d k n
  refine ⟨a,z,distance ..,fun _ h => local_tests b d k h,block_len ..,public_block _,?_⟩
  simp only [Rank.bill,block_len,u,v,a,z,true_and]
  rcases Nat.le_total n k with h | h
  · rw [show n-k=0 by omega,Nat.min_zero,Nat.add_zero,show min (k+d) n = min k n by omega]
  · rw [Nat.min_eq_left h,show min (k+d) n = k+min d (n-k) by omega,
      ← Nat.add_assoc,Nat.mul_comm]

/-- Even when no single public request has zero acquisition cost, the ratio
of acquisition counts alone exceeds any prescribed factor (k fixed > 0). -/
theorem acquisition_unbounded (k m : Nat) (hk : 0 < k) :
    let d := m*k+1
    let R := model (k+d)
    let S := block askA (k+d)
    R.Agree (K 0 d) (L 0 d) S k ∧ 0 < R.need (K 0 d) S ∧
      m*R.need (K 0 d) S < R.need (L 0 d) S := by
  intro d R S
  refine ⟨local_tests _ _ _ (public_block _),?_⟩
  obtain ⟨a,z⟩ := workload 0 d k (k+d)
  dsimp only [R,S]
  rw [a,z,Nat.min_eq_left (by omega),Nat.min_self]
  unfold d; omega

end MPIReusable.Example
