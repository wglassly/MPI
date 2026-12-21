import MPI.ProofDag
import MPI.FinitePrice

/-! A two-level paid derivation system. Each set is a nullary inference.
An item needs one previously obtained set containing it. The reduction
targets the repository's occurrence-counted DAG optimum, including the
unavoidable output vertices. -/
set_option autoImplicit false
namespace MPI.CommitCover
open ProofDag
variable {A U : Type} {ss : List A} {us : List U} {R : A → U → Prop}
  {n t : Nat}

inductive Rule (ss : List A) (R : A → U → Prop) : Rules (Sum A U) where
  | buy {a} : a ∈ ss → Rule ss R [] (.inl a)
  | use {a u} : R a u → Rule ss R [.inl a] (.inr u)

def Covers (R : A → U → Prop) (p : List A) (us : List U) :=
  ∀ u ∈ us, ∃ a ∈ p, R a u

def feasible (ss : List A) (R : A → U → Prop) (us : List U) (t : Nat) :=
  ∃ p : List A, p ⊆ ss ∧ Covers R p us ∧ p.length = t

def goals (ps : List A) (us : List U) : List (Sum A U) :=
  ps.map Sum.inl ++ us.map Sum.inr

theorem count {X : Type} {xs ys : List X} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    have mem := sub (List.mem_cons_self ..)
    have lo := ih ht (ys := ys.erase x) (by
      intro y hy
      rw [List.mem_erase_of_ne (show y ≠ x from fun e => hx (e ▸ hy))]
      exact sub (by simp [hy]))
    rw [List.length_erase_of_mem mem] at lo
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    simp only [List.length_cons]; omega

/-- A paid history is summarized by two lists with multiplicities. -/
private theorem extract {Γ gs : List (Sum A U)} (h : Seq (Rule ss R) Γ gs n)
    (p : List A) (v : List U) (valid : p ⊆ ss) (cov : Covers R p v)
    (left : ∀ a, Sum.inl a ∈ Γ → a ∈ p)
    (right : ∀ u, Sum.inr u ∈ Γ → u ∈ v) :
    ∃ x y, x ⊆ ss ∧ Covers R x y ∧
      (∀ a, Sum.inl a ∈ gs → a ∈ x) ∧ (∀ u, Sum.inr u ∈ gs → u ∈ y) ∧
      x.length + y.length = p.length + v.length + n := by
  induction h generalizing p v with
  | done sub =>
    exact ⟨p,v,valid,cov,fun a e => left a (sub e),fun u e => right u (sub e),rfl⟩
  | line sub step _ ih =>
    cases step with
    | @buy a ha =>
      have ok : a::p ⊆ ss := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|e
        · exact ha
        · exact valid e
      have more : Covers R (a::p) v := by
        intro u hu
        obtain ⟨b,hb,r⟩ := cov u hu
        exact ⟨b,by simp [hb],r⟩
      obtain ⟨x,y,hx,hy,l,r,e⟩ := ih (a::p) v ok more
        (by intro b hb; simp at hb; exact List.mem_cons.mpr (hb.imp_right (left b)))
        (by intro u hu; exact right u (by simpa using hu))
      exact ⟨x,y,hx,hy,l,r,by simp only [List.length_cons] at e; omega⟩
    | @use a u hr =>
      have more : Covers R p (u::v) := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl|e
        · exact ⟨a,left a (sub (by simp)),hr⟩
        · exact cov w e
      obtain ⟨x,y,hx,hy,l,r,e⟩ := ih p (u::v) valid more
        (by intro b hb; exact left b (by simpa using hb))
        (by intro w hw; simp at hw; exact List.mem_cons.mpr (hw.imp_right (right w)))
      exact ⟨x,y,hx,hy,l,r,by simp only [List.length_cons] at e; omega⟩

theorem unpack {ps : List A} (nd : us.Nodup)
    (h : DagCost (Rule ss R) (goals ps us) n) :
    ∃ x : List A, x ⊆ ss ∧ Covers R x us ∧ ps ⊆ x ∧ x.length + us.length ≤ n := by
  have seq := (exact_spectrum ..).mpr h
  obtain ⟨x,y,hx,hy,l,r,e⟩ := extract seq [] [] (by simp)
    (by simp [Covers]) (by simp) (by simp)
  have sub : us ⊆ y := by intro u hu; exact r u (by simp [goals,hu])
  refine ⟨x,hx,fun u hu => hy u (sub hu),?_,?_⟩
  · intro a ha; exact l a (by simp [goals,ha])
  · have := count nd sub; simp at e; omega

private theorem deliver {Γ gs : List (Sum A U)} (p : List A) (v : List U)
    (ready : ∀ a ∈ p, Sum.inl a ∈ Γ) (cov : Covers R p v)
    (done : gs ⊆ Γ ++ v.map Sum.inr) :
    Seq (Rule ss R) Γ gs v.length := by
  induction v generalizing Γ with
  | nil => exact .done (by simpa using done)
  | cons u v ih =>
    obtain ⟨a,ha,r⟩ := cov u (by simp)
    refine .line (ps := [.inl a]) (by simpa using ready a ha) (.use r) ?_
    apply ih
    · intro b hb; simp [ready b hb]
    · intro w hw; exact cov w (by simp [hw])
    · intro j hj
      have := done hj
      simp only [List.map_cons,List.mem_append,List.mem_cons] at this ⊢
      exact this.elim (fun h => .inl (.inr h))
        (fun h => h.elim (fun z => .inl (.inl z)) .inr)

private theorem preload {Γ gs : List (Sum A U)} (p : List A) (ok : p ⊆ ss)
    (cont : ∀ Δ, Γ ⊆ Δ → (∀ a ∈ p, Sum.inl a ∈ Δ) → Seq (Rule ss R) Δ gs n) :
    Seq (Rule ss R) Γ gs (p.length+n) := by
  induction p generalizing Γ with
  | nil => simpa using cont Γ (List.Subset.refl _) (by simp)
  | cons a p ih =>
    rw [List.length_cons,Nat.succ_add]
    refine .line (ps := []) (by simp) (.buy (ok (by simp : a ∈ a::p))) ?_
    refine ih (by intro b hb; exact ok (by simp [hb])) ?_
    intro Δ prev new
    refine cont Δ (fun _ h => prev (List.mem_cons_of_mem _ h)) ?_
    intro b hb
    rcases List.mem_cons.mp hb with rfl|e
    · exact prev (by simp)
    · exact new b e

theorem pack {p ps : List A} (ok : p ⊆ ss) (cov : Covers R p us) (all : ps ⊆ p) :
    DagCost (Rule ss R) (goals ps us) (p.length+us.length) := by
  apply (exact_spectrum ..).mp
  apply preload p ok
  intro Δ _ ready
  apply deliver p us ready cov
  intro v hv
  rcases List.mem_append.mp hv with e|e
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp e
    exact List.mem_append.mpr (.inl (ready a (all ha)))
  · exact List.mem_append.mpr (.inr e)

theorem cover_identity (nd : us.Nodup) (h : Minimizes (feasible ss R us) t) :
    DagOpt (Rule ss R) (goals [] us) (t+us.length) := by
  constructor
  · obtain ⟨p,ok,cov,rfl⟩ := h.1
    exact pack ok cov (by simp)
  · intro m d
    obtain ⟨x,hx,cx,_,le⟩ := unpack nd d
    exact Nat.le_trans (Nat.add_le_add_right (h.2 _ ⟨x,hx,cx,rfl⟩) _) le

/-- The high-demand world also needs every set token. Before a fair
signal both worlds have to be covered by the same sealed proof. -/
theorem one_bit (ns : ss.Nodup) (nu : us.Nodup) (h : Minimizes (feasible ss R us) t) :
    DagOpt (Rule ss R) (goals [] us) (t+us.length) ∧
    DagOpt (Rule ss R) (goals ss us) (ss.length+us.length) ∧
    (ss.length+us.length)*2 =
      (t+us.length) + (ss.length+us.length) + (ss.length-t) := by
  obtain ⟨p,ok,cov,_⟩ := h.1
  have all : Covers R ss us := by
    intro u hu
    obtain ⟨a,ha,e⟩ := cov u hu
    exact ⟨a,ok ha,e⟩
  have ht := h.2 ss.length ⟨ss,List.Subset.refl _,all,rfl⟩
  refine ⟨cover_identity nu h,⟨pack (List.Subset.refl _) all (List.Subset.refl _),?_⟩,by omega⟩
  intro m d
  obtain ⟨x,_,_,sub,le⟩ := unpack nu d
  exact Nat.le_trans (Nat.add_le_add_right (count ns sub) _) le


open MPI.Finite

/-- Weighted weak duality. Clear denominators once in w and z. The
argument permits duplicate sets and overlapping coverage. -/
theorem dual {p : List A} (w : A → Nat) (z : U → Nat)
    (ok : p ⊆ ss) (cov : Covers R p us)
    [DecidableRel R] (fit : ∀ a ∈ ss, total us (fun u => if R a u then z u else 0) ≤ w a) :
    total us z ≤ total p w := by
  let charge := fun u a => if R a u then z u else 0
  have paid (u : U) (hu : u ∈ us) : z u ≤ total p (charge u) := by
    obtain ⟨a,ha,h⟩ := cov u hu
    suffices ∀ l : List A, a ∈ l → z u ≤ total l (charge u) from this p ha
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      intro hab
      rw [Finite.cons]
      rcases List.mem_cons.mp hab with rfl|hm
      · simp [charge,h]
      · have := ih hm; omega
  refine Nat.le_trans (mono paid) ?_
  rw [swap us p charge]
  exact mono fun a ha => fit a (ok ha)

/-- A feasible dual and any concrete cover bracket twice the signal
value. This is an additive certificate even when the value is zero. -/
theorem bracket {p : List A} (z : U → Nat) (D : Nat)
    [DecidableRel R] (fit : ∀ a ∈ ss, total us (fun u => if R a u then z u else 0) ≤ D)
    (ok : p ⊆ ss) (cov : Covers R p us) (h : Minimizes (feasible ss R us) t) :
    ss.length - p.length ≤ ss.length - t ∧
    D * (ss.length - t) + total us z ≤ D * ss.length := by
  obtain ⟨x,hx,xc,lx⟩ := h.1
  have d := dual (fun _ => D) z hx xc fit
  have all : Covers R ss us := by
    intro u hu
    obtain ⟨a,ha,e⟩ := xc u hu
    exact ⟨a,hx ha,e⟩
  have ht := h.2 _ ⟨ss,List.Subset.refl _,all,rfl⟩
  have eq (ys : List A) : total ys (fun _ => D) = D * ys.length := by
    induction ys <;> simp_all only [Finite.nil,Finite.cons,List.length_nil,List.length_cons,
      Nat.mul_zero,Nat.mul_succ,Nat.add_comm]
  rw [eq,lx] at d
  constructor
  · have := h.2 _ ⟨p,ok,cov,rfl⟩; omega
  · exact Nat.le_trans (Nat.add_le_add_left d _)
      (by rw [← Nat.mul_add,Nat.sub_add_cancel ht]; exact Nat.le_refl _)

end MPI.CommitCover
