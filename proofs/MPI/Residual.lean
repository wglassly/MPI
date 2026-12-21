import MPI.QueryTree

/-! Extract the active coordinates of a stream of ordered group products.
Append one symbol for every fresh factor except the selected pivot.
The coded policy itself only has to reveal the requested products. -/
set_option autoImplicit false
namespace MPI.Code
open MPI.Finite
variable {α ι σ : Type} {q H d j : Nat} {xs : List α}

/-- Split by one q-valued observation. The root already consumed that
symbol. Fewer than q possible answers can be padded by empty branches. -/
private theorem buckets (readout : α → Nat) (k : Nat) (hk : 0 < k)
    (bound : ∀ x ∈ xs, readout x < k) {b : α → Nat} {post : List α → Prop}
    (leaf : ∀ f : α → Bool, (∀ x ∈ xs.filter f, ∀ y ∈ xs.filter f,
      readout x = readout y) → Replies q H b post (xs.filter f) d 1) :
    Replies q H b post xs d k := by
  induction k generalizing xs with
  | zero => omega
  | succ k ih =>
    by_cases pos : 0 < k
    · let f x := decide (readout x < k)
      have low : ∀ x ∈ xs.filter f, readout x < k :=
        fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have left := ih pos low (by
        intro g h
        rw [List.filter_filter] at h ⊢
        exact leaf _ h)
      have right := leaf (fun x => !f x) (by
        intro x hx y hy
        simp [f] at hx hy
        have := bound x hx.1
        have := bound y hy.1
        omega)
      exact .join (List.filter_append_perm f xs).symm left right
    · have h := leaf (fun _ => true) (by
        intro x hx y hy
        have := bound x (by simpa using hx)
        have := bound y (by simpa using hy)
        omega)
      have : k = 0 := by omega
      subst k
      rwa [List.filter_eq_self.mpr (by simp)] at h

def uniformOn (val : ι → α → Fin q) (is : List ι) (zs : List α) :=
  ∀ i ∈ is, ∀ x ∈ zs, ∀ y ∈ zs, val i x = val i y

private theorem extend (val : ι → α → Fin q) (side : List ι) (pos : 0 < q)
    {b : α → Nat} {post : List α → Prop} (same : ∀ x ∈ xs, b x = d + side.length)
    (cap : d + side.length ≤ H)
    (finish : ∀ f : α → Bool, uniformOn val side (xs.filter f) → post (xs.filter f)) :
    Replies q H b post xs d 1 := by
  induction side generalizing xs d with
  | nil =>
    have z := finish (fun _ => true) (by simp [uniformOn])
    rw [List.filter_eq_self.mpr (by simp)] at z
    exact .done (by simpa using same) z
  | cons i is ih =>
    rw [List.length_cons] at cap
    apply Replies.ask (by omega)
    apply buckets (fun x => (val i x).val) q pos (fun x _ => (val i x).isLt)
    intro f h
    refine ih (fun x hx => ?_) (by omega) ?_
    · rw [same x (List.mem_filter.mp hx).1,List.length_cons]; omega
    · intro g known
      rw [List.filter_filter] at known ⊢
      apply finish
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · rw [← List.filter_filter]
        exact fun x hx y hy => Fin.ext (h x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
      · exact known _ hk

/-- Add the residual suffix to each terminal transcript. -/
private theorem refineTree (val : ι → α → Fin q) (side : List ι) (pos : 0 < q)
    {b : α → Nat} {old new : List α → Prop}
    (t : Replies q H b old xs d j) (cap : d ≤ H) (H' : Nat) (h : H + side.length ≤ H')
    (finish : ∀ ys, old ys → ∀ f : α → Bool, uniformOn val side (ys.filter f) →
      new (ys.filter f)) :
    Replies q H' (fun x => b x + side.length) new xs d j := by
  induction t with
  | done same leaf =>
    exact extend val side pos (fun x hx => by rw [same x hx]) (by omega) (finish _ leaf)
  | ask z _ ih => exact .ask (by omega) (ih z)
  | join p _ _ l r => exact .join p (l cap) (r cap)
  | pad z _ ih => exact .pad z (ih cap)

structure ProductLaw (q : Nat) where
  unit : Fin q
  op : Fin q → Fin q → Fin q
  left : ∀ a b c, op a b = op a c → b = c
  right : ∀ a b c, op a c = op b c → a = b

def output (G : ProductLaw q) (v : ι → α → Fin q) (w : List ι) (x : α) :=
  w.foldr (fun i z => G.op (v i x) z) G.unit

theorem recover (G : ProductLaw q) (v : ι → α → Fin q) (l r : List ι) (i : ι)
    (x y : α) (others : ∀ k ∈ l++r, v k x = v k y)
    (same : output G v (l++i::r) x = output G v (l++i::r) y) : v i x = v i y := by
  induction l with
  | nil =>
    have z : output G v r x = output G v r y := by
      clear same
      induction r with
      | nil => rfl
      | cons k r ih =>
        change G.op (v k x) (output G v r x) = G.op (v k y) (output G v r y)
        rw [others k (by simp),ih (fun j hj => others j (by simp_all))]
    change G.op (v i x) (output G v r x) = G.op (v i y) (output G v r y) at same
    rw [z] at same
    exact G.right _ _ _ same
  | cons k l ih =>
    change G.op (v k x) (output G v (l++i::r) x) =
      G.op (v k y) (output G v (l++i::r) y) at same
    rw [others k (by simp)] at same
    exact ih (fun j hj => others j (List.mem_cons_of_mem _ hj)) (G.left _ _ _ same)

variable [DecidableEq ι]

def residual (known : List ι) : List (List ι) → Nat
  | [] => 0
  | w::ws => ((w.filter fun i => i ∉ known).length - 1) + residual (w++known) ws

/-- A schedule identifies the pivot and the residual positions of each
request. Its construction uses the public words only. -/
inductive Schedule : List ι → List (List ι) → List ι → Prop where
  | done {known} : Schedule known [] []
  | old {known w ws rest} (sub : w ⊆ known)
      (tail : Schedule (w++known) ws rest) : Schedule known (w::ws) rest
  | pivot {known w ws rest l r i extra}
      (split : w = l++i::r) (sub : l++r ⊆ extra++known)
      (cost : extra.length = (w.filter fun a => a ∉ known).length - 1)
      (tail : Schedule (w++known) ws rest) : Schedule known (w::ws) (extra++rest)

theorem schedule (ws : List (List ι)) (known : List ι) :
    ∃ side, Schedule known ws side := by
  induction ws generalizing known with
  | nil => exact ⟨[],.done⟩
  | cons w ws ih =>
    obtain ⟨rest,tail⟩ := ih (w++known)
    by_cases h : ∃ i ∈ w, i ∉ known
    · obtain ⟨i,hi,new⟩ := h
      obtain ⟨l,r,eq⟩ := List.append_of_mem hi
      let extra := (l++r).filter fun j => decide (j ∉ known)
      refine ⟨extra++rest, .pivot eq ?_ ?_ tail⟩
      · intro j hj
        by_cases e : j ∈ known
        · exact List.mem_append.mpr (.inr e)
        · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hj,by simp [e]⟩))
      · simp [extra,eq,new]; omega
    · exact ⟨rest,.old (fun {i} hi => by
        by_cases e : i ∈ known
        · exact e
        · exact (h ⟨i,hi,e⟩).elim) tail⟩

theorem side_length {known side : List ι} {ws : List (List ι)} (h : Schedule known ws side) :
    side.length = residual known ws := by
  induction h with
  | done => rfl
  | @old known w ws rest sub _ ih =>
    have z : w.filter (fun i => decide (i ∉ known)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [sub hx]
    rw [residual,z,ih]; simp
  | pivot _ _ cost _ ih => simp [residual,cost,ih]

theorem decode (G : ProductLaw q) (v : ι → α → Fin q) (x y : α)
    {known side : List ι} {ws : List (List ι)} (t : Schedule known ws side)
    (prior : ∀ i ∈ known, v i x = v i y) (extra : ∀ i ∈ side, v i x = v i y)
    (answers : ∀ w ∈ ws, output G v w x = output G v w y) :
    ∀ w ∈ ws, ∀ i ∈ w, v i x = v i y := by
  induction t with
  | done => simp
  | @old known w ws rest sub _ ih =>
    have cur : ∀ i ∈ w, v i x = v i y := fun i hi => prior i (sub hi)
    have next := ih (fun i hi => (List.mem_append.mp hi).elim (cur i) (prior i)) extra
      (fun u hu => answers u (by simp [hu]))
    intro u hu; rcases List.mem_cons.mp hu with rfl|h
    · exact cur
    · exact next u h
  | @pivot known w ws rest l r i aux split sub _ _ ih =>
    subst w
    have z (j : ι) (hj : j ∈ l++r) : v j x = v j y :=
      (List.mem_append.mp (sub hj)).elim (fun a => extra j (by simp [a])) (prior j)
    have eq := recover G v l r i x y z (answers _ (by simp))
    have cur : ∀ j ∈ l++i::r, v j x = v j y := by
      intro j hj
      simp only [List.mem_append,List.mem_cons] at hj
      rcases hj with h|rfl|h
      · exact z j (by simp [h])
      · exact eq
      · exact z j (by simp [h])
    have next := ih (fun j hj => (List.mem_append.mp hj).elim (cur j) (prior j))
      (fun j hj => extra j (by simp [hj])) (fun u hu => answers u (by simp [hu]))
    intro u hu; rcases List.mem_cons.mp hu with rfl|h
    · exact cur
    · exact next u h

def outputsAgree (G : ProductLaw q) (v : ι → α → Fin q)
    (ws : List (List ι)) (ys zs : List α) :=
  (∃ f, zs.Perm (ys.filter f)) ∧
  ∀ w ∈ ws, ∀ x ∈ zs, ∀ y ∈ zs, output G v w x = output G v w y

def active (ws : List (List ι)) (i : ι) := ws.any fun w => w.contains i

private theorem convertTree {H' : Nat} {post post' : List α → Prop} {b : α → Nat}
    (t : Replies q H b post xs d j) (h : H ≤ H')
    (f : ∀ ys, post ys → post' ys) : Replies q H' b post' xs d j := by
  induction t with
  | done same leaf => exact .done same (f _ leaf)
  | ask z _ ih => exact .ask (by omega) ih
  | join p _ _ l r => exact .join p l r
  | pad z _ ih => exact .pad z ih

structure Setup (N D H : Nat) (is : List ι) (ss : List σ) (G : ProductLaw q)
    (val : ι → α → Fin q) (g : ι → α → Nat) (u : α → Nat)
    (words : σ → List (List ι)) (v : σ → α → Nat) (ys : List α) : Prop where
  trie : Trie q D (fun i x => (val i x).val) g is ys ys.length q
  ratio : ∀ x ∈ ys, ys.length * u x = N * D
  replies : ∀ s ∈ ss, Replies q H (v s) (outputsAgree G val (words s) ys) ys 0 1

/-- Note 01, Theorem 1, finite query-tree converse before delivery.
The terminal condition refers only to requested products. -/
theorem grammar_converse {D : Nat} (is : List ι) (ss : List σ) (G : ProductLaw q)
    (val : ι → α → Fin q) (g : ι → α → Nat) (u : α → Nat)
    (words : σ → List (List ι)) (v : σ → α → Nat) (b : α → Nat) (r : Nat)
    (hq : 1 < q) (hd : 0 < D) (full : xs.length = q^is.length)
    (early : Replies q H b (Setup xs.length D H is ss G val g u words v) xs 0 1) :
    xs.length * total is (fun i => min r (hits ss (fun s => active (words s)) i)) ≤
      r * total xs b + total ss (fun s => total xs (v s)) +
      xs.length * total ss (fun s => residual [] (words s)) := by
  let cap := H + total ss (fun s => residual [] (words s))
  refine query_converse (val:=fun i x => (val i x).val) (g:=g) (H:=cap) xs is ss
    (fun s => active (words s)) r u v (fun s => residual [] (words s)) hq hd full
    (convertTree early (Nat.le_add_right ..) ?_)
  intro ys h
  refine ⟨h.trie,h.ratio,?_⟩
  intro s hs
  obtain ⟨side,plan⟩ := schedule (words s) []
  have bound (ss' : List σ) (hs' : s ∈ ss') :
      residual [] (words s) ≤ total ss' (fun t => residual [] (words t)) := by
    induction ss' with
    | nil => simp at hs'
    | cons z zs ih =>
      rcases List.mem_cons.mp hs' with e|e
      · rw [cons,e]; exact Nat.le_add_right ..
      · exact Nat.le_trans (ih e) (Nat.le_add_left ..)
  rw [← side_length plan]
  apply refineTree val side (by omega) (h.replies s hs) (Nat.zero_le _)
    cap (Nat.add_le_add_left (by rw [side_length plan]; exact bound ss hs) _)
  rintro zs ⟨⟨f,p⟩,answers⟩ a same
  constructor
  · have z := p.filter a
    rw [List.filter_filter] at z
    exact ⟨_,z⟩
  · intro i hi x hx y hy
    obtain ⟨w,hw,hit⟩ := List.any_eq_true.mp hi
    have eq := decode G val x y plan (by simp) (fun j hj => same j hj x hx y hy)
      (fun w' hw' => answers w' hw' x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
      w hw i (List.contains_iff.mp hit)
    exact congrArg Fin.val eq

end MPI.Code
