import PanZk.Bushel.Spec
import PanZk.Layerless.NecessityLaws

/-! # `PanZk.Bushel.Modality` — which operations need an order, and what a history records

An operation is `@confluent` when it is in the `ConfluentClass` of its bushel, and ordered
otherwise. A `ConfluentClass` is a field of the `BushelSpec` and contains the proof
`IConfluentStep` for its operations, so no bushel can mark an operation `@confluent` without that
proof; the default class is empty.

* `IConfluent B p C` is `IConfluentStep B.step p C`: an accepted operation of `C` emits no deltas,
  any two calls of `C` commute, and a repeated call changes nothing, at every state.
  `IConfluent.converge` is the consequence: two replicas that have applied the same *set* of
  calls, in any order and with any repetition, are in the same state. A run of calls of the
  bushel's own class counts no ordered operation (`anchorTouches_confluent`).
* `IConfluent.of_join` and `IConfluent.toLayerless` relate this to the state-based
  `PanZk.Layerless.Necessity.IConfluent`. A bushel whose operations of `C` are joins with a
  payload in a `Necessity.Semilattice` is `IConfluent`, its `fold` is `Necessity.mergeAll` of the
  payloads, and a merge-closed invariant holds of every fold (`fold_inv_of_layerless`).
  Conversely, the sets of delivered calls of an `IConfluent` class form a `Necessity.Semilattice`
  under union, the replica state is a function of the set, and an invariant every call preserves
  is merge-closed there.
* An ordered run is a chain of receipts (`BushelSpec.trace`): each consumes the commitment of the
  state it starts from (its nullifier), creates the commitment of the state it ends in, and
  carries its signed deltas and its ordering domain. `trace_linear` is the chaining, `trace_run`
  says the receipts carry exactly the deltas of the run, and `trace_no_double_spend` says two
  receipts of one run with the same nullifier exhibit a collision of the commitment. These are
  properties of one run, not exclusivity against a second writer.
* `BushelSpec.journal` records every call, accepted or refused. A refused call leaves the state
  and the sequence number as they were, emits no deltas, and is recorded as a `RefusalReceipt`
  (`journal_refused`), which anyone holding the state can check by running the step
  (`RefusalReceipt.Checks`, `refusal_binding`).
* A public leg of a joint needs an anchor when its operation is not in the bushel's
  `ConfluentClass` and either the caller is outside the instance's bonded cohort or the operation
  reads the verified era (`PubLeg.needsAnchor`). Nothing in a leg is a caller-set flag. A private
  leg always needs one. -/

namespace PanZk.Bushel

set_option autoImplicit false

open PanZk.Layerless

namespace BushelSpec

variable (B : BushelSpec)

/-- The state after a call; a refused call leaves the state alone. -/
def next (p : B.Params) (x : B.Call) (s : B.State) : B.State := stepNext B.step p x s

theorem next_accepted {p : B.Params} {c : AuthCtx} {o : B.Op} {s : B.State}
    {r : B.State × DeltaVec} (h : B.step c p s o = .accepted r) : B.next p (c, o) s = r.1 := by
  simp [next, stepNext, h]

theorem next_refused {p : B.Params} {c : AuthCtx} {o : B.Op} {s : B.State} {r : B.Refusal}
    (h : B.step c p s o = .refused r) : B.next p (c, o) s = s := by
  simp [next, stepNext, h]

/-- Apply calls left to right with `next`. -/
def fold (p : B.Params) (s : B.State) (os : List B.Call) : B.State :=
  os.foldl (fun s x => B.next p x s) s

@[simp] theorem fold_nil (p : B.Params) (s : B.State) : B.fold p s [] = s := rfl

theorem fold_cons (p : B.Params) (s : B.State) (a : B.Call) (l : List B.Call) :
    B.fold p s (a :: l) = B.fold p (B.next p a s) l := rfl

/-- The number of calls in a run whose operation is ordered. -/
def anchorTouches (os : List B.Call) : Nat := os.countP fun x => !B.confluent.isConfluent x.2

theorem anchorTouches_confluent (os : List B.Call)
    (h : ∀ x ∈ os, B.confluent.isConfluent x.2 = true) : B.anchorTouches os = 0 := by
  unfold anchorTouches
  rw [List.countP_eq_zero]
  intro x hx
  simp [h x hx]

end BushelSpec

/-- The operations in `C` are coordination-free at parameters `p`. -/
abbrev IConfluent (B : BushelSpec) (p : B.Params) (C : B.Op → Prop) : Prop :=
  IConfluentStep B.step p C

/-- The operations a bushel marks `@confluent` are coordination-free: the proof is the one its
`ConfluentClass` carries. -/
theorem BushelSpec.confluent_iconfluent (B : BushelSpec) (p : B.Params) :
    IConfluent B p (fun o => B.confluent.isConfluent o = true) :=
  B.confluent.proof p

namespace IConfluent

variable {B : BushelSpec} {p : B.Params} {C : B.Op → Prop}

theorem comm' (h : IConfluent B p C) (s : B.State) (a b : B.Call) (ha : C a.2) (hb : C b.2) :
    B.next p a (B.next p b s) = B.next p b (B.next p a s) :=
  IConfluentStep.comm h s a b ha hb

theorem idem' (h : IConfluent B p C) (s : B.State) (a : B.Call) (ha : C a.2) :
    B.next p a (B.next p a s) = B.next p a s :=
  IConfluentStep.idem h s a ha

open Classical in
/-- Once `a` has been absorbed, later copies of `a` can be dropped. -/
theorem fold_filter (h : IConfluent B p C) {a : B.Call} (ha : C a.2) (l : List B.Call) :
    ∀ s, (∀ x ∈ l, C x.2) → B.next p a s = s →
      B.fold p s l = B.fold p s (l.filter fun x => decide (x ≠ a)) := by
  induction l with
  | nil => intro s _ _; rfl
  | cons b l ih =>
    intro s hl hs
    have hb : C b.2 := hl b List.mem_cons_self
    have hl' : ∀ x ∈ l, C x.2 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases hba : b = a
    · subst hba
      rw [List.filter_cons_of_neg (by simp), BushelSpec.fold_cons, hs]
      exact ih s hl' hs
    · rw [List.filter_cons_of_pos (by simpa using hba), BushelSpec.fold_cons,
        BushelSpec.fold_cons]
      exact ih _ hl' (by rw [h.comm' s a b ha hb, hs])

open Classical in
/-- A call that occurs in a run can be moved to its front. -/
theorem fold_front (h : IConfluent B p C) {a : B.Call} (ha : C a.2) (l : List B.Call) :
    ∀ s, (∀ x ∈ l, C x.2) → a ∈ l →
      B.fold p s l = B.fold p (B.next p a s) (l.filter fun x => decide (x ≠ a)) := by
  induction l with
  | nil => intro s _ hm; cases hm
  | cons b l ih =>
    intro s hl hm
    have hb : C b.2 := hl b List.mem_cons_self
    have hl' : ∀ x ∈ l, C x.2 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases hba : b = a
    · subst hba
      rw [List.filter_cons_of_neg (by simp), BushelSpec.fold_cons]
      exact h.fold_filter ha l _ hl' (h.idem' s b hb)
    · have hm' : a ∈ l := by
        rcases List.mem_cons.mp hm with e | e
        · exact absurd e.symm hba
        · exact e
      rw [List.filter_cons_of_pos (by simpa using hba), BushelSpec.fold_cons,
        BushelSpec.fold_cons, ih _ hl' hm', h.comm' s a b ha hb]

open Classical in
/-- **Convergence.** Runs of coordination-free calls that contain the same set of calls end in
the same state, whatever their order and multiplicities. -/
theorem converge (h : IConfluent B p C) (l₁ : List B.Call) :
    ∀ (l₂ : List B.Call) (s : B.State), (∀ x ∈ l₁, C x.2) → (∀ x ∈ l₂, C x.2) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → B.fold p s l₁ = B.fold p s l₂ := by
  induction l₁ with
  | nil =>
    intro l₂ s _ _ hset
    have : l₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun o ho => by
      have := (hset o).mpr ho
      cases this
    subst this
    rfl
  | cons a t ih =>
    intro l₂ s h1 h2 hset
    have ha : C a.2 := h1 a List.mem_cons_self
    have ht : ∀ x ∈ t, C x.2 := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    by_cases hat : a ∈ t
    · have e : B.fold p s (a :: t) = B.fold p s t := by
        rw [BushelSpec.fold_cons, h.fold_front ha t s ht hat]
        exact h.fold_filter ha t _ ht (h.idem' s a ha)
      rw [e]
      refine ih l₂ s ht h2 fun o => ⟨fun ho => (hset o).mp (List.mem_cons_of_mem _ ho), fun ho => ?_⟩
      rcases List.mem_cons.mp ((hset o).mpr ho) with e' | e'
      · exact e' ▸ hat
      · exact e'
    · have ha2 : a ∈ l₂ := (hset a).mp List.mem_cons_self
      rw [BushelSpec.fold_cons, h.fold_front ha l₂ s h2 ha2]
      refine ih _ _ ht (fun o ho => h2 o (List.mem_filter.mp ho).1) fun o => ⟨fun ho => ?_, fun ho => ?_⟩
      · refine List.mem_filter.mpr ⟨(hset o).mp (List.mem_cons_of_mem _ ho), ?_⟩
        have : o ≠ a := fun e' => hat (e' ▸ ho)
        simpa using this
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp ho
        have hne' : o ≠ a := by simpa using hne
        rcases List.mem_cons.mp ((hset o).mpr hm) with e' | e'
        · exact absurd e' hne'
        · exact e'

/-- An invariant every call of the class preserves holds after any run of such calls. -/
theorem fold_inv (I : B.State → Prop) (hI : ∀ (x : B.Call) s, C x.2 → I s → I (B.next p x s)) :
    ∀ (l : List B.Call) (s : B.State), (∀ x ∈ l, C x.2) → I s → I (B.fold p s l)
  | [], _, _, hs => hs
  | a :: t, s, hl, hs =>
    fold_inv I hI t _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (hI a s (hl a List.mem_cons_self) hs)

/-! ### The bridge to state-based invariant confluence -/

/-- The state after a call that joins an optional payload into the state. -/
def joinNext {σ : Type} (L : Necessity.Semilattice σ) (payload : Option σ) (s : σ) : σ :=
  match payload with
  | some x => L.join x s
  | none => s

theorem joinNext_comm {σ : Type} (L : Necessity.Semilattice σ) (x y : Option σ) (s : σ) :
    joinNext L x (joinNext L y s) = joinNext L y (joinNext L x s) := by
  cases x <;> cases y <;> simp only [joinNext]
  rename_i a b
  rw [← L.assoc, L.comm a b, L.assoc]

theorem joinNext_idem {σ : Type} (L : Necessity.Semilattice σ) (x : Option σ) (s : σ) :
    joinNext L x (joinNext L x s) = joinNext L x s := by
  cases x <;> simp only [joinNext]
  rw [← L.assoc, L.idem]

/-- **State-based implies operation-based.** If the states of `B` carry a `Necessity.Semilattice`
and every call of `C` joins a payload into the state (or is refused and joins nothing), and
accepted calls of `C` emit no deltas, then `C` is `IConfluent`. -/
theorem of_join (L : Necessity.Semilattice B.State) (g : B.Call → Option B.State)
    (hjoin : ∀ (x : B.Call) s, C x.2 → B.next p x s = joinNext L (g x) s)
    (hquiet : ∀ c s o s' ds, C o → B.step c p s o = .accepted (s', ds) → ds = []) :
    IConfluent B p C where
  quiet := hquiet
  comm := fun s a b ha hb => by
    have ea : ∀ t, B.next p a t = joinNext L (g a) t := fun t => hjoin a t ha
    have eb : ∀ t, B.next p b t = joinNext L (g b) t := fun t => hjoin b t hb
    show B.next p a (B.next p b s) = B.next p b (B.next p a s)
    rw [eb s, ea s, ea, eb]
    exact joinNext_comm L (g a) (g b) s
  idem := fun s a ha => by
    have ea : ∀ t, B.next p a t = joinNext L (g a) t := fun t => hjoin a t ha
    show B.next p a (B.next p a s) = B.next p a s
    rw [ea s, ea]
    exact joinNext_idem L (g a) s

/-- The fold of join-presented calls is the semilattice merge of their payloads. -/
theorem fold_eq_mergeAll (L : Necessity.Semilattice B.State) (g : B.Call → Option B.State)
    (hjoin : ∀ (x : B.Call) s, C x.2 → B.next p x s = joinNext L (g x) s) :
    ∀ (l : List B.Call) (s : B.State), (∀ x ∈ l, C x.2) →
      B.fold p s l = Necessity.mergeAll L s (l.reverse.filterMap g)
  | [], _, _ => rfl
  | a :: t, s, hl => by
    have ha : C a.2 := hl a List.mem_cons_self
    rw [BushelSpec.fold_cons, fold_eq_mergeAll L g hjoin t _ fun x hx =>
      hl x (List.mem_cons_of_mem _ hx), hjoin a s ha]
    rw [List.reverse_cons, List.filterMap_append]
    generalize t.reverse.filterMap g = ys
    induction ys with
    | nil =>
      cases hg : g a <;> simp [joinNext, Necessity.mergeAll, hg, List.filterMap]
    | cons y ys ih =>
      simp only [List.cons_append, Necessity.mergeAll, ih]

/-- **A merge-closed invariant holds of every fold.** With the states of `B` a semilattice and
the calls of `C` joins, an invariant that is `Necessity.IConfluent` (closed under merge) and holds
of the start state and of every payload holds of the state after any run. -/
theorem fold_inv_of_layerless (L : Necessity.Semilattice B.State) (g : B.Call → Option B.State)
    (hjoin : ∀ (x : B.Call) s, C x.2 → B.next p x s = joinNext L (g x) s)
    (I : B.State → Prop) (hI : Necessity.IConfluent L I) (l : List B.Call) (s : B.State)
    (hl : ∀ x ∈ l, C x.2) (hs : I s) (hp : ∀ x ∈ l, ∀ y, g x = some y → I y) :
    I (B.fold p s l) := by
  rw [fold_eq_mergeAll L g hjoin l s hl]
  refine Necessity.mergeAll_inv L I hI s hs _ fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.mp hy
  exact hp x (List.mem_reverse.mp hx) y hxy

/-- Sets of delivered calls, merged by union. -/
def callSets (B : BushelSpec) : Necessity.Semilattice (B.Call → Prop) where
  join a b := fun x => a x ∨ b x
  assoc _ _ _ := funext fun _ => propext or_assoc
  comm _ _ := funext fun _ => propext or_comm
  idem _ := funext fun _ => propext or_self_iff

/-- A list of calls of `C` that contains exactly the calls of the set `S`. -/
def Lists (C : B.Op → Prop) (S : B.Call → Prop) (l : List B.Call) : Prop :=
  (∀ x ∈ l, C x.2) ∧ ∀ x, x ∈ l ↔ S x

/-- **The replica state is a function of the set of delivered calls.** Any two listings of one
set fold to the same state. -/
theorem state_of_set (h : IConfluent B p C) (S : B.Call → Prop) (s : B.State)
    (l₁ l₂ : List B.Call) (h₁ : Lists C S l₁) (h₂ : Lists C S l₂) :
    B.fold p s l₁ = B.fold p s l₂ :=
  h.converge l₁ l₂ s h₁.1 h₂.1 fun x => (h₁.2 x).trans (h₂.2 x).symm

/-- The union of two delivered sets is listed by the concatenation of their listings, so merging
two replicas is running one's calls after the other's. -/
theorem lists_join {S T : B.Call → Prop} {l₁ l₂ : List B.Call} (h₁ : Lists C S l₁)
    (h₂ : Lists C T l₂) : Lists C ((callSets B).join S T) (l₁ ++ l₂) :=
  ⟨fun x hx => (List.mem_append.mp hx).elim (h₁.1 x) (h₂.1 x), fun x => by
    rw [List.mem_append, h₁.2 x, h₂.2 x]
    exact Iff.rfl⟩

/-- **Operation-based implies state-based.** For a class of calls each of which preserves `I`,
"every listing of the set folds, from `s`, to a state satisfying `I`" is an invariant of delivered
sets that is closed under merge: it is `Necessity.IConfluent` on `callSets B`. -/
theorem toLayerless (I : B.State → Prop)
    (hI : ∀ (x : B.Call) s, C x.2 → I s → I (B.next p x s)) (s : B.State) (hs : I s) :
    Necessity.IConfluent (callSets B)
      (fun S => ∀ l, Lists C S l → I (B.fold p s l)) :=
  fun _ _ _ _ l hl => fold_inv I hI l s hl.1 hs

end IConfluent

/-! ## Ordered runs: linear receipts -/

/-- What an accepted ordered step publishes: the commitment it consumes, the commitment it
creates, its signed deltas, and the domain that orders it. -/
structure Receipt where
  nullifier : Digest50
  commitment : Digest50
  deltas : DeltaVec
  domain : OrderingDomain

/-- What a refused call publishes: the commitment of the state it was refused at, who called, at
what verified era, and the typed reason. -/
structure RefusalReceipt (R : Type) where
  commit : Digest50
  caller : PrincipalId
  era : BitVec 64
  reason : R

/-- One entry of an object's journal. -/
inductive JournalEntry (R : Type) where
  | accepted (r : Receipt)
  | refused (r : RefusalReceipt R)

namespace BushelSpec

variable (B : BushelSpec)

/-- The receipts of a run from sequence number `n`. The commitment `H` covers the sequence
number, so a state that recurs later is committed afresh. -/
def trace (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params) :
    Nat → B.State → List B.Call → Option (List Receipt × B.State)
  | _, s, [] => some ([], s)
  | n, s, (c, o) :: os =>
    match B.step? c p s o with
    | none => none
    | some (s1, d) =>
      match trace H dom p (n + 1) s1 os with
      | none => none
      | some (rs, s2) => some (⟨H (n, s), H (n + 1, s1), d, dom⟩ :: rs, s2)

variable {B}

theorem trace_cons_inv {H : Nat × B.State → Digest50} {dom : OrderingDomain} {p : B.Params}
    {n : Nat} {s : B.State} {c : AuthCtx} {o : B.Op} {os : List B.Call} {rs : List Receipt}
    {s' : B.State} (h : B.trace H dom p n s ((c, o) :: os) = some (rs, s')) :
    ∃ s1 d rs', B.step? c p s o = some (s1, d) ∧ B.trace H dom p (n + 1) s1 os = some (rs', s') ∧
      rs = ⟨H (n, s), H (n + 1, s1), d, dom⟩ :: rs' := by
  simp only [trace] at h
  cases hs : B.step? c p s o with
  | none => simp [hs] at h
  | some r =>
    obtain ⟨s1, d⟩ := r
    simp only [hs] at h
    cases ht : B.trace H dom p (n + 1) s1 os with
    | none => simp [ht] at h
    | some r2 =>
      obtain ⟨rs', s2⟩ := r2
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨s1, d, rs', rfl, by rw [ht, h.2], h.1.symm⟩

/-- The `i`-th receipt of a run from `n` consumes a commitment to sequence number `n + i`. -/
theorem trace_nullifier (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H dom p n s os = some (rs, s') →
      ∀ (i : Nat) (r : Receipt), rs[i]? = some r → ∃ si, r.nullifier = H (n + i, si) := by
  induction os with
  | nil =>
    intro n s s' rs h i r hr
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons x os ih =>
    intro n s s' rs h i r hr
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', _, ht, rfl⟩ := trace_cons_inv h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      exact ⟨s, by rw [← hr]; rfl⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hr
      obtain ⟨si, hsi⟩ := ih (n + 1) s1 s' rs' ht k r hr
      exact ⟨si, by rw [hsi, show n + 1 + k = n + (k + 1) by omega]⟩

/-- **Linearity.** Each receipt consumes exactly the commitment its predecessor created. -/
theorem trace_linear (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H dom p n s os = some (rs, s') →
      ∀ (i : Nat) (r r' : Receipt), rs[i]? = some r → rs[i + 1]? = some r' →
        r.commitment = r'.nullifier := by
  induction os with
  | nil =>
    intro n s s' rs h i r r' hr _
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons x os ih =>
    intro n s s' rs h i r r' hr hr'
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', _, ht, rfl⟩ := trace_cons_inv h
    simp only [List.getElem?_cons_succ] at hr'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      cases os with
      | nil =>
        simp only [trace, Option.some.injEq, Prod.mk.injEq] at ht
        rw [← ht.1] at hr'
        cases hr'
      | cons x2 os2 =>
        obtain ⟨c2, o2⟩ := x2
        obtain ⟨_, _, _, _, _, rfl⟩ := trace_cons_inv ht
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
        rw [← hr, ← hr']
    | succ k =>
      simp only [List.getElem?_cons_succ] at hr
      exact ih (n + 1) s1 s' rs' ht k r r' hr hr'

/-- **No double spend.** Two different receipts of one ordered run that consume the same
commitment exhibit a collision of the commitment. -/
theorem trace_no_double_spend (H : Nat × B.State → Digest50) (dom : OrderingDomain)
    (p : B.Params) (os : List B.Call)
    (n : Nat) (s s' : B.State) (rs : List Receipt) (h : B.trace H dom p n s os = some (rs, s'))
    (i j : Nat) (hij : i ≠ j) (ri rj : Receipt) (hi : rs[i]? = some ri) (hj : rs[j]? = some rj)
    (heq : ri.nullifier = rj.nullifier) : Nonempty (HashCollisionWitness H) := by
  obtain ⟨si, hsi⟩ := trace_nullifier H dom p os n s s' rs h i ri hi
  obtain ⟨sj, hsj⟩ := trace_nullifier H dom p os n s s' rs h j rj hj
  refine ⟨⟨(n + i, si), (n + j, sj), fun e => ?_, by rw [← hsi, ← hsj, heq]⟩⟩
  have := congrArg Prod.fst e
  simp only at this
  omega

/-- The deltas of all receipts, in order. -/
def receiptDeltas : List Receipt → DeltaVec
  | [] => []
  | r :: rs => r.deltas ++ receiptDeltas rs

/-- The receipts of an ordered run carry exactly the run's conservation deltas. -/
theorem trace_run (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H dom p n s os = some (rs, s') →
      B.run p s os = some (s', receiptDeltas rs) := by
  induction os with
  | nil =>
    intro n s s' rs h
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    rfl
  | cons x os ih =>
    intro n s s' rs h
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', hs, ht, rfl⟩ := trace_cons_inv h
    simp only [run, hs, ih (n + 1) s1 s' rs' ht, receiptDeltas]

/-! ### The journal: accepted and refused calls alike -/

variable (B)

/-- One call against the state with sequence number `n`: the next sequence number and state, the
deltas, and the entry recorded. A refused call advances nothing. -/
def exec (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params) (n : Nat)
    (s : B.State) (x : B.Call) : (Nat × B.State) × DeltaVec × JournalEntry B.Refusal :=
  match B.step x.1 p s x.2 with
  | .accepted a => ((n + 1, a.1), a.2, .accepted ⟨H (n, s), H (n + 1, a.1), a.2, dom⟩)
  | .refused r => ((n, s), [], .refused ⟨H (n, s), x.1.caller, x.1.verifiedEra, r⟩)

/-- Every call of a list, in order, each against the state the previous one left. -/
def journal (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params) :
    Nat → B.State → List B.Call → List (JournalEntry B.Refusal) × (Nat × B.State)
  | n, s, [] => ([], (n, s))
  | n, s, x :: xs =>
    let r := B.exec H dom p n s x
    let rest := journal H dom p r.1.1 r.1.2 xs
    (r.2.2 :: rest.1, rest.2)

variable {B}

/-- **A refusal changes nothing and is recorded.** The committed state and its sequence number
are as before, no delta is emitted, and the entry is the `RefusalReceipt` of the reason at the
commitment of the unchanged state. -/
theorem exec_refused (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (n : Nat) (s : B.State) (x : B.Call) (r : B.Refusal) (h : B.step x.1 p s x.2 = .refused r) :
    B.exec H dom p n s x =
      ((n, s), [], .refused ⟨H (n, s), x.1.caller, x.1.verifiedEra, r⟩) := by
  simp [exec, h]

theorem exec_accepted (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (n : Nat) (s s1 : B.State) (d : DeltaVec) (x : B.Call)
    (h : B.step x.1 p s x.2 = .accepted (s1, d)) :
    B.exec H dom p n s x = ((n + 1, s1), d, .accepted ⟨H (n, s), H (n + 1, s1), d, dom⟩) := by
  simp [exec, h]

/-- The state `exec` leaves is `next`. -/
theorem exec_state (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params) (n : Nat)
    (s : B.State) (x : B.Call) : (B.exec H dom p n s x).1.2 = B.next p x s := by
  unfold exec next stepNext
  cases B.step x.1 p s x.2 <;> rfl

/-- The journal ends in the state `fold` computes: refused calls are skipped, not fatal. -/
theorem journal_state (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params) :
    ∀ (xs : List B.Call) (n : Nat) (s : B.State),
      (B.journal H dom p n s xs).2.2 = B.fold p s xs
  | [], _, _ => rfl
  | x :: xs, n, s => by
    simp only [journal, fold_cons]
    rw [journal_state H dom p xs, exec_state]

/-- The journal has one entry per call. -/
theorem journal_length (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params) :
    ∀ (xs : List B.Call) (n : Nat) (s : B.State), (B.journal H dom p n s xs).1.length = xs.length
  | [], _, _ => rfl
  | x :: xs, n, s => by
    simp only [journal, List.length_cons, journal_length H dom p xs]

/-- `(n, s, x)` checks the refusal receipt `rr`: `s` at sequence number `n` has the receipt's
commitment, the call has the receipt's caller and era, and the step refuses it for the receipt's
reason. -/
def RefusalReceipt.Checks (H : Nat × B.State → Digest50) (p : B.Params)
    (rr : RefusalReceipt B.Refusal) (n : Nat) (s : B.State) (x : B.Call) : Prop :=
  H (n, s) = rr.commit ∧ x.1.caller = rr.caller ∧ x.1.verifiedEra = rr.era ∧
    B.step x.1 p s x.2 = .refused rr.reason

/-- The refusal `exec` records checks against the state and call it was recorded for. -/
theorem exec_refused_checks (H : Nat × B.State → Digest50) (p : B.Params) (n : Nat) (s : B.State)
    (x : B.Call) (r : B.Refusal) (h : B.step x.1 p s x.2 = .refused r) :
    RefusalReceipt.Checks H p ⟨H (n, s), x.1.caller, x.1.verifiedEra, r⟩ n s x :=
  ⟨rfl, rfl, rfl, h⟩

/-- **A refusal receipt binds the state it was refused at.** Two checks of one receipt are at
the same sequence number and state, or they exhibit a collision of the commitment. -/
theorem refusal_binding (H : Nat × B.State → Digest50) (p : B.Params)
    (rr : RefusalReceipt B.Refusal) (n₁ n₂ : Nat) (s₁ s₂ : B.State) (x₁ x₂ : B.Call)
    (h₁ : RefusalReceipt.Checks H p rr n₁ s₁ x₁) (h₂ : RefusalReceipt.Checks H p rr n₂ s₂ x₂) :
    (n₁, s₁) = (n₂, s₂) ∨ Nonempty (HashCollisionWitness H) := by
  by_cases he : (n₁, s₁) = (n₂, s₂)
  · exact .inl he
  · exact .inr ⟨⟨(n₁, s₁), (n₂, s₂), he, h₁.1.trans h₂.1.symm⟩⟩

/-- A receipt checked for one reason is not a receipt for another: the step is a function. -/
theorem refusal_reason_unique (p : B.Params) (s : B.State) (x : B.Call) (r₁ r₂ : B.Refusal)
    (h₁ : B.step x.1 p s x.2 = .refused r₁) (h₂ : B.step x.1 p s x.2 = .refused r₂) : r₁ = r₂ :=
  StepOutcome.refused.inj (h₁.symm.trans h₂)

end BushelSpec


/-! ## When a joint leg needs an anchor -/

/-- A public leg needs an anchor when its operation is ordered and either its caller is outside
the bonded cohort of the instance or the operation reads the verified era. All three are read
off the bushel and the call. -/
def PubLeg.needsAnchor (l : PubLeg) : Bool :=
  !l.B.confluent.isConfluent l.o &&
    (!(l.B.cohort l.p l.s).contains l.c.caller || l.B.era.readsEra l.o)

/-- A private leg consumes a commitment and shows neither its cohort nor its operation, so
nothing exempts it. -/
def LegBody.needsAnchor : LegBody → Bool
  | .pub l => l.needsAnchor
  | .priv _ => true

def Leg.needsAnchor (l : Leg) : Bool := l.body.needsAnchor

/-- The number of legs of a joint that need an anchor. -/
def MixedJoint.anchorTouches (j : MixedJoint) : Nat := j.countP Leg.needsAnchor

/-- A joint of public legs, each coordination-free or else a call from inside the cohort that
reads no deadline, needs no anchor. -/
theorem MixedJoint.anchorTouches_eq_zero (j : MixedJoint)
    (h : ∀ l ∈ j, ∃ pl, l.body = .pub pl ∧
      (pl.B.confluent.isConfluent pl.o = true ∨
        ((pl.B.cohort pl.p pl.s).contains pl.c.caller = true ∧ pl.B.era.readsEra pl.o = false))) :
    MixedJoint.anchorTouches j = 0 := by
  unfold MixedJoint.anchorTouches
  rw [List.countP_eq_zero]
  intro l hl
  obtain ⟨pl, hb, hc⟩ := h l hl
  rcases hc with e | ⟨e₁, e₂⟩
  · simp [Leg.needsAnchor, LegBody.needsAnchor, PubLeg.needsAnchor, hb, e]
  · have e₁' : pl.c.caller ∈ pl.B.cohort pl.p pl.s := by simpa using e₁
    simp [Leg.needsAnchor, LegBody.needsAnchor, PubLeg.needsAnchor, hb, e₁', e₂]

/-- A stranger's ordered call needs an anchor, whatever else is true of it. -/
theorem PubLeg.needsAnchor_of_stranger (l : PubLeg)
    (hord : l.B.confluent.isConfluent l.o = false)
    (hout : (l.B.cohort l.p l.s).contains l.c.caller = false) : l.needsAnchor = true := by
  have hout' : ¬ l.c.caller ∈ l.B.cohort l.p l.s := by simpa using hout
  simp [PubLeg.needsAnchor, hord, hout']

/-- An ordered call that reads a deadline needs an anchor, even from inside the cohort. -/
theorem PubLeg.needsAnchor_of_deadline (l : PubLeg)
    (hord : l.B.confluent.isConfluent l.o = false) (hera : l.B.era.readsEra l.o = true) :
    l.needsAnchor = true := by
  simp [PubLeg.needsAnchor, hord, hera]

end PanZk.Bushel
