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
  leg needs one unless it is a leg of a bonded cohort that every member signed
  (`LegBody.peer`, `CohortWitness.unanimous`).
* **Off-spine sessions.** A run traced under `OrderingDomain.localPeer` touches no anchor
  (`session_zero_spine_touches`), whatever its length. It folds into one `settlement` receipt
  that consumes the commitment the session started from, creates the one it ended in and carries
  exactly the deltas of the run (`settlement_run`, `settlement_chains`), so a session costs the
  anchor one touch (`session_settles_in_one_touch`). A claim made from an earlier point of the
  session is a prefix of the later chain (`stale_exit_is_prefix`).
* **Exclusivity inside a cohort.** Two receipts that every member signed cannot fork while one
  member signs at most one successor of each commitment (`one_honest_member_excludes_forks`); a
  fork is signed twice by every member (`fork_convicts_every_member`). A quorum short of
  unanimity gives neither (`partial_quorum_forks_without_culprit`).
* **Membranes.** `BushelSpec.capture` is the step with the parameters and the state already
  applied and the call left open; filling it gives the receipt of the one-call session
  (`capture_fill_is_trace`) and shows the counterparty a commitment, not the state. -/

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

/-- The `(seq, state)` pairs committed to by an accepted `trace`. -/
def traceStates (p : B.Params) : Nat → B.State → List B.Call → List (Nat × B.State)
  | _, _, [] => []
  | n, s, x :: os =>
    match B.step? x.1 p s x.2 with
    | some (s1, _) => (n, s) :: traceStates p (n + 1) s1 os
    | none => []

/-- The `i`-th receipt of a run from `n` consumes a commitment to sequence number `n + i` from
`traceStates`. -/
theorem trace_nullifier (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H dom p n s os = some (rs, s') →
      ∀ (i : Nat) (r : Receipt), rs[i]? = some r →
        ∃ si, (n + i, si) ∈ B.traceStates p n s os ∧ r.nullifier = H (n + i, si) := by
  induction os with
  | nil =>
    intro n s s' rs h i r hr
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons x os ih =>
    intro n s s' rs h i r hr
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', hs, ht, rfl⟩ := trace_cons_inv h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      exact ⟨s, by simp [traceStates, hs], by rw [← hr]; rfl⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hr
      obtain ⟨si, hmem, hsi⟩ := ih (n + 1) s1 s' rs' ht k r hr
      refine ⟨si, ?_, by rw [hsi, show n + 1 + k = n + (k + 1) by omega]⟩
      simp only [traceStates, hs, List.mem_cons]
      exact .inr (by simpa [show n + 1 + k = n + (k + 1) by omega] using hmem)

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
commitment exhibit a collision among the `(seq, state)` inputs committed along that run. -/
theorem trace_no_double_spend (H : Nat × B.State → Digest50) (dom : OrderingDomain)
    (p : B.Params) (os : List B.Call)
    (n : Nat) (s s' : B.State) (rs : List Receipt) (h : B.trace H dom p n s os = some (rs, s'))
    (i j : Nat) (hij : i ≠ j) (ri rj : Receipt) (hi : rs[i]? = some ri) (hj : rs[j]? = some rj)
    (heq : ri.nullifier = rj.nullifier) : Dsig.CollisionIn H (B.traceStates p n s os) := by
  obtain ⟨si, hmi, hsi⟩ := trace_nullifier H dom p os n s s' rs h i ri hi
  obtain ⟨sj, hmj, hsj⟩ := trace_nullifier H dom p os n s s' rs h j rj hj
  refine ⟨(n + i, si), hmi, (n + j, sj), hmj, fun e => ?_, by rw [← hsi, ← hsj, heq]⟩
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
the same sequence number and state, or those two `(seq, state)` pairs collide under `H`. -/
theorem refusal_binding (H : Nat × B.State → Digest50) (p : B.Params)
    (rr : RefusalReceipt B.Refusal) (n₁ n₂ : Nat) (s₁ s₂ : B.State) (x₁ x₂ : B.Call)
    (h₁ : RefusalReceipt.Checks H p rr n₁ s₁ x₁) (h₂ : RefusalReceipt.Checks H p rr n₂ s₂ x₂) :
    (n₁, s₁) = (n₂, s₂) ∨ Dsig.CollisionIn H [(n₁, s₁), (n₂, s₂)] :=
  Dsig.eq_or_collisionIn_pair (h₁.1.trans h₂.1.symm)

/-- A receipt checked for one reason is not a receipt for another: the step is a function. -/
theorem refusal_reason_unique (p : B.Params) (s : B.State) (x : B.Call) (r₁ r₂ : B.Refusal)
    (h₁ : B.step x.1 p s x.2 = .refused r₁) (h₂ : B.step x.1 p s x.2 = .refused r₂) : r₁ = r₂ :=
  StepOutcome.refused.inj (h₁.symm.trans h₂)

end BushelSpec


/-! ## Replaying a mixed joint with the private inputs available -/

/-- Receiver input, before running the step. The receiver supplies the class,
commitment function and expected target for the leg. We need a decision
procedure for its pre-invariant, not evidence that the invariant holds. -/
structure LegReplay where
  B : BushelSpec
  H : B.State → Digest50
  p : B.Params
  self : Target
  c : AuthCtx
  s : B.State
  o : B.Op
  invariant : Decidable (B.Inv p s)

/-- Replay under a second live context only after comparing authority and
checking that the operation does not inspect the era. -/
def LegReplay.canReuse (x : LegReplay) (c' : AuthCtx) : Bool :=
  !x.B.era.readsEra x.o && x.c.sameAuthorityB c'

theorem LegReplay.reuse_step (x : LegReplay) (c' : AuthCtx) (ok : x.canReuse c' = true) :
    x.B.step x.c x.p x.s x.o = x.B.step c' x.p x.s x.o := by
  simp only [canReuse, Bool.and_eq_true, Bool.not_eq_true', AuthCtx.sameAuthorityB_iff] at ok
  exact x.B.era.indep _ _ _ _ _ ok.1 ok.2

/-- Both commitments and the entire signed delta vector must match the
self-bound dispatch. Refusals have no opening. -/
def LegReplay.check (x : LegReplay) (l : PrivLeg) : Bool :=
  @decide _ x.invariant && decide (x.H x.s = l.before) &&
    (x.B.stepOn x.self x.c x.p x.s x.o).any fun r =>
      decide (r.2 = l.deltas ∧ x.H r.1 = l.after)

theorem LegReplay.checked {x : LegReplay} {l : PrivLeg} (ok : x.check l = true) :
    x.c.target = x.self ∧ x.B.Inv x.p x.s ∧ PrivLeg.Opens x.B x.H x.p l x.c x.s x.o := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨inv, pre⟩, result⟩ := ok
  unfold BushelSpec.stepOn at result
  split at result
  · rename_i self
    cases h : x.B.step? x.c x.p x.s x.o with
    | none => rw [h] at result; cases result
    | some pair =>
      obtain ⟨t, ds⟩ := pair
      rw [h] at result
      have e : ds = l.deltas ∧ x.H t = l.after := of_decide_eq_true result
      obtain ⟨rfl, post⟩ := e
      exact ⟨self, inv, pre, t, x.B.step?_eq_some.mp h, post⟩
  · cases result

/-- A successful opening is reusable at the new verified context only
after both the authority and era checks pass. -/
theorem LegReplay.reuse_opening {x : LegReplay} {l : PrivLeg} {other : AuthCtx}
    (ok : x.check l = true) (reuse : x.canReuse other = true) :
    other.target = x.self ∧ PrivLeg.Opens x.B x.H x.p l other x.s x.o := by
  obtain ⟨target, _, pre, t, step, post⟩ := checked ok
  rw [reuse_step x other reuse] at step
  simp only [canReuse, Bool.and_eq_true, AuthCtx.sameAuthorityB_iff] at reuse
  have same := reuse.2
  exact ⟨same.2.2.1.symm.trans target, pre, t, step, post⟩

theorem LegReplay.preserves {x : LegReplay} {l : PrivLeg} (ok : x.check l = true) :
    ∃ t, x.B.step x.c x.p x.s x.o = .accepted (t, l.deltas) ∧ x.H t = l.after ∧ x.B.Inv x.p t :=
  privLeg_inv _ _ _ _ _ _ _ (checked ok).2.2 (checked ok).2.1

def LegReplay.checkPeer (x : LegReplay) (l : PrivLeg) (w : CohortWitness) : Bool :=
  x.check l && (decide (x.B.cohort x.p x.s = w.cohort) && w.unanimous)

theorem LegReplay.checkedPeer {x : LegReplay} {l : PrivLeg} {w : CohortWitness}
    (ok : x.checkPeer l w = true) :
    PrivLeg.OpensBonded x.B x.H x.p l w x.c x.s x.o ∧ w.unanimous = true := by
  simp only [checkPeer, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨⟨(checked ok.1).2.2, ok.2.1⟩, ok.2.2⟩

theorem LegReplay.peer_signers {x : LegReplay} {l : PrivLeg} {w : CohortWitness}
    (ok : x.checkPeer l w = true) :
    x.B.cohort x.p x.s ≠ [] ∧ ∀ m ∈ x.B.cohort x.p x.s, m ∈ w.cosigners :=
  peerLeg_signed_by_cohort _ _ _ _ _ _ _ _ (checkedPeer ok).1 (checkedPeer ok).2

/-- Pair each statement with its own replay input. A public leg already
contains its call. No private or peer leg can omit the input. -/
def Leg.checkReplay (l : Leg) (input : Option LegReplay) : Bool :=
  match l.body, input with
  | .pub pl, none => (pl.B.step? pl.c pl.p pl.s pl.o).isSome
  | .priv pl, some x => x.check pl
  | .peer pl w, some x => x.checkPeer pl w
  | _, _ => false

theorem Leg.valid_of_replay {l : Leg} {input : Option LegReplay}
    (ok : l.checkReplay input = true) : LegValid l := by
  obtain ⟨owner, vk, body⟩ := l
  cases body with
  | pub pl =>
    cases input with
    | some => cases ok
    | none =>
      have someStep : (pl.B.step? pl.c pl.p pl.s pl.o).isSome = true := ok
      obtain ⟨⟨t, ds⟩, h⟩ := Option.isSome_iff_exists.mp someStep
      exact ⟨t, ds, pl.B.step?_eq_some.mp h⟩
  | priv pl =>
    cases input with
    | none => cases ok
    | some x =>
      obtain ⟨self, inv, opens⟩ := LegReplay.checked (x := x) (l := pl) ok
      exact ⟨⟨x.B, x.H, x.p, x.self, x.c, x.s, x.o, self, inv, opens⟩⟩
  | peer pl w =>
    cases input with
    | none => cases ok
    | some x =>
      change x.checkPeer pl w = true at ok
      have checked := LegReplay.checkedPeer ok
      simp only [LegReplay.checkPeer, Bool.and_eq_true] at ok
      have basic := LegReplay.checked ok.1
      exact ⟨checked.2, ⟨x.B, x.H, x.p, x.self, x.c, x.s, x.o,
        basic.1, basic.2.1, checked.1.1⟩, checked.1.2⟩

def MixedJoint.checkReplay (xs : List (Leg × Option LegReplay)) : Bool :=
  (xs.all fun e => e.1.checkReplay e.2) && MixedJoint.commitsB (xs.map Prod.fst)

theorem MixedJoint.valid_of_replay {xs : List (Leg × Option LegReplay)}
    (ok : MixedJoint.checkReplay xs = true) : MixedJoint.ValidJoint (xs.map Prod.fst) := by
  simp only [MixedJoint.checkReplay, Bool.and_eq_true] at ok
  obtain ⟨legs, bal⟩ := ok
  refine ⟨(MixedJoint.commitsB_iff _).mp bal, fun l mem => ?_⟩
  obtain ⟨e, belongs, rfl⟩ := List.mem_map.mp mem
  exact Leg.valid_of_replay (List.all_eq_true.mp legs e belongs)

theorem MixedJoint.replay_conserves {xs : List (Leg × Option LegReplay)}
    (ok : MixedJoint.checkReplay xs = true) (n : Nat) (owners : ∀ l ∈ xs.map Prod.fst, l.owner < n)
    (h : Holdings) (a : AssetId) :
    ∃ es, MixedJoint.entries? (xs.map Prod.fst) = some es ∧ total (settle h es) a n = total h a n :=
  MixedJoint.commit_conserves _ n owners
    (MixedJoint.validJoint_implies_commits (MixedJoint.valid_of_replay ok)) h a

/-! ## When a joint leg needs an anchor -/

/-- A public leg needs an anchor when its operation is ordered and either its caller is outside
the bonded cohort of the instance or the operation reads the verified era. All three are read
off the bushel and the call. -/
def PubLeg.needsAnchor (l : PubLeg) : Bool :=
  !l.B.confluent.isConfluent l.o &&
    (!(l.B.cohort l.p l.s).contains l.c.caller || l.B.era.readsEra l.o)

/-- A private leg consumes a commitment and shows neither its cohort nor its operation, so
nothing exempts it. A leg of a bonded cohort is exempt exactly when every member signed it:
agreement inside the cohort is all a step confined to the cohort needs. -/
def LegBody.needsAnchor : LegBody → Bool
  | .pub l => l.needsAnchor
  | .priv _ => true
  | .peer _ w => !w.unanimous

def Leg.needsAnchor (l : Leg) : Bool := l.body.needsAnchor

/-- The number of legs of a joint that need an anchor. -/
def MixedJoint.anchorTouches (j : MixedJoint) : Nat := j.countP Leg.needsAnchor

/-- A joint needs no anchor when each leg is a public leg that is coordination-free or a call
from inside the cohort that reads no deadline, or a bonded leg every member of its cohort
signed. -/
theorem MixedJoint.anchorTouches_eq_zero (j : MixedJoint)
    (h : ∀ l ∈ j,
      (∃ pl, l.body = .pub pl ∧
        (pl.B.confluent.isConfluent pl.o = true ∨
          ((pl.B.cohort pl.p pl.s).contains pl.c.caller = true ∧
            pl.B.era.readsEra pl.o = false))) ∨
      ∃ pl w, l.body = .peer pl w ∧ w.unanimous = true) :
    MixedJoint.anchorTouches j = 0 := by
  unfold MixedJoint.anchorTouches
  rw [List.countP_eq_zero]
  intro l hl
  rcases h l hl with ⟨pl, hb, hc⟩ | ⟨pl, w, hb, hu⟩
  · rcases hc with e | ⟨e₁, e₂⟩
    · simp [Leg.needsAnchor, LegBody.needsAnchor, PubLeg.needsAnchor, hb, e]
    · have e₁' : pl.c.caller ∈ pl.B.cohort pl.p pl.s := by simpa using e₁
      simp [Leg.needsAnchor, LegBody.needsAnchor, PubLeg.needsAnchor, hb, e₁', e₂]
  · simp [Leg.needsAnchor, LegBody.needsAnchor, hb, hu]

/-- A plain private leg needs an anchor, whoever made it. -/
theorem LegBody.needsAnchor_priv (l : PrivLeg) : (LegBody.priv l).needsAnchor = true := rfl

/-- A bonded leg one member did not sign needs an anchor. -/
theorem LegBody.needsAnchor_of_missing_signer (l : PrivLeg) (w : CohortWitness)
    (m : PrincipalId) (hm : m ∈ w.cohort) (hno : m ∉ w.cosigners) :
    (LegBody.peer l w).needsAnchor = true := by
  cases hu : w.unanimous with
  | false => simp [LegBody.needsAnchor, hu]
  | true => exact absurd ((CohortWitness.unanimous_mem hu).2 m hm) hno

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

/-! ## Off-spine sessions of a bonded cohort -/

/-- A receipt touches an anchor when its domain is not the owner's own log. -/
def Receipt.touchesSpine (r : Receipt) : Bool := r.domain != .localPeer

/-- The number of receipts of a chain that touch an anchor. -/
def spineTouches (rs : List Receipt) : Nat := rs.countP Receipt.touchesSpine

namespace BushelSpec

variable {B : BushelSpec}

theorem trace_cons_intro {H : Nat × B.State → Digest50} {dom : OrderingDomain} {p : B.Params}
    {n : Nat} {s s1 s' : B.State} {c : AuthCtx} {o : B.Op} {os : List B.Call} {d : DeltaVec}
    {rs' : List Receipt} (hs : B.step? c p s o = some (s1, d))
    (ht : B.trace H dom p (n + 1) s1 os = some (rs', s')) :
    B.trace H dom p n s ((c, o) :: os) = some (⟨H (n, s), H (n + 1, s1), d, dom⟩ :: rs', s') := by
  simp only [trace, hs, ht]

/-- Every receipt of a run is on the domain the run was traced under. -/
theorem trace_domain (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H dom p n s os = some (rs, s') →
      ∀ r ∈ rs, r.domain = dom := by
  induction os with
  | nil =>
    intro n s s' rs h r hr
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons x os ih =>
    intro n s s' rs h r hr
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', _, ht, rfl⟩ := trace_cons_inv h
    rcases List.mem_cons.mp hr with rfl | hm
    · rfl
    · exact ih (n + 1) s1 s' rs' ht r hm

/-- A run has one receipt per call. -/
theorem trace_length (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H dom p n s os = some (rs, s') →
      rs.length = os.length := by
  induction os with
  | nil =>
    intro n s s' rs h
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | cons x os ih =>
    intro n s s' rs h
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', _, ht, rfl⟩ := trace_cons_inv h
    simp only [List.length_cons, ih (n + 1) s1 s' rs' ht]

/-- **An off-spine session touches no anchor.** A run of any length traced under the cohort's
own log has no receipt on any other domain. -/
theorem session_zero_spine_touches (H : Nat × B.State → Digest50) (p : B.Params)
    (os : List B.Call) (n : Nat) (s s' : B.State) (rs : List Receipt)
    (h : B.trace H .localPeer p n s os = some (rs, s')) : spineTouches rs = 0 := by
  unfold spineTouches
  rw [List.countP_eq_zero]
  intro r hr
  simp [Receipt.touchesSpine, trace_domain H _ p os n s s' rs h r hr]

/-- A run of two parts is the run of the first followed by the run of the second from where the
first ended. -/
theorem trace_append_inv (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os₁ os₂ : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt),
      B.trace H dom p n s (os₁ ++ os₂) = some (rs, s') →
      ∃ rs₁ s₁ rs₂, B.trace H dom p n s os₁ = some (rs₁, s₁) ∧
        B.trace H dom p (n + os₁.length) s₁ os₂ = some (rs₂, s') ∧ rs = rs₁ ++ rs₂ := by
  induction os₁ with
  | nil =>
    intro n s s' rs h
    exact ⟨[], s, rs, rfl, h, rfl⟩
  | cons x os ih =>
    intro n s s' rs h
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', hs, ht, rfl⟩ := trace_cons_inv (os := os ++ os₂) h
    obtain ⟨rs₁, s₁, rs₂, h₁, h₂, rfl⟩ := ih (n + 1) s1 s' rs' ht
    refine ⟨_, s₁, rs₂, trace_cons_intro hs h₁, ?_, rfl⟩
    rw [List.length_cons, show n + (os.length + 1) = n + 1 + os.length by omega]
    exact h₂

/-- **A stale exit is a prefix.** The chain of an earlier point of a session is an initial
segment of the chain of any later point, so the longer chain contains everything the shorter
one claims. -/
theorem stale_exit_is_prefix (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os₁ os₂ : List B.Call) (n : Nat) (s s' : B.State) (rs : List Receipt)
    (h : B.trace H dom p n s (os₁ ++ os₂) = some (rs, s')) :
    ∃ rs₁ s₁, B.trace H dom p n s os₁ = some (rs₁, s₁) ∧ rs₁ <+: rs ∧ rs₁.length ≤ rs.length := by
  obtain ⟨rs₁, s₁, rs₂, h₁, _, rfl⟩ := trace_append_inv H dom p os₁ os₂ n s s' rs h
  exact ⟨rs₁, s₁, h₁, List.prefix_append rs₁ rs₂, by simp⟩

/-- The first receipt of a run consumes the commitment the run started from. -/
theorem trace_head_nullifier (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) (n : Nat) (s s' : B.State) (rs : List Receipt)
    (h : B.trace H dom p n s os = some (rs, s')) (r : Receipt) (hr : rs.head? = some r) :
    r.nullifier = H (n, s) := by
  cases os with
  | nil =>
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons x os =>
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', _, _, rfl⟩ := trace_cons_inv h
    simp only [List.head?_cons, Option.some.injEq] at hr
    rw [← hr]

/-- The last receipt of a run creates the commitment of the state the run ended in. -/
theorem trace_last_commitment (H : Nat × B.State → Digest50) (dom : OrderingDomain)
    (p : B.Params) (os : List B.Call) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H dom p n s os = some (rs, s') →
      ∀ r, rs.getLast? = some r → r.commitment = H (n + rs.length, s') := by
  induction os with
  | nil =>
    intro n s s' rs h r hr
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons x os ih =>
    intro n s s' rs h r hr
    obtain ⟨c, o⟩ := x
    obtain ⟨s1, d, rs', _, ht, rfl⟩ := trace_cons_inv h
    cases rs' with
    | nil =>
      cases os with
      | nil =>
        simp only [trace, Option.some.injEq, Prod.mk.injEq] at ht
        simp only [List.getLast?_singleton, Option.some.injEq] at hr
        rw [← hr, ← ht.2]
        rfl
      | cons x2 os2 =>
        obtain ⟨c2, o2⟩ := x2
        obtain ⟨_, _, _, _, _, e⟩ := trace_cons_inv ht
        cases e
    | cons r2 rs2 =>
      rw [List.getLast?_cons_cons] at hr
      have := ih (n + 1) s1 s' (r2 :: rs2) ht r hr
      rw [this, List.length_cons, List.length_cons, List.length_cons]
      congr 2
      omega

/-- The receipt a session folds into: it consumes the commitment the session started from,
creates the commitment of the state it ended in, and carries every delta, on the domain that
settles it. -/
def settlement (H : Nat × B.State → Digest50) (dom : OrderingDomain) (n : Nat) (s s' : B.State)
    (rs : List Receipt) : Receipt :=
  ⟨H (n, s), H (n + rs.length, s'), receiptDeltas rs, dom⟩

/-- **The settlement carries exactly the session's deltas.** Running the calls of the session
from its first state ends in its last state with the deltas of the settlement receipt. -/
theorem settlement_run (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) (n : Nat) (s s' : B.State) (rs : List Receipt)
    (h : B.trace H .localPeer p n s os = some (rs, s')) :
    B.run p s os = some (s', (settlement H dom n s s' rs).deltas) :=
  trace_run H .localPeer p os n s s' rs h

/-- **The settlement spans the chain.** It consumes what the first receipt of the session
consumed and creates what the last one created. -/
theorem settlement_chains (H : Nat × B.State → Digest50) (dom : OrderingDomain) (p : B.Params)
    (os : List B.Call) (n : Nat) (s s' : B.State) (rs : List Receipt)
    (h : B.trace H .localPeer p n s os = some (rs, s')) :
    (∀ r, rs.head? = some r → (settlement H dom n s s' rs).nullifier = r.nullifier) ∧
      ∀ r, rs.getLast? = some r → (settlement H dom n s s' rs).commitment = r.commitment :=
  ⟨fun r hr => (trace_head_nullifier H _ p os n s s' rs h r hr).symm,
    fun r hr => (trace_last_commitment H _ p os n s s' rs h r hr).symm⟩

/-- **A session costs its anchor one touch.** The chain of the session followed by its
settlement on any domain other than the cohort's own log touches an anchor once, however many
steps the session had. -/
theorem session_settles_in_one_touch (H : Nat × B.State → Digest50) (dom : OrderingDomain)
    (hdom : dom ≠ .localPeer) (p : B.Params) (os : List B.Call) (n : Nat) (s s' : B.State)
    (rs : List Receipt) (h : B.trace H .localPeer p n s os = some (rs, s')) :
    spineTouches (rs ++ [settlement H dom n s s' rs]) = 1 := by
  have h0 := session_zero_spine_touches H p os n s s' rs h
  unfold spineTouches at h0 ⊢
  rw [List.countP_append, h0]
  simp [Receipt.touchesSpine, settlement, hdom]

/-- The settlement of the cohort's own log touches nothing either: a session can be folded and
kept, and settled later. -/
theorem local_settlement_untouched (H : Nat × B.State → Digest50) (n : Nat) (s s' : B.State)
    (rs : List Receipt) : (settlement H .localPeer n s s' rs).touchesSpine = false := by
  simp [Receipt.touchesSpine, settlement]

/-! ### Membranes: the step with its state already applied -/

/-- What a peer hands its counterparty in place of its state: the commitment of the state, and
the step specialised to the parameters and the state, with the call left open. -/
structure Membrane (B : BushelSpec) where
  commit : Digest50
  fill : B.Call → Option (Digest50 × DeltaVec)

variable (B) in
/-- The membrane of the state `s` at sequence number `n`. -/
def capture (H : Nat × B.State → Digest50) (p : B.Params) (n : Nat) (s : B.State) : Membrane B :=
  ⟨H (n, s), fun x => (B.step? x.1 p s x.2).map fun r => (H (n + 1, r.1), r.2)⟩

/-- **Filling a membrane is the one-call session.** The commitment and deltas a filled membrane
returns are those of the receipt the call has in the cohort's own log. -/
theorem capture_fill_is_trace (H : Nat × B.State → Digest50) (p : B.Params) (n : Nat)
    (s : B.State) (x : B.Call) (com : Digest50) (ds : DeltaVec)
    (h : (B.capture H p n s).fill x = some (com, ds)) :
    ∃ s', B.trace H .localPeer p n s [x] =
      some ([⟨(B.capture H p n s).commit, com, ds, .localPeer⟩], s') := by
  obtain ⟨c, o⟩ := x
  simp only [capture] at h
  cases hs : B.step? c p s o with
  | none => simp [hs] at h
  | some r =>
    obtain ⟨s1, d⟩ := r
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s1, trace_cons_intro hs rfl⟩

/-- A membrane refuses exactly the calls the step refuses. -/
theorem capture_fill_none (H : Nat × B.State → Digest50) (p : B.Params) (n : Nat) (s : B.State)
    (x : B.Call) : (B.capture H p n s).fill x = none ↔ ∃ r, B.step x.1 p s x.2 = .refused r := by
  simp only [capture, Option.map_eq_none_iff]
  exact B.step?_eq_none

end BushelSpec

/-! ### Exclusivity inside a cohort -/

/-- A receipt with the principals who signed it. -/
structure Cosigned where
  receipt : Receipt
  signers : List PrincipalId

/-- Every member of the cohort signed the receipt. -/
def Cosigned.By (cohort : List PrincipalId) (a : Cosigned) : Prop := ∀ m ∈ cohort, m ∈ a.signers

/-- Two receipts fork: they consume one commitment and create different ones. -/
def Forks (a b : Cosigned) : Prop :=
  a.receipt.nullifier = b.receipt.nullifier ∧ a.receipt.commitment ≠ b.receipt.commitment

/-- Among the receipts of `pool`, `m` signed at most one successor of each commitment. -/
def SignsOnce (m : PrincipalId) (pool : List Cosigned) : Prop :=
  ∀ a ∈ pool, ∀ b ∈ pool, m ∈ a.signers → m ∈ b.signers →
    a.receipt.nullifier = b.receipt.nullifier → a.receipt.commitment = b.receipt.commitment

/-- **One member who signs once excludes every fork.** No two receipts signed by the whole
cohort fork while a single member signs at most one successor of each commitment. A member of
the cohort needs to trust nobody but itself, and no anchor. -/
theorem one_honest_member_excludes_forks (cohort : List PrincipalId) (pool : List Cosigned)
    (m : PrincipalId) (hm : m ∈ cohort) (hon : SignsOnce m pool) (a b : Cosigned)
    (ha : a ∈ pool) (hb : b ∈ pool) (ca : a.By cohort) (cb : b.By cohort) : ¬ Forks a b :=
  fun ⟨hn, hc⟩ => hc (hon a ha b hb (ca m hm) (cb m hm) hn)

/-- **A fork convicts the whole cohort.** Both receipts of a fork signed by the whole cohort
carry the signature of every member: the two receipts are the evidence. -/
theorem fork_convicts_every_member (cohort : List PrincipalId) (a b : Cosigned)
    (_hf : Forks a b) (ca : a.By cohort) (cb : b.By cohort) :
    ∀ m ∈ cohort, m ∈ a.signers ∧ m ∈ b.signers :=
  fun m hm => ⟨ca m hm, cb m hm⟩

/-- **Less than unanimity excludes nothing.** In a cohort of two, two receipts each signed by
one member fork on any two different commitments, and no principal signed both. -/
theorem partial_quorum_forks_without_culprit (n c₁ c₂ : Digest50) (hne : c₁ ≠ c₂) :
    ∃ a b : Cosigned, (∃ m ∈ [1#64, 2#64], m ∈ a.signers) ∧ (∃ m ∈ [1#64, 2#64], m ∈ b.signers) ∧
      Forks a b ∧ ∀ m, ¬ (m ∈ a.signers ∧ m ∈ b.signers) := by
  refine ⟨⟨⟨n, c₁, [], .localPeer⟩, [1#64]⟩, ⟨⟨n, c₂, [], .localPeer⟩, [2#64]⟩,
    ⟨1#64, by simp, by simp⟩, ⟨2#64, by simp, by simp⟩, ⟨rfl, hne⟩, ?_⟩
  intro m ⟨h1, h2⟩
  simp only [List.mem_singleton] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by decide)

end PanZk.Bushel
