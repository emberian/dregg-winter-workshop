import PanZk.Bushel.Spec

/-! # `PanZk.Bushel.Modality` — which operations need an order

An operation is `@confluent` or `@ordered` (`BushelSpec.modality`). The classification is a
proof obligation, not an annotation:

* `IConfluent B p C` says the operations in the class `C` are always accepted, emit no deltas,
  commute pairwise and are idempotent, at every state. `IConfluent.converge` is the consequence
  that makes them coordination-free: two replicas that have applied the same *set* of operations,
  in any order and with any repetition, are in the same state. No operation of such a class
  touches the global checkpoint (`spineTouches_confluent`).
* An ordered run is a chain of receipts (`BushelSpec.trace`): each consumes the commitment of the
  state it starts from (its nullifier), creates the commitment of the state it ends in, and carries
  its signed deltas. `trace_linear` is the chaining, `trace_run` says the receipts carry exactly
  the deltas of the run, and `trace_no_double_spend` says two receipts of one run with the same
  nullifier exhibit a collision of the commitment.
* A leg of a joint needs the checkpoint only when it is ordered and its counterparty is a
  stranger (`Leg.needsSpine`). -/

namespace PanZk.Bushel

set_option autoImplicit false

namespace BushelSpec

variable (B : BushelSpec)

/-- The state after `o`; a rejected operation leaves the state alone. -/
def next (p : B.Params) (o : B.Op) (s : B.State) : B.State :=
  match B.step p s o with
  | some r => r.1
  | none => s

/-- Apply operations left to right with `next`. -/
def fold (p : B.Params) (s : B.State) (os : List B.Op) : B.State :=
  os.foldl (fun s o => B.next p o s) s

@[simp] theorem fold_nil (p : B.Params) (s : B.State) : B.fold p s [] = s := rfl

theorem fold_cons (p : B.Params) (s : B.State) (a : B.Op) (l : List B.Op) :
    B.fold p s (a :: l) = B.fold p (B.next p a s) l := rfl

/-- The number of operations in a run that touch the global checkpoint. -/
def spineTouches (os : List B.Op) : Nat := os.countP fun o => B.modality o == .ordered

theorem spineTouches_confluent (os : List B.Op) (h : ∀ o ∈ os, B.modality o = .confluent) :
    B.spineTouches os = 0 := by
  unfold spineTouches
  rw [List.countP_eq_zero]
  intro o ho
  simp [h o ho]

end BushelSpec

/-- The operations in `C` are coordination-free at parameters `p`: always accepted with no
deltas, pairwise commuting, and idempotent. -/
structure IConfluent (B : BushelSpec) (p : B.Params) (C : B.Op → Prop) : Prop where
  enabled : ∀ s o, C o → ∃ s', B.step p s o = some (s', [])
  comm : ∀ s a b, C a → C b → B.next p a (B.next p b s) = B.next p b (B.next p a s)
  idem : ∀ s a, C a → B.next p a (B.next p a s) = B.next p a s

namespace IConfluent

variable {B : BushelSpec} {p : B.Params} {C : B.Op → Prop}

open Classical in
/-- Once `a` has been absorbed, later copies of `a` can be dropped. -/
theorem fold_filter (h : IConfluent B p C) {a : B.Op} (ha : C a) (l : List B.Op) :
    ∀ s, (∀ o ∈ l, C o) → B.next p a s = s →
      B.fold p s l = B.fold p s (l.filter fun o => decide (o ≠ a)) := by
  induction l with
  | nil => intro s _ _; rfl
  | cons b l ih =>
    intro s hl hs
    have hb : C b := hl b List.mem_cons_self
    have hl' : ∀ o ∈ l, C o := fun o ho => hl o (List.mem_cons_of_mem _ ho)
    by_cases hba : b = a
    · subst hba
      rw [List.filter_cons_of_neg (by simp), BushelSpec.fold_cons, hs]
      exact ih s hl' hs
    · rw [List.filter_cons_of_pos (by simpa using hba), BushelSpec.fold_cons,
        BushelSpec.fold_cons]
      exact ih _ hl' (by rw [h.comm s a b ha hb, hs])

open Classical in
/-- An operation that occurs in a run can be moved to its front. -/
theorem fold_front (h : IConfluent B p C) {a : B.Op} (ha : C a) (l : List B.Op) :
    ∀ s, (∀ o ∈ l, C o) → a ∈ l →
      B.fold p s l = B.fold p (B.next p a s) (l.filter fun o => decide (o ≠ a)) := by
  induction l with
  | nil => intro s _ hm; cases hm
  | cons b l ih =>
    intro s hl hm
    have hb : C b := hl b List.mem_cons_self
    have hl' : ∀ o ∈ l, C o := fun o ho => hl o (List.mem_cons_of_mem _ ho)
    by_cases hba : b = a
    · subst hba
      rw [List.filter_cons_of_neg (by simp), BushelSpec.fold_cons]
      exact h.fold_filter ha l _ hl' (h.idem s b hb)
    · have hm' : a ∈ l := by
        rcases List.mem_cons.mp hm with e | e
        · exact absurd e.symm hba
        · exact e
      rw [List.filter_cons_of_pos (by simpa using hba), BushelSpec.fold_cons,
        BushelSpec.fold_cons, ih _ hl' hm', h.comm s a b ha hb]

open Classical in
/-- **Convergence.** Runs of coordination-free operations that contain the same set of
operations end in the same state, whatever their order and multiplicities. -/
theorem converge (h : IConfluent B p C) (l₁ : List B.Op) :
    ∀ (l₂ : List B.Op) (s : B.State), (∀ o ∈ l₁, C o) → (∀ o ∈ l₂, C o) →
      (∀ o, o ∈ l₁ ↔ o ∈ l₂) → B.fold p s l₁ = B.fold p s l₂ := by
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
    have ha : C a := h1 a List.mem_cons_self
    have ht : ∀ o ∈ t, C o := fun o ho => h1 o (List.mem_cons_of_mem _ ho)
    by_cases hat : a ∈ t
    · have e : B.fold p s (a :: t) = B.fold p s t := by
        rw [BushelSpec.fold_cons, h.fold_front ha t s ht hat]
        exact h.fold_filter ha t _ ht (h.idem s a ha)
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

/-- A run of coordination-free operations is accepted, ends in `fold`, and moves no value. -/
theorem run_eq (h : IConfluent B p C) (l : List B.Op) :
    ∀ s, (∀ o ∈ l, C o) → B.run p s l = some (B.fold p s l, []) := by
  induction l with
  | nil => intro s _; rfl
  | cons a t ih =>
    intro s hl
    obtain ⟨s', hs'⟩ := h.enabled s a (hl a List.mem_cons_self)
    have hn : B.next p a s = s' := by simp [BushelSpec.next, hs']
    rw [BushelSpec.fold_cons, hn]
    simp only [BushelSpec.run, hs', ih s' fun o ho => hl o (List.mem_cons_of_mem _ ho),
      List.nil_append]

/-- Replicas that saw the same set of coordination-free operations agree on the whole result of
their runs. -/
theorem run_converge (h : IConfluent B p C) (l₁ l₂ : List B.Op) (s : B.State)
    (h1 : ∀ o ∈ l₁, C o) (h2 : ∀ o ∈ l₂, C o) (hset : ∀ o, o ∈ l₁ ↔ o ∈ l₂) :
    B.run p s l₁ = B.run p s l₂ := by
  rw [h.run_eq l₁ s h1, h.run_eq l₂ s h2, h.converge l₁ l₂ s h1 h2 hset]

end IConfluent

/-! ## Ordered runs: linear receipts -/

/-- What an ordered step publishes: the commitment it consumes, the commitment it creates, and
its signed deltas. -/
structure Receipt where
  nullifier : Digest50
  commitment : Digest50
  deltas : DeltaVec

namespace BushelSpec

variable (B : BushelSpec)

/-- The receipts of a run from sequence number `n`. The commitment `H` covers the sequence
number, so a state that recurs later is committed afresh. -/
def trace (H : Nat × B.State → Digest50) (p : B.Params) :
    Nat → B.State → List B.Op → Option (List Receipt × B.State)
  | _, s, [] => some ([], s)
  | n, s, o :: os =>
    match B.step p s o with
    | none => none
    | some (s1, d) =>
      match trace H p (n + 1) s1 os with
      | none => none
      | some (rs, s2) => some (⟨H (n, s), H (n + 1, s1), d⟩ :: rs, s2)

variable {B}

theorem trace_cons_inv {H : Nat × B.State → Digest50} {p : B.Params} {n : Nat} {s : B.State}
    {o : B.Op} {os : List B.Op} {rs : List Receipt} {s' : B.State}
    (h : B.trace H p n s (o :: os) = some (rs, s')) :
    ∃ s1 d rs', B.step p s o = some (s1, d) ∧ B.trace H p (n + 1) s1 os = some (rs', s') ∧
      rs = ⟨H (n, s), H (n + 1, s1), d⟩ :: rs' := by
  simp only [trace] at h
  cases hs : B.step p s o with
  | none => simp [hs] at h
  | some r =>
    obtain ⟨s1, d⟩ := r
    simp only [hs] at h
    cases ht : B.trace H p (n + 1) s1 os with
    | none => simp [ht] at h
    | some r2 =>
      obtain ⟨rs', s2⟩ := r2
      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨s1, d, rs', rfl, by rw [ht, h.2], h.1.symm⟩

/-- The `i`-th receipt of a run from `n` consumes a commitment to sequence number `n + i`. -/
theorem trace_nullifier (H : Nat × B.State → Digest50) (p : B.Params) (os : List B.Op) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H p n s os = some (rs, s') →
      ∀ (i : Nat) (r : Receipt), rs[i]? = some r → ∃ si, r.nullifier = H (n + i, si) := by
  induction os with
  | nil =>
    intro n s s' rs h i r hr
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons o os ih =>
    intro n s s' rs h i r hr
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
theorem trace_linear (H : Nat × B.State → Digest50) (p : B.Params) (os : List B.Op) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H p n s os = some (rs, s') →
      ∀ (i : Nat) (r r' : Receipt), rs[i]? = some r → rs[i + 1]? = some r' →
        r.commitment = r'.nullifier := by
  induction os with
  | nil =>
    intro n s s' rs h i r r' hr _
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hr
    cases hr
  | cons o os ih =>
    intro n s s' rs h i r r' hr hr'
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
      | cons o2 os2 =>
        obtain ⟨_, _, _, _, _, rfl⟩ := trace_cons_inv ht
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
        rw [← hr, ← hr']
    | succ k =>
      simp only [List.getElem?_cons_succ] at hr
      exact ih (n + 1) s1 s' rs' ht k r r' hr hr'

/-- **No double spend.** Two different receipts of one ordered run that consume the same
commitment exhibit a collision of the commitment. -/
theorem trace_no_double_spend (H : Nat × B.State → Digest50) (p : B.Params) (os : List B.Op)
    (n : Nat) (s s' : B.State) (rs : List Receipt) (h : B.trace H p n s os = some (rs, s'))
    (i j : Nat) (hij : i ≠ j) (ri rj : Receipt) (hi : rs[i]? = some ri) (hj : rs[j]? = some rj)
    (heq : ri.nullifier = rj.nullifier) : Nonempty (HashCollisionWitness H) := by
  obtain ⟨si, hsi⟩ := trace_nullifier H p os n s s' rs h i ri hi
  obtain ⟨sj, hsj⟩ := trace_nullifier H p os n s s' rs h j rj hj
  refine ⟨⟨(n + i, si), (n + j, sj), fun e => ?_, by rw [← hsi, ← hsj, heq]⟩⟩
  have := congrArg Prod.fst e
  simp only at this
  omega

/-- The deltas of all receipts, in order. -/
def receiptDeltas : List Receipt → DeltaVec
  | [] => []
  | r :: rs => r.deltas ++ receiptDeltas rs

/-- The receipts of an ordered run carry exactly the run's conservation deltas. -/
theorem trace_run (H : Nat × B.State → Digest50) (p : B.Params) (os : List B.Op) :
    ∀ (n : Nat) (s s' : B.State) (rs : List Receipt), B.trace H p n s os = some (rs, s') →
      B.run p s os = some (s', receiptDeltas rs) := by
  induction os with
  | nil =>
    intro n s s' rs h
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    rfl
  | cons o os ih =>
    intro n s s' rs h
    obtain ⟨s1, d, rs', hs, ht, rfl⟩ := trace_cons_inv h
    simp only [run, hs, ih (n + 1) s1 s' rs' ht, receiptDeltas]

end BushelSpec

/-! ## When a joint leg needs the checkpoint -/

/-- A public leg has the modality of its operation; a private leg consumes a commitment and is
ordered. -/
def LegBody.modality : LegBody → Modality
  | .pub l => l.B.modality l.o
  | .priv _ => .ordered

/-- A leg needs the global checkpoint only when it is ordered and crosses to a stranger. -/
def Leg.needsSpine (l : Leg) : Bool := l.stranger && l.body.modality == .ordered

/-- The number of legs of a joint that need the global checkpoint. -/
def MixedJoint.spineTouches (j : MixedJoint) : Nat := j.countP Leg.needsSpine

theorem MixedJoint.spineTouches_eq_zero (j : MixedJoint)
    (h : ∀ l ∈ j, l.stranger = false ∨ l.body.modality = .confluent) :
    MixedJoint.spineTouches j = 0 := by
  unfold MixedJoint.spineTouches
  rw [List.countP_eq_zero]
  intro l hl
  rcases h l hl with e | e <;> simp [Leg.needsSpine, e]

end PanZk.Bushel
