import Coordination.Application

/-!
Model of replay for prefix_market::authority::journal. A pin covers a
specific enrolled origin and an ordered sequence of canonical event bytes.
We reason under the SAME authenticated origin and decoder on each replay.
Successful verification of an event must entail an Application.Step.

A holder can retain a pin, disappear, and return to a longer journal.
Agreement at that length either recovers the exact earlier prefix or gives
a collision in an individual compression step. This is a reduction, with
no assumption that a finite hash is injective. Availability, an externally
retained trusted pin, non-equivocation beyond it, and file-system durability
remain assumptions. The observation lemma is about effective Ledger state,
not which participant saw the last acknowledgement.
-/
namespace Coordination.Journal
open Coordination.Application Coordination.Circuit
set_option autoImplicit false

variable {Event Digest : Type}
abbrev Seal (Event Digest : Type) := Nat → Digest → Event → Digest

/-- Two distinct inputs to the same sequence-numbered compression step. -/
def Collision (compress : Seal Event Digest) : Prop :=
  ∃ n a b x y, (a ≠ b ∨ x ≠ y) ∧ compress n a x = compress n b y

variable (compress : Seal Event Digest) (origin : Digest)

-- Use reverse order here to expose the final digest operation.
private def chain : List Event → Digest
  | [] => origin
  | e :: rest => compress (rest.length + 1) (chain rest) e

def tip (xs : List Event) := chain compress origin xs.reverse

private theorem equal_chain (x y : List Event) (size : x.length = y.length)
    (eq : chain compress origin x = chain compress origin y) :
    Collision compress ∨ x = y := by
  classical
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at size
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      simp only [chain, size] at eq
      by_cases h : chain compress origin xs = chain compress origin ys
      · by_cases e : a = b
        · rcases ih ys size h with c | rfl
          · exact .inl c
          · simp [e]
        · exact .inl ⟨_, _, _, _, _, .inr e, eq⟩
      · exact .inl ⟨_, _, _, _, _, .inl h, eq⟩

/-- The recovered log contains the same acknowledged prefix, including
its exact order, even if a longer suffix made it to storage. -/
theorem recover_prefix (ack disk : List Event) (len : ack.length ≤ disk.length)
    (pin : tip compress origin ack = tip compress origin (disk.take ack.length)) :
    Collision compress ∨ disk = ack ++ disk.drop ack.length := by
  have size : ack.reverse.length = (disk.take ack.length).reverse.length := by
    simp only [List.length_reverse,List.length_take_of_le len]
  rcases equal_chain compress origin _ _ size pin with c | same
  · exact .inl c
  · have h := List.reverse_inj.mp same
    exact .inr (by simpa only [← h] using (List.take_append_drop ack.length disk).symm)

abbrev Decoder (Event : Type) := State → Event → Option State

variable (decode : Decoder Event) {domain : Nat}

def Sound (d : Nat) : Prop := ∀ s e u, decode s e = some u → Step d s u

theorem replay_steps (ok : Sound decode domain) (xs : List Event) (s t : State)
    (run : xs.foldlM decode s = some t) : Reach domain s t := by
  suffices ∀ v, Reach domain s v → xs.foldlM decode v = some t → Reach domain s t from
    this s .start run
  clear run
  induction xs with
  | nil =>
    intro v prior done
    simp at done
    exact done ▸ prior
  | cons e rest ih =>
    intro v prior done
    cases step : decode v e with
    | none => simp [step] at done
    | some u =>
      exact ih u (.next prior (ok _ _ _ step)) (by simpa [step] using done)

theorem replay_from_pin (ok : Sound decode domain) (ack disk : List Event)
    (len : ack.length ≤ disk.length)
    (pin : tip compress origin ack = tip compress origin (disk.take ack.length))
    (start old now : State) (stored : ack.foldlM decode start = some old)
    (recovered : disk.foldlM decode start = some now) :
    Collision compress ∨ Reach domain old now := by
  rcases recover_prefix compress origin ack disk len pin with c | suffix
  · exact .inl c
  · rw [suffix, List.foldlM_append, stored] at recovered
    exact .inr (replay_steps decode ok _ old now recovered)

abbrev Paid := Owner → Bool

/-- An independently identifiable posted claim. -/
def Posted (s : State) (o : Order) (flags : Paid) :=
  s.entries[o.terms.serial]? = some ⟨o,.posted flags⟩

def Extends (p q : Paid) := ∀ i, p i = true → q i = true

/-- A change of a paid flag requires one exact transfer and maturity.
    This also covers zero-sized claims, where balances alone are silent. -/
def Credits (s t : State) (o : Order) (p q : Paid) := ∀ i, p i = false → q i = true →
  q = mark p i ∧ t.free = plus s.free (award o i) ∧ o.terms.maturity ≤ t.now

private theorem same_entry {s t : State} {o : Order} {paid : Paid}
    (atIndex : t.entries[o.terms.serial]? = s.entries[o.terms.serial]?)
    (was : Posted s o paid) :
    ∃ q, Posted t o q ∧ Extends paid q ∧ Credits s t o paid q :=
  ⟨paid,atIndex.trans was, (fun _ h => h), by intro i a b; simp [a] at b⟩

theorem step_preserves {s t : State} {o : Order} {paid : Paid}
    (step : Step domain s t) (was : Posted s o paid) :
    ∃ q, Posted t o q ∧ Extends paid q ∧ Credits s t o paid q := by
  cases step with
  | admit s x u _ _ _ _ _ =>
    apply same_entry _ was
    exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp was).choose
  | applyAt t u b p before after e f clock atId h =>
    by_cases earlier : o.terms.serial < before.length
    · apply same_entry _ was
      simp only [List.getElem?_append_left earlier]
    by_cases same : o.terms.serial = before.length
    · simp only [Posted, same, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at was
      subst e
      cases h with
      | collect _ _ i mature _ =>
        refine ⟨mark paid i, ?_, ?_, ?_⟩
        · simp [Posted, same]
        · intro j hj
          simp [mark,hj]
        · intro j unpaid credit
          have who : j = i := by simpa [mark,unpaid] using credit
          subst j
          exact ⟨rfl,rfl,mature⟩
    · apply same_entry _ was
      have bound : before.length ≤ o.terms.serial := by omega
      have succ : o.terms.serial - before.length = o.terms.serial - before.length - 1 + 1 := by omega
      simp only [List.getElem?_append_right bound]
      rw [succ]
      simp

theorem persistent {s t : State} {o : Order} {paid : Paid}
    (path : Reach domain s t) (was : Posted s o paid) :
    ∃ q, Posted t o q ∧ Extends paid q := by
  induction path with
  | start => exact ⟨paid, was, fun _ h => h⟩
  | next _ step ih =>
    obtain ⟨q,h,old⟩ := ih
    obtain ⟨r,hr,more,_⟩ := step_preserves step h
    exact ⟨r,hr,fun i hi => more i (old i hi)⟩

/-- A fresh, mature claim can be paid to the same beneficiary, even
when unrelated books have since entered or exited the journal. -/
theorem exercise (d : Nat) {s : State} {o : Order} {paid : Paid}
    (h : Posted s o paid) (i : Owner) (fresh : paid i = false) :
    ∃ u, Step d s u ∧ u.now = max s.now o.terms.maturity ∧
      u.free = plus s.free (award o i) ∧ Posted u o (mark paid i) := by
  obtain ⟨index, found⟩ := List.getElem?_eq_some_iff.mp h
  let left := s.entries.take o.terms.serial
  let right := s.entries.drop (o.terms.serial + 1)
  have len : left.length = o.terms.serial := List.length_take_of_le (Nat.le_of_lt index)
  have shape : left ++ ⟨o,.posted paid⟩ :: right = s.entries := by
    simpa only [List.drop_eq_getElem_cons index, found] using
      List.take_append_drop o.terms.serial s.entries
  have step := @Step.applyAt d s.now (max s.now o.terms.maturity) s.free (award o i)
    left right ⟨o,.posted paid⟩ ⟨o,.posted (mark paid i)⟩ (Nat.le_max_left ..)
    len.symm (Apply.collect o paid i (Nat.le_max_right ..) fresh)
  rw [shape] at step
  refine ⟨_, step, rfl, rfl, ?_⟩
  simp [Posted, len]

/-- A concrete transfer at a specific event position of the verified
    suffix. The owner could subsequently spend the entire credit. -/
def CreditedAt (s : State) (xs : List Event) (o : Order) (i : Owner) :=
  ∃ before e after u v p,
    xs = before ++ e :: after ∧ before.foldlM decode s = some u ∧
    decode u e = some v ∧ Posted u o p ∧ p i = false ∧ Posted v o (mark p i) ∧
    v.free = plus u.free (award o i) ∧ o.terms.maturity ≤ v.now

/-- Start at the state immediately after any credit. Even an incomplete
    re-run cannot credit the same book and beneficiary a second time.
    This statement is per history. Two forks need a common serialization
    boundary before either can consume real external resources. -/
theorem no_second_credit (ok : Sound decode domain) {s : State} {o : Order} {p : Paid}
    (was : Posted s o p) (i : Owner) (done : p i = true) (xs : List Event) :
    ¬ CreditedAt decode s xs o i := by
  rintro ⟨pre,_,_,u,_,paid,_,prior,_,before,fresh,_⟩
  obtain ⟨q,later,kept⟩ := persistent (replay_steps decode ok pre s u prior) was
  have same : q = paid := by
    have eq := Option.some.inj (later.symm.trans before)
    cases eq
    rfl
  exact Bool.false_ne_true (fresh.symm.trans (same ▸ kept i done))

theorem locate (ok : Sound decode domain) {o : Order} {s t : State}
    (xs : List Event) (run : xs.foldlM decode s = some t)
    {paid : Paid} (was : Posted s o paid) (i : Owner) (fresh : paid i = false) :
    CreditedAt decode s xs o i ∨ ∃ q, Posted t o q ∧ q i = false := by
  induction xs generalizing s paid with
  | nil =>
    simp at run
    exact .inr ⟨paid,run ▸ was,fresh⟩
  | cons e rest ih =>
    cases h : decode s e with
    | none => simp [h] at run
    | some u =>
      have tail : rest.foldlM decode u = some t := by simpa [h] using run
      obtain ⟨q,posted,_,credit⟩ := step_preserves (ok _ _ _ h) was
      cases hq : q i with
      | true =>
        obtain ⟨rfl,amount,time⟩ := credit i fresh hq
        exact .inl ⟨[],e,rest,s,u,paid,rfl,rfl,h,was,fresh,posted,amount,time⟩
      | false =>
        rcases ih tail posted hq with paidAt | still
        · obtain ⟨pre,a,post,v,w,p,rfl,prior,step,claim⟩ := paidAt
          exact .inl ⟨e::pre,a,post,v,w,p,rfl,by simp [h,prior],step,claim⟩
        · exact .inr still

/-- A dormant holder retains an earlier acknowledged prefix. Except for
    a collision, a verified extension either contains the actual credit
    or admits the corresponding collection without a fresh authorization. -/
theorem recovery (ok : Sound decode domain) (ack disk : List Event)
    (len : ack.length ≤ disk.length)
    (pin : tip compress origin ack = tip compress origin (disk.take ack.length))
    (start old now : State) (stored : ack.foldlM decode start = some old)
    (recovered : disk.foldlM decode start = some now)
    {o : Order} {paid : Paid} (was : Posted old o paid) (i : Owner)
    (fresh : paid i = false) :
    Collision compress ∨ CreditedAt decode old (disk.drop ack.length) o i ∨
      ∃ q u, Posted now o q ∧ q i = false ∧
        Step domain now u ∧ u.now = max now.now o.terms.maturity ∧
        u.free = plus now.free (award o i) ∧ Posted u o (mark q i) := by
  rcases recover_prefix compress origin ack disk len pin with c | suffix
  · exact .inl c
  · rw [suffix, List.foldlM_append, stored] at recovered
    rcases locate decode ok (disk.drop ack.length) recovered was i fresh with paidAt | still
    · exact .inr (.inl paidAt)
    · obtain ⟨q,posted,hq⟩ := still
      obtain ⟨u,credit⟩ := exercise domain posted i hq
      exact .inr (.inr ⟨q,u,posted,hq,credit⟩)

end Coordination.Journal
