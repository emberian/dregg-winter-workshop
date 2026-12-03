-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# `DRGCHN01` channel invariants

A model of the account transitions in
`crates/dreggference-program/src/channel.rs`: settlement of co-signed states,
refund on deletion, the slot window that keeps a deleted channel's address
dead, once-per-statement slashing, and the `PTJ1` accumulator bound for each
supported input width. Signatures, hashing, Merkle paths and the court's
arithmetic are outside the model: a `State` offered to `settle` is one both
parties are taken to have signed.

Deployed constants are arguments of the theorems and instantiated at the end.
-/

namespace Dreggference.Channel

set_option autoImplicit false

/-- A co-signed channel state, reduced to what settlement reads. -/
structure State where
  seq : Nat
  cumFee : Nat

/-- The settlement-relevant fields of the account, plus the total paid out. -/
structure Account where
  depositCap : Nat
  settledSeq : Nat
  settledCum : Nat
  paid : Nat

def opened (cap : Nat) : Account :=
  { depositCap := cap, settledSeq := 0, settledCum := 0, paid := 0 }

def admissible (a : Account) (s : State) : Prop :=
  a.settledSeq < s.seq ∧ a.settledCum ≤ s.cumFee ∧ s.cumFee ≤ a.depositCap

instance (a : Account) (s : State) : Decidable (admissible a s) := by
  unfold admissible; exact inferInstance

/-- `apply_state`: refuse, or pay the increase in cumulative fee. -/
def settle (a : Account) (s : State) : Option Account :=
  if admissible a s then
    some { a with
      settledSeq := s.seq
      settledCum := s.cumFee
      paid := a.paid + (s.cumFee - a.settledCum) }
  else none

/-- Offer states in any order; refused ones leave the account unchanged. -/
def run (a : Account) : List State → Account
  | [] => a
  | s :: rest => run ((settle a s).getD a) rest

structure Sound (a : Account) : Prop where
  paidIsSettled : a.paid = a.settledCum
  withinDeposit : a.settledCum ≤ a.depositCap

theorem opened_sound (cap : Nat) : Sound (opened cap) :=
  ⟨rfl, Nat.zero_le _⟩

theorem settle_sound {a b : Account} {s : State} (h : Sound a)
    (step : settle a s = some b) :
    Sound b ∧ b.depositCap = a.depositCap ∧ a.settledSeq < b.settledSeq
      ∧ a.paid ≤ b.paid := by
  unfold settle at step
  split at step
  next ok =>
    obtain ⟨hseq, hmono, hcap⟩ := ok
    injection step with step
    subst step
    have hp := h.paidIsSettled
    refine ⟨⟨?_, hcap⟩, rfl, hseq, ?_⟩
    · show a.paid + (s.cumFee - a.settledCum) = s.cumFee
      omega
    · show a.paid ≤ a.paid + (s.cumFee - a.settledCum)
      omega
  next => cases step

/-- Whatever is offered, in whatever order, the channel has paid exactly the
settled cumulative fee, never more than the deposit, and its sequence never
goes back. -/
theorem run_sound (states : List State) :
    ∀ {a : Account}, Sound a →
      Sound (run a states) ∧ (run a states).depositCap = a.depositCap
        ∧ a.settledSeq ≤ (run a states).settledSeq := by
  induction states with
  | nil => intro a h; exact ⟨h, rfl, Nat.le_refl _⟩
  | cons s rest ih =>
    intro a h
    unfold run
    cases step : settle a s with
    | none => exact ih h
    | some b =>
      obtain ⟨hb, hcap, hseq, _⟩ := settle_sound h step
      obtain ⟨hr, hrcap, hrseq⟩ := ih hb
      exact ⟨hr, hrcap.trans hcap, Nat.le_trans (Nat.le_of_lt hseq) hrseq⟩

theorem never_overpays (cap : Nat) (states : List State) :
    (run (opened cap) states).paid ≤ cap := by
  obtain ⟨h, hcap, _⟩ := run_sound states (opened_sound cap)
  have h1 := h.paidIsSettled
  have h2 := h.withinDeposit
  have h3 : (run (opened cap) states).depositCap = cap := hcap
  omega

/-- A state at or below the settled sequence is refused, whatever it claims. -/
theorem stale_refused (a : Account) (s : State) (stale : s.seq ≤ a.settledSeq) :
    settle a s = none := by
  unfold settle
  split
  next ok => exact absurd ok.1 (Nat.not_lt.mpr stale)
  next => rfl

/-- What deletion returns to the owner. -/
def refund (a : Account) : Nat := a.depositCap - a.paid

theorem close_conserves_deposit (cap : Nat) (states : List State) :
    (run (opened cap) states).paid + refund (run (opened cap) states) = cap := by
  have le := never_overpays cap states
  have hcap : (run (opened cap) states).depositCap = cap :=
    (run_sound states (opened_sound cap)).2.1
  unfold refund
  omega

/-! ## A deleted channel cannot be opened again -/

/-- `OPEN_CHANNEL` accepts a nonce slot within the last `window` slots. -/
def mayOpen (window nonceSlot now : Nat) : Prop :=
  nonceSlot ≤ now ∧ now - nonceSlot ≤ window

/-- Deletion waits until that window has passed. -/
def mayDelete (window nonceSlot now : Nat) : Prop := nonceSlot + window < now

theorem deleted_nonce_cannot_reopen {window nonceSlot deletedAt later : Nat}
    (gone : mayDelete window nonceSlot deletedAt) (after : deletedAt ≤ later) :
    ¬ mayOpen window nonceSlot later := by
  unfold mayDelete at gone
  unfold mayOpen
  omega

/-! ## One slash per statement -/

/-- The slashed markers: claiming a marked statement is refused. -/
def claim {S : Type} [DecidableEq S] (slashed : List S) (statement : S) :
    Option (List S) :=
  if statement ∈ slashed then none else some (statement :: slashed)

def claimAll {S : Type} [DecidableEq S] (slashed : List S) : List S → List S
  | [] => slashed
  | s :: rest => claimAll ((claim slashed s).getD slashed) rest

theorem claimAll_nodup {S : Type} [DecidableEq S] (offers : List S) :
    ∀ {slashed : List S}, slashed.Nodup → (claimAll slashed offers).Nodup := by
  induction offers with
  | nil => intro _ h; exact h
  | cons s rest ih =>
    intro slashed h
    unfold claimAll claim
    by_cases seen : s ∈ slashed
    · simpa [seen] using ih h
    · simpa [seen] using ih (List.nodup_cons.mpr ⟨seen, h⟩)

theorem second_claim_refused {S : Type} [DecidableEq S] (slashed next : List S)
    (statement : S) (first : claim slashed statement = some next) :
    claim next statement = none := by
  unfold claim at first ⊢
  split at first
  · cases first
  · injection first with first
    subst first
    simp

/-! ## The court's accumulator does not overflow -/

/-- A `K`-term dot product of `|row| ≤ rowBound` and `|weight| ≤ weightBound`
stays below `limit` whenever the worst case does. -/
theorem accumulator_bound {K rowBound weightBound limit : Nat}
    (terms : List Nat) (count : terms.length = K)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound)
    (fits : K * (rowBound * weightBound) < limit) :
    terms.sum < limit := by
  have bound : ∀ (l : List Nat), (∀ t ∈ l, t ≤ rowBound * weightBound) →
      l.sum ≤ l.length * (rowBound * weightBound) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      have hx := h x (List.mem_cons_self ..)
      have hxs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have := bound terms each
  rw [count] at this
  omega

/-! ## Deployed values -/

def deployedOpenWindow : Nat := 150
def courtWidths : List Nat := [5120, 6144, 10240, 17408]
/-- A signed 40-bit row entry. -/
def rowBound : Nat := 2 ^ 39
/-- A trit times a signed 8-bit column scale. -/
def weightBound : Nat := 2 ^ 7
def accumulatorLimit : Nat := 2 ^ 63

theorem deployed_widths_fit :
    ∀ K ∈ courtWidths, K * (rowBound * weightBound) < accumulatorLimit := by
  decide

theorem deployed_accumulator_never_overflows (K : Nat) (supported : K ∈ courtWidths)
    (terms : List Nat) (count : terms.length = K)
    (each : ∀ t ∈ terms, t ≤ rowBound * weightBound) :
    terms.sum < accumulatorLimit :=
  accumulator_bound terms count each (deployed_widths_fit K supported)

theorem deployed_deleted_nonce_cannot_reopen (nonceSlot deletedAt later : Nat)
    (gone : mayDelete deployedOpenWindow nonceSlot deletedAt)
    (after : deletedAt ≤ later) :
    ¬ mayOpen deployedOpenWindow nonceSlot later :=
  deleted_nonce_cannot_reopen gone after

end Dreggference.Channel
