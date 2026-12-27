-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dreggference.VaultInvariants

/-!
# `DRGTAB01` PayWord escrow: chain binding, conservation, claim window & forgery reduction

A model of the pure escrow state machine in
`crates/dreggference-wire/src/tab_escrow.rs` (`OpenPqTabArgs::validate`,
`TabEscrow::{opened, claim, initiate_expiry, finalize_expiry, remaining_deposit}`,
`PoolTabTerms::expand`), of the checkpoint splitter `pq_tab_claim_checkpoints` in
`crates/dreggference-sdk/src/pq_tab.rs`, and of the payout split applied by
`CLAIM_PQ_TAB_TICKS` in `crates/dreggference-program/src/pq_tab.rs`.

Amounts, ticks and slots are `Nat`. The PayWord step is an arbitrary function
`H : D → D`; on chain it is `x ↦ keccak256(payword_input(payword_id, chain_id, x))`
for the escrow's own `payword_id` and `chain_id`. Nothing below assumes anything
about `H`: the security statements hand back explicit collisions or preimages.

1. Chain binding (`chain_invariant`, `accepted_preimage_is_genuine`): after any
   sequence of claims and expiry steps, `H^settledTick(lastPreimage) = payRoot`.
2. Conservation (`never_overpays`, `refund_conservation`, `closed_is_final`):
   `paid = settledTick * unitPrice ≤ maxTicks * unitPrice`, stale ticks are
   refused, and a successful finalize refunds exactly the rest of the deposit.
3. Claim window (`finalize_not_before`, `no_refund_before_window`,
   `claim_ignores_expiry`, `honest_claim_lands_in_window`).
4. Honest completeness (`honest_checkpoints_accepted`,
   `voucher_split_pays_exactly`).
5. Forgery reduction (`extractCollision_sound`,
   `forged_preimage_yields_collision`, `extractForgery_sound`).
6. Payout split (`claim_split_conserves`, `dregg_claim_pays_worker_in_full`),
   term validation (`validated_claim_fits_u64`) and pool terms
   (`pool_expand_some_iff`, `pool_expand_deposit`).

Deployed constants are explicit arguments and instantiated at the end.
-/

namespace Dreggference.TabEscrow

open Dreggference.VaultInvariants

set_option autoImplicit false

/-! ## 1. The hash chain -/

/-- `iter H n x = H^n x`: the loop of `TabEscrow::claim` and of `payword_iterate`. -/
def iter {D : Type} (H : D → D) : Nat → D → D
  | 0, x => x
  | n + 1, x => iter H n (H x)

theorem iter_add {D : Type} (H : D → D) (m : Nat) :
    ∀ (n : Nat) (x : D), iter H (m + n) x = iter H m (iter H n x)
  | 0, _ => rfl
  | n + 1, x => iter_add H m n (H x)

theorem iter_split {D : Type} (H : D → D) {s t : Nat} (h : s ≤ t) (x : D) :
    iter H t x = iter H s (iter H (t - s) x) := by
  have hsum : s + (t - s) = t := Nat.add_sub_of_le h
  rw [← iter_add, hsum]

theorem tick_mul_split {s t u : Nat} (h : s ≤ t) : s * u + (t - s) * u = t * u := by
  rw [← Nat.add_mul, Nat.add_sub_of_le h]

/-! ## 2. Terms, account and transitions -/

/-- `TabEscrowStatus`. `active` is the Rust `Open`. A finalized escrow is a closed account and
    has no status; see `Ledger`. -/
inductive Status where
  | active
  | expiring
  deriving DecidableEq, Repr

/-- The fields of `OpenPqTabArgs` the state machine reads. -/
structure OpenTerms (D : Type) where
  payRoot : D
  maxTicks : Nat
  unitPrice : Nat
  expirySlot : Nat
  claimGraceSlots : Nat

/-- `OpenPqTabArgs::validate`, without the non-zero checks on the identifiers and roots: the
    deposit, or `none` for refused terms. `u64Limit` is `2^64`. -/
def validate {D : Type} (maxAllowanceTicks minGrace u64Limit : Nat) (t : OpenTerms D)
    (now : Nat) : Option Nat :=
  if t.maxTicks ≠ 0 ∧ t.maxTicks ≤ maxAllowanceTicks ∧ t.unitPrice ≠ 0 ∧
      minGrace ≤ t.claimGraceSlots ∧ now < t.expirySlot ∧
      t.expirySlot + t.claimGraceSlots + minGrace < u64Limit ∧
      t.maxTicks * t.unitPrice < u64Limit then
    some (t.maxTicks * t.unitPrice)
  else none

/-- The fields of `TabEscrow` the state machine reads, plus the total paid out by claims. -/
structure Escrow (D : Type) where
  maxTicks : Nat
  unitPrice : Nat
  settledTick : Nat
  lastPreimage : D
  payRoot : D
  expirySlot : Nat
  claimGraceSlots : Nat
  expiryInitiatedSlot : Nat
  status : Status
  paid : Nat

/-- `TabEscrow::opened`. -/
def opened {D : Type} (t : OpenTerms D) : Escrow D :=
  { maxTicks := t.maxTicks
    unitPrice := t.unitPrice
    settledTick := 0
    lastPreimage := t.payRoot
    payRoot := t.payRoot
    expirySlot := t.expirySlot
    claimGraceSlots := t.claimGraceSlots
    expiryInitiatedSlot := 0
    status := .active
    paid := 0 }

/-- `TabEscrow::remaining_deposit`. -/
def Escrow.remainingDeposit {D : Type} (e : Escrow D) : Nat :=
  (e.maxTicks - e.settledTick) * e.unitPrice

/-- The checks of `TabEscrow::claim`, in order: `StaleOrOutOfRange`, `StepTooLarge`,
    `InvalidPreimage`. -/
def Admissible {D : Type} (H : D → D) (stepCap : Nat) (e : Escrow D) (tick : Nat)
    (preimage : D) : Prop :=
  e.settledTick < tick ∧ tick ≤ e.maxTicks ∧ tick - e.settledTick ≤ stepCap ∧
    iter H (tick - e.settledTick) preimage = e.lastPreimage

instance {D : Type} [DecidableEq D] (H : D → D) (stepCap : Nat) (e : Escrow D) (tick : Nat)
    (preimage : D) : Decidable (Admissible H stepCap e tick preimage) := by
  unfold Admissible; exact inferInstance

/-- The account after an accepted claim. -/
def advance {D : Type} (e : Escrow D) (tick : Nat) (preimage : D) : Escrow D :=
  { e with
    settledTick := tick
    lastPreimage := preimage
    paid := e.paid + (tick - e.settledTick) * e.unitPrice }

/-- `TabEscrow::claim`: refuse, or advance the checkpoint and return the gross payout. -/
def claim {D : Type} [DecidableEq D] (H : D → D) (stepCap : Nat) (e : Escrow D) (tick : Nat)
    (preimage : D) : Option (Escrow D × Nat) :=
  if Admissible H stepCap e tick preimage then
    some (advance e tick preimage, (tick - e.settledTick) * e.unitPrice)
  else none

/-- `TabEscrow::initiate_expiry`. -/
def initiateExpiry {D : Type} (e : Escrow D) (now : Nat) : Option (Escrow D) :=
  if e.status = .active ∧ e.expirySlot + e.claimGraceSlots < now then
    some { e with status := .expiring, expiryInitiatedSlot := now }
  else none

/-- `TabEscrow::finalize_expiry`: the refund owed to the payer, or `none` when refused. -/
def finalizeExpiry {D : Type} (minGrace : Nat) (e : Escrow D) (now : Nat) : Option Nat :=
  if e.status = .expiring ∧ e.expiryInitiatedSlot + minGrace ≤ now then
    some e.remainingDeposit
  else none

theorem claim_some {D : Type} [DecidableEq D] {H : D → D} {stepCap : Nat} {e : Escrow D}
    {tick : Nat} {p : D} {out : Escrow D × Nat} (h : claim H stepCap e tick p = some out) :
    Admissible H stepCap e tick p ∧
      out = (advance e tick p, (tick - e.settledTick) * e.unitPrice) := by
  unfold claim at h
  split at h
  next ok =>
    injection h with h
    exact ⟨ok, h.symm⟩
  next => cases h

theorem claim_of_admissible {D : Type} [DecidableEq D] {H : D → D} {stepCap : Nat}
    {e : Escrow D} {tick : Nat} {p : D} (ok : Admissible H stepCap e tick p) :
    claim H stepCap e tick p =
      some (advance e tick p, (tick - e.settledTick) * e.unitPrice) := by
  unfold claim
  exact ite_eq_left ok

theorem initiate_some {D : Type} {e e' : Escrow D} {now : Nat}
    (h : initiateExpiry e now = some e') :
    e.status = .active ∧ e.expirySlot + e.claimGraceSlots < now ∧
      e' = { e with status := .expiring, expiryInitiatedSlot := now } := by
  unfold initiateExpiry at h
  split at h
  next ok =>
    injection h with h
    exact ⟨ok.1, ok.2, h.symm⟩
  next => cases h

theorem finalize_some {D : Type} {minGrace : Nat} {e : Escrow D} {now r : Nat}
    (h : finalizeExpiry minGrace e now = some r) :
    e.status = .expiring ∧ e.expiryInitiatedSlot + minGrace ≤ now ∧
      r = e.remainingDeposit := by
  unfold finalizeExpiry at h
  split at h
  next ok =>
    injection h with h
    exact ⟨ok.1, ok.2, h.symm⟩
  next => cases h

/-! ## 3. The invariant of a live escrow -/

/-- What every escrow reachable from `opened t` satisfies. -/
structure Sound {D : Type} (H : D → D) (t : OpenTerms D) (e : Escrow D) : Prop where
  sameMaxTicks : e.maxTicks = t.maxTicks
  sameUnitPrice : e.unitPrice = t.unitPrice
  samePayRoot : e.payRoot = t.payRoot
  sameExpirySlot : e.expirySlot = t.expirySlot
  sameClaimGrace : e.claimGraceSlots = t.claimGraceSlots
  chain : iter H e.settledTick e.lastPreimage = t.payRoot
  inRange : e.settledTick ≤ t.maxTicks
  paidIsSettled : e.paid = e.settledTick * t.unitPrice
  expiringLate : e.status = .expiring →
    t.expirySlot + t.claimGraceSlots < e.expiryInitiatedSlot

theorem opened_sound {D : Type} (H : D → D) (t : OpenTerms D) : Sound H t (opened t) where
  sameMaxTicks := rfl
  sameUnitPrice := rfl
  samePayRoot := rfl
  sameExpirySlot := rfl
  sameClaimGrace := rfl
  chain := rfl
  inRange := Nat.zero_le _
  paidIsSettled := (Nat.zero_mul _).symm
  expiringLate := by
    intro h
    simp [opened] at h

/-- An accepted claim keeps the invariant, pays `(tick - settledTick) * unitPrice`, and its
    preimage is a genuine `tick`-th preimage of the committed root. -/
theorem claim_sound {D : Type} [DecidableEq D] {H : D → D} {stepCap : Nat} {t : OpenTerms D}
    {e : Escrow D} {tick : Nat} {p : D} {out : Escrow D × Nat}
    (hs : Sound H t e) (h : claim H stepCap e tick p = some out) :
    Sound H t out.1 ∧ out.2 = (tick - e.settledTick) * t.unitPrice ∧
      out.1.settledTick = tick ∧ out.1.lastPreimage = p ∧ e.settledTick < tick ∧
      out.1.paid = e.paid + out.2 ∧ iter H tick p = t.payRoot := by
  obtain ⟨ok, rfl⟩ := claim_some h
  obtain ⟨hlt, hle, _, hpre⟩ := ok
  have hchain : iter H tick p = t.payRoot := by
    rw [iter_split H (Nat.le_of_lt hlt) p, hpre]
    exact hs.chain
  have hpaid : e.paid + (tick - e.settledTick) * e.unitPrice = tick * t.unitPrice := by
    rw [hs.paidIsSettled, hs.sameUnitPrice]
    exact tick_mul_split (Nat.le_of_lt hlt)
  refine ⟨⟨hs.sameMaxTicks, hs.sameUnitPrice, hs.samePayRoot, hs.sameExpirySlot,
    hs.sameClaimGrace, hchain, ?_, hpaid, hs.expiringLate⟩, ?_, rfl, rfl, hlt, rfl, hchain⟩
  · have := hs.sameMaxTicks
    show tick ≤ t.maxTicks
    omega
  · show (tick - e.settledTick) * e.unitPrice = (tick - e.settledTick) * t.unitPrice
    rw [hs.sameUnitPrice]

theorem initiate_sound {D : Type} {H : D → D} {t : OpenTerms D} {e e' : Escrow D} {now : Nat}
    (hs : Sound H t e) (h : initiateExpiry e now = some e') :
    Sound H t e' ∧ e'.settledTick = e.settledTick ∧ e'.lastPreimage = e.lastPreimage ∧
      e'.paid = e.paid ∧ e'.maxTicks = e.maxTicks ∧ e'.unitPrice = e.unitPrice := by
  obtain ⟨_, hlate, rfl⟩ := initiate_some h
  refine ⟨⟨hs.sameMaxTicks, hs.sameUnitPrice, hs.samePayRoot, hs.sameExpirySlot,
    hs.sameClaimGrace, hs.chain, hs.inRange, hs.paidIsSettled, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  intro _
  have h1 := hs.sameExpirySlot
  have h2 := hs.sameClaimGrace
  show t.expirySlot + t.claimGraceSlots < now
  omega

/-- (c) A tick at or below the settled one is refused, whatever preimage comes with it. -/
theorem stale_refused {D : Type} [DecidableEq D] (H : D → D) (stepCap : Nat) (e : Escrow D)
    (tick : Nat) (p : D) (stale : tick ≤ e.settledTick) :
    claim H stepCap e tick p = none := by
  unfold claim
  split
  next ok => exact absurd ok.1 (Nat.not_lt.mpr stale)
  next => rfl

/-- A tick beyond the allowance is refused. -/
theorem beyond_allowance_refused {D : Type} [DecidableEq D] (H : D → D) (stepCap : Nat)
    (e : Escrow D) (tick : Nat) (p : D) (beyond : e.maxTicks < tick) :
    claim H stepCap e tick p = none := by
  unfold claim
  split
  next ok => exact absurd ok.2.1 (Nat.not_le.mpr beyond)
  next => rfl

/-- (d), one step: a successful finalize refunds exactly what the claims have not paid. -/
theorem finalize_conserves {D : Type} {H : D → D} {minGrace : Nat} {t : OpenTerms D}
    {e : Escrow D} {now r : Nat} (hs : Sound H t e)
    (h : finalizeExpiry minGrace e now = some r) :
    e.paid + r = t.maxTicks * t.unitPrice := by
  obtain ⟨_, _, rfl⟩ := finalize_some h
  unfold Escrow.remainingDeposit
  rw [hs.paidIsSettled, hs.sameMaxTicks, hs.sameUnitPrice]
  exact tick_mul_split hs.inRange

/-- (e), one step: finalize is refused before slot
    `expirySlot + claimGraceSlots + 1 + minGrace`. -/
theorem finalize_not_before {D : Type} {H : D → D} {minGrace : Nat} {t : OpenTerms D}
    {e : Escrow D} {now r : Nat} (hs : Sound H t e)
    (h : finalizeExpiry minGrace e now = some r) :
    t.expirySlot + t.claimGraceSlots + 1 + minGrace ≤ now := by
  obtain ⟨hexp, hlate, _⟩ := finalize_some h
  have := hs.expiringLate hexp
  omega

/-- (e) Initiating expiry changes nothing a claim reads: the same claims are accepted, for the
    same payout, while the escrow is expiring. -/
theorem claim_ignores_expiry {D : Type} [DecidableEq D] (H : D → D) (stepCap : Nat)
    {e e' : Escrow D} {now : Nat} (h : initiateExpiry e now = some e') (tick : Nat) (p : D) :
    (claim H stepCap e' tick p).map Prod.snd = (claim H stepCap e tick p).map Prod.snd := by
  obtain ⟨_, _, rfl⟩ := initiate_some h
  unfold claim
  by_cases hA : Admissible H stepCap e tick p
  · have hA' : Admissible H stepCap
        { e with status := .expiring, expiryInitiatedSlot := now } tick p := hA
    rw [ite_eq_left hA, ite_eq_left hA']
    rfl
  · have hA' : ¬ Admissible H stepCap
        { e with status := .expiring, expiryInitiatedSlot := now } tick p := hA
    rw [ite_eq_right hA, ite_eq_right hA']

/-! ## 4. Interleavings: claims, initiation and finalization in any order -/

/-- An escrow account together with what `FINALIZE_TAB_EXPIRY` returned to the payer.
    `refunded = some r` is a closed account: no instruction acts on it any more. -/
structure Ledger (D : Type) where
  escrow : Escrow D
  refunded : Option Nat

/-- The three permissionless instructions, each with the slot or data its caller supplies. -/
inductive Action (D : Type) where
  | claim (tick : Nat) (preimage : D)
  | initiate (now : Nat)
  | finalize (now : Nat)

/-- One instruction. A refused instruction leaves the ledger unchanged. -/
def step {D : Type} [DecidableEq D] (H : D → D) (stepCap minGrace : Nat) :
    Ledger D → Action D → Ledger D
  | ⟨e, some r⟩, _ => ⟨e, some r⟩
  | ⟨e, none⟩, .claim tick p => ⟨((claim H stepCap e tick p).map Prod.fst).getD e, none⟩
  | ⟨e, none⟩, .initiate now => ⟨(initiateExpiry e now).getD e, none⟩
  | ⟨e, none⟩, .finalize now => ⟨e, finalizeExpiry minGrace e now⟩

def run {D : Type} [DecidableEq D] (H : D → D) (stepCap minGrace : Nat) :
    Ledger D → List (Action D) → Ledger D
  | l, [] => l
  | l, a :: rest => run H stepCap minGrace (step H stepCap minGrace l a) rest

/-- A freshly funded escrow. -/
def fresh {D : Type} (t : OpenTerms D) : Ledger D := ⟨opened t, none⟩

structure LedgerSound {D : Type} (H : D → D) (t : OpenTerms D) (l : Ledger D) : Prop where
  escrow : Sound H t l.escrow
  refund : ∀ r, l.refunded = some r → l.escrow.paid + r = t.maxTicks * t.unitPrice

theorem fresh_sound {D : Type} (H : D → D) (t : OpenTerms D) : LedgerSound H t (fresh t) :=
  ⟨opened_sound H t, fun r hr => by simp [fresh] at hr⟩

theorem step_sound {D : Type} [DecidableEq D] {H : D → D} {stepCap minGrace : Nat}
    {t : OpenTerms D} {l : Ledger D} (a : Action D) (h : LedgerSound H t l) :
    LedgerSound H t (step H stepCap minGrace l a) := by
  rcases l with ⟨e, _ | r⟩
  · have hs : Sound H t e := h.escrow
    cases a with
    | claim tick p =>
      show LedgerSound H t ⟨((claim H stepCap e tick p).map Prod.fst).getD e, none⟩
      cases hc : claim H stepCap e tick p with
      | none => exact ⟨hs, fun r hr => by simp at hr⟩
      | some out => exact ⟨(claim_sound hs hc).1, fun r hr => by simp at hr⟩
    | initiate now =>
      show LedgerSound H t ⟨(initiateExpiry e now).getD e, none⟩
      cases hi : initiateExpiry e now with
      | none => exact ⟨hs, fun r hr => by simp at hr⟩
      | some e' => exact ⟨(initiate_sound hs hi).1, fun r hr => by simp at hr⟩
    | finalize now =>
      show LedgerSound H t ⟨e, finalizeExpiry minGrace e now⟩
      exact ⟨hs, fun r hr => finalize_conserves hs hr⟩
  · cases a <;> exact h

theorem run_sound {D : Type} [DecidableEq D] {H : D → D} {stepCap minGrace : Nat}
    {t : OpenTerms D} (actions : List (Action D)) :
    ∀ {l : Ledger D}, LedgerSound H t l → LedgerSound H t (run H stepCap minGrace l actions) := by
  induction actions with
  | nil => intro l h; exact h
  | cons a rest ih => intro l h; exact ih (step_sound a h)

/-- (a) Chain invariant: whatever is submitted, in whatever order, the stored preimage is a
    genuine `settledTick`-th preimage of the committed root. -/
theorem chain_invariant {D : Type} [DecidableEq D] (H : D → D) (stepCap minGrace : Nat)
    (t : OpenTerms D) (actions : List (Action D)) :
    iter H (run H stepCap minGrace (fresh t) actions).escrow.settledTick
      (run H stepCap minGrace (fresh t) actions).escrow.lastPreimage = t.payRoot :=
  (run_sound actions (fresh_sound H t)).escrow.chain

/-- (a) Every preimage a reachable escrow accepts at `tick` satisfies `H^tick(p) = payRoot`. -/
theorem accepted_preimage_is_genuine {D : Type} [DecidableEq D] (H : D → D)
    (stepCap minGrace : Nat) (t : OpenTerms D) (actions : List (Action D)) (tick : Nat) (p : D)
    (out : Escrow D × Nat)
    (accepted : claim H stepCap (run H stepCap minGrace (fresh t) actions).escrow tick p
      = some out) :
    iter H tick p = t.payRoot :=
  (claim_sound (run_sound actions (fresh_sound H t)).escrow accepted).2.2.2.2.2.2

/-- (c) Never overpays: the claims have paid exactly `settledTick * unitPrice`, which is at
    most the deposit. -/
theorem never_overpays {D : Type} [DecidableEq D] (H : D → D) (stepCap minGrace : Nat)
    (t : OpenTerms D) (actions : List (Action D)) :
    (run H stepCap minGrace (fresh t) actions).escrow.paid =
        (run H stepCap minGrace (fresh t) actions).escrow.settledTick * t.unitPrice ∧
      (run H stepCap minGrace (fresh t) actions).escrow.paid ≤ t.maxTicks * t.unitPrice := by
  have hs := (run_sound (stepCap := stepCap) (minGrace := minGrace) actions
    (fresh_sound H t)).escrow
  refine ⟨hs.paidIsSettled, ?_⟩
  rw [hs.paidIsSettled]
  exact Nat.mul_le_mul_right _ hs.inRange

/-- (d) Refund conservation in every interleaving: once finalize has succeeded, what the claims
    paid plus the refund is exactly the deposit. -/
theorem refund_conservation {D : Type} [DecidableEq D] (H : D → D) (stepCap minGrace : Nat)
    (t : OpenTerms D) (actions : List (Action D)) (r : Nat)
    (closed : (run H stepCap minGrace (fresh t) actions).refunded = some r) :
    (run H stepCap minGrace (fresh t) actions).escrow.paid + r = t.maxTicks * t.unitPrice :=
  (run_sound actions (fresh_sound H t)).refund r closed

/-- (d) A refunded escrow is final: no later instruction pays or refunds anything. -/
theorem closed_is_final {D : Type} [DecidableEq D] (H : D → D) (stepCap minGrace : Nat)
    (actions : List (Action D)) :
    ∀ (l : Ledger D) (r : Nat), l.refunded = some r →
      run H stepCap minGrace l actions = l := by
  induction actions with
  | nil => intro l r _; rfl
  | cons a rest ih =>
    intro l r hr
    rcases l with ⟨e, _ | r'⟩
    · simp at hr
    · have hstep : step H stepCap minGrace ⟨e, some r'⟩ a = ⟨e, some r'⟩ := by
        cases a <;> rfl
      show run H stepCap minGrace (step H stepCap minGrace ⟨e, some r'⟩ a) rest = _
      rw [hstep]
      exact ih ⟨e, some r'⟩ r' rfl

/-- A finalize that names a slot before `bound`; other instructions are unconstrained. -/
def Action.FinalizesBefore {D : Type} (bound : Nat) : Action D → Prop
  | .finalize now => now < bound
  | _ => True

/-- (e) Claim window: as long as every finalize attempt names a slot before
    `expirySlot + claimGraceSlots + 1 + minGrace`, no interleaving of claims, initiations and
    finalize attempts closes the escrow or refunds anything. -/
theorem no_refund_before_window {D : Type} [DecidableEq D] (H : D → D)
    (stepCap minGrace : Nat) (t : OpenTerms D) (actions : List (Action D)) :
    ∀ (l : Ledger D), LedgerSound H t l → l.refunded = none →
      (∀ a ∈ actions,
        Action.FinalizesBefore (t.expirySlot + t.claimGraceSlots + 1 + minGrace) a) →
      (run H stepCap minGrace l actions).refunded = none := by
  induction actions with
  | nil => intro l _ hlive _; exact hlive
  | cons a rest ih =>
    intro l hl hlive hall
    have ha := hall a (List.mem_cons_self ..)
    refine ih _ (step_sound a hl) ?_ (fun b hb => hall b (List.mem_cons_of_mem _ hb))
    rcases l with ⟨e, _ | r⟩
    · cases a with
      | claim tick p => rfl
      | initiate now => rfl
      | finalize now =>
        show finalizeExpiry minGrace e now = none
        cases hf : finalizeExpiry minGrace e now with
        | none => rfl
        | some r =>
          have hlate := finalize_not_before hl.escrow hf
          have hearly : now < t.expirySlot + t.claimGraceSlots + 1 + minGrace := ha
          omega
    · simp at hlive

/-! ## 5. Honest completeness -/

/-- The preimage the payer reveals for tick `k` of a chain of `maxTicks` steps over `seed`. -/
def tickPreimage {D : Type} (H : D → D) (seed : D) (maxTicks k : Nat) : D :=
  iter H (maxTicks - k) seed

/-- The stored preimage is the payer's own value for the settled tick. -/
def OnHonestChain {D : Type} (H : D → D) (seed : D) (maxTicks : Nat) (e : Escrow D) : Prop :=
  e.maxTicks = maxTicks ∧ e.lastPreimage = tickPreimage H seed maxTicks e.settledTick

theorem opened_on_honest_chain {D : Type} (H : D → D) (seed : D) (t : OpenTerms D)
    (root : t.payRoot = iter H t.maxTicks seed) :
    OnHonestChain H seed t.maxTicks (opened t) :=
  ⟨rfl, root⟩

/-- (b) The payer's preimage for any later tick within the step cap is accepted. -/
theorem honest_claim_accepted {D : Type} [DecidableEq D] {H : D → D} {stepCap : Nat} {seed : D}
    {maxTicks : Nat} {e : Escrow D} {tick : Nat}
    (hon : OnHonestChain H seed maxTicks e) (later : e.settledTick < tick)
    (inRange : tick ≤ maxTicks) (gap : tick - e.settledTick ≤ stepCap) :
    claim H stepCap e tick (tickPreimage H seed maxTicks tick) =
      some (advance e tick (tickPreimage H seed maxTicks tick),
        (tick - e.settledTick) * e.unitPrice) := by
  apply claim_of_admissible
  have hM := hon.1
  have hsum : tick - e.settledTick + (maxTicks - tick) = maxTicks - e.settledTick := by omega
  have hpre : iter H (tick - e.settledTick) (tickPreimage H seed maxTicks tick) =
      e.lastPreimage := by
    rw [hon.2]
    unfold tickPreimage
    rw [← iter_add, hsum]
  unfold Admissible
  exact ⟨later, by omega, gap, hpre⟩

/-- Checkpoint ticks that strictly increase from `settled`, stay within `maxTicks`, and are at
    most `stepCap` apart. -/
def Checkpoints (stepCap maxTicks : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | settled, t :: rest =>
    settled < t ∧ t ≤ maxTicks ∧ t - settled ≤ stepCap ∧ Checkpoints stepCap maxTicks t rest

/-- The last checkpoint (`settled` when there is none). -/
def lastTick : Nat → List Nat → Nat
  | settled, [] => settled
  | _, t :: rest => lastTick t rest

theorem checkpoints_nil (stepCap maxTicks settled : Nat) :
    Checkpoints stepCap maxTicks settled [] := trivial

theorem checkpoints_cons {stepCap maxTicks settled t : Nat} {rest : List Nat} :
    Checkpoints stepCap maxTicks settled (t :: rest) ↔
      settled < t ∧ t ≤ maxTicks ∧ t - settled ≤ stepCap ∧
        Checkpoints stepCap maxTicks t rest := Iff.rfl

theorem lastTick_snoc (t : Nat) : ∀ (ts : List Nat) (settled : Nat),
    lastTick settled (ts ++ [t]) = t
  | [], _ => rfl
  | _ :: rest, _ => lastTick_snoc t rest _

theorem checkpoints_snoc {stepCap maxTicks t : Nat} : ∀ (ts : List Nat) (settled : Nat),
    Checkpoints stepCap maxTicks settled ts → lastTick settled ts < t → t ≤ maxTicks →
      t - lastTick settled ts ≤ stepCap → Checkpoints stepCap maxTicks settled (ts ++ [t])
  | [], settled, _, hlt, hle, hgap =>
    checkpoints_cons.mpr ⟨hlt, hle, hgap, checkpoints_nil ..⟩
  | u :: rest, settled, hck, hlt, hle, hgap => by
    obtain ⟨h1, h2, h3, h4⟩ := checkpoints_cons.mp hck
    exact checkpoints_cons.mpr ⟨h1, h2, h3, checkpoints_snoc rest u h4 hlt hle hgap⟩

/-- Submit the payer's preimages for the listed ticks in order; `none` if any is refused. -/
def claimAll {D : Type} [DecidableEq D] (H : D → D) (stepCap : Nat) (seed : D)
    (maxTicks : Nat) : Escrow D → List Nat → Option (Escrow D)
  | e, [] => some e
  | e, t :: rest =>
    match claim H stepCap e t (tickPreimage H seed maxTicks t) with
    | none => none
    | some out => claimAll H stepCap seed maxTicks out.1 rest

/-- (b) Honest completeness: every increasing sequence of checkpoints with gaps `≤ stepCap` is
    accepted in full, ends at its last tick, and pays `unitPrice` per tick advanced. -/
theorem honest_checkpoints_accepted {D : Type} [DecidableEq D] (H : D → D) (stepCap : Nat)
    (seed : D) (maxTicks : Nat) :
    ∀ (ts : List Nat) (e : Escrow D), OnHonestChain H seed maxTicks e →
      Checkpoints stepCap maxTicks e.settledTick ts →
      ∃ e', claimAll H stepCap seed maxTicks e ts = some e' ∧
        e'.settledTick = lastTick e.settledTick ts ∧
        e'.paid + e.settledTick * e.unitPrice =
          e.paid + lastTick e.settledTick ts * e.unitPrice ∧
        OnHonestChain H seed maxTicks e' ∧ e'.unitPrice = e.unitPrice
  | [], e, hon, _ => ⟨e, rfl, rfl, rfl, hon, rfl⟩
  | t :: rest, e, hon, hck => by
    obtain ⟨hlt, hle, hgap, hrest⟩ := checkpoints_cons.mp hck
    have hc := honest_claim_accepted (stepCap := stepCap) hon hlt hle hgap
    have hon' : OnHonestChain H seed maxTicks
        (advance e t (tickPreimage H seed maxTicks t)) := ⟨hon.1, rfl⟩
    obtain ⟨e', h1, h2, h3, h4, h5⟩ :=
      honest_checkpoints_accepted H stepCap seed maxTicks rest
        (advance e t (tickPreimage H seed maxTicks t)) hon' hrest
    have h3' : e'.paid + t * e.unitPrice =
        e.paid + (t - e.settledTick) * e.unitPrice + lastTick t rest * e.unitPrice := h3
    have hsplit := tick_mul_split (u := e.unitPrice) (Nat.le_of_lt hlt)
    refine ⟨e', ?_, h2, ?_, h4, h5⟩
    · show (match claim H stepCap e t (tickPreimage H seed maxTicks t) with
        | none => none
        | some out => claimAll H stepCap seed maxTicks out.1 rest) = some e'
      rw [hc]
      exact h1
    · show e'.paid + e.settledTick * e.unitPrice = e.paid + lastTick t rest * e.unitPrice
      omega

/-- The ticks `pq_tab_claim_checkpoints` walks down from the voucher tick `t`, highest first:
    `t, t - stepCap, …` until one is within `stepCap` of `settled`. -/
def checkpointsDesc (stepCap settled : Nat) : Nat → Nat → List Nat
  | 0, t => [t]
  | fuel + 1, t =>
    if t - settled ≤ stepCap then [t]
    else t :: checkpointsDesc stepCap settled fuel (t - stepCap)

/-- `pq_tab_claim_checkpoints`: the ticks a voucher at tick `t` is landed with, lowest first. -/
def claimCheckpoints (stepCap settled t : Nat) : List Nat :=
  if t ≤ settled then [] else (checkpointsDesc stepCap settled t t).reverse

theorem checkpointsDesc_valid {stepCap maxTicks settled : Nat} (positive : 0 < stepCap) :
    ∀ (fuel t : Nat), settled < t → t ≤ maxTicks → t - settled ≤ fuel →
      Checkpoints stepCap maxTicks settled (checkpointsDesc stepCap settled fuel t).reverse ∧
        lastTick settled (checkpointsDesc stepCap settled fuel t).reverse = t
  | 0, t, hlt, _, hfuel => by omega
  | fuel + 1, t, hlt, hle, hfuel => by
    by_cases hsmall : t - settled ≤ stepCap
    · rw [checkpointsDesc, ite_eq_left hsmall]
      exact ⟨checkpoints_cons.mpr ⟨hlt, hle, hsmall, checkpoints_nil ..⟩, rfl⟩
    · rw [checkpointsDesc, ite_eq_right hsmall, List.reverse_cons]
      have hbig : stepCap < t - settled := Nat.lt_of_not_le hsmall
      have hgt : stepCap < t := by omega
      have hlow : settled < t - stepCap := by omega
      have hcap : t - stepCap ≤ maxTicks := by omega
      have hfuel' : t - stepCap - settled ≤ fuel := by omega
      obtain ⟨ih1, ih2⟩ := checkpointsDesc_valid (maxTicks := maxTicks) positive fuel
        (t - stepCap) hlow hcap hfuel'
      have hl : lastTick settled (checkpointsDesc stepCap settled fuel (t - stepCap)).reverse < t := by
        rw [ih2]; exact Nat.sub_lt (Nat.lt_trans positive hgt) positive
      have hg : t - lastTick settled (checkpointsDesc stepCap settled fuel (t - stepCap)).reverse
          ≤ stepCap := by
        rw [ih2]; omega
      exact ⟨checkpoints_snoc _ _ ih1 hl hle hg, lastTick_snoc ..⟩

/-- The splitter's output is a valid checkpoint sequence ending at the voucher tick. -/
theorem claimCheckpoints_valid {stepCap maxTicks settled t : Nat} (positive : 0 < stepCap)
    (later : settled < t) (inRange : t ≤ maxTicks) :
    Checkpoints stepCap maxTicks settled (claimCheckpoints stepCap settled t) ∧
      lastTick settled (claimCheckpoints stepCap settled t) = t := by
  unfold claimCheckpoints
  rw [ite_eq_right (Nat.not_le.mpr later)]
  exact checkpointsDesc_valid positive t t later inRange (Nat.sub_le _ _)

/-- (b) Landing one voucher at tick `t` as the splitter's checkpoints is accepted in full and
    pays exactly `unitPrice` for each tick between the settled tick and `t`. -/
theorem voucher_split_accepted {D : Type} [DecidableEq D] (H : D → D) {stepCap : Nat}
    (seed : D) {maxTicks : Nat} {e : Escrow D} {t : Nat} (positive : 0 < stepCap)
    (hon : OnHonestChain H seed maxTicks e) (later : e.settledTick < t)
    (inRange : t ≤ maxTicks) :
    ∃ e', claimAll H stepCap seed maxTicks e (claimCheckpoints stepCap e.settledTick t)
        = some e' ∧
      e'.settledTick = t ∧
      e'.paid + e.settledTick * e.unitPrice = e.paid + t * e.unitPrice := by
  obtain ⟨hck, hlast⟩ := claimCheckpoints_valid positive later inRange
  obtain ⟨e', h1, h2, h3, _, _⟩ :=
    honest_checkpoints_accepted H stepCap seed maxTicks _ e hon hck
  rw [hlast] at h2 h3
  exact ⟨e', h1, h2, h3⟩

/-- (b) On a freshly opened escrow, one voucher at tick `t` split into checkpoints pays exactly
    `t * unitPrice` in total. -/
theorem voucher_split_pays_exactly {D : Type} [DecidableEq D] (H : D → D) {stepCap : Nat}
    (seed : D) (t : OpenTerms D) (root : t.payRoot = iter H t.maxTicks seed) {tick : Nat}
    (positive : 0 < stepCap) (nonzero : 0 < tick) (inRange : tick ≤ t.maxTicks) :
    ∃ e', claimAll H stepCap seed t.maxTicks (opened t) (claimCheckpoints stepCap 0 tick)
        = some e' ∧
      e'.settledTick = tick ∧ e'.paid = tick * t.unitPrice := by
  obtain ⟨e', h1, h2, h3⟩ := voucher_split_accepted H seed positive
    (opened_on_honest_chain H seed t root) (show (opened t).settledTick < tick from nonzero)
    inRange
  have h3' : e'.paid + 0 * t.unitPrice = 0 + tick * t.unitPrice := h3
  refine ⟨e', h1, h2, ?_⟩
  omega

/-- A claim that carries the payer's own preimage; other instructions are unconstrained. -/
def Action.ClaimsOnChain {D : Type} (H : D → D) (seed : D) (maxTicks : Nat) : Action D → Prop
  | .claim tick p => p = tickPreimage H seed maxTicks tick
  | _ => True

theorem step_on_honest_chain {D : Type} [DecidableEq D] {H : D → D} {stepCap minGrace : Nat}
    {seed : D} {maxTicks : Nat} {l : Ledger D} {a : Action D}
    (hon : OnHonestChain H seed maxTicks l.escrow)
    (ha : Action.ClaimsOnChain H seed maxTicks a) :
    OnHonestChain H seed maxTicks (step H stepCap minGrace l a).escrow := by
  rcases l with ⟨e, _ | r⟩
  · cases a with
    | claim tick p =>
      show OnHonestChain H seed maxTicks (((claim H stepCap e tick p).map Prod.fst).getD e)
      cases hc : claim H stepCap e tick p with
      | none => exact hon
      | some out =>
        obtain ⟨_, rfl⟩ := claim_some hc
        exact ⟨hon.1, ha⟩
    | initiate now =>
      show OnHonestChain H seed maxTicks ((initiateExpiry e now).getD e)
      cases hi : initiateExpiry e now with
      | none => exact hon
      | some e' =>
        obtain ⟨_, _, rfl⟩ := initiate_some hi
        exact hon
    | finalize now => exact hon
  · cases a <;> exact hon

/-- (e) The worker's claim lands throughout the window. Take any interleaving in which the
    claims carry preimages of the payer's chain and every finalize attempt names a slot before
    `expirySlot + claimGraceSlots + 1 + minGrace`; expiry may have been initiated at any point.
    Then the escrow is still live, and the payer's preimage for any later tick within the step
    cap is accepted and brings the total paid to `tick * unitPrice`. -/
theorem honest_claim_lands_in_window {D : Type} [DecidableEq D] (H : D → D)
    (stepCap minGrace : Nat) (seed : D) (t : OpenTerms D)
    (root : t.payRoot = iter H t.maxTicks seed) (actions : List (Action D))
    (early : ∀ a ∈ actions,
      Action.FinalizesBefore (t.expirySlot + t.claimGraceSlots + 1 + minGrace) a)
    (onChain : ∀ a ∈ actions, Action.ClaimsOnChain H seed t.maxTicks a)
    (tick : Nat)
    (later : (run H stepCap minGrace (fresh t) actions).escrow.settledTick < tick)
    (inRange : tick ≤ t.maxTicks)
    (gap : tick - (run H stepCap minGrace (fresh t) actions).escrow.settledTick ≤ stepCap) :
    ∃ e', step H stepCap minGrace (run H stepCap minGrace (fresh t) actions)
          (.claim tick (tickPreimage H seed t.maxTicks tick)) = ⟨e', none⟩ ∧
      e'.settledTick = tick ∧ e'.paid = tick * t.unitPrice := by
  have hlive := no_refund_before_window H stepCap minGrace t actions (fresh t)
    (fresh_sound H t) rfl early
  have hsound := run_sound (stepCap := stepCap) (minGrace := minGrace) actions
    (fresh_sound H t)
  have hon : ∀ (acts : List (Action D)) (l : Ledger D),
      OnHonestChain H seed t.maxTicks l.escrow →
      (∀ a ∈ acts, Action.ClaimsOnChain H seed t.maxTicks a) →
      OnHonestChain H seed t.maxTicks (run H stepCap minGrace l acts).escrow := by
    intro acts
    induction acts with
    | nil => intro l h _; exact h
    | cons a rest ih =>
      intro l h hall
      exact ih _ (step_on_honest_chain h (hall a (List.mem_cons_self ..)))
        (fun b hb => hall b (List.mem_cons_of_mem _ hb))
  have honest := hon actions (fresh t) (opened_on_honest_chain H seed t root) onChain
  generalize run H stepCap minGrace (fresh t) actions = l at hlive hsound honest later gap
  rcases l with ⟨e, _ | r⟩
  · have hc := honest_claim_accepted (stepCap := stepCap) honest later inRange gap
    refine ⟨advance e tick (tickPreimage H seed t.maxTicks tick), ?_, rfl, ?_⟩
    · show (⟨((claim H stepCap e tick (tickPreimage H seed t.maxTicks tick)).map
        Prod.fst).getD e, none⟩ : Ledger D) = _
      rw [hc]
      rfl
    · exact (claim_sound hsound.escrow hc).1.paidIsSettled
  · simp at hlive

/-- Replay a window against the worker's latest voucher. The SDK
derives earlier checkpoints by hashing from that voucher, without the
payer's seed. Include all finalize attempts, even rejected ones. -/
def checkWindow {D : Type} [DecidableEq D] (H : D → D) (tick : Nat) (word : D)
    (bound : Nat) (actions : List (Action D)) : Bool :=
  actions.all fun
    | .claim k p => decide (k ≤ tick) && decide (p = iter H (tick - k) word)
    | .finalize now => decide (now < bound)
    | .initiate _ => true

/-- If the voucher is the payer's, every checkpoint verified against
it is the payer's too. A check against just the public root could not
give this equality for an arbitrary step function. -/
theorem action_of_window {D : Type} [DecidableEq D] {H : D → D} {seed : D}
    {maxTicks bound tick : Nat} {actions : List (Action D)} {a : Action D}
    (inRange : tick ≤ maxTicks)
    (ok : checkWindow H tick (tickPreimage H seed maxTicks tick) bound actions = true)
    (mem : a ∈ actions) :
    Action.FinalizesBefore bound a ∧ Action.ClaimsOnChain H seed maxTicks a := by
  unfold checkWindow at ok
  have pass := List.all_eq_true.mp ok a mem
  cases a with
  | claim k p =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨le, word⟩ := pass
    refine ⟨trivial, ?_⟩
    change p = iter H (maxTicks - k) seed
    rw [word, tickPreimage, ← iter_add, show tick - k + (maxTicks - tick) = maxTicks - k by omega]
  | finalize now => exact ⟨show now < bound from of_decide_eq_true pass, trivial⟩
  | initiate now => exact ⟨trivial, trivial⟩

/-- An audited window is still live and a later in-cap voucher pays the
exact cumulative amount. No restriction on the order of instructions. -/
theorem checked_claim_lands {D : Type} [DecidableEq D] (H : D → D)
    (stepCap minGrace : Nat) (seed : D) (t : OpenTerms D)
    (root : t.payRoot = iter H t.maxTicks seed) (actions : List (Action D))
    (tick : Nat)
    (checked : checkWindow H tick (tickPreimage H seed t.maxTicks tick)
      (t.expirySlot + t.claimGraceSlots + 1 + minGrace) actions = true)
    (later : (run H stepCap minGrace (fresh t) actions).escrow.settledTick < tick)
    (inRange : tick ≤ t.maxTicks)
    (gap : tick - (run H stepCap minGrace (fresh t) actions).escrow.settledTick ≤ stepCap) :
    ∃ e', step H stepCap minGrace (run H stepCap minGrace (fresh t) actions)
          (.claim tick (tickPreimage H seed t.maxTicks tick)) = ⟨e', none⟩ ∧
      e'.settledTick = tick ∧ e'.paid = tick * t.unitPrice :=
  honest_claim_lands_in_window H stepCap minGrace seed t root actions
    (fun _ mem => (action_of_window inRange checked mem).1)
    (fun _ mem => (action_of_window inRange checked mem).2) tick later inRange gap

/-! ## 6. Forgery reduction -/

/-- Walk two chains that agree after `n` steps and return the first pair of values with equal
    images. -/
def extractCollision {D : Type} [DecidableEq D] (H : D → D) : Nat → D → D → Option (D × D)
  | 0, _, _ => none
  | n + 1, a, b => if H a = H b then some (a, b) else extractCollision H n (H a) (H b)

/-- Two distinct inputs of `H` with the same image, found `i < n` steps along the chains from
    `a` and `b`. -/
def IsChainCollision {D : Type} (H : D → D) (n : Nat) (a b : D) (c : D × D) : Prop :=
  c.1 ≠ c.2 ∧ H c.1 = H c.2 ∧ ∃ i, i < n ∧ c.1 = iter H i a ∧ c.2 = iter H i b

/-- Two different values whose chains meet after `n` steps always yield a collision of `H`. -/
theorem extractCollision_sound {D : Type} [DecidableEq D] (H : D → D) :
    ∀ (n : Nat) (a b : D), a ≠ b → iter H n a = iter H n b →
      match extractCollision H n a b with
      | some c => IsChainCollision H n a b c
      | none => False
  | 0, _, _, hne, heq => hne heq
  | n + 1, a, b, hne, heq => by
    unfold extractCollision
    by_cases hstep : H a = H b
    · rw [ite_eq_left hstep]
      exact ⟨hne, hstep, 0, Nat.succ_pos n, rfl, rfl⟩
    · rw [ite_eq_right hstep]
      have ih := extractCollision_sound H n (H a) (H b) hstep heq
      cases hx : extractCollision H n (H a) (H b) with
      | none => rw [hx] at ih; exact ih
      | some c =>
        rw [hx] at ih
        obtain ⟨h1, h2, i, hi, h3, h4⟩ := ih
        exact ⟨h1, h2, i + 1, Nat.succ_lt_succ hi, h3, h4⟩

/-- (f) A forged preimage is a collision. If a reachable escrow whose root is the payer's
    `H^maxTicks(seed)` accepts a claim at `tick` with a preimage other than the payer's own
    value for that tick, then walking the forged chain and the payer's chain returns two
    distinct inputs of `H` with the same image, within the first `tick` steps of the two
    chains. This holds whatever earlier claims were accepted, forged or not. -/
theorem forged_preimage_yields_collision {D : Type} [DecidableEq D] (H : D → D)
    (stepCap minGrace : Nat) (seed : D) (t : OpenTerms D)
    (root : t.payRoot = iter H t.maxTicks seed) (actions : List (Action D)) (tick : Nat)
    (p : D) (out : Escrow D × Nat)
    (accepted : claim H stepCap (run H stepCap minGrace (fresh t) actions).escrow tick p
      = some out)
    (forged : p ≠ tickPreimage H seed t.maxTicks tick) :
    match extractCollision H tick p (tickPreimage H seed t.maxTicks tick) with
    | some c => IsChainCollision H tick p (tickPreimage H seed t.maxTicks tick) c
    | none => False := by
  have hs := (run_sound (stepCap := stepCap) (minGrace := minGrace) actions
    (fresh_sound H t)).escrow
  obtain ⟨ok, _⟩ := claim_some accepted
  have hle : tick ≤ t.maxTicks := by
    have h1 := ok.2.1
    have h2 := hs.sameMaxTicks
    omega
  have hforged : iter H tick p = t.payRoot := (claim_sound hs accepted).2.2.2.2.2.2
  have hhonest : iter H tick (tickPreimage H seed t.maxTicks tick) = t.payRoot := by
    unfold tickPreimage
    rw [← iter_add, Nat.add_sub_of_le hle, root]
  exact extractCollision_sound H tick p _ forged (hforged.trans hhonest.symm)

/-- What an accepted claim beyond the last revealed tick hands back. -/
inductive ForgeryWitness (D : Type) where
  /-- Two inputs of `H`. -/
  | collision (x y : D)
  /-- One input of `H`. -/
  | inversion (x : D)

/-- A collision is two distinct inputs with one image; an inversion is a preimage under `H` of
    `revealed`. -/
def ForgeryWitness.Valid {D : Type} (H : D → D) (revealed : D) : ForgeryWitness D → Prop
  | .collision x y => x ≠ y ∧ H x = H y
  | .inversion x => H x = revealed

/-- From a claim `(tick, p)` and the chain value `revealed` at an earlier tick `r`, compute
    `x = H^(tick - r - 1)(p)`. If `H x = revealed` it inverts `H` at `revealed`; otherwise
    the chains from `H x` and `revealed` collide before the root. Uses no secret of the
    payer. -/
def extractForgery {D : Type} [DecidableEq D] (H : D → D) (r tick : Nat) (revealed p : D) :
    Option (ForgeryWitness D) :=
  if H (iter H (tick - r - 1) p) = revealed then
    some (.inversion (iter H (tick - r - 1) p))
  else
    (extractCollision H r (H (iter H (tick - r - 1) p)) revealed).map
      (fun c => .collision c.1 c.2)

/-- (f) Forgery reduction against a payer that has revealed nothing past tick `r`. Let
    `revealed` be any value with `H^r(revealed) = payRoot` (the payer's tick-`r` preimage, or
    `payRoot` itself for `r = 0`). Every claim a reachable escrow accepts at a tick beyond `r`
    yields, by a computation on public values only, either a preimage of `revealed` under `H`
    or two distinct inputs of `H` with the same image. -/
theorem extractForgery_sound {D : Type} [DecidableEq D] (H : D → D) (stepCap minGrace : Nat)
    (t : OpenTerms D) (actions : List (Action D)) (r tick : Nat) (revealed p : D)
    (out : Escrow D × Nat)
    (onChain : iter H r revealed = t.payRoot) (beyond : r < tick)
    (accepted : claim H stepCap (run H stepCap minGrace (fresh t) actions).escrow tick p
      = some out) :
    match extractForgery H r tick revealed p with
    | some w => w.Valid H revealed
    | none => False := by
  have hgenuine : iter H tick p = t.payRoot :=
    accepted_preimage_is_genuine H stepCap minGrace t actions tick p out accepted
  have hsum : r + 1 + (tick - r - 1) = tick := by omega
  have hmeet : iter H r (H (iter H (tick - r - 1) p)) = iter H r revealed := by
    have h1 : iter H (r + 1) (iter H (tick - r - 1) p) = iter H tick p := by
      rw [← iter_add, hsum]
    have h2 : iter H (r + 1) (iter H (tick - r - 1) p) =
        iter H r (H (iter H (tick - r - 1) p)) := rfl
    rw [← h2, h1, hgenuine, onChain]
  unfold extractForgery
  by_cases hinv : H (iter H (tick - r - 1) p) = revealed
  · rw [ite_eq_left hinv]
    exact hinv
  · rw [ite_eq_right hinv]
    have hc := extractCollision_sound H r _ _ hinv hmeet
    cases hx : extractCollision H r (H (iter H (tick - r - 1) p)) revealed with
    | none => rw [hx] at hc; exact hc
    | some c =>
      rw [hx] at hc
      exact ⟨hc.1, hc.2.1⟩

/-! ## 7. Payout split, term validation and pool terms -/

/-- (g) The royalty, worker and treasury payouts of an accepted claim add up to what the claim
    takes out of the escrow. -/
theorem claim_split_conserves {D : Type} [DecidableEq D] {H : D → D} {stepCap : Nat}
    {e : Escrow D} {tick : Nat} {p : D} {out : Escrow D × Nat}
    {bpsDenom treasuryBps royaltyBps : Nat} (isDregg : Bool)
    (hDenom : 0 < bpsDenom) (hRoy : royaltyBps ≤ bpsDenom) (hTreas : treasuryBps ≤ bpsDenom)
    (accepted : claim H stepCap e tick p = some out) :
    (computePaymentSplit bpsDenom out.2 isDregg treasuryBps royaltyBps).totalSum =
        (tick - e.settledTick) * e.unitPrice ∧
      out.1.paid = e.paid +
        (computePaymentSplit bpsDenom out.2 isDregg treasuryBps royaltyBps).totalSum := by
  obtain ⟨_, rfl⟩ := claim_some accepted
  have h := payment_split_conserves_total (totalAmount := (tick - e.settledTick) * e.unitPrice)
    isDregg hDenom hRoy hTreas
  exact ⟨h, by rw [h]; rfl⟩

/-- (g) A `$DREGG` escrow for a model without royalty pays the whole claim to the worker. -/
theorem dregg_claim_pays_worker_in_full {D : Type} [DecidableEq D] {H : D → D} {stepCap : Nat}
    {e : Escrow D} {tick : Nat} {p : D} {out : Escrow D × Nat} {bpsDenom treasuryBps : Nat}
    (accepted : claim H stepCap e tick p = some out) :
    (computePaymentSplit bpsDenom out.2 true treasuryBps 0).workerPayout =
        (tick - e.settledTick) * e.unitPrice ∧
      (computePaymentSplit bpsDenom out.2 true treasuryBps 0).treasuryPayout = 0 ∧
      (computePaymentSplit bpsDenom out.2 true treasuryBps 0).creatorRoyalty = 0 := by
  obtain ⟨_, rfl⟩ := claim_some accepted
  have h := dregg_payment_zero_treasury_and_full_worker (bpsDenom := bpsDenom)
    (totalAmount := (tick - e.settledTick) * e.unitPrice) (treasuryBps := treasuryBps)
  exact ⟨h.2.2, h.1, h.2.1⟩

theorem validate_some {D : Type} {maxAllowanceTicks minGrace u64Limit : Nat} {t : OpenTerms D}
    {now deposit : Nat} (h : validate maxAllowanceTicks minGrace u64Limit t now = some deposit) :
    deposit = t.maxTicks * t.unitPrice ∧ deposit < u64Limit ∧
      t.maxTicks ≤ maxAllowanceTicks ∧ minGrace ≤ t.claimGraceSlots ∧
      t.expirySlot + t.claimGraceSlots + minGrace < u64Limit := by
  unfold validate at h
  split at h
  next ok =>
    injection h with h
    exact ⟨h.symm, h ▸ ok.2.2.2.2.2.2, ok.2.1, ok.2.2.2.1, ok.2.2.2.2.2.1⟩
  next => cases h

/-- For validated terms no `u64` computation of the state machine overflows: every claim
    payout and every refund is at most the deposit, which is below `u64Limit`. -/
theorem validated_claim_fits_u64 {D : Type} [DecidableEq D] {H : D → D}
    {stepCap maxAllowanceTicks minGrace u64Limit : Nat} {t : OpenTerms D} {now deposit : Nat}
    {e : Escrow D} {tick : Nat} {p : D} {out : Escrow D × Nat}
    (valid : validate maxAllowanceTicks minGrace u64Limit t now = some deposit)
    (hs : Sound H t e) (accepted : claim H stepCap e tick p = some out) :
    out.2 ≤ deposit ∧ e.remainingDeposit ≤ deposit ∧ deposit < u64Limit := by
  obtain ⟨rfl, hfit, _⟩ := validate_some valid
  obtain ⟨_, hpay, _⟩ := claim_sound hs accepted
  obtain ⟨ok, _⟩ := claim_some accepted
  have h1 := ok.2.1
  have h2 := hs.sameMaxTicks
  refine ⟨?_, ?_, hfit⟩
  · rw [hpay]
    exact Nat.mul_le_mul_right _ (by omega)
  · unfold Escrow.remainingDeposit
    rw [hs.sameUnitPrice, hs.sameMaxTicks]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- The fields of `PoolTabTerms` the state machine reads. -/
structure PoolTerms (D : Type) where
  payRoot : D
  maxTicks : Nat
  expirySlot : Nat
  claimGraceSlots : Nat

/-- `PoolTabTerms::expand` for a pool denomination of `amount`. -/
def PoolTerms.expand {D : Type} (terms : PoolTerms D) (amount : Nat) : Option (OpenTerms D) :=
  if terms.maxTicks = 0 ∨ amount % terms.maxTicks ≠ 0 then none
  else some
    { payRoot := terms.payRoot
      maxTicks := terms.maxTicks
      unitPrice := amount / terms.maxTicks
      expirySlot := terms.expirySlot
      claimGraceSlots := terms.claimGraceSlots }

/-- (h) `expand` succeeds exactly when the tick count is non-zero and divides the amount. -/
theorem pool_expand_some_iff {D : Type} (terms : PoolTerms D) (amount : Nat) :
    (terms.expand amount).isSome ↔ terms.maxTicks ≠ 0 ∧ terms.maxTicks ∣ amount := by
  unfold PoolTerms.expand
  by_cases hbad : terms.maxTicks = 0 ∨ amount % terms.maxTicks ≠ 0
  · rw [ite_eq_left hbad]
    constructor
    · intro h; cases h
    · intro h
      cases hbad with
      | inl h0 => exact absurd h0 h.1
      | inr hmod => exact absurd (Nat.mod_eq_zero_of_dvd h.2) hmod
  · rw [ite_eq_right hbad]
    constructor
    · intro _
      refine ⟨fun h0 => hbad (Or.inl h0), Nat.dvd_of_mod_eq_zero ?_⟩
      cases Nat.decEq (amount % terms.maxTicks) 0 with
      | isTrue h => exact h
      | isFalse h => exact absurd (Or.inr h) hbad
    · intro _; rfl

/-- (h) The expanded terms keep the pool's tick count and commit exactly the denomination:
    `unitPrice * maxTicks = amount`. -/
theorem pool_expand_deposit {D : Type} {terms : PoolTerms D} {amount : Nat} {t : OpenTerms D}
    (h : terms.expand amount = some t) :
    t.unitPrice * t.maxTicks = amount ∧ t.maxTicks = terms.maxTicks ∧
      t.payRoot = terms.payRoot ∧ t.expirySlot = terms.expirySlot ∧
      t.claimGraceSlots = terms.claimGraceSlots := by
  unfold PoolTerms.expand at h
  split at h
  next => cases h
  next hok =>
    injection h with h
    subst h
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    have hmod : amount % terms.maxTicks = 0 := by
      cases Nat.decEq (amount % terms.maxTicks) 0 with
      | isTrue h => exact h
      | isFalse h => exact absurd (Or.inr h) hok
    have hdiv := Nat.div_add_mod amount terms.maxTicks
    show amount / terms.maxTicks * terms.maxTicks = amount
    rw [Nat.mul_comm]
    omega

/-- (h) A pool-funded escrow that validates escrows the pool denomination, and after any
    interleaving that ends in a refund, claims plus refund return exactly that denomination. -/
theorem pool_funded_escrow_conserves_denomination {D : Type} [DecidableEq D] (H : D → D)
    (stepCap minGrace maxAllowanceTicks u64Limit : Nat) (terms : PoolTerms D)
    (amount now deposit : Nat) (t : OpenTerms D) (actions : List (Action D)) (r : Nat)
    (expanded : terms.expand amount = some t)
    (valid : validate maxAllowanceTicks minGrace u64Limit t now = some deposit)
    (closed : (run H stepCap minGrace (fresh t) actions).refunded = some r) :
    deposit = amount ∧
      (run H stepCap minGrace (fresh t) actions).escrow.paid + r = amount := by
  have hdep := (pool_expand_deposit expanded).1
  have hval := (validate_some valid).1
  have hcons := refund_conservation H stepCap minGrace t actions r closed
  rw [Nat.mul_comm] at hdep
  exact ⟨hval.trans hdep, hcons.trans hdep⟩

/-! ## 8. Deployed values -/

/-- `MAX_CLAIM_STEP_TICKS`. -/
def deployedStepCap : Nat := 4096
/-- `MAX_ALLOWANCE_TICKS`. -/
def deployedMaxAllowanceTicks : Nat := 2 ^ 20
/-- `MIN_CLAIM_GRACE_SLOTS`. -/
def deployedMinGrace : Nat := 150
def u64Limit : Nat := 2 ^ 64

/-- Deployed claim window: terms accepted at open keep the escrow unrefundable for at least
    `claimGraceSlots + 150 ≥ 300` slots after `expirySlot`, in every interleaving. -/
theorem deployed_claim_window {D : Type} [DecidableEq D] (H : D → D) (t : OpenTerms D)
    (openedAt deposit : Nat)
    (valid : validate deployedMaxAllowanceTicks deployedMinGrace u64Limit t openedAt
      = some deposit)
    (actions : List (Action D)) (now r : Nat)
    (finalized : finalizeExpiry deployedMinGrace
      (run H deployedStepCap deployedMinGrace (fresh t) actions).escrow now = some r) :
    t.expirySlot + t.claimGraceSlots + 151 ≤ now ∧ t.expirySlot + 301 ≤ now := by
  have hlate := finalize_not_before
    (run_sound (stepCap := deployedStepCap) (minGrace := deployedMinGrace) actions
      (fresh_sound H t)).escrow finalized
  have hgrace := (validate_some valid).2.2.2.1
  unfold deployedMinGrace at hlate hgrace
  omega

/-- Deployed claim window, as a statement about interleavings: finalize attempts before slot
    `expirySlot + claimGraceSlots + 151` never close the escrow. -/
theorem deployed_no_refund_before_window {D : Type} [DecidableEq D] (H : D → D)
    (t : OpenTerms D) (actions : List (Action D))
    (early : ∀ a ∈ actions,
      Action.FinalizesBefore (t.expirySlot + t.claimGraceSlots + 1 + deployedMinGrace) a) :
    (run H deployedStepCap deployedMinGrace (fresh t) actions).refunded = none :=
  no_refund_before_window H deployedStepCap deployedMinGrace t actions (fresh t)
    (fresh_sound H t) rfl early

/-- Deployed checkpointing: a voucher at any tick of the allowance, landed in steps of at most
    `4096` ticks, is accepted in full and pays `tick * unitPrice`. -/
theorem deployed_voucher_split_pays_exactly {D : Type} [DecidableEq D] (H : D → D) (seed : D)
    (t : OpenTerms D) (root : t.payRoot = iter H t.maxTicks seed) {tick : Nat}
    (nonzero : 0 < tick) (inRange : tick ≤ t.maxTicks) :
    ∃ e', claimAll H deployedStepCap seed t.maxTicks (opened t)
        (claimCheckpoints deployedStepCap 0 tick) = some e' ∧
      e'.settledTick = tick ∧ e'.paid = tick * t.unitPrice :=
  voucher_split_pays_exactly H seed t root (by decide) nonzero inRange

/-- Deployed split of a claim: with the `15%` treasury fee and any royalty up to the `25%`
    cap, the three payouts add up to the claim's gross payout. -/
theorem deployed_claim_split_conserves {D : Type} [DecidableEq D] {H : D → D} {e : Escrow D}
    {tick : Nat} {p : D} {out : Escrow D × Nat} (isDregg : Bool) (royalty : Nat)
    (hRoy : royalty ≤ deployedMaxRoyaltyBps)
    (accepted : claim H deployedStepCap e tick p = some out) :
    (computePaymentSplit deployedBpsDenom out.2 isDregg deployedTreasuryBps royalty).totalSum =
      (tick - e.settledTick) * e.unitPrice :=
  (claim_split_conserves isDregg (by decide)
    (by unfold deployedMaxRoyaltyBps deployedBpsDenom at *; omega) (by decide) accepted).1

end Dreggference.TabEscrow
