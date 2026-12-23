/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import Dsig.Tactics.StdAxioms
import Dsig.Piop.Core

/-!
# `Dsig.Crypto.BeltWal`: a leaf is released once, behind a permit that opens nothing early

A threshold signer of one-time leaves keeps a latch: the next unused leaf and the digest last
bound. The latch lives in two alternating slots of a disk and a checkpoint (`anchor`) kept where
the disk's owner cannot roll it back. Shares of a signature reach the signer masked, each with an
affine one-time MAC tag.

* `openPermit` releases the unmasked shares of leaf `leaf` only when a quorum of distinct parties
  answered, the latch is readable and at `leaf`, the write that burns `leaf` reads back, and every
  share's MAC equation holds on the masked value. It then returns the burned latch.
* `masked_residual`: the MAC equation checked on a masked value with the offset `β - α r` leaves
  `e_tag - α e_value`, the errors alone; `verifyShare` multiplies it by a checked unit before the
  zero test, so the test's one bit is all that leaves.
* `wrong_value_fixes_alpha`: a party that sends another value than its share passes the check
  under at most one `α`, and its own share and tag say nothing about `α`.
* `bad_share_aborts`: a collection holding one failing share aborts and leaves the latch as it was,
  whatever the other shares are.
* `no_leaf_twice_across_crashes`: over any sequence of requests, restarts, torn writes and damaged
  slots, cut at any point of a request, the leaves released are strictly increasing and at or
  above the checkpoint the run started from. No assumption on the first state.
* `detectEquivocation`: two signed headers of one lair and one sequence number with different
  states. A lair that signs one state a sequence number is never blamed
  (`detect_never_blames_one_history`), and two such headers always are (`detect_catches`).

`Dsig.Crypto.BeltLatch` is the same rule for the record of `identity/crates/dregg-belt`, with any
earlier write restorable; here the storage is the two slots, so that a torn write of the slot
being replaced and a damaged idle slot are steps of the model. A lost checkpoint and a forged
slot MAC are outside it.
-/

namespace Dsig.Crypto.BeltWal

open Dsig.Piop
open Dsig.Piop.CommRingOps

set_option autoImplicit false

abbrev Digest := List UInt8

/-- `threshold` of `parties`. -/
structure Quorum where
  threshold : Nat
  parties : Nat
  deriving DecidableEq, Repr, Inhabited

def Quorum.valid (q : Quorum) : Bool := decide (1 ≤ q.threshold ∧ q.threshold ≤ q.parties)

/-! ## The two slots -/

structure Slot where
  lair : Nat
  generation : Nat
  head : Digest
  macValid : Bool
  deriving DecidableEq, Repr, Inhabited

structure TwoSlot where
  even : Option Slot
  odd : Option Slot
  /-- The checkpoint outside the disk's rollback domain. -/
  anchor : Nat
  staged : Option Slot
  deriving DecidableEq, Repr, Inhabited

namespace TwoSlot

/-- A write, complete or torn, replaces only the slot of its generation's parity. -/
def writeSlot (wal : TwoSlot) (s : Slot) : TwoSlot :=
  if s.generation % 2 = 0 then { wal with even := some s, staged := none }
  else { wal with odd := some s, staged := none }

def init (lair leaf : Nat) (head : Digest) : TwoSlot :=
  writeSlot ⟨none, none, leaf, none⟩ ⟨lair, leaf, head, true⟩

def usable (lair parity : Nat) (slot : Option Slot) : Option Slot :=
  slot.filter fun s => s.macValid && s.lair == lair && s.generation % 2 == parity

/-- The newest authentic slot, if it is not older than the checkpoint. -/
def recover (wal : TwoSlot) (lair : Nat) : Option Slot :=
  let best := match usable lair 0 wal.even, usable lair 1 wal.odd with
    | some a, some b => if a.generation ≤ b.generation then some b else some a
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  best.filter fun s => decide (wal.anchor ≤ s.generation)

theorem recover_above_anchor (w : TwoSlot) (lair : Nat) (s : Slot) (ok : w.recover lair = some s) :
    w.anchor ≤ s.generation := by
  unfold recover at ok
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp ok).2

def flush (w : TwoSlot) (complete : Bool) : TwoSlot :=
  match w.staged with
  | none => w
  | some s => w.writeSlot { s with macValid := complete }

def invalidate (w : TwoSlot) (g : Nat) : TwoSlot :=
  if g % 2 = 0 then { w with even := none, staged := none }
  else { w with odd := none, staged := none }

theorem flush_anchor (w : TwoSlot) (b : Bool) : (w.flush b).anchor = w.anchor := by
  unfold flush
  split
  · rfl
  · unfold writeSlot
    split <;> rfl

theorem invalidate_anchor (w : TwoSlot) (g : Nat) : (w.invalidate g).anchor = w.anchor := by
  unfold invalidate
  split <;> rfl

end TwoSlot

/-! ## The latch -/

/-- `lair`, `next` and `head` are a cache of the opened slot; the disk decides. -/
structure Latch where
  lair : Nat
  next : Nat
  head : Digest
  wal : TwoSlot := TwoSlot.init lair next head
  deriving DecidableEq, Repr, Inhabited

inductive Crash where
  | dropStaged | tornIdleWrite | flushedBeforePowerLoss | tornActiveSlot | idleSlotDamaged
  deriving DecidableEq, Repr

namespace Latch

def init (lair leaf : Nat) (head : Digest) : Latch := { lair := lair, next := leaf, head := head }

/-- Nothing staged, and the recovered slot is the cached one. -/
def ready (s : Latch) : Bool :=
  s.wal.staged.isNone &&
    match s.wal.recover s.lair with
    | none => false
    | some t => t.head == s.head && t.generation == s.next

theorem ready_anchor (s : Latch) (h : s.ready = true) : s.wal.anchor ≤ s.next := by
  unfold ready at h
  cases r : s.wal.recover s.lair with
  | none => simp [r] at h
  | some t =>
    rw [r] at h
    have e : t.generation = s.next :=
      eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
    rw [← e]
    exact s.wal.recover_above_anchor s.lair t r

def stage (s : Latch) (head : Digest) : Latch :=
  { s with wal := { s.wal with staged := some ⟨s.lair, s.next + 1, head, true⟩ } }

def flush (s : Latch) : Latch := { s with wal := s.wal.flush true }

/-- Stage, write, and move the checkpoint: leaf `next` is spent. -/
def burn (s : Latch) (head : Digest) : Latch :=
  let disk := (s.stage head).flush.wal
  { s with next := s.next + 1, head := head, wal := { disk with anchor := s.next + 1 } }

theorem burn_anchor (s : Latch) (head : Digest) : (s.burn head).wal.anchor = s.next + 1 := rfl

/-- What a restart finds after power is lost in `mode`. -/
def crash (s : Latch) (mode : Crash) : Latch :=
  let active := (s.wal.recover s.lair).getD ⟨s.lair, s.next, s.head, false⟩
  let disk := match mode with
    | .dropStaged => { s.wal with staged := none }
    | .tornIdleWrite => s.wal.flush false
    | .flushedBeforePowerLoss => s.wal.flush true
    | .tornActiveSlot => s.wal.invalidate active.generation
    | .idleSlotDamaged => s.wal.invalidate (active.generation + 1)
  match disk.recover s.lair with
  | none => { s with wal := disk }
  | some p => { s with wal := disk, next := p.generation, head := p.head }

theorem crash_anchor (s : Latch) (mode : Crash) : (s.crash mode).wal.anchor = s.wal.anchor := by
  unfold crash
  dsimp only
  cases mode <;> split <;>
    first | rfl | exact s.wal.flush_anchor _ | exact s.wal.invalidate_anchor _

end Latch

/-! ## Masked shares with affine MAC tags -/

section Mac

variable {R : Type} [LawfulCommRing R]

local instance : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩

/-- `τ = α s + β`. -/
def macTag (alpha beta share : R) : R := add (mul alpha share) beta

/-- `τ - (α m + β')`, the MAC equation on a masked value `m` with offset `β'`. -/
def maskedResidual (alpha betaMask masked tag : R) : R := sub tag (add (mul alpha masked) betaMask)

/-- **The masked check sees the errors alone.** With `m = s + r + e_value`, `τ = α s + β + e_tag`
and the offset `β - α r`, the residual is `e_tag - α e_value`: neither `s` nor `r` is in it. -/
theorem masked_residual (alpha beta s r eValue eTag : R) :
    maskedResidual alpha (sub beta (mul alpha r)) (add (add s r) eValue)
        (add (macTag alpha beta s) eTag) = sub eTag (mul alpha eValue) := by
  have h1 : add (mul alpha (add (add s r) eValue)) (sub beta (mul alpha r)) =
      add (add (mul alpha s) beta) (mul alpha eValue) := by
    rw [LawfulCommRing.left_distrib, LawfulCommRing.left_distrib, LawfulCommRing.sub_eq_add_neg]
    have e : add (add (add (mul alpha s) (mul alpha r)) (mul alpha eValue))
          (add beta (neg (mul alpha r))) =
        add (add (add (mul alpha s) beta) (mul alpha eValue))
          (add (mul alpha r) (neg (mul alpha r))) := by ac_rfl
    rw [e, LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]
  unfold maskedResidual macTag
  rw [h1, LawfulCommRing.sub_eq_add_neg, LawfulCommRing.neg_add, LawfulCommRing.sub_eq_add_neg]
  have e : add (add (add (mul alpha s) beta) eTag)
        (add (neg (add (mul alpha s) beta)) (neg (mul alpha eValue))) =
      add (add (add (mul alpha s) beta) (neg (add (mul alpha s) beta)))
        (add eTag (neg (mul alpha eValue))) := by ac_rfl
  rw [e, LawfulCommRing.add_right_neg, LawfulCommRing.zero_add]

/-- What a party sends: its masked share and the tag. -/
structure MacShare (R : Type) where
  party : Nat
  masked : R
  tag : R
  deriving DecidableEq

/-- What the permit holder was given beforehand, indexed by party, leaf and message: a one-time
offset and mask, and a unit with its inverse to blind each zero test. -/
structure MacKeys (R : Type) where
  alpha : R
  beta : Nat → Nat → Digest → R
  mask : Nat → Nat → Digest → R
  blind : Nat → Nat → Digest → R × R

/-- The residual of a share on its masked value. -/
def shareResidual (keys : MacKeys R) (leaf : Nat) (msg : Digest) (sh : MacShare R) : R :=
  maskedResidual keys.alpha
    (sub (keys.beta sh.party leaf msg) (mul keys.alpha (keys.mask sh.party leaf msg)))
    sh.masked sh.tag

/-- The zero test of the blinded residual; the blinder is checked to be a unit first. -/
def verifyShare [DecidableEq R] (keys : MacKeys R) (leaf : Nat) (msg : Digest) (sh : MacShare R) :
    Bool :=
  decide (mul (keys.blind sh.party leaf msg).2 (keys.blind sh.party leaf msg).1 = one ∧
    mul (keys.blind sh.party leaf msg).1 (shareResidual keys leaf msg sh) = zero)

theorem blinded_zero_iff (r ri d : R) (hu : mul ri r = one) : mul r d = zero ↔ d = zero := by
  constructor
  · intro h
    have t := congrArg (mul ri) h
    rwa [← LawfulCommRing.mul_assoc, hu, LawfulCommRing.one_mul, LawfulCommRing.mul_zero] at t
  · intro h
    rw [h, LawfulCommRing.mul_zero]

theorem verifyShare_residual [DecidableEq R] (keys : MacKeys R) (leaf : Nat) (msg : Digest)
    (sh : MacShare R) (ok : verifyShare keys leaf msg sh = true) :
    shareResidual keys leaf msg sh = zero := by
  simp only [verifyShare, decide_eq_true_eq] at ok
  exact (blinded_zero_iff _ _ _ ok.1).mp ok.2

/-! ## The permit -/

inductive Permit (R : Type) where
  | aborted
  | opened (leaf : Nat) (values : List R)
  deriving DecidableEq

def quorumOk (q : Quorum) (shares : List (MacShare R)) : Bool :=
  q.valid && decide (q.threshold ≤ shares.length) &&
    decide (shares.map MacShare.party).Nodup &&
    shares.all fun sh => decide (sh.party < q.parties)

variable [DecidableEq R]

/-- Everything that must hold before a mask is removed. -/
def barrier (q : Quorum) (keys : MacKeys R) (latch : Latch) (leaf : Nat) (msg : Digest)
    (shares : List (MacShare R)) : Bool :=
  quorumOk q shares && latch.ready && (leaf == latch.next) && (latch.burn msg).ready &&
    shares.all (verifyShare keys leaf msg)

/-- Unmask the shares of `leaf` and burn it, or abort and change nothing. -/
def openPermit (q : Quorum) (keys : MacKeys R) (latch : Latch) (leaf : Nat) (msg : Digest)
    (shares : List (MacShare R)) : Permit R × Latch :=
  if barrier q keys latch leaf msg shares then
    (.opened leaf (shares.map fun sh => sub sh.masked (keys.mask sh.party leaf msg)), latch.burn msg)
  else (.aborted, latch)

/-- What an opening proves: distinct parties, a quorum of them, each within the committee with a
zero residual, and the values are the unmasked shares. -/
theorem opened_spec (q : Quorum) (keys : MacKeys R) (latch latch' : Latch) (leaf : Nat)
    (msg : Digest) (shares : List (MacShare R)) (values : List R)
    (h : openPermit q keys latch leaf msg shares = (.opened leaf values, latch')) :
    (shares.map MacShare.party).Nodup ∧ q.threshold ≤ shares.length ∧
      (∀ sh ∈ shares, sh.party < q.parties ∧ shareResidual keys leaf msg sh = zero) ∧
      values = shares.map (fun sh => sub sh.masked (keys.mask sh.party leaf msg)) ∧
      latch' = latch.burn msg := by
  unfold openPermit at h
  split at h
  · rename_i ok
    simp only [barrier, quorumOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨_, ht⟩, hn⟩, hr⟩, _⟩, _⟩, _⟩, hm⟩ := ok
    exact ⟨hn, ht, fun sh hs => ⟨hr sh hs, verifyShare_residual keys leaf msg sh (hm sh hs)⟩,
      (Permit.opened.inj (Prod.mk.inj h).1).2.symm, (Prod.mk.inj h).2.symm⟩
  · cases (Prod.mk.inj h).1

/-- One party's share three times is not a quorum of three. -/
theorem duplicate_quorum_rejected (n : Nat) (keys : MacKeys R) (latch : Latch) (leaf : Nat)
    (msg : Digest) (sh : MacShare R) :
    openPermit ⟨3, n⟩ keys latch leaf msg [sh, sh, sh] = (.aborted, latch) := by
  unfold openPermit
  split
  · rename_i ok
    simp only [barrier, quorumOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact absurd List.mem_cons_self (List.nodup_cons.mp ok.1.1.1.1.1.2).1
  · rfl

/-- **A failing share aborts, and nothing else is learned.** The outcome and the latch are the
same for every collection that holds a failing share. -/
theorem bad_share_aborts (q : Quorum) (keys : MacKeys R) (latch : Latch) (leaf : Nat) (msg : Digest)
    (shares : List (MacShare R)) (bad : ∃ sh ∈ shares, verifyShare keys leaf msg sh = false) :
    openPermit q keys latch leaf msg shares = (.aborted, latch) := by
  obtain ⟨sh, hm, hf⟩ := bad
  unfold openPermit
  split
  · rename_i h
    unfold barrier at h
    have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 sh hm
    rw [hf] at ht
    contradiction
  · rfl

/-- After leaf `leaf` is opened, no request for it or an earlier leaf opens, whatever it sends. -/
theorem opened_leaf_is_spent (q : Quorum) (keys : MacKeys R) (latch latch' : Latch)
    (leaf idx : Nat) (msg msg' : Digest) (values : List R) (xs ys : List (MacShare R))
    (hOpen : openPermit q keys latch leaf msg xs = (.opened leaf values, latch'))
    (hLe : idx ≤ leaf) : (openPermit q keys latch' idx msg' ys).1 = .aborted := by
  unfold openPermit at *
  split at hOpen
  · rename_i h
    simp only [barrier, Bool.and_eq_true, beq_iff_eq] at h
    have he := (Prod.mk.inj hOpen).2
    subst he
    split
    · rename_i again
      simp only [barrier, Bool.and_eq_true, beq_iff_eq] at again
      have e : idx = latch.next + 1 := again.1.1.2
      have e' : leaf = latch.next := h.1.1.2
      omega
    · rfl
  · cases (Prod.mk.inj hOpen).1

/-! ## Requests, restarts and cuts -/

/-- Where a request is cut by a power loss. -/
inductive Cut where
  | beforeFlush | beforeCheckpoint | beforeRelease
  deriving DecidableEq, Repr

inductive Event (R : Type) where
  | restart (mode : Crash)
  | request (leaf : Nat) (msg : Digest) (shares : List (MacShare R))
      (interrupt : Option (Cut × Crash))

/-- One event. An interrupted request passes the same barrier and takes the same storage steps
up to its cut, and releases nothing. -/
def step (q : Quorum) (keys : MacKeys R) (s : Latch) : Event R → Permit R × Latch
  | .restart m => (.aborted, s.crash m)
  | .request i msg xs none => openPermit q keys s i msg xs
  | .request i msg xs (some (cut, m)) =>
    if barrier q keys s i msg xs then
      let atCut := match cut with
        | .beforeFlush => s.stage msg
        | .beforeCheckpoint => (s.stage msg).flush
        | .beforeRelease => s.burn msg
      (.aborted, atCut.crash m)
    else (.aborted, s.crash m)

private theorem step_bounds (q : Quorum) (keys : MacKeys R) (s : Latch) (e : Event R) :
    match (step q keys s e).1 with
    | .aborted => s.wal.anchor ≤ (step q keys s e).2.wal.anchor
    | .opened i _ => s.wal.anchor ≤ i ∧ i < (step q keys s e).2.wal.anchor := by
  have bound (i : Nat) (msg : Digest) (xs : List (MacShare R))
      (h : barrier q keys s i msg xs = true) : s.wal.anchor ≤ s.next ∧ i = s.next := by
    simp only [barrier, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨s.ready_anchor h.1.1.1.2, h.1.1.2⟩
  cases e with
  | restart m => exact Nat.le_of_eq (s.crash_anchor m).symm
  | request i msg xs interrupt =>
    cases interrupt with
    | none =>
      simp only [step, openPermit]
      cases ok : barrier q keys s i msg xs
      · exact Nat.le_refl _
      · obtain ⟨h, rfl⟩ := bound i msg xs ok
        exact ⟨h, Nat.lt_succ_self s.next⟩
    | some p =>
      obtain ⟨cut, m⟩ := p
      simp only [step]
      cases ok : barrier q keys s i msg xs
      · exact Nat.le_of_eq (s.crash_anchor m).symm
      · have h := (bound i msg xs ok).1
        simp only [↓reduceIte, Latch.crash_anchor]
        cases cut with
        | beforeFlush => exact Nat.le_refl _
        | beforeCheckpoint => exact Nat.le_of_eq ((s.stage msg).wal.flush_anchor true).symm
        | beforeRelease => exact Nat.le.step h

/-- The leaves released over a sequence of events, and the last state. -/
def run (q : Quorum) (keys : MacKeys R) : Latch → List (Event R) → List Nat × Latch
  | s, [] => ([], s)
  | s, e :: es =>
    match (step q keys s e).1 with
    | .aborted => run q keys (step q keys s e).2 es
    | .opened i _ => (i :: (run q keys (step q keys s e).2 es).1, (run q keys (step q keys s e).2 es).2)

/-- **No leaf is released twice, across any crashes.** The released leaves are strictly
increasing and none is below the checkpoint the run began with. -/
theorem no_leaf_twice_across_crashes (q : Quorum) (keys : MacKeys R) :
    ∀ (es : List (Event R)) (s : Latch),
      (run q keys s es).1.Pairwise (· < ·) ∧ ∀ i ∈ (run q keys s es).1, s.wal.anchor ≤ i
  | [], _ => ⟨.nil, fun _ h => nomatch h⟩
  | e :: es, s => by
    have b := step_bounds q keys s e
    obtain ⟨sorted, floor⟩ := no_leaf_twice_across_crashes q keys es (step q keys s e).2
    unfold run
    cases h : (step q keys s e).1 with
    | aborted =>
      rw [h] at b
      exact ⟨sorted, fun i mem => Nat.le_trans b (floor i mem)⟩
    | opened i values =>
      rw [h] at b
      refine ⟨List.pairwise_cons.mpr ⟨fun j mem => Nat.lt_of_lt_of_le b.2 (floor j mem), sorted⟩, ?_⟩
      intro j mem
      cases mem with
      | head => exact b.1
      | tail _ hj => exact Nat.le_trans b.1 (Nat.le_trans (Nat.le_of_lt b.2) (floor j hj))

end Mac

/-! ## A wrong value without the key -/

/-- **A wrong value passes under at most one `α`.** A party holds a share `s` and its tag `τ`; for
every `α` there is an offset `β = τ - α s` under which they are a valid pair, so the pair says
nothing about `α`. If it sends another value (`eValue ≠ 0`) with any tag, the masked check passes
for one `α` at most: over a field of `2 ^ k` elements, with probability `2 ^ -k`. A permit holder
that keeps no copy of the tags relies on this bound. -/
theorem wrong_value_fixes_alpha {R : Type} [LawfulIntegralDomain R] (alpha alpha' tau s r eValue eTag : R)
    (wrong : eValue ≠ zero)
    (pass : maskedResidual alpha (sub (sub tau (mul alpha s)) (mul alpha r)) (add (add s r) eValue)
      (add tau eTag) = zero)
    (pass' : maskedResidual alpha' (sub (sub tau (mul alpha' s)) (mul alpha' r))
      (add (add s r) eValue) (add tau eTag) = zero) : alpha = alpha' := by
  have key : ∀ a : R, maskedResidual a (sub (sub tau (mul a s)) (mul a r)) (add (add s r) eValue)
      (add tau eTag) = zero → eTag = mul a eValue := by
    intro a h
    have e : add tau eTag = add (macTag a (sub tau (mul a s)) s) eTag := by
      unfold macTag
      rw [LawfulCommRing.add_sub_cancel_left]
    rw [e, masked_residual] at h
    exact LawfulCommRing.eq_of_sub_eq_zero h
  exact LawfulIntegralDomain.mul_right_cancel wrong ((key alpha pass).symm.trans (key alpha' pass'))

/-! ## Instances -/

/-- An honest opening over the integers; the same share under another message; a changed masked
value; and a second request for the opened leaf. -/
theorem permit_witness :
    let k : MacKeys Int := ⟨3, fun _ _ _ => 0, fun _ _ _ => 5, fun _ _ _ => (-1, -1)⟩
    let latch := Latch.init 0 0 []
    let good : List (MacShare Int) := [⟨0, 12, 21⟩]
    openPermit ⟨1, 1⟩ k latch 0 [] good = (.opened 0 [7], latch.burn []) ∧
      openPermit ⟨1, 1⟩ k latch 0 [] [⟨0, 13, 21⟩] = (.aborted, latch) ∧
      openPermit ⟨1, 1⟩ k latch 0 [] [⟨0, 12, 22⟩] = (.aborted, latch) ∧
      (openPermit ⟨1, 1⟩ k (latch.burn []) 0 [] good).1 = .aborted := by
  decide

/-- A torn write of the idle slot permits a retry. Before the checkpoint a torn active slot falls
back to the older slot; after it the same damage blocks signing. A damaged idle slot is harmless. -/
theorem crash_witness :
    let s := Latch.init 9 0 []
    let pending := s.stage []
    let committed := s.burn []
    (pending.crash .tornIdleWrite).ready = true ∧ (pending.crash .tornIdleWrite).next = 0 ∧
      (pending.crash .flushedBeforePowerLoss).next = 1 ∧
      (pending.flush.crash .tornActiveSlot).next = 0 ∧
      (pending.flush.crash .tornActiveSlot).ready = true ∧
      (committed.crash .tornActiveSlot).ready = false ∧
      (committed.crash .idleSlotDamaged).ready = true := by
  decide

/-- A request cut before its write is retried and opens leaf 0; a damaged idle slot changes
nothing; a second request for leaf 0 is refused; a request for leaf 1 cut just before release
spends leaf 1 without releasing it; leaf 2 opens next. -/
theorem trace_witness :
    let k : MacKeys Int := ⟨3, fun _ _ _ => 0, fun _ _ _ => 5, fun _ _ _ => (1, 1)⟩
    let submit := fun i mode => Event.request i [] [(⟨0, 12, 21⟩ : MacShare Int)] mode
    (run ⟨1, 1⟩ k (.init 7 0 [])
      [submit 0 (some (.beforeFlush, .tornIdleWrite)), submit 0 none, .restart .idleSlotDamaged,
        submit 0 none, submit 1 (some (.beforeRelease, .dropStaged)), submit 1 none,
        submit 2 none]).1 = [0, 2] := by
  decide

/-! ## Two signed headers of one sequence number -/

/-- A lair's signed statement of its state at a sequence number. -/
structure Header where
  lair : Nat
  seq : Nat
  state : Digest
  deriving DecidableEq, Repr

/-- Both headers are signed, name one lair and one sequence number, and differ in state. -/
def detectEquivocation {Sig : Type} (verify : Header → Sig → Bool) (h₁ h₂ : Header)
    (s₁ s₂ : Sig) : Bool :=
  verify h₁ s₁ && verify h₂ s₂ && (h₁.lair == h₂.lair) && (h₁.seq == h₂.seq) &&
    (h₁.state != h₂.state)

theorem detect_rejects_unsigned {Sig : Type} (verify : Header → Sig → Bool) (a b : Header)
    (s t : Sig) (bad : verify a s = false ∨ verify b t = false) :
    detectEquivocation verify a b s t = false := by
  rcases bad with h | h <;> simp [detectEquivocation, h]

/-- A lair whose headers are one state a sequence number is never blamed, whatever is signed. -/
theorem detect_never_blames_one_history {Sig : Type} (verify : Header → Sig → Bool)
    (sig₁ sig₂ : Sig) (lair : Nat) (hist : Nat → Digest) (s₁ s₂ : Nat) :
    detectEquivocation verify ⟨lair, s₁, hist s₁⟩ ⟨lair, s₂, hist s₂⟩ sig₁ sig₂ = false := by
  by_cases h : s₁ = s₂
  · subst h
    simp [detectEquivocation]
  · simp [detectEquivocation, h]

theorem detect_catches {Sig : Type} (verify : Header → Sig → Bool) (a b : Header) (s t : Sig)
    (va : verify a s = true) (vb : verify b t = true) (lair : a.lair = b.lair)
    (seq : a.seq = b.seq) (ne : a.state ≠ b.state) : detectEquivocation verify a b s t = true := by
  simp [detectEquivocation, va, vb, lair, seq, ne]

#assert_std_axioms
  masked_residual
  wrong_value_fixes_alpha
  verifyShare_residual
  opened_spec
  duplicate_quorum_rejected
  bad_share_aborts
  opened_leaf_is_spent
  no_leaf_twice_across_crashes
  permit_witness
  crash_witness
  trace_witness
  detect_rejects_unsigned
  detect_never_blames_one_history
  detect_catches

end Dsig.Crypto.BeltWal
