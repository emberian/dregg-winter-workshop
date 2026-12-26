-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# Forced epoch envelopes

The vault numbers an entry *after* encryption. Its payload digest, vault and
assigned number index release authority. The number never selects a key or
enters re-encryption. This models the kind-3 inbox, including arbitrary wire
bytes. Ring correctness for an honest quorum, authenticated decryption of
honest bodies, and the wire round trip are explicit interfaces below;
`scheme_exists` has one instance of all three together.
-/

namespace PanZk.Zkvm.PositionFreeL1Envelope

set_option autoImplicit false

abbrev Bytes := List UInt8
abbrev Digest := BitVec 256

structure EpochKey where
  epoch : Nat
  keyHash : Digest
  deriving DecidableEq

structure L1EpochEnvelope where
  key : EpochKey
  u : Bytes
  v : Bytes
  ciphertext : Bytes
  tag : Digest
  deriving DecidableEq

structure InboxEntry where
  vault : Digest
  seq : Nat
  ctHash : Digest
  deriving DecidableEq

/-- A quorum is supplied to recovery only after checking its entry and weight.
    Missing shares are a pending opening, outside the void decision.
    The scheme resolves a pinned epoch digest to the full public key.
    The argument r is the derived 32-byte encapsulation message. -/
structure Scheme where
  pinned : EpochKey → Prop
  encode : L1EpochEnvelope → Bytes
  parse : Bytes → Option L1EpochEnvelope
  hash : Bytes → Digest
  encapsulate : EpochKey → Digest → Digest → Bytes × Bytes
  recover : EpochKey → Digest → Bytes → Bytes → Digest
  protect : EpochKey → Digest → Digest → Bytes → Bytes × Digest
  authenticate : EpochKey → Digest → Digest → Bytes → Digest → Option Bytes
  wire : ∀ k a r (m : Bytes), pinned k → m.length ≤ 568 →
    let uv := encapsulate k a r
    let c := protect k a r m
    let e : L1EpochEnvelope := ⟨k, uv.1, uv.2, c.1, c.2⟩
    (encode e).length = 1992 + m.length ∧ parse (encode e) = some e
  quorum : ∀ k a r, pinned k → recover k a (encapsulate k a r).1 (encapsulate k a r).2 = r
  body : ∀ k a r (m : Bytes), pinned k → m.length ≤ 568 → authenticate k a r (protect k a r m).1 (protect k a r m).2 = some m

private def bits (r : Digest) : Bytes := (List.finRange 256).map fun i => if r.getLsbD i.val then 1 else 0

private theorem bits_inj {a b : Digest} (h : bits a = bits b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have at_ := List.map_inj_left.1 h ⟨i, hi⟩ (List.mem_finRange _)
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

open Classical in
/-- The interfaces of `Scheme` hold together, for any one pinned key: here of a
    scheme that hides nothing. -/
theorem scheme_exists (k : EpochKey) : ∃ s : Scheme, s.pinned k := by
  refine ⟨{
    pinned := fun k' => k' = k
    encode := fun e => e.u ++ (List.replicate 1736 0 ++ e.ciphertext)
    parse := fun raw => some ⟨k, raw.take 256, [], raw.drop 1992, 0⟩
    hash := fun _ => 0
    encapsulate := fun _ _ r => (bits r, [])
    recover := fun _ _ u _ => if h : ∃ r, bits r = u then h.choose else 0
    protect := fun _ _ _ m => (m, 0)
    authenticate := fun _ _ _ c _ => some c
    wire := ?_
    quorum := ?_
    body := fun _ _ _ _ _ _ => rfl }, rfl⟩
  · intro k' a r m same _
    subst same
    have len : (bits r).length = 256 := by simp [bits]
    have pad : (List.replicate 1736 (0 : UInt8)).length = 1736 := List.length_replicate
    generalize List.replicate 1736 (0 : UInt8) = z at pad ⊢
    have u : (bits r ++ (z ++ m)).take 256 = bits r := List.take_left' len
    have c : (bits r ++ (z ++ m)).drop 1992 = m := by
      rw [← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, len, pad])
    refine ⟨by simp only [List.length_append, len, pad]; omega, ?_⟩
    show some (⟨k', (bits r ++ (z ++ m)).take 256, [], (bits r ++ (z ++ m)).drop 1992, 0⟩ : L1EpochEnvelope) = _
    rw [u, c]
  · intro k' a r _
    have h : ∃ r', bits r' = bits r := ⟨r, rfl⟩
    show (if h : ∃ r', bits r' = bits r then h.choose else 0) = r
    rw [dite_eq_left h]
    exact bits_inj h.choose_spec

def seal_l1_epoch_envelope (s : Scheme) (k : EpochKey) (a r : Digest) (m : Bytes) :
    L1EpochEnvelope :=
  let uv := s.encapsulate k a r
  let c := s.protect k a r m
  ⟨k, uv.1, uv.2, c.1, c.2⟩

inductive Outcome where
  | ValidPlaintext (m : Bytes)
  | DeterministicVoid
  deriving DecidableEq

open Outcome

/-- Parse and check the epoch, recompute both KEM components and authenticate
    the body under the recovered secret. -/
def verified (s : Scheme) (k : EpochKey) (a : Digest) (raw : Bytes) : Option Bytes := do
  let e ← s.parse raw
  guard (e.key = k)
  let r := s.recover k a e.u e.v
  guard (s.encapsulate k a r = (e.u, e.v))
  s.authenticate k a r e.ciphertext e.tag

def combine_l1_inbox_opening (s : Scheme) (k : EpochKey) (a : Digest) (raw : Bytes) : Outcome :=
  match verified s k a raw with
  | some m => ValidPlaintext m
  | none => DeterministicVoid

/-- A specification independent of the control flow of the opening routine. -/
def Accepts (s : Scheme) (k : EpochKey) (a : Digest) (raw m : Bytes) : Prop :=
  ∃ e, s.parse raw = some e ∧ e.key = k ∧
    s.encapsulate k a (s.recover k a e.u e.v) = (e.u, e.v) ∧
    s.authenticate k a (s.recover k a e.u e.v) e.ciphertext e.tag = some m

theorem deterministic_fo_void_totality (s : Scheme) (k : EpochKey) (a : Digest) (raw : Bytes) :
    (∃ m, combine_l1_inbox_opening s k a raw = ValidPlaintext m ∧
      ∀ m', Accepts s k a raw m' ↔ m' = m) ∨
    (combine_l1_inbox_opening s k a raw = DeterministicVoid ∧ ∀ m, ¬ Accepts s k a raw m) := by
  have spec (m : Bytes) : verified s k a raw = some m ↔ Accepts s k a raw m := by
    cases h : s.parse raw with
    | none => simp [verified, Accepts, h]
    | some e =>
      by_cases hk : e.key = k
      · by_cases hu : s.encapsulate k a (s.recover k a e.u e.v) = (e.u, e.v) <;>
          simp [verified, Accepts, h, guard, Alternative.failure, Option.bind, hk, hu]
      · simp [verified, Accepts, h, guard, Alternative.failure, Option.bind, hk]
  cases hv : verified s k a raw with
  | none =>
    right
    exact ⟨by simp [combine_l1_inbox_opening, hv], fun m => by rw [← spec, hv]; simp⟩
  | some m =>
    left
    exact ⟨m, by simp [combine_l1_inbox_opening, hv], fun m' => by rw [← spec, hv]; simp [eq_comm]⟩

def enqueue (s : Scheme) (a : Digest) (seq : Nat) (raw : Bytes) : InboxEntry :=
  ⟨a, seq, s.hash raw⟩

/-- A mismatch with the finalized digest cannot be used to settle a void. -/
def openEntry (s : Scheme) (k : EpochKey) (entry : InboxEntry) (raw : Bytes) : Option Outcome :=
  if s.hash raw = entry.ctHash then some (combine_l1_inbox_opening s k entry.vault raw)
  else none

theorem assigned_entry_opens (s : Scheme) (k : EpochKey) (a r : Digest) (m : Bytes) (seq : Nat)
    (hk : s.pinned k) (hm : m.length ≤ 568) :
    let raw := s.encode (seal_l1_epoch_envelope s k a r m)
    raw.length ≤ 2560 ∧ openEntry s k (enqueue s a seq raw) raw = some (ValidPlaintext m) := by
  have hw : (s.encode (seal_l1_epoch_envelope s k a r m)).length = 1992 + m.length ∧
      s.parse (s.encode (seal_l1_epoch_envelope s k a r m)) = some (seal_l1_epoch_envelope s k a r m) :=
    s.wire k a r m hk hm
  constructor
  · rw [hw.1]
    omega
  · simp only [openEntry, enqueue, ite_true, combine_l1_inbox_opening, verified, hw.2]
    simp [seal_l1_epoch_envelope, s.quorum k a r hk, s.body k a r m hk hm, guard]

/-- Arbitrary finite batches, including identical plaintexts and seeds. Each
    sender uses the very same bytes for every injective L1 assignment. -/
theorem position_free_concurrent_submission_collision_free {n : Nat}
    (s : Scheme) (k : EpochKey) (a : Digest) (coins : Fin n → Digest) (messages : Fin n → Bytes)
    (first : Nat) (π : Fin n → Fin n) (hπ : Function.Injective π)
    (hk : s.pinned k) (hm : ∀ i, (messages i).length ≤ 568) (fits : first + n ≤ 2^64) :
    let raw := fun i => s.encode (seal_l1_epoch_envelope s k a (coins i) (messages i))
    let record := fun i => enqueue s a (first + (π i).val) (raw i)
    (∀ i j, (record i).seq = (record j).seq → i = j) ∧
    (∀ i, (record i).seq < 2^64 ∧ (raw i).length ≤ 2560 ∧
      openEntry s k (record i) (raw i) = some (ValidPlaintext (messages i))) := by
  intro raw record
  constructor
  · intro i j h
    exact hπ (Fin.ext (Nat.add_left_cancel h))
  · intro i
    refine ⟨?_, assigned_entry_opens s k a (coins i) (messages i) _ hk (hm i)⟩
    change first + (π i).val < 2^64
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (π i).isLt first) fits

abbrev KeyStore := Nat → Nat → Option Digest

structure Release where
  seat : Nat
  record : InboxEntry

def HonestSeatReleases (s : Scheme) (keys : KeyStore) (finalized : List InboxEntry)
    (a : Digest) (e : L1EpochEnvelope) (r : Release) : Prop :=
  r.record ∈ finalized ∧ r.record.vault = a ∧
  r.record.ctHash = s.hash (s.encode e) ∧ (keys r.seat e.key.epoch).isSome = true

/-- Even a share for the same digest on another vault is excluded. -/
theorem unfinalized_envelope_zero_honest_shares (s : Scheme) (keys : KeyStore)
    (finalized : List InboxEntry) (a : Digest) (e : L1EpochEnvelope)
    (absent : ∀ seq, enqueue s a seq (s.encode e) ∉ finalized) :
    HonestSeatReleases s keys finalized a e = (fun _ => False) := by
  funext r
  apply propext
  constructor
  · rintro ⟨h, ha, hc, _⟩
    have he : enqueue s a r.record.seq (s.encode e) = r.record := by
      unfold enqueue
      rw [← ha, ← hc]
    exact absent r.record.seq (he.symm ▸ h)
  · exact False.elim

def erase (keys : KeyStore) (epoch : Nat) : KeyStore :=
  fun seat e => if e = epoch then none else keys seat e

def EpochKeyErased (keys : KeyStore) (epoch : Nat) : Prop := ∀ i, keys i epoch = none

theorem erased_epoch_no_release (s : Scheme) (keys : KeyStore) (log : List InboxEntry)
    (a : Digest) (e : L1EpochEnvelope) (r : Release)
    (gone : EpochKeyErased keys e.key.epoch) : ¬ HonestSeatReleases s keys log a e r := by
  simp [HonestSeatReleases, gone r.seat]

structure Pending where
  entry : InboxEntry
  env : L1EpochEnvelope
  postedSlot : Nat

def Settleable (s : Scheme) (keys : KeyStore) (log : List InboxEntry)
    (quorum : List Nat → Prop) (p : Pending) : Prop :=
  ∃ seats, quorum seats ∧ ∀ i ∈ seats,
    HonestSeatReleases s keys log p.entry.vault p.env ⟨i, p.entry⟩

/-- With the vault lag boundary, every item of the retired epoch is below
    consumed_seq. Every still-pending quorum survives, including all later epochs. -/
theorem forward_erasure_after_lag_drain (s : Scheme) (keys : KeyStore) (log : List InboxEntry)
    (quorum : List Nat → Prop) (inbox : List Pending) (epoch consumed_seq refSlot lag : Nat)
    (aged : ∀ p ∈ inbox, p.env.key.epoch = epoch → p.postedSlot + lag ≤ refSlot)
    (lagRule : ∀ p ∈ inbox, consumed_seq ≤ p.entry.seq → refSlot < p.postedSlot + lag) :
    EpochKeyErased (erase keys epoch) epoch ∧
    (∀ p ∈ inbox, p.env.key.epoch = epoch → p.entry.seq < consumed_seq) ∧
    (∀ p ∈ inbox, consumed_seq ≤ p.entry.seq ∨ epoch < p.env.key.epoch →
      (Settleable s (erase keys epoch) log quorum p ↔ Settleable s keys log quorum p)) := by
  have drained (p : Pending) (hp : p ∈ inbox) (he : p.env.key.epoch = epoch) :
      p.entry.seq < consumed_seq := by
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_lt_of_ge (aged p hp he) (lagRule p hp h)
  refine ⟨fun i => by simp [erase], drained, ?_⟩
  intro p hp h
  have ne : p.env.key.epoch ≠ epoch := by
    intro he
    have := drained p hp he
    omega
  simp [Settleable, HonestSeatReleases, erase, ne]

#assert_std_axioms
  scheme_exists
  assigned_entry_opens
  position_free_concurrent_submission_collision_free
  unfinalized_envelope_zero_honest_shares
  erased_epoch_no_release
  deterministic_fo_void_totality
  forward_erasure_after_lag_drain

end PanZk.Zkvm.PositionFreeL1Envelope
