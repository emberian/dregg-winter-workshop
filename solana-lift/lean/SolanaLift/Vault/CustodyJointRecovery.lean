-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointSound
import SolanaLift.Vault.CustodyJointInner
import SolanaLift.Vault.CustodySpanRecovery

/-!
# Recompute the 36 words while preparing a shard copy

The staged bytes and four-byte hints occupy one section. Split it at
the same offset as receiveSection. The resulting frame must still be
compared to authenticated proof outputs before accepting the new table.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open SolanaLift.Ran (keccak)

set_option autoImplicit false

def sectionBytes (chunk : List UInt8) : List UInt8 :=
  chunk.take (128 + 193 * ((chunk.length - 128) / 197))

def prepare (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (read : Parents) (s : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) (before : Table) (slots : List Keep.Shards.Slot)
    (chunk : List UInt8) : Option (List Word × Table) := do
  let body ← Keep.decodeKept (sectionBytes chunk)
  let x ← rebuild prior installed keys read s child ps bs body
  let j := Keep.keccakDg (jointBytes s x)
  let after ← Keep.Shards.receiveSection j s x before slots chunk
  return (s.words ++ j.words, after)

variable {prior : Dg → Option (List UInt8)} {installed : Dg → Word → Option Window}
    {keys : Keys} {read : Parents} {s : Settled} {child : Dg} {ps : List Part} {bs : List Packet}
    {before after : Table} {slots : List Keep.Shards.Slot} {chunk : List UInt8} {ws : List Word}

/-- The caller uses one account, checkpoint, header list and record
section throughout. The digest word order is the receiver's public ABI. -/
theorem prepared (ok : prepare prior installed keys read s child ps bs before slots chunk = some (ws, after)) :
    produce prior installed keys read s child ps bs (sectionBytes chunk) = some ws ∧
    ∃ v w body x, prior s.vault = some v ∧ installed s.vault (u64 v Clean.v3BatchSeq) = some w ∧
      Keep.decodeKept (sectionBytes chunk) = some body ∧
      rebuild prior installed keys read s child ps bs body = some x ∧
      ws.take 32 = s.words ∧ ws.drop 32 = (Keep.keccakDg (jointBytes s x)).words ∧
      receiveSpan keccak ⟨w.headers, w.custody, x⟩ s ws child ps bs before slots chunk = some after := by
  unfold prepare at ok
  obtain ⟨body, decoded, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x, built, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t, copy, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨v, w, old, checkpoint, _, _, packets, _⟩ := rebuilt built
  have frame := Caller.accepts_own_frame s x
  have range := reception built frame
  obtain ⟨head, tail⟩ := Caller.split_frame frame
  refine ⟨?_, v, w, body, x, old, checkpoint, decoded, built, head, tail, ?_⟩
  · unfold produce
    exact Option.bind_eq_some_iff.mpr ⟨body, decoded, Option.bind_eq_some_iff.mpr ⟨x, built, rfl⟩⟩
  · exact receive_of_checks range packets copy

/-- Keep the proposed table only if the entire independently computed
frame matches. Authenticate these words against the isolated book. -/
def receiveChecked (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (read : Parents) (s : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) (before : Table) (slots : List Keep.Shards.Slot)
    (chunk : List UInt8) (ws : List Word) : Option Table := do
  let pair ← prepare prior installed keys read s child ps bs before slots chunk
  if pair.1 = ws then some pair.2 else none

theorem receiveChecked_iff :
    receiveChecked prior installed keys read s child ps bs before slots chunk ws = some after ↔
    prepare prior installed keys read s child ps bs before slots chunk = some (ws, after) := by
  unfold receiveChecked
  constructor
  · intro h
    obtain ⟨⟨words, table⟩, ok, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i same
      cases h
      exact same ▸ ok
    · contradiction
  · intro h
    exact Option.bind_eq_some_iff.mpr ⟨_, h, if_pos rfl⟩

#tooth changed_output : ∀ {prior installed keys read s child ps bs before slots chunk ws after other},
    prepare prior installed keys read s child ps bs before slots chunk = some (ws, after) →
    ws ≠ other → receiveChecked prior installed keys read s child ps bs before slots chunk other = none := by
  intro prior installed keys read s child ps bs before slots chunk ws after other ok wrong
  simp [receiveChecked, ok, wrong]

open PanZk.Zkvm.SemBookWP

/-- Consume the words from the actual return spine. The matched opening
carries both approval branches and the verified child and cursor. The cut
used for recovery and Flow reads is the one reconstructed from the prior. -/
theorem checked {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel}
    {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (run : Caller.Run H Q P (Caller.book fixed) sp mem fixed pre vault ret)
    (ok : receiveChecked prior installed keys read s child ps bs before slots chunk
      (Caller.publicWords mem pre vault ret) = some after) :
    (∃ v w body x, prior s.vault = some v ∧ installed s.vault (u64 v Clean.v3BatchSeq) = some w ∧
      Keep.decodeKept (sectionBytes chunk) = some body ∧
      rebuild prior installed keys read s child ps bs body = some x ∧
      receiveSpan keccak ⟨w.headers, w.custody, x⟩ s (Caller.publicWords mem pre vault ret)
        child ps bs before slots chunk = some after ∧
      ∀ b ∈ bs, ∃ inputs os, read b = some inputs ∧ observations read x b = some os ∧
        CheckedLegs x b inputs os) ∧
    ∀ body x, Keep.decodeKept (sectionBytes chunk) = some body →
      rebuild prior installed keys read s child ps bs body = some x →
      Broken H Q ∨ Keep.Clash (jointBytes run.span.s run.x) (jointBytes s x) ∨
        Caller.Matched run s x child := by
  obtain ⟨_, v, w, body, x, old, cut, decoded, built, _, _, copy⟩ :=
    prepared (receiveChecked_iff.mp ok)
  refine ⟨⟨v, w, body, x, old, cut, decoded, built, copy, fun _ hb => checked_parents built hb⟩, ?_⟩
  intro body' x' decoded' built'
  cases Option.some.inj (decoded.symm.trans decoded')
  cases Option.some.inj (built.symm.trans built')
  unfold receiveSpan at copy
  split at copy
  · rename_i good
    exact run.checked_range run.public_eq s x child ps _ (Bool.and_eq_true_iff.mp good).1
  · contradiction

#assert_std_axioms prepared receiveChecked_iff changed_output checked

end SolanaLift.Vault.Settle.CustodyHeader.Inner
