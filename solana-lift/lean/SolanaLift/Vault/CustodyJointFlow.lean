-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodyJointRecovery
import PanZk.Zkvm.ShieldedFlowRegistered

/-!
# Registered Flow calls in the checked joint receiver

The authenticated selection fixes the complete ordered list per physical
packet, the trace of each order child, its immediate predecessor, host
and original wire bytes. Only the public computation and the copies of
the verifier recordings come from the presenter. These reads must be
authenticated externally. Neither a joint statement nor a list of
successful host calls by itself establishes packet coverage.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner.Flow

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open PanZk.Zkvm.ShieldedFlowRegistered (Capture)
open SolanaLift.Ran (keccak)

set_option autoImplicit false

structure Position where
  host : ShieldedFlowRegistered.Host
  root : Dg
  inbox : Word
  prior : Pool5FlowClear.Prior
  trace : SemVmLinks.Trace
  packet : ShieldedFlowRecorded.Retained

structure Display where
  batch : Pool5FlowClear.BatchInput
  runs : List Capture

abbrev Selection := Packet → Option (List Position)
abbrev Evidence := Packet → Option (List Display)

def Position.atWindow (p : Position) (x : Opening) := { p.prior with joint := x }

/-- Compare both serialized key headers directly. Markets in the
same epoch may still have distinct scopes and venues. -/
def sameDeal (k : ShieldedFlowAggregate.Epoch) (d : Display) :=
  decide (k.number = d.batch.epoch.number ∧
    Pool5FlowClear.epochKeyBytes k = Pool5FlowClear.epochKeyBytes d.batch.epoch ∧
    Pool5FlowClear.shareKeyBytes k = Pool5FlowClear.shareKeyBytes d.batch.epoch)

def assign (keys : Keys) (x : Opening) : List Position → List Display → Option (List Parent)
  | [], [] => some []
  | p :: ps, a :: as_ => do
    let k ← keys x.flow
    if !sameDeal k a then none else
      let g ← ShieldedFlowRegistered.register p.host (p.atWindow x) p.trace a.batch ⟨p.packet, a.runs⟩
      let rest ← assign keys x ps as_
      return ⟨g.install, p.root, p.inbox, p.prior, p.trace, a.batch⟩ :: rest
  | _, _ => none

def parents (keys : Keys) (select : Selection) (shown : Evidence) (x : Opening) : Parents := fun b => do
  let ps ← select b
  let ds ← shown b
  assign keys x ps ds

/-- The signatures and all recordings are checked by the actual replay
at the corresponding position. The outputs are those computed there. -/
def InOrder (keys : Keys) (x : Opening) (b : Packet) (ps : List Position) (ds : List Display)
    (os : List (List Word)) : Prop :=
  ds.length = ps.length ∧ os.length = ps.length ∧
    ∀ i (hi : i < ps.length), let p := ps[i]
      p.prior.seq.toNat = b.row.seq ∧
      ∃ d e k, ds[i]? = some d ∧ keys x.flow = some k ∧
        k.number = d.batch.epoch.number ∧
        Pool5FlowClear.epochKeyBytes k = Pool5FlowClear.epochKeyBytes d.batch.epoch ∧
        Pool5FlowClear.shareKeyBytes k = Pool5FlowClear.shareKeyBytes d.batch.epoch ∧
        ShieldedFlowRegistered.reopen p.host p.root p.inbox (p.atWindow x) p.trace d.batch
          ⟨p.packet, d.runs⟩ = some e ∧
        os[i]? = some (e.outputs (p.atWindow x) (SemVmLinks.heapOf p.trace.arena))

theorem projected_in_order {keys : Keys} {x : Opening} {b : Packet} {ps : List Position} {ds : List Display}
    {inputs : List Parent} {os : List (List Word)}
    (made : assign keys x ps ds = some inputs) (ok : project x b inputs = some os) :
    InOrder keys x b ps ds os := by
  induction ps generalizing ds inputs os with
  | nil =>
    cases ds with
    | nil =>
      cases Option.some.inj made
      cases Option.some.inj ok
      exact ⟨rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | cons => contradiction
  | cons p ps ih =>
    cases ds with
    | nil => contradiction
    | cons a ds =>
      rw [assign] at made
      obtain ⟨k, key, made⟩ := Option.bind_eq_some_iff.mp made
      split at made
      · contradiction
      rename_i eq
      have sameKey : sameDeal k a = true := by simpa using eq
      obtain ⟨num, first, second⟩ := of_decide_eq_true sameKey
      obtain ⟨g, reg, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨tail, more, made⟩ := Option.bind_eq_some_iff.mp made
      cases Option.some.inj made
      rw [project] at ok
      split at ok
      · contradiction
      rename_i same
      obtain ⟨e, run, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest, rows, ok⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj ok
      obtain ⟨dlen, olen, every⟩ := ih more rows
      refine ⟨congrArg Nat.succ dlen, congrArg Nat.succ olen, ?_⟩
      intro i hi
      cases i with
      | zero =>
        refine ⟨Classical.byContradiction same, a, e, k, rfl, key, num, first, second, ?_, rfl⟩
        exact Option.bind_eq_some_iff.mpr ⟨g, reg, run⟩
      | succ j => exact every j (Nat.lt_of_succ_lt_succ hi)

variable {prior : Dg → Option (List UInt8)} {installed : Dg → Word → Option Window}
    {keys : Keys} {select : Selection} {shown : Evidence} {s : Settled} {child : Dg}
    {ps : List Part} {bs : List Packet} {before after : Table} {slots : List Keep.Shards.Slot}
    {chunk : List UInt8} {ws : List Word} {x : Opening} {body : Keep.Payload}

/-- A successful rebuild also rules out missing parent reads, even in
packets with no Flow operations. -/
theorem all_packets (ok : rebuild prior installed keys (parents keys select shown x) s child ps bs body = some x) :
    ∀ b ∈ bs, ∃ positions data inputs os,
      select b = some positions ∧ shown b = some data ∧
      assign keys x positions data = some inputs ∧ project x b inputs = some os ∧
      CheckedLegs x b inputs os ∧ InOrder keys x b positions data os := by
  intro b hb
  obtain ⟨inputs, os, found, projected, checked⟩ := checked_parents ok hb
  unfold observations at projected
  rw [found] at projected
  change project x b inputs = some os at projected
  unfold parents at found
  obtain ⟨positions, hp, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨data, hd, found⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨positions, data, inputs, os, hp, hd, found, projected, checked, projected_in_order found projected⟩

/-- Use the reconstruction from the same predecessor and decoded section
when registering the evidence. In particular no sender selects a different
epoch for its own verification. -/
def receive (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (select : Selection) (shown : Evidence) (s : Settled) (child : Dg)
    (ps : List Part) (bs : List Packet) (before : Table) (slots : List Keep.Shards.Slot)
    (chunk : List UInt8) (ws : List Word) : Option (Opening × Table) := do
  let v ← prior s.vault
  let w ← installed s.vault (u64 v Clean.v3BatchSeq)
  let z ← Keep.decodeKept (sectionBytes chunk)
  let x := assemble v w bs z
  let after ← receiveChecked prior installed keys (parents keys select shown x) s child ps bs before slots chunk ws
  return (x, after)

theorem accepted (ok : receive prior installed keys select shown s child ps bs before slots chunk ws =
    some (x, after)) :
    receiveChecked prior installed keys (parents keys select shown x) s child ps bs before slots chunk ws =
      some after ∧
    ∃ z, Keep.decodeKept (sectionBytes chunk) = some z ∧
      rebuild prior installed keys (parents keys select shown x) s child ps bs z = some x ∧
      ws.take 32 = s.words ∧ ws.drop 32 = (Keep.keccakDg (jointBytes s x)).words := by
  unfold receive at ok
  obtain ⟨v, hv, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w, hw, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z, hz, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out, kept, ret⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj ret
  obtain ⟨_, v', w', z', y, hv', hw', hz', built, front, back, _⟩ :=
    prepared (receiveChecked_iff.mp kept)
  cases Option.some.inj (hv.symm.trans hv')
  cases Option.some.inj (hw.symm.trans hw')
  cases Option.some.inj (hz.symm.trans hz')
  obtain ⟨v₀, w₀, pv, pw, _, assembled, _⟩ := rebuilt built
  cases Option.some.inj (hv.symm.trans pv)
  cases Option.some.inj (hw.symm.trans pw)
  subst y
  exact ⟨kept, z, hz, built, front, back⟩

theorem missing_packet {b : Packet} (member : b ∈ bs)
    (missing : select b = none ∨ shown b = none)
    (ok : receive prior installed keys select shown s child ps bs before slots chunk ws =
      some (x, after)) : False := by
  obtain ⟨_, _, _, built, _⟩ := accepted ok
  obtain ⟨_, _, _, _, sel, data, _⟩ := all_packets built b member
  rcases missing with h | h
  · rw [h] at sel; contradiction
  · rw [h] at data; contradiction

open PanZk.Zkvm.SemBookWP

/-- On the actual return spine, recover every parent at its exact index
alongside the original matched-caller or located hash failure. -/
theorem checked_result {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel}
    {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (run : Caller.Run H Q P (Caller.book fixed) sp mem fixed pre vault ret)
    (ok : receive prior installed keys select shown s child ps bs before slots chunk
      (Caller.publicWords mem pre vault ret) = some (x, after)) :
    ((∀ b ∈ bs, ∃ positions data inputs os, select b = some positions ∧ shown b = some data ∧
      assign keys x positions data = some inputs ∧ project x b inputs = some os ∧
      CheckedLegs x b inputs os ∧ InOrder keys x b positions data os)) ∧
    (Broken H Q ∨ Keep.Clash (jointBytes run.span.s run.x) (jointBytes s x) ∨
      Caller.Matched run s x child) := by
  obtain ⟨kept, _, decoded, built, _⟩ := accepted ok
  exact ⟨all_packets built, (checked run kept).2 _ _ decoded built⟩

#assert_std_axioms projected_in_order all_packets accepted missing_packet checked_result

end SolanaLift.Vault.Settle.CustodyHeader.Inner.Flow
