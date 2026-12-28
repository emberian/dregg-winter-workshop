-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowPublic
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTransition
import Dsig.Spine.FlowAdmissionCodec

/-!
# Binding the public Flow receiver to a verified admission recording

The installed host runs the compiled full-wire Chain verifier. The only
source of recordings is that operation, after its opening succeeds. A
recording supplied by an order or a prover is insufficient. The checks
here tie it to the exact canonical SLP1 bytes, specialized SLBC4 digest,
statement, commitment and all the inputs of all the hiding runs. This
does not make a host recording into a recursive child proof.
-/

namespace PanZk.Zkvm.ShieldedFlowRecorded

open PanZk.Zkvm.ShieldedFlowPublic
open PanZk.Zkvm.ShieldedFlowAggregate (Epoch)
open PanZk.Zkvm.ShieldedFlowShares (Words)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open PanZk.Pool.FlowKeeperSettle (Market)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open Dsig.Verifier Dsig.Verifier.FlatCHidModel Dsig.Verifier.FlatCStmt
open Dsig.Verifier.SlabStatement (bytesWords stmtWords statementWords headerWords)
open Dsig.BinField (BinExt320)
open Dsig.Spine.FlowAdmissionCodec (decode encode mulCount)
open Dsig.Spine.BinPcsVerify (extsBytes)

set_option autoImplicit false

structure RecordedRun where
  kind : Nat
  sent : List UInt64
  products : List UInt64
  cross : List UInt64
  opened : List UInt64
  deriving DecidableEq

def runWords (r : Dsig.Spine.FlowAdmissionCodec.Run) : RecordedRun :=
  ⟨r.kind, bytesWords (extsBytes r.sent), bytesWords (extsBytes r.products),
    bytesWords (extsBytes r.cross), bytesWords (extsBytes r.opened)⟩

structure Recording where
  publicWords : List UInt64
  context : List UInt8
  profile : Nat
  flat : Array UInt64
  runs : List RecordedRun
  batch : List UInt64
  absorbed : List UInt64

def Recording.word (r : Recording) (i : UInt64) := r.flat[i.toNat]?.getD 0

def body (c : Call) := headerWords (statementWords c.gateDigest c.pub c.ctx)

def suffix (c : Call) (p : Dsig.Spine.FlowAdmissionCodec.Proof) :=
  c.profile.val.toUInt64 :: bytesWords p.opening.root

/-- The variable part consists of the uniform plan, mask shapes and
layout computed by the installed verifier. The statement is at the end
of the binding before the profile word and the commitment root. -/
def before (r : Recording) (c : Call) (p : Dsig.Spine.FlowAdmissionCodec.Proof) :=
  (r.flat.toList.drop 3).take ((r.word 1).toNat - ((body c).length + (suffix c p).length))

def expected (r : Recording) (c : Call) (p : Dsig.Spine.FlowAdmissionCodec.Proof) :=
  before r c p ++ body c ++ suffix c p

private def tags :=
  [formatWord] ++ SlabStatement.header "dsig-slab/slab-circuit/transcript/v1".toUTF8.data.toList ++
    SlabStatement.header "dsig-spine/zk/pcs/uniform/v1".toUTF8.data.toList

def aligned (w : UInt64 → UInt64) (ws : List UInt64) :=
  decide ((w 1).toNat = ws.length) &&
    (List.range ws.length).all fun i => decide (w (3 + UInt64.ofNat i) = ws.getD i 0)

/-- The discriminator and number of product wires must be those at
the offset FlatC actually follows. A short table cannot supply a
default zero in place of a missing word run. -/
def Recording.tableOk (r : Recording) :=
  let t := 3 + (r.word 1).toNat
  decide (r.flat.size < 2^64 ∧ t + r.runs.length + 2 ≤ r.flat.size ∧
    (r.word 2).toNat = r.runs.length ∧
    ∀ i ∈ List.range r.runs.length,
      let o := r.word (3 + r.word 1 + UInt64.ofNat i)
      r.word o ≤ 3 ∧ t + r.runs.length + 2 ≤ o.toNat ∧ o.toNat + 7 ≤ r.flat.size ∧
        ∃ a ∈ r.runs[i]?.toList, a.kind = (r.word o).toNat ∧
          a.products.length = 5 * (r.word (o + 5)).toNat)

private theorem kinds (r : Recording) (E : HFlatEnv BinExt320) (bank : Nat → BinExt320)
    (words : E.w = r.word) (checked : r.tableOk = true) (k : UInt64) :
    FlatC.kindsOk (HTk E bank) (3 + E.w 1) (E.w 2) k = true := by
  rw [FlatC.kindsOk]
  by_cases h : k < E.w 2
  · obtain ⟨_, _, len, rows⟩ := of_decide_eq_true checked
    have mem : k.toNat ∈ List.range r.runs.length := by
      rw [List.mem_range, ← len, ← words]
      exact UInt64.lt_iff_toNat_lt.mp h
    have ok : FlatC.rd (HTk E bank) (FlatC.rd (HTk E bank) (3 + E.w 1 + k)) ≤ 3 := by
      change E.w (E.w (3 + E.w 1 + k)) ≤ 3
      rw [words]
      simpa only [UInt64.ofNat_toNat] using (rows k.toNat mem).1
    simp only [h, ↓reduceDIte, ok, ↓reduceIte]
    exact kinds r E bank words checked (k+1)
  · simp only [h, ↓reduceDIte]
termination_by (E.w 2 - k).toNat
decreasing_by exact FlatC.sub_succ_lt h

def Recording.check (r : Recording) (c : Call) (p : Dsig.Spine.FlowAdmissionCodec.Proof) :=
  let ws := expected r c p
  decide (c.profile.val = p.opening.profileId ∧ r.profile = c.profile.val ∧
    r.publicWords = c.pub ∧ r.context = c.ctx ∧
    r.runs = p.runs.map runWords ∧ r.batch = bytesWords (extsBytes p.batchSent) ∧
    r.word 0 = 2 ∧ r.tableOk = true ∧
    3 + ws.length + p.runs.length + 2 ≤ r.flat.size ∧
    (before r c p).take tags.length = tags ∧ r.absorbed.take ws.length = ws) &&
    aligned r.word ws

/-- Corresponds to `flow_admit::record::admission`. The result comes
from the host verifier on this call, never from the batch. -/
abbrev Verify := Call → Option Recording

def receive (verify : Verify) (c : Call) : Bool :=
  match decode c.proof with
  | none => false
  | some p => (verify c).any fun r => r.check c p

def receiver (verify : Verify) (signature : Words → Words → List UInt8 → Bool) : Receiver :=
  ⟨⟨0, by decide⟩, receive verify, signature⟩

theorem received {verify : Verify} {c : Call} (ok : receive verify c = true) :
    ∃ p r, decode c.proof = some p ∧ verify c = some r ∧ r.check c p = true ∧
      encode p = c.proof ∧ p.mulProofs.length = mulCount ∧ c.profile.val = 0 ∧
      r.runs = p.runs.map runWords ∧ r.batch = bytesWords (extsBytes p.batchSent) ∧
      r.absorbed.take (expected r c p).length = expected r c p := by
  unfold receive at ok
  split at ok
  · contradiction
  rename_i p parsed
  cases hr : verify c with
  | none => simp [hr] at ok
  | some r =>
    rw [hr] at ok
    change r.check c p = true at ok
    obtain ⟨wire, count, profile⟩ := Dsig.Spine.FlowAdmissionCodec.decode_spec parsed
    obtain ⟨same, _, _, _, runs, sent, _, _, _, _, actual⟩ :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    exact ⟨p, r, parsed, rfl, ok, wire, count, same.trans profile, runs, sent, actual⟩

/-- The supplied flat words fix the same absorbed statement for every
mathematical bank. No private bank is an input to the comparison. -/
theorem absorbed {r : Recording} {c : Call} {p : Dsig.Spine.FlowAdmissionCodec.Proof}
    (h : r.check c p = true) (E : HFlatEnv BinExt320) (bank : Nat → BinExt320)
    (words : E.w = r.word) :
    ∃ pre post : List (FlatFS.TOp BinExt320),
      (FlatC.verify (T := HTk E bank) HFlatSt.init).log =
        pre ++ (stmtWords (bytesWords c.gateDigest) c.pub c.ctx).map FlatFS.TOp.absorb ++ post ∧
      pre.length = (before r c p).length + 6 := by
  obtain ⟨facts, eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, _, _, _, _, _, ending, tableOk, _⟩ := of_decide_eq_true facts
  rw [← words] at eq ending
  have hw : FlatC.wordsOk (HTk E bank) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, kinds r E bank words tableOk 0⟩
    change decide (E.w 0 ≤ 2) = true
    rw [ending]
    decide
  have bind : checkBinding (E.clear bank) (expected r c p) = true := eq
  exact verify_hid_absorbs E bank hw ending _ _
    (binding_stmtAt (E.clear bank) (before r c p) (suffix c p) c.gateDigest c.pub c.ctx
      (binding_of_check bind))

theorem missing_refused {verify : Verify} {c : Call} (missing : verify c = none) :
    receive verify c = false := by
  simp only [receive, missing]
  split <;> rfl

theorem batch_recordings {verify : Verify} {sig : Words → Words → List UInt8 → Bool}
    {m : Market} {l : Ladder} {k : Epoch} {installed : Dg} {number seq : Nat}
    {scope : Words} {xs : List SpendPub} {ds : List Words} {b : Batch}
    (ok : check (receiver verify sig) m l k installed number seq scope xs ds b = true) :
    ∀ order ∈ b.admissions, let c := order.call (receiver verify sig).profile m l k
      ∃ p r, decode c.proof = some p ∧ verify c = some r ∧ r.check c p = true ∧
        encode p = c.proof ∧ p.mulProofs.length = mulCount ∧ c.profile.val = 0 ∧
        r.runs = p.runs.map runWords ∧ r.batch = bytesWords (extsBytes p.batchSent) ∧
        r.absorbed.take (expected r c p).length = expected r c p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, admitted, _⟩ := pins ok
  intro order mem
  exact received (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (admitted order mem)).2).2

#assert_std_axioms received absorbed missing_refused batch_recordings

open PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Pool.SwapClear (Word)

/-- Install the full-wire verifier independently of the order and batch.
The spend child is still registered by the parent. -/
structure Registration where
  verify : Verify
  signature : Words → Words → List UInt8 → Bool
  fission : List UInt8
  descriptor : Words
  circuit : TransparentHiding.Circuit

def Registration.install (g : Registration) : Installed :=
  ⟨receiver g.verify g.signature, g.fission, g.descriptor, g.circuit⟩

def executeOrders (g : Registration) (root : Dg) (inbox : Word) (p : Prior) (o : OrdersRun) (b : BatchInput) :=
  parent g.install root inbox p o b

/-- Recover the exact registration and both input vectors at this
execution. Even a valid order subproof alone cannot supply the admission
recording or take the place of a share under the installed epoch. -/
theorem executed {g : Registration} {root : Dg} {inbox : Word} {p : Prior} {o : OrdersRun}
    {b : BatchInput} {e : Effect} (ok : executeOrders g root inbox p o b = some e) :
    p.joint.flow = epochRef b.epoch ∧ p.joint.flow ≠ Dg.zero ∧
    b.epoch.number = p.joint.epoch.toNat ∧ b.epoch.scope = (o.frame.scope permute).words ∧
    b.epoch.venue = o.frame.market.venue ∧
    o.spends = b.batch.admissions.map (fun a => a.wire.spend) ∧
    o.digests = b.batch.admissions.map (fun a => a.wire.digest o.frame.market.venue) ∧
    (∀ i ∈ b.batch.ids, let ys := b.batch.submitted o.frame.market p.ladder b.epoch
      (b.batch.replies i).check b.epoch p.seq.toNat (ShieldedFlowAggregate.sumU ys)
        (ShieldedFlowAggregate.digestU o.frame.market ys) = true) ∧
    ∀ a ∈ b.batch.admissions, let c := a.call g.install.receiver.profile o.frame.market p.ladder b.epoch
      ∃ proof r, decode c.proof = some proof ∧ g.verify c = some r ∧ r.check c proof = true ∧
        encode proof = c.proof ∧ proof.mulProofs.length = mulCount ∧ c.profile.val = 0 ∧
        r.runs = proof.runs.map runWords ∧ r.batch = bytesWords (extsBytes proof.batchSent) ∧
        r.absorbed.take (expected r c proof).length = expected r c proof := by
  have h := (PanZk.Zkvm.SolanaSquared.Pool5FlowClear.received ok).admission
  unfold admitted at h
  obtain ⟨ref, nz, number, _, _, scope, venue, _, _, _, sp, dig, _, replies⟩ :=
    ShieldedFlowPublic.pins h
  exact ⟨ref, nz, number, scope, venue, sp, dig, replies,
    batch_recordings (verify := g.verify) (sig := g.signature) h⟩

theorem no_recording {g : Registration} {root : Dg} {inbox : Word} {p : Prior} {o : OrdersRun}
    {b : BatchInput} {a : Admission} (member : a ∈ b.batch.admissions)
    (missing : g.verify (a.call g.install.receiver.profile o.frame.market p.ladder b.epoch) = none) :
    executeOrders g root inbox p o b = none := by
  cases ok : executeOrders g root inbox p o b with
  | none => rfl
  | some e =>
    obtain ⟨_, _, _, _, _, _, _, _, allRecorded⟩ := executed ok
    obtain ⟨_, _, _, found, _⟩ := allRecorded a member
    rw [missing] at found
    contradiction

#assert_std_axioms executed no_recording

open PanZk.Zkvm.SemVmRegionsEmit (entrySettledRoots)
open PanZk.Zkvm.SolanaSquared.Book (dgAt)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.ShieldedFlowDeferred (table)

/-- Run the registered receiver on the very heap authenticated by the
order trace. The caller still has to authenticate the joint prior. -/
def execute (g : Registration) (root : Dg) (inbox : Word) (p : Prior)
    (t : SemVmLinks.Trace) (b : BatchInput) : Option Effect :=
  executeParent g.install root inbox p t b

/-- The recorded public calls, the exact masked sum and the waiting
transition belong to this one committed execution. -/
theorem execute_sound {g : Registration} {root : Dg} {inbox : Word} {p : Prior}
    {t : SemVmLinks.Trace} {b : BatchInput} {e : Effect}
    (ok : execute g root inbox p t b = some e) :
    ∃ checked : checkTrace t = true, let o := ofTrace t checked
      dgAt (entrySettledRoots.map t.entry) 0 = e.digest ∧
      p.joint.flow = epochRef b.epoch ∧ b.epoch.scope = (o.frame.scope permute).words ∧
      o.digests = b.batch.admissions.map (fun a => a.wire.digest o.frame.market.venue) ∧
      (∀ a ∈ b.batch.admissions, let c := a.call g.install.receiver.profile o.frame.market p.ladder b.epoch
        ∃ proof r, decode c.proof = some proof ∧ g.verify c = some r ∧ r.check c proof = true ∧
          encode proof = c.proof ∧ r.runs = proof.runs.map runWords ∧
          Dsig.Spine.UniformZkByteCodec.decodeSlabProofWire c.proof = none) ∧
      ∀ old : List Waits, (beforeAt o.mem).pending = table o.frame.market old →
        ∃ rs, Trace p o b e rs ∧
          ((∃ child, BankedSpendReceiver.Registered g.descriptor g.circuit child ∧
              ∃ r ∈ rs, OrderFailure o.mem permute o.frame g.descriptor g.circuit child r) ∨
            Failure g.install.receiver o.frame.market p.ladder b.epoch p.seq.toNat b.batch ∨
            ∃ s pk, Clearance o.frame.market p.ladder b.epoch.matrix s pk
              (b.batch.submitted o.frame.market p.ladder b.epoch) b.batch.mask o.spends
              12 (o.frame.scope permute).words o.frame.slot.toNat old (reserveAt o.mem) e.result) := by
  obtain ⟨valid, accepted, digest, _⟩ := executeParent_sound ok
  obtain ⟨installed, _, _, scope, _, _, ds, _, records⟩ := executed (g := g) accepted
  refine ⟨valid, digest, installed, scope, ds, ?_, ?_⟩
  · intro a ha
    obtain ⟨proof, r, parsed, actual, verified, wire, _, _, runs, _⟩ := records a ha
    exact ⟨proof, r, parsed, actual, verified, wire, runs,
      Dsig.Spine.FlowAdmissionCodec.word_only_rejects parsed⟩
  · intro old prior
    obtain ⟨rs, trace, _, _, _, _, _, outcome⟩ := parent_backed accepted prior
    exact ⟨rs, trace, outcome⟩

#assert_std_axioms execute_sound

/-! ## Exact inputs retained by the ledger

The proof bundle can be kept in process. There is no new wire message.
Re-encoding the supplied public data checks each selected ciphertext,
signature and proof against those retained bytes. The original crowd is
separate from FLOWORD1, and the admission's fee precedes SLP1.
-/

open Dsig.Compiler.SlabKeccak (le8)
open PanZk.Zkvm.ShieldedFlowAggregate (Crowd interleaved)
open PanZk.Zkvm.SemVmLinks (heapOf)

abbrev Bytes := List UInt8

private def num (n : Nat) := le8 (BitVec.ofNat 64 n)

def ciphertext (venue : Words) (order : Admission) : Bytes × UInt8 × Bytes :=
  let tag : UInt8 := match order.wire.crowd with
    | Crowd.strict => 0
    | Crowd.tradeNow => 1
    | Crowd.publicMaker => 2
  (order.wire.wire venue, tag,
    (order.wire.chain ++ order.wire.spend.keep₁).flatMap le8 ++ order.proof)

def signedReply (a : Answer) (signature : Bytes) : Bytes :=
  "FLOWSHR1".toUTF8.data.toList ++ (num a.id).take 2 ++ num a.seq ++ a.venue.flatMap le8 ++
    ((List.finRange 256).flatMap fun i => num (a.value i).1 ++ num (a.value i).2) ++ signature

def proofBytes (a : Answer) : Bytes :=
  let polys := (List.finRange 2).flatMap fun i =>
    (a.lo.round i).shown.coeffs.flatMap (fun x => num x.val) ++
    (a.hi.round i).shown.coeffs.flatMap (fun x => num x.val)
  let queries := a.samples.flatMap fun z =>
    z.query.salt ++ (interleaved z.lo.words z.hi.words).flatMap num ++
      z.query.way.flatMap (fun h => h.flatMap le8)
  "FLOWSHP1".toUTF8.data.toList ++ a.slotRoot.flatMap le8 ++ [a.path.length.toUInt8] ++
    a.path.flatMap (fun h => h.flatMap le8) ++ polys ++ queries

structure Retained where
  scope : Words
  sequence : Nat
  number : Nat
  installed : Dg
  key : Bytes
  checks : Bytes
  terms : Words
  admissions : List (Bytes × UInt8 × Bytes)
  replies : List (Bytes × Bytes)
  deriving DecidableEq

def retained (p : Prior) (t : SemVmLinks.Trace) (b : BatchInput) : Retained :=
  let f := frameAt (heapOf t.arena)
  ⟨(f.scope permute).words, p.seq.toNat, p.joint.epoch.toNat, p.joint.flow,
    epochKeyBytes b.epoch, shareKeyBytes b.epoch, Pool.FlowOrderAdmission.Compact.settings f.market p.ladder,
    b.batch.admissions.map (ciphertext f.market.venue),
    b.batch.ids.map fun i => (signedReply (b.batch.replies i) (b.batch.signatures i),
      proofBytes (b.batch.replies i))⟩

def replay (g : Registration) (root : Dg) (inbox : Word) (p : Prior)
    (t : SemVmLinks.Trace) (b : BatchInput) (saved : Retained) :=
  if saved = retained p t b then execute g root inbox p t b else none

theorem replay_checked {g : Registration} {root : Dg} {inbox : Word} {p : Prior}
    {t : SemVmLinks.Trace} {b : BatchInput} {saved : Retained} {e : Effect}
    (ok : replay g root inbox p t b saved = some e) :
    execute g root inbox p t b = some e ∧ saved = retained p t b ∧
    saved.installed = epochRef b.epoch ∧ saved.scope = b.epoch.scope ∧
    saved.number = b.epoch.number ∧ b.epoch.first ≤ saved.sequence ∧
    saved.sequence < b.epoch.first + b.epoch.slots ∧
    dgAt (entrySettledRoots.map t.entry) 0 = e.digest := by
  unfold replay at ok
  obtain ⟨rfl, run⟩ := guards_passed ok
  obtain ⟨_, _, digest, h⟩ := executeParent_sound run
  have adm := h.admission
  unfold admitted at adm
  obtain ⟨ref, _, number, lo, hi, scope, _⟩ := ShieldedFlowPublic.pins adm
  exact ⟨run, rfl, ref, scope.symm, number.symm, lo, hi, digest⟩

#assert_std_axioms replay_checked

end PanZk.Zkvm.ShieldedFlowRecorded
