-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearAccounts
import PanZk.Zkvm.ShieldedFlowPublic

/-! The D12 waiting parent. The trusted call site selects the registered
receivers, verification keys, joint opening, step root and absolute packet
position. It supplies one verified order walk. The public batch and two
account paths are untrusted. No party supplies a successor, spend list,
mask, crossing payment or clearing to the transition.

The order subproof only publishes a digest. Its *actual execution heap*
must be the one used here. Two unrelated heaps with the same digest are
not a compositional proof. This entry does not authorize settlement. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.ShieldedFlowCompact (fromWire)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.ShieldedFlowDeferred (table)
open PanZk.Pool.SwapClear (Each)
open PanZk.Zkvm.BankedSpendReceiver (Registered)

set_option autoImplicit false

structure Installed where
  receiver : ShieldedFlowPublic.Receiver
  fission : List UInt8
  descriptor : List Word
  circuit : TransparentHiding.Circuit

structure OrdersRun where
  mem : Heap
  entry : SRec
  verified : BookSem spendBook mem (realSponge 12 0x1f) entry

structure BatchInput where
  accounts : Accounts
  poolData : Dg
  epoch : ShieldedFlowAggregate.Epoch
  batch : ShieldedFlowPublic.Batch

def OrdersRun.rows (o : OrdersRun) := orderRows o.mem permute
def OrdersRun.frame (o : OrdersRun) := frameAt o.mem
def OrdersRun.spends (o : OrdersRun) := o.rows.map (readSpend o.mem)
def OrdersRun.digests (o : OrdersRun) := o.rows.map ctWords
def OrdersRun.answer (o : OrdersRun) := recAt o.mem (o.mem o.entry.ret).1

def OrdersRun.matchesPrior (o : OrdersRun) (p : Prior) :=
  let r := o.entry
  decide (r.region = 10#64 ∧ r.status = 0#64 ∧ r.arg0 = 0 ∧ r.arg1 = 0 ∧ r.fuelIn = 0x100000000 ∧
    dgAt r.carry 0 = p.pre ∧ dgAt r.carry 4 = p.terms)

def BatchInput.sum (b : BatchInput) (o : OrdersRun) (p : Prior) :=
  fromWire (b.batch.submitted o.frame.market p.ladder b.epoch) b.batch.mask

def admitted (g : Installed) (p : Prior) (o : OrdersRun) (b : BatchInput) :=
  ShieldedFlowPublic.check g.receiver o.frame.market p.ladder b.epoch p.joint.flow
    p.joint.epoch.toNat p.seq.toNat (o.frame.scope permute).words o.spends o.digests b.batch

def parent (g : Installed) (root : Dg) (inbox : Word) (p : Prior) (o : OrdersRun) (b : BatchInput) :
    Option Effect :=
  if o.matchesPrior p && fitsArena o.mem && frameOK p o.mem && windowOK p.joint p.seq &&
      accountsOK root inbox p b.poolData b.accounts then
    (BankedSpendReceiver.register g.descriptor g.circuit).bind fun _ =>
      if o.rows.all (receiptPins permute o.frame g.descriptor) && admitted g p o b then
        (step g.fission p o.mem b.poolData (b.sum o p)).bind fun e =>
          if o.answer = e.digest then some e else none
      else none
  else none

structure Received (g : Installed) (root : Dg) (inbox : Word) (p : Prior) (o : OrdersRun)
    (b : BatchInput) (e : Effect) : Prop where
  entry : o.matchesPrior p = true
  accounts : accountsOK root inbox p b.poolData b.accounts = true
  registered : ∃ child, Registered g.descriptor g.circuit child
  pins : o.rows.all (receiptPins permute o.frame g.descriptor) = true
  admission : admitted g p o b = true
  applied : Applied g.fission p o.mem b.poolData (b.sum o p) e
  answer : o.answer = e.digest

variable {g : Installed} {root : Dg} {inbox : Word} {p : Prior} {o : OrdersRun}
  {b : BatchInput} {e : Effect}

theorem received (ok : parent g root inbox p o b = some e) : Received g root inbox p o b e := by
  unfold parent at ok
  obtain ⟨start, ok⟩ := guards_passed ok
  simp only [Bool.and_eq_true] at start
  obtain ⟨⟨⟨⟨matched, _⟩, _⟩, _⟩, accounts⟩ := start
  obtain ⟨child, reg, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨guards, ok⟩ := guards_passed ok
  obtain ⟨pins, admission⟩ := Bool.and_eq_true_iff.mp guards
  obtain ⟨out, run, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨answer, ok⟩ := guards_passed ok
  cases Option.some.inj ok
  exact ⟨matched, accounts, ⟨child, BankedSpendReceiver.registered_of_register reg⟩, pins,
    admission, applied run, answer⟩

def Trace (p : Prior) (o : OrdersRun) (b : BatchInput) (e : Effect) (rs : List SRec) : Prop :=
  Each (Agrees o.mem) rs o.rows ∧
    (∀ r ∈ rs, BookSem spendBook o.mem (realSponge 12 0x1f) r) ∧
    replayState compress permute o.mem o.frame (beforeAt o.mem) p.terms p.pre rs
      (editsAt o.mem permute) p.ladder (b.sum o p) e.chosenRoute.idx
      (e.chosenRoute.execution p b.poolData).2 = some (e.digest, e.post, e.result)

theorem Received.trace (h : Received g root inbox p o b e) : ∃ rs, Trace p o b e rs := by
  obtain ⟨id, ok, _⟩ := of_decide_eq_true h.entry
  obtain ⟨rs, agree, runs, _⟩ := orders_records compress_ok permute_ok o.verified id ok
  exact ⟨rs, agree, runs, (row_replay agree _ _ _ _ _ _ _ _ _ _ _).trans h.applied.replayed⟩

theorem Received.window (h : Received g root inbox p o b e) :
    o.frame.inst = p.joint.installed ∧ p.joint.mode ≠ 0 ∧
    p.joint.first.toNat ≤ p.seq.toNat ∧ p.seq.toNat < p.joint.past.toNat ∧
    current b.epoch p.joint.flow p.joint.epoch.toNat p.seq.toNat = true ∧
    p.joint.flow = epochRef b.epoch ∧ p.joint.flow ≠ Dg.zero ∧
    o.spends = b.batch.admissions.map (fun a => a.wire.spend) ∧
    o.digests = b.batch.admissions.map (fun a => a.wire.digest o.frame.market.venue) := by
  obtain ⟨inst, _⟩ := of_decide_eq_true h.applied.frame
  obtain ⟨lo, hi, mode⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h.applied.window).2
  have pub := h.admission
  unfold admitted at pub
  obtain ⟨ref, nz, _, _, _, _, _, _, _, _, sp, dg, _⟩ := ShieldedFlowPublic.pins pub
  refine ⟨inst, ?_, lo, hi, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pub).1).1,
    ref, nz, sp, dg⟩
  rcases mode with ⟨m, _⟩ | m <;> rw [m] <;> decide

theorem Received.outputs (h : Received g root inbox p o b e) (fixed : Nat → Word) :
    let S := e.record p o.mem fixed
    e.outputs p o.mem = output o.frame p.tx p.joint.flow p.nonce e.result.movement ∧
    Closing.Gains S p.pre e.post (o.frame.terms.commit compress)
      (BitVec.ofInt 64 e.result.movement.d0) (BitVec.ofInt 64 e.result.movement.d1) ∧
    Closing.Where S p.tx p.account p.joint.installed p.nonce p.slot ∧
    dgS S (nameWords + (outsAt + 17)) = epochRef b.epoch ∧
    (S (nameWords + (outsAt + 1))).toInt = e.result.movement.d0 ∧
    (S (nameWords + (outsAt + 2))).toInt = e.result.movement.d1 := by
  obtain ⟨_, _, runs, state⟩ := h.trace
  obtain ⟨inst, account, slot, _, _, asset, _⟩ := of_decide_eq_true h.applied.frame
  obtain ⟨_, _, _, _, _, ref, nz, _⟩ := h.window
  obtain ⟨_, gains, loc, ep, _, money, goods, _⟩ :=
    closing_words compress_ok permute_ok runs state (record_ok e p o.mem fixed asset.symm nz)
  change Closing.Where _ _ (frameAt o.mem).account (frameAt o.mem).inst _ (frameAt o.mem).slot at loc
  rw [account, inst, slot] at loc
  exact ⟨rfl, gains, loc, ep.trans ref, money, goods⟩

/-- No supplied per-order proofs, decrypted orders, or aggregate secret.
Even a successful replay has explicit, local soundness alternatives for
the admission proof, the deal, the share transcripts and the D12 child. -/
theorem parent_backed (ok : parent g root inbox p o b = some e)
    {old : List Waits} (prior : (beforeAt o.mem).pending = table o.frame.market old) :
    ∃ rs, Trace p o b e rs ∧ o.frame.terms.commit compress = p.terms ∧
      beforeView o.mem permute o.frame (beforeAt o.mem) = p.pre ∧
      o.answer = e.digest ∧ e.digest = Book.chain compress (rs.flatMap (fields o.mem)) ∧
      Checked p.ladder (b.sum o p) o.spends (beforeAt o.mem).pending (reserveAt o.mem)
        e.chosenRoute.idx (e.chosenRoute.execution p b.poolData).2 e.result ∧
      ((∃ child, Registered g.descriptor g.circuit child ∧
          ∃ r ∈ rs, OrderFailure o.mem permute o.frame g.descriptor g.circuit child r) ∨
        ShieldedFlowPublic.Failure g.receiver o.frame.market p.ladder b.epoch p.seq.toNat b.batch ∨
        ∃ s pk, Clearance o.frame.market p.ladder b.epoch.matrix s pk
          (b.batch.submitted o.frame.market p.ladder b.epoch) b.batch.mask o.spends
          12 (o.frame.scope permute).words o.frame.slot.toNat old (reserveAt o.mem) e.result) := by
  have h := received ok
  obtain ⟨rs, agree, runs, state⟩ := h.trace
  obtain ⟨terms, before, hash, _, same, settled, _⟩ := replayState_sound compress_ok permute_ok runs state
  obtain ⟨sp, ct, _, pin⟩ := row_values agree permute o.frame g.descriptor
  rw [sp] at settled
  refine ⟨rs, ⟨agree, runs, state⟩, terms, before, h.answer, hash, checked settled, ?_⟩
  obtain ⟨child, reg⟩ := h.registered
  rcases recovered compress_ok permute_ok reg rs runs same (List.all_eq_true.mp (pin.trans h.pins)) with verified | bad
  · change Each _ _ (rs.map ctWords) at verified
    rw [sp, ct] at verified
    rw [prior] at settled
    exact .inr (ShieldedFlowPublic.clear_public h.admission (d := 12) (by decide) verified settled)
  · exact .inl ⟨child, reg, bad⟩

#assert_std_axioms received Received.trace Received.window Received.outputs parent_backed

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
