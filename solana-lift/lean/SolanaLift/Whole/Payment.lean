-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.World
import SolanaLift.Vault.Carried
import Svm.Proof.Foreign
import Svm.Proof.Invocation
import Svm.Proof.Exec.Context
import SolanaLift.Ran.Output
import SolanaLift.Ran.Log
import Dsig.Tooth

/-!
# From one vault instruction to a committed transaction

A model machine budget says nothing about admission, fees, account loading,
the runtime's dispatch or the slot cost limit. The packet below supplies
these separate checks. We assemble the transaction from the checked call,
and use the runtime's commit rule to read back the model balances. Only
instruction accounts are compared. A separate fee payer can pay the fee.
-/

namespace SolanaLift.SolanaSquared.Whole
open Svm SolanaLift.Vault SolanaLift.Vault.Kit SolanaLift.Ran
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open SolanaLift.Layout (execute_eq concluded)
open SolanaLift.Refine (idxOf)

set_option autoImplicit false

structure Packet where
  bank : SlotBank
  raw : ByteArray
  verified : Wire.VerifiedTxn raw
  admission : Admitted
  feeBalance : Nat
  ix : CompiledInstr

namespace Packet

variable (p : Packet)

abbrev tx := p.verified.txn
abbrev input := p.admission.instructionContext p.tx p.feeBalance
abbrev env := p.admission.executionEnv p.bank.toBank p.input.accounts
abbrev info := p.tx.instrInfo p.admission.writable p.ix
abbrev call := executeTopLevel p.env p.input p.info p.admission.budget.unitLimit 0
abbrev load := loadAccounts p.bank.toBank p.tx p.admission.keys p.input.accounts p.admission.budget.loadedAccountsDataSizeLimit

/-- Exact instruction data, ordered accounts, signer and write privileges,
and the indices of repeated accounts. -/
structure Names (program : Dg) (ns : List Passed) (data : List UInt8) : Prop where
  single : p.tx.instrs = #[p.ix]
  programKey : p.admission.keys[p.ix.programIdx]? = some (keyOfDg program)
  bytes : p.ix.data.data.toList = data
  size : p.ix.accounts.size = ns.length
  account : ∀ (j : Nat) k sign write, ns[j]? = some (Passed.new k sign write) → ∃ i,
    p.ix.accounts[j]? = some i ∧ p.admission.keys[i]? = some (keyOfDg k) ∧
    p.tx.isSigner i = sign ∧ p.admission.writable[i]? = some write
  repeatAt : ∀ (j i : Nat), ns[j]? = some (Passed.again i) → i < j ∧ p.ix.accounts[j]? = p.ix.accounts[i]?

/-- The result assembled from the fee check, load and single instruction. -/
def executed : ExecutedTxn where
  admitted := p.admission
  signatureFee := p.tx.signatureFee
  feePayerLamports := p.feeBalance
  loadedDataSize := p.load.1
  after := p.call.txn.accounts
  cuLeft := p.call.cu
  returnData := p.call.txn.returnData

def charged : List Pubkey :=
  (List.range p.admission.keys.size).filterMap fun i =>
    if p.admission.writable.getD i false then p.admission.keys[i]? else none

/-- Separate checks before and after the instruction, including inclusion
capacity. No transaction result or successor bank is supplied. -/
structure Preflight (t : Nat) : Prop where
  slot : p.bank.slot = t
  admitted : admitTxn p.bank.toBank p.tx = .ok p.admission
  fresh : (p.admission.nonce.isNone && p.bank.toBank.alreadyProcessed p.tx) = false
  writable : p.tx.isWritableInMessage 0 = true
  paid : p.admission.feeBalance p.bank.toBank p.tx = .ok p.feeBalance
  loaded : p.load.2 = .ok ()
  checked : checkAfter p.bank.toBank p.admission.rent p.admission.keys p.admission.writable
    p.admission.before p.call.txn.accounts p.feeBalance = .ok ()
  capacity : (p.bank.cost.tryAdd p.bank.features p.bank.slotParams p.charged
    (txnCost p.bank.features p.tx (.executed p.executed none))).isSome = true

structure Ready (t : Nat) : Prop extends p.Preflight t where
  framed : ∃ (depth : Nat) (pushed : TxnCtx) (out : InstrOutcome) (done : TxnCtx),
    let start := p.input.beginTopLevel p.info 0
    maxInstructionStackDepth - start.stack.length = depth + 1 ∧ start.push p.info = .ok pushed ∧
    dispatch (executeInstrN depth p.env) p.env pushed p.info p.admission.budget.unitLimit = out ∧
    out.result = .ok () ∧ out.txn.pop = (done, .ok ())

/-- The runtime entered a frame and returned with balanced account totals.
An error from the program or the subsequent pop cannot give success. -/
theorem returned {t : Nat} (h : p.Ready t) : p.call.result = .ok () := by
  obtain ⟨depth, pushed, out, done, size, push, dispatched, result, pop⟩ := h.framed
  unfold call executeTopLevel executeInstr
  rw [size, executeInstrN, push]
  dsimp only
  rw [dispatched, pop]
  dsimp only
  rw [result]

theorem run {t : Nat} (h : p.Ready t) (one : p.tx.instrs = #[p.ix]) :
    executeTxn p.bank.toBank p.tx = .ok (.executed p.executed none) := by
  have loop : p.admission.execution p.bank.toBank p.tx p.feeBalance =
      ⟨p.call.txn, p.call.cu, .ok ()⟩ := by
    have size : p.tx.instrs.size = 1 := by rw [one]; rfl
    have ix : p.tx.instrs[0]? = some p.ix := by rw [one]; rfl
    unfold Admitted.execution
    dsimp only
    rw [size, runInstructions, ix]
    change (match p.call.result with
      | .error e => InstructionRun.mk p.call.txn p.call.cu (.error (e.map (0, ·)))
      | .ok () => runInstructions p.env p.tx p.admission.writable p.call.txn p.call.cu (0 + 1) 0) = _
    rw [p.returned h]
    rfl
  unfold executeTxn
  rw [h.admitted]
  simp only [h.fresh, Bool.false_eq_true, ↓reduceIte]
  unfold executeAdmitted
  dsimp only
  have fee := h.paid
  unfold Admitted.feeBalance at fee
  rw [ite_eq_left h.writable, fee]
  dsimp only
  have loaded := h.loaded
  unfold load input at loaded
  rw [loaded]
  dsimp only
  unfold Admitted.execution at loop
  dsimp only at loop
  rw [loop]
  dsimp only
  rw [h.checked]
  rfl

/-- A header comparison before commit. A closed account has zero lamports,
whether the runtime returns its final bytes or removes it from the store. -/
def Balances (W W' : World) (ns : List Passed) : Prop :=
  ∀ k sign write, Passed.new k sign write ∈ ns →
    ∃ (i : Nat) (a b : UInt64) (x : Svm.Account), p.admission.keys[i]? = some (keyOfDg k) ∧ p.admission.writable[i]? = some write ∧
      p.call.txn.accounts[i]? = some x ∧
      (W k).hw aLamports = some a ∧ (W' k).hw aLamports = some b ∧
      a.toNat = (p.bank.get (keyOfDg k)).lamports ∧ b.toNat = x.lamports ∧
      (write = false → x.lamports = a.toNat)

/-- The model's two headers read back from the incoming and committed banks. -/
def Matches (next : SlotBank) (W W' : World) (ns : List Passed) : Prop :=
  ∀ k sign write, Passed.new k sign write ∈ ns →
    ∃ a b, (W k).hw aLamports = some a ∧ (W' k).hw aLamports = some b ∧
      a.toNat = (p.bank.get (keyOfDg k)).lamports ∧ b.toNat = (next.get (keyOfDg k)).lamports

theorem commit {t : Nat} (h : p.Ready t) {ns : List Passed} {W W' : World} (balances : p.Balances W W' ns) :
    ∃ next, p.bank.commit p.tx (.executed p.executed none) = .ok next ∧ p.Matches next W W' ns := by
  obtain ⟨cost, hc⟩ := Option.isSome_iff_exists.mp h.capacity
  let base := p.bank.commitAccounts p.tx.numSignatures (.executed p.executed none)
  let b := { base with cost := cost }
  let next := if p.admission.nonce.isNone then b.recordProcessed p.tx else b
  have accounts (key : Pubkey) : next.account key = base.account key := by
    unfold next
    split <;> rfl
  refine ⟨next, ?_, ?_⟩
  · unfold SlotBank.commit
    change (match p.bank.cost.tryAdd p.bank.features p.bank.slotParams p.charged
      (txnCost p.bank.features p.tx (.executed p.executed none)) with
      | some c =>
        let b' := { base with cost := c }
        .ok (if p.admission.nonce.isNone then b'.recordProcessed p.tx else b')
      | none => .error BlockError.costLimit) = (Except.ok next : Except BlockError SlotBank)
    rw [hc]
  · intro k sign write mem
    obtain ⟨i, a₀, b₀, x, key, wr, after, ea, eb, old, new, ro⟩ := balances _ _ _ mem
    refine ⟨a₀, b₀, ea, eb, old, ?_⟩
    have saved := SlotBank.commit_success_at p.bank p.tx (.executed p.executed none)
      rfl (admitted_keys_nodup h.admitted) (i := i) (key := keyOfDg k) key
    unfold SlotBank.get
    rw [accounts]
    change _ = ((base.account (keyOfDg k)).getD emptyAccount).lamports
    unfold base
    rw [saved]
    change _ = ((storedAt p.admission.writable p.call.txn.accounts i
      (p.bank.account (keyOfDg k))).getD emptyAccount).lamports
    unfold storedAt
    rw [after, wr]
    cases write
    · exact new.trans ((ro rfl).trans old)
    · rw [new]
      simp only [Account.stored?]
      split
      · assumption
      · rfl

/-- A complete bank transition for this packet with no rejected, fees-only,
no-op or executed-error branch. -/
structure Committed (next : SlotBank) (W W' : World) (ns : List Passed) : Prop where
  ran : executeTxn p.bank.toBank p.tx = .ok (.executed p.executed none)
  included : p.bank.commit p.tx (.executed p.executed none) = .ok next
  balances : p.Matches next W W' ns

theorem realize {t : Nat} {program : Dg} {ns : List Passed} {data : List UInt8} {W W' : World}
    (names : p.Names program ns data) (ready : p.Ready t) (balances : p.Balances W W' ns) :
    ∃ next, p.Committed next W W' ns := by
  obtain ⟨next, included, eq⟩ := p.commit ready balances
  exact ⟨next, p.run ready names.single, included, eq⟩


/-- Only the instruction accounts are compared. The fee payer can be separate. -/
def OnKeys (W : World) (ns : List Passed) : Prop :=
  ∀ k sign write, Passed.new k sign write ∈ ns → ShowsA (W k) (p.bank.get (keyOfDg k))

theorem onKeys {W : World} (h : ShowsW W p.bank.get) (ns : List Passed) : p.OnKeys W ns := by
  intro k _ _ _
  simpa only [dgK_keyOf] using h.shows_ (keyOfDg k)

/-- One invocation as assembled by the executor after the stack push. -/
def course (n : Nat) (v : TxnCtx) (rp : ReadyProgram) (sr : Serialized) : Course :=
  ⟨p.env, n, {v with returnData := {}}, p.info, p.admission.budget.unitLimit, rp, sr⟩

/-- The loader's input, VM run and output buffer for this model extension.
The old serializer is the one used by the vault machine proofs. These
conditions speak about the serialized bytes and the VM before deserialization.
No instruction outcome, saved account or transaction result is supplied. -/
def Replay (program : Dg) (ns : List Passed) (data : List UInt8) (W W' : World) : Prop :=
  ∃ n v rp sr,
    let start := p.input.beginTopLevel p.info 0
    let c := p.course n v rp sr
    maxInstructionStackDepth - start.stack.length = n + 1 ∧ start.push p.info = .ok v ∧
    p.env.bpfTarget? v p.info = some (rp, false) ∧ c.Older ∧ c.Clean ∧
    Svm.heapCost c.env.heapSize ≤ c.cu ∧ c.sr.buffer.data.toList = inputBytes W program ns data ∧
    c.out.status = .ok () ∧ c.out.vm.getReg 0 = 0 ∧
    One c.out.vm.mem ∧ (inputOf_ c.out.vm.mem).size = c.sr.buffer.size ∧
    (∀ i, i < c.instr.accounts.size → (c.sr.metas.getD i default).vmKeyAddr = headOf W ns i + 8) ∧
    (∀ (j : Nat) k sign write, ns[j]? = some (Passed.new k sign write) →
      (∀ off, aOwner ≤ off → off < aData → (W' k).hw off = (Acc.mk (guest c.out.vm.mem) (headOf W ns j)).hw off) ∧
      (write = false → (W' k).hw aLamports = (W k).hw aLamports)) ∧
    (deserializeParameters (.ofFeatures c.env.features)
      (pullAccounts c.sr.regions c.instr c.out.env.txn c.out.vm.mem)
      c.instr false c.sr.preLens (c.sr.bufferAfter c.out.vm.mem.input)).1 = .ok () ∧
    c.done.txn.pop.2 = .ok ()

/-- The account order and both privileges can be checked at the transaction
index actually stored in the compiled instruction. -/
theorem names_of_indices {program ns data}
    (single : p.tx.instrs = #[p.ix])
    (key : p.admission.keys[p.ix.programIdx]? = some (keyOfDg program))
    (bytes : p.ix.data.data.toList = data)
    (size : p.ix.accounts.size = List.length ns)
    (new_ : ∀ (j : Nat) k sign write, ns[j]? = some (Passed.new k sign write) →
      let i := p.ix.accounts.getD j 0
      p.admission.keys[i]? = some (keyOfDg k) ∧ p.tx.isSigner i = sign ∧ p.admission.writable[i]? = some write)
    (again : ∀ (j i : Nat), ns[j]? = some (Passed.again i) →
      i < j ∧ p.ix.accounts.getD j 0 = p.ix.accounts.getD i 0) :
    p.Names program ns data := by
  have there (j : Nat) (h : j < ns.length) :
      p.ix.accounts[j]? = some (p.ix.accounts.getD j 0) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (size.symm ▸ h)]
    rfl
  refine ⟨single, key, bytes, size, ?_, ?_⟩
  · intro j k sign write hj
    exact ⟨_, there j (List.getElem?_eq_some_iff.mp hj).1, new_ j k sign write hj⟩
  · intro j i hj
    obtain ⟨lt, eq⟩ := again j i hj
    have bound := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨lt, by rw [there j bound, there i (Nat.lt_trans lt bound), eq]⟩

/-- In the form returned by the handler proofs the post-state is
`afterOf`. Its account correspondence follows from the final VM memory
and the original slot layout. No output account lookup is assumed. -/
theorem replay_after {program : Dg} {W : World} {ns : List Passed} {data : List UInt8}
    {n : Nat} {v : TxnCtx} {rp : ReadyProgram} {sr : Serialized} {c : Course}
    (courseEq : c = p.course n v rp sr)
    (depth : maxInstructionStackDepth - (p.input.beginTopLevel p.info 0).stack.length = n + 1)
    (push : (p.input.beginTopLevel p.info 0).push p.info = .ok v)
    (target : p.env.bpfTarget? v p.info = some (rp, false))
    (old : c.Older) (clean : c.Clean) (heap : Svm.heapCost c.env.heapSize ≤ c.cu)
    (allowed : Allowed W ns) (bytes : c.sr.buffer.data.toList = inputBytes W program ns data)
    {s : Svm.VmState} {e : Svm.InvokeCtx} (ran : c.out = ⟨.ok (), s, e⟩) (exit : s.getReg 0 = 0)
    (one : One s.mem) (size : (inputOf_ s.mem).size = c.sr.buffer.size)
    (metas : ∀ i, i < c.instr.accounts.size → (c.sr.metas.getD i default).vmKeyAddr = headOf W ns i + 8)
    (framed : ∀ (j : Nat) k sign, ns[j]? = some (Passed.new k sign false) →
      (Acc.mk (guest s.mem) (slotAt W ns j)).hw aLamports = (W k).hw aLamports)
    (saved : (deserializeParameters (.ofFeatures c.env.features)
      (pullAccounts c.sr.regions c.instr e.txn s.mem) c.instr false c.sr.preLens
      (c.sr.bufferAfter s.mem.input)).1 = .ok ())
    (balanced : c.done.txn.pop.2 = .ok ()) :
    p.Replay program ns data W (afterOf W ns (guest s.mem)) := by
  subst c
  refine ⟨n, v, rp, sr, depth, push, target, old, clean, heap, bytes,
    ?_, ?_, ?_, ?_, metas, ?_, ?_, balanced⟩
  · rw [ran]
  · rw [ran]; exact exit
  · rw [ran]; exact one
  · rw [ran]; exact size
  · intro j k sign write hj
    rw [after_at allowed hj, ran]
    have slot : headOf W ns j = slotAt W ns j := by unfold headOf; rw [hj]
    rw [slot]
    exact ⟨fun _ _ _ => rfl, fun h => framed j k sign (h ▸ hj)⟩
  · rw [ran]; exact saved


theorem vm_return {c : Course} (old : c.Older) (heap : Svm.heapCost c.env.heapSize ≤ c.cu)
    (status : c.out.status = .ok ()) (zero : c.out.vm.getReg 0 = 0)
    (saved : (deserializeParameters (.ofFeatures c.env.features)
      (pullAccounts c.sr.regions c.instr c.out.env.txn c.out.vm.mem)
      c.instr false c.sr.preLens (c.sr.bufferAfter c.out.vm.mem.input)).1 = .ok ()) :
    c.done.result = .ok () := by
  unfold Course.done
  rw [execute_eq _ _ _ _ _ _ old.laid, ite_eq_right (Nat.not_lt.mpr heap), ite_eq_right (Nat.not_lt.mpr old.heap.2)]
  change (concluded c.env c.table c.instr c.sr c.out).result = _
  rcases h : c.out with ⟨st, s, e⟩
  rw [h] at status zero saved
  change st = _ at status
  subst st
  unfold concluded bpfReturn
  simp only [Id.run]
  have yes : (s.getReg 0).toNat = 0 := by rw [show s.getReg 0 = 0 from zero]; rfl
  rw [ite_eq_right (fun ne => ne yes)]
  exact Completion.ofExcept_ok.2 saved

/-- Account indices are those of the transaction, even for reused keys. -/
theorem account_index {j i : Nat} (h : p.ix.accounts[j]? = some i) :
    j < p.info.accounts.size ∧ idxOf p.info j = i := by
  obtain ⟨lt, e⟩ := Array.getElem?_eq_some_iff.mp h
  have hj : j < p.info.accounts.size := by simpa only [info, Txn.instrInfo, Array.size_map] using lt
  refine ⟨hj, ?_⟩
  simp only [idxOf, info, Txn.instrInfo, Array.getD_eq_getD_getElem?, Array.getElem?_map, h,
    Option.map_some, Option.getD_some]

/-- The two balances come from the input bank and deserialization of the
VM's output region. The runtime may discard a read-only account on commit. -/
theorem replayed {program ns data W W' t}
    (before : p.OnKeys W ns) (names : p.Names program ns data)
    (fee : p.Preflight t) (trace : p.Replay program ns data W W') :
    p.Ready t ∧ p.Balances W W' ns := by
  obtain ⟨n, v, rp, sr, depth, push, target, old, clean, heap, _, status, zero, one, size,
    metas, outputs, saved, balanced⟩ := trace
  let c := p.course n v rp sr
  have success : c.done.result = .ok () := vm_return old heap status zero saved
  have dispatches : dispatch (executeInstrN n p.env) p.env v p.info p.admission.budget.unitLimit = c.done :=
    dispatch_bpf target _ _
  have pop : c.done.txn.pop = (c.done.txn.pop.1, .ok ()) := Prod.ext rfl balanced
  have frame : p.Ready t := ⟨fee, n, v, c.done, _, depth, push, dispatches, success, pop⟩
  refine ⟨frame, ?_⟩
  have table : p.call.txn.accounts = c.done.txn.accounts := by
    unfold call executeTopLevel executeInstr
    rw [depth, executeInstrN, push]
    dsimp only
    rw [dispatches, pop]
    dsimp only
    rw [success]
    exact TxnCtx.pop_accounts _
  obtain ⟨s, e, runEq, _, _, _, length, reads, _⟩ := written c old clean (o' := c.done) rfl success
  have vm : c.out.vm = s := congrArg (fun x : Svm.Outcome InvokeCtx => x.vm) runEq
  rw [← vm] at reads
  intro k sign write mem
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨i, ix, key, _, wr⟩ := names.account j k sign write at_
  obtain ⟨hi, idx⟩ : j < c.instr.accounts.size ∧ idxOf c.instr j = i := p.account_index ix
  obtain ⟨a, _, ha, _⟩ := account_there clean hi
  have lt : idxOf c.instr j < c.done.txn.accounts.size := by
    rw [length]
    exact (Array.getElem?_eq_some_iff.mp ha).1
  obtain ⟨x, hx⟩ : ∃ x, c.done.txn.accounts[idxOf c.instr j]? = some x :=
    ⟨_, Array.getElem?_eq_getElem lt⟩
  have initial := before _ _ _ mem
  obtain ⟨a₀, read, val⟩ := initial.lamports
  obtain ⟨b₀, new, after⟩ := (reads _ one size metas j x hi hx).lamports
  obtain ⟨header, ro⟩ := outputs j k sign write at_
  have wrote := (header aLamports (by decide) (by decide)).trans new
  refine ⟨i, a₀, b₀, x, key, wr, by rw [table, ← idx]; exact hx, read, wrote, val, after, ?_⟩
  intro h
  rw [ro h, read] at wrote
  rw [Option.some.inj wrote]
  exact after.symm

theorem realize_replay {program ns data W W' t}
    (before : p.OnKeys W ns) (names : p.Names program ns data)
    (fee : p.Preflight t) (trace : p.Replay program ns data W W') :
    ∃ next, p.Committed next W W' ns := by
  obtain ⟨ready, b⟩ := p.replayed before names fee trace
  exact p.realize names ready b

#assert_std_axioms vm_return account_index replayed realize_replay


/-- Build a packet from signed bytes. This computes admission, freshness,
payment, load, rent and available block capacity. It never executes or
commits a transaction. Rent and cost read the single instruction's table
and compute consumption. A VM error is ruled out separately by replay. -/
def prepare (bank : SlotBank) (raw : ByteArray) : Option Packet :=
  match Wire.verify raw with
  | .error _ => none
  | .ok v =>
    match v.txn.instrs[0]?, admitTxn bank.toBank v.txn with
    | some ix, .ok a =>
      if a.nonce.isNone && bank.toBank.alreadyProcessed v.txn then none
      else if v.txn.isWritableInMessage 0 then
        match a.feeBalance bank.toBank v.txn with
        | .error _ => none
        | .ok fee =>
          let p : Packet := ⟨bank, raw, v, a, fee, ix⟩
          match p.load.2, checkAfter bank.toBank a.rent a.keys a.writable
              a.before p.call.txn.accounts fee with
          | .ok (), .ok () =>
            if (bank.cost.tryAdd bank.features bank.slotParams p.charged
                (txnCost bank.features v.txn (.executed p.executed none))).isSome then some p else none
          | _, _ => none
      else none
    | _, _ => none

theorem prepared {bank : SlotBank} {raw : ByteArray} (h : prepare bank raw = some p) :
    p.bank = bank ∧ p.raw = raw ∧ p.Preflight bank.slot := by
  unfold prepare at h
  split at h
  · contradiction
  rename_i v verified
  split at h
  · rename_i ix a first admitted
    split at h
    · contradiction
    rename_i fresh
    split at h
    · rename_i writable
      split at h
      · contradiction
      rename_i fee paid
      dsimp only at h
      split at h
      · rename_i loaded checked
        split at h
        · rename_i capacity
          cases h
          exact ⟨rfl, rfl, rfl, admitted, Bool.eq_false_iff.mpr fresh, writable, paid, loaded, checked, capacity⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- A candidate has to pass the executable packet checks. In particular,
a universal assertion about the replay of rejected bytes cannot qualify. -/
def Available (bank : SlotBank) (raw : ByteArray) (program : Dg) (ns : List Passed)
    (data : List UInt8) (W W' : World) : Prop :=
  (prepare bank raw).isSome = true ∧ ∀ q, prepare bank raw = some q →
    q.Names program ns data ∧ q.Replay program ns data W W'

#tooth tooth_rejected_bytes : ∀ {bank raw program ns data W W'},
    prepare bank raw = none → ¬ Available bank raw program ns data W W' := by
  rintro bank raw program ns data W W' no ⟨some_, _⟩
  rw [no] at some_
  cases some_

theorem available_of_checked {bank raw program ns data W W'}
    (made : prepare bank raw = some p) (names : p.Names program ns data)
    (trace : p.Replay program ns data W W') : Available bank raw program ns data W W' := by
  refine ⟨by rw [made]; rfl, fun q eq => ?_⟩
  cases Option.some.inj (eq.symm.trans made)
  exact ⟨names, trace⟩

theorem submitted {bank raw program ns data W W'}
    (prior : ShowsW W bank.get) (h : Available bank raw program ns data W W') :
    ∃ q next, prepare bank raw = some q ∧ q.bank = bank ∧ q.raw = raw ∧
      q.Names program ns data ∧ q.Committed next W W' ns := by
  obtain ⟨q, eq⟩ := Option.isSome_iff_exists.mp h.1
  obtain ⟨hb, hr, pre⟩ := q.prepared eq
  obtain ⟨names, trace⟩ := h.2 q eq
  obtain ⟨next, done⟩ := q.realize_replay (q.onKeys (hb.symm ▸ prior) ns) names pre trace
  exact ⟨q, next, eq, hb, hr, names, done⟩

#assert_std_axioms names_of_indices replay_after available_of_checked prepared submitted tooth_rejected_bytes

#tooth tooth_no_empty_withdrawal : ∀ {p : Packet} {program ns data},
    p.tx.instrs = #[] → ¬ p.Names program ns data := by
  intro p program ns data empty names
  have h := congrArg Array.size (empty.symm.trans names.single)
  exact Nat.zero_ne_one h

#assert_std_axioms returned run commit realize tooth_no_empty_withdrawal
end Packet
end SolanaLift.SolanaSquared.Whole
