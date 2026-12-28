-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Refine.SystemTransfer
import Svm.Proof.Lib.Instructions
import Dsig.Tactics.StdAxioms

/-! System Assign on a payer's own empty wallet. The target is instruction
data, not an instruction account. The two keys of this legacy transaction
are the payer and System. The runtime derives privileges from that message,
including the reserved-key demotion. Assign is a native instruction and
does not execute the target. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Assign

open Svm SolanaLift.Refine
set_option autoImplicit false

def data (owner : Pubkey) := Bytes.le 4 1 ++ owner.bytes

open Svm.Bincode in
theorem decode (owner : Pubkey) : System.decode (data owner) = some (.assign owner) := by
  have small : (data owner).size ≤ txnMtuV0 := by
    rw [data, ByteArray.size_append, Bytes.le_size, owner.size_eq]; decide
  have short : (data owner).extract 0 txnMtuV0 = data owner := by
    simpa only [Nat.max_eq_left small] using
      (ByteArray.extract_zero_max_size (a := data owner) (i := txnMtuV0))
  have tag : Rd.u32 { b := data owner } = some (1, { b := data owner, pos := 4 }) :=
    Codec.uint_reads (n := 4) (v := 1) (by decide) _ 0 (BytesAt.left _ _)
  have target : Rd.key { b := data owner, pos := 4 } =
      some (owner, { b := data owner, pos := 4 + owner.bytes.size }) :=
    Codec.key_reads owner _ _ (BytesAt.right (Bytes.le 4 1) owner.bytes)
  rw [System.decode_eq, Hand.systemDecode, short]
  simp only [tag, Option.bind_eq_bind, Option.bind_some, target, Option.pure_def]

structure Request where
  payer : Pubkey
  owner : Pubkey
  lifetime : Pubkey
  balance : Nat

def wallet (n : Nat) : Account := ⟨n, .empty, Pubkey.systemProgram, false⟩

namespace Request

variable (r : Request)

def ix : CompiledInstr := ⟨1, #[0], data r.owner⟩

def message : Txn where
  numSignatures := 1
  numReadonlySigned := 0
  numReadonlyUnsigned := 1
  staticKeys := #[r.payer, Pubkey.systemProgram]
  recentBlockhash := r.lifetime.bytes
  instrs := #[r.ix]
  format := .legacy

def locks := (Array.range r.message.staticKeys.size).map (r.message.isWritable r.message.staticKeys)
def instr := r.message.instrInfo r.locks r.ix

def table (sys : Account) (n : Nat) : TxnCtx where
  keys := r.message.staticKeys
  accounts := #[wallet n, sys]
  txnInstrData := #[data r.owner]

def charged (sys : Account) := r.table sys r.balance
def changed : Account := { wallet r.balance with owner := r.owner }

def finished (sys : Account) : TxnCtx :=
  { r.charged sys with accounts := #[r.changed, sys], trace := #[⟨r.instr, 1⟩] }

theorem fee : r.message.signatureFee = 5000 := rfl

theorem privileges (free : r.payer ∉ reservedKeys) :
    r.locks = #[true, false] ∧ r.instr = ⟨1, #[⟨0,0,true,true⟩], data r.owner⟩ ∧
    r.message.isSigner 0 = true ∧ r.message.isSigner 1 = false := by
  have wr : r.message.isWritable r.message.staticKeys 0 = true := by
    simp [Txn.isWritable, message, ix, free, Txn.isWritableInMessage, MessageFormat.isV0]
  have ro : r.message.isWritable r.message.staticKeys 1 = false := rfl
  have flags : r.locks = #[true, false] := by
    rw [locks, show Array.range r.message.staticKeys.size = #[0,1] from rfl]
    simp only [List.map_toArray, List.map_cons, List.map_nil, wr, ro]
  refine ⟨flags, ?_, rfl, rfl⟩
  rw [instr, flags]
  simp [Txn.instrInfo, ix, Txn.isSigner, message, Array.getD_eq_getD_getElem?]

theorem noSysvar (free : r.payer ∉ reservedKeys) :
    r.message.staticKeys.findIdx? (· = Pubkey.sysvarInstructions) = none := by
  have ne : r.payer ≠ Pubkey.sysvarInstructions := fun e => free (e ▸ by decide)
  have sys : Pubkey.systemProgram ≠ Pubkey.sysvarInstructions := by decide
  rw [Array.findIdx?_eq_none_iff]
  simp [message, ne, sys]

/-- The native operation, including the check on the signing authority
and the borrow rule for changing the owner of writable, zeroed data. -/
theorem execute (env : System.Env) (t : TxnCtx) (keys : t.keys = r.message.staticKeys)
    (payer : t.accounts[0]? = some (wallet r.balance))
    (free : r.payer ∉ reservedKeys) (fresh : r.owner ≠ Pubkey.systemProgram) :
    (System.execute env r.instr.data).run.run (t, r.instr) =
      (.ok (), (t.setAccount 0 r.changed, r.instr)) := by
  rw [(r.privileges free).2.1]
  let i : InstrInfo := ⟨1, #[⟨0,0,true,true⟩], data r.owner⟩
  have arg : t.instrAcct? i 0 = some (0, wallet r.balance) :=
    instrAcct_of (ia := ⟨0,0,true,true⟩) rfl payer
  have key : (System.keyAt 0).run.run (t, i) = (.ok r.payer, (t, i)) := by
    unfold System.keyAt
    rw [SysM.bind_ok _ _ (SysM.instr_run t i)]
    simp only [show i.accounts[0]? = some ⟨0,0,true,true⟩ from rfl]
    rw [SysM.bind_ok _ _ (SysM.txn_run t i), keys]
    rfl
  have signed : (System.anySigned r.payer).run.run (t, i) = (.ok true, (t, i)) := by
    unfold System.anySigned
    rw [SysM.bind_ok _ _ (SysM.txn_run t i), SysM.bind_ok _ _ (SysM.instr_run t i)]
    have yes : i.accounts.any (fun ia => ia.isSigner && t.keys[ia.indexInTxn]? == some r.payer) = true := by
      rw [Array.any_eq_true']
      exact ⟨⟨0,0,true,true⟩, by simp [i], by simp [keys, message]⟩
    rw [yes]
    rfl
  have owner : t.isOwnedByCurrentProgram i 0 = true := by
    rw [TxnCtx.isOwnedByCurrentProgram, arg,
      show t.programKey? i = some Pubkey.systemProgram by rw [TxnCtx.programKey?, keys]; rfl]
    simp [wallet]
  have ne : (wallet r.balance).owner ≠ r.owner := Ne.symm fresh
  have write : t.setOwner i 0 r.owner = .ok (t.setAccount 0 r.changed) := by
    have zero : (wallet r.balance).data.data.any (· ≠ 0) = false := by
      rw [Array.any_eq_false']
      rw [show (wallet r.balance).data.data = #[] from rfl]
      simp
    simp only [TxnCtx.setOwner, arg, owner, show TxnCtx.isWritableIdx i 0 = true from rfl,
      zero, ne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    <;> rfl
  have assign : (System.assign 0 r.owner r.payer).run.run (t, i) =
      (.ok (), (t.setAccount 0 r.changed, i)) := by
    unfold System.assign
    rw [SysM.bind_ok _ _ (SysM.acctAt_run _ _ _ _ _ arg)]
    simp only [ne, ↓reduceIte]
    rw [SysM.bind_ok _ _ signed]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold System.lift
    rw [SysM.bind_ok _ _ (SysM.txn_run t i), SysM.bind_ok _ _ (SysM.instr_run t i)]
    simp only [write]
    <;> rfl
  change (System.execute env (data r.owner)).run.run (t, i) = _
  unfold System.execute
  simp only [decode]
  rw [SysM.bind_ok _ _ (SysM.requireAccts_run 1 t i (by exact Nat.le_refl 1)),
      SysM.bind_ok _ _ (SysM.acctAt_run _ _ _ _ _ arg), SysM.bind_ok _ _ key]
  exact assign

/-- Dispatch, metering, balanced lamports and the popped stack. The
System account is read-only. No property of the target ELF is used. -/
theorem top (env : ExecEnv) (sys : Account) (native : sys.owner = Pubkey.nativeLoader)
    (free : r.payer ∉ reservedKeys) (fresh : r.owner ≠ Pubkey.systemProgram)
    (cu : Nat) (enough : System.computeUnits ≤ cu) :
    executeTopLevel env (r.charged sys) r.instr cu 0 =
      ⟨r.finished sys, cu - System.computeUnits, .ok ()⟩ := by
  let t := r.charged sys
  let u := cleared t r.instr 0
  have run := r.execute (sysEnv env) u rfl rfl free fresh
  have hd : dispatch (executeInstrN 4 env) env (pushed t r.instr 0) r.instr cu =
      ⟨u.setAccount 0 r.changed, cu - System.computeUnits, .ok ()⟩ := by
    have prog : (pushed t r.instr 0).programKey? r.instr = some Pubkey.systemProgram := rfl
    have acc : (pushed t r.instr 0).accounts[r.instr.programIdx]? = some sys := rfl
    simp [dispatch, prog, acc, system_not_precompile, native, system_not_loader,
      system_ne_computeBudget, consumeCu, Nat.not_lt.mpr enough]
    erw [run]
    rfl
  have lam : (u.setAccount 0 r.changed).instrLamports r.instr = t.instrLamports r.instr := by
    apply instrLamports_congr
    intro j
    rw [setAccount_get _ (show u.accounts[0]? = some (wallet r.balance) from rfl)]
    split
    · subst j; rfl
    · rfl
  rw [executeTopLevel_of_dispatch env t r.instr cu 0 rfl rfl (show 0 < maxInstructionTraceLength by decide)
    (r.noSysvar free) hd rfl lam]
  rfl

end Request

#assert_std_axioms decode Request.fee Request.privileges Request.noSysvar Request.execute Request.top

end SolanaLift.SolanaSquared.SbpfGeneral.Assign
