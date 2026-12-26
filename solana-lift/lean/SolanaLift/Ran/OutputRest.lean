-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.OutputFar

/-!
# Every program of Solana leaves an account that its instruction does not name

The System program, the vote program, the loader, the proof program and what a program on the machine leaves in its input. With `OutputFar`, `executeInstrN_spares`: an instruction, with all that it invokes, leaves the account in a
place that it does not name as it was.
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Refine

set_option autoImplicit false

section
variable {K : Array Pubkey} {I k : Nat} {v : Option Account}

/-! ## What is read back -/

namespace Reads_
open Svm.Deserialize

theorem upd_still {f : TxnCtx → Except InstrError TxnCtx} (h : ∀ t t', Still K I k v t → f t = .ok t' → Still K I k v t') : Inv (Still K I k v) (upd f) := by
  unfold upd
  apply Inv.bind_get
  intro s hs
  split
  · rename_i t ht; exact Inv.set (h s t hs ht)
  · exact Inv.throw _

@[inv] theorem lamports_still (i : InstrInfo) (f : Far k i) (j n : Nat) : Inv (Still K I k v) (upd (·.setLamports i j n)) := upd_still fun _ _ h e => h.setLamports f e
@[inv] theorem slice_still (i : InstrInfo) (f : Far k i) (j : Nat) (d : ByteArray) : Inv (Still K I k v) (upd (·.setDataFromSlice i j d)) := upd_still fun _ _ h e => h.setDataFromSlice f e
@[inv] theorem length_still (i : InstrInfo) (f : Far k i) (j n : Nat) : Inv (Still K I k v) (upd (·.setDataLength i j n)) := upd_still fun _ _ h e => h.setDataLength f e
@[inv] theorem owner_still (i : InstrInfo) (f : Far k i) (j : Nat) (o : Pubkey) : Inv (Still K I k v) (upd (·.setOwner i j o)) := upd_still fun _ _ h e => h.setOwner f e

@[inv] theorem acctOf_still : still_stmt% (Still K I k v) (Far k) (Spares K I k v) acctOf := by intros; unfold acctOf; inv_auto
theorem abiV1_still : still_stmt% (Still K I k v) (Far k) (Spares K I k v) abiV1 := by intros; unfold abiV1; inv_auto
theorem abiV0_still : still_stmt% (Still K I k v) (Far k) (Spares K I k v) abiV0 := by intros; unfold abiV0; inv_auto
end Reads_

theorem deserialize_still {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} (f : Far k instr) (old : Bool) (pre : Array Nat) (buf : ByteArray) (h : Still K I k v t) : Still K I k v (deserializeParameters cfg t instr old pre buf).2 := by
  unfold deserializeParameters
  split
  · exact (Reads_.abiV0_still cfg instr pre buf f).keep t h
  · exact (Reads_.abiV1_still cfg instr pre buf f).keep t h

/-! ## The System program -/

namespace System_
open Svm.System

/-- While it runs the instruction `i0`. -/
def On (K : Array Pubkey) (I k : Nat) (v : Option Account) (i₀ : InstrInfo) (s : TxnCtx × InstrInfo) : Prop := Still K I k v s.1 ∧ s.2 = i₀

variable {i0 : InstrInfo}

theorem lift_on {f : TxnCtx → InstrInfo → Except InstrError TxnCtx} (h : ∀ t t', Still K I k v t → f t i0 = .ok t' → Still K I k v t') : Inv (On K I k v i0) (lift f) := by
  constructor
  intro ⟨t, i⟩ ⟨hs, hi⟩
  cases hi
  show On K I k v i ((match f t i with | .ok t => setTxn t | .error e => throw e : M Unit).run.run (t, i)).2
  cases e : f t i with
  | ok t' => exact ⟨h t t' hs e, rfl⟩
  | error x => exact ⟨hs, rfl⟩

variable (far : Far k i0)
include far

@[inv] theorem lamports_on (i l : Nat) : Inv (On K I k v i0) (lift fun t ins => t.setLamports ins i l) := lift_on fun _ _ h e => h.setLamports far e
@[inv] theorem owner_on (i : Nat) (o : Pubkey) : Inv (On K I k v i0) (lift fun t ins => t.setOwner ins i o) := lift_on fun _ _ h e => h.setOwner far e
@[inv] theorem length_on (i n : Nat) : Inv (On K I k v i0) (lift fun t ins => t.setDataLength ins i n) := lift_on fun _ _ h e => h.setDataLength far e
@[inv] theorem write_on (i o : Nat) (d : ByteArray) : Inv (On K I k v i0) (lift fun t ins => t.writeDataAt ins i o d) := lift_on fun _ _ h e => h.writeDataAt far e
omit far in
@[inv] theorem same_on (i : Nat) : Inv (On K I k v i0) (lift fun t ins => (t.canDataBeChanged ins i).map fun _ => t) := lift_on fun t t' h e => by
  cases c : t.canDataBeChanged i0 i with
  | error x => simp [c, Except.map] at e
  | ok u => simp only [c, Except.map, Except.ok.injEq] at e; subst e; exact h

local macro "still " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => `(derive_inv_for (On K I k v i0) on $f)
  return ⟨Lean.mkNullNode cmds⟩

omit far in
still txn, instr, custom, createWithSeed
set_option linter.unusedSectionVars false in
still keyAt, acctAt, requireAccts, isSigner, anySigned, setLamports, checkedAdd, checkedSub, verifySeedAddress, transferVerified, transfer, allocate, assign, allocateAndAssign, createAccount
set_option linter.unusedSectionVars false in
still requireKey, requireRecentBlockhashes, requireRent, setNonceState, decodeNonce, advanceNonce, withdrawNonce, initializeNonce, authorizeNonce, upgradeNonce
set_option linter.unusedSectionVars false in
derive_inv_for (On K I k v i0) on execute
end System_

/-! ## The vote program and the loader -/

namespace Native_
open Svm.Native

/-- While one of them runs. -/
def On (K : Array Pubkey) (I k : Nat) (v : Option Account) (s : St) : Prop := Still K I k v s.txn

theorem upd_on {f : TxnCtx → Except InstrError TxnCtx} (h : ∀ t t', Still K I k v t → f t = .ok t' → Still K I k v t') : Inv (On K I k v) (upd f) := by
  unfold upd
  apply Inv.bind_get
  intro s hs
  split
  · rename_i t e
    apply Inv.modify
    exact fun _ _ => h s.txn t hs e
  · exact Inv.throw _

@[inv] theorem lamports_on (i : InstrInfo) (f : Far k i) (j n : Nat) : Inv (On K I k v) (upd (·.setLamports i j n)) := upd_on fun _ _ h e => h.setLamports f e
@[inv] theorem slice_on (i : InstrInfo) (f : Far k i) (j : Nat) (d : ByteArray) : Inv (On K I k v) (upd (·.setDataFromSlice i j d)) := upd_on fun _ _ h e => h.setDataFromSlice f e
@[inv] theorem length_on (i : InstrInfo) (f : Far k i) (j n : Nat) : Inv (On K I k v) (upd (·.setDataLength i j n)) := upd_on fun _ _ h e => h.setDataLength f e
@[inv] theorem owner_on (i : InstrInfo) (f : Far k i) (j : Nat) (o : Pubkey) : Inv (On K I k v) (upd (·.setOwner i j o)) := upd_on fun _ _ h e => h.setOwner f e
@[inv] theorem write_on (i : InstrInfo) (f : Far k i) (j o : Nat) (d : ByteArray) : Inv (On K I k v) (upd (·.writeDataAt i j o d)) := upd_on fun _ _ h e => h.writeDataAt f e
@[inv] theorem flag_on (i : InstrInfo) (f : Far k i) (j : Nat) (m : Nat → Nat) (b : Bool) : Inv (On K I k v) (upd (·.setExecutable i j m b)) := upd_on fun _ _ h e => h.setExecutable f e
@[inv] theorem resized_on {s : St} {i : InstrInfo} (f : Far k i) {j n : Nat} {t : TxnCtx} (e : s.txn.setDataLength i j n = .ok t) (h : On K I k v s) : Inv (On K I k v) (modify fun st : St => { st with txn := t } : M PUnit) := by
  apply Inv.modify
  exact fun _ _ => Still.setDataLength f h e

local macro "still " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => `(@[inv] theorem $(derivedName f "on") : still_stmt% (On K I k v) (Far k) (Spares K I k v) $f := by intros; unfold $f; inv_auto)
  return ⟨Lean.mkNullNode cmds⟩

still Native.gap, Native.liftE, Native.charge, Native.keyAt, Native.acctAt, Native.requireAccts
still Vote.requireSysvarAcct, Vote.sysvar, Vote.signers, Vote.requireSigned, Vote.loadState, Vote.storeState, Vote.authorize, Vote.authorizeWithSeed, Vote.requireSignerAcct, Vote.beginVote, Vote.updateTower, Vote.withdraw, Vote.process
still LoaderV3.requireSigner, LoaderV3.requireDistinct, LoaderV3.writeData, LoaderV3.stateOf, LoaderV3.requireDataMut, LoaderV3.setState, LoaderV3.setLamports, LoaderV3.checkedAddLamports, LoaderV3.setDataLength
still LoaderV3.requireSysvarAccount, LoaderV3.rentOf, LoaderV3.clockSlot, LoaderV3.setExecutable

@[inv] theorem invokes_on : still_stmt% (On K I k v) (Far k) (Spares K I k v) LoaderV3.invokeSystem := by
  intro instr env data metas signers far sp
  unfold LoaderV3.invokeSystem
  inv_auto
  rename_i s h _ _ p
  exact sp _ _ _ (far_callee far p) (h.frame rfl rfl rfl)

still LoaderV3.deployProgram, LoaderV3.checkBuffer, LoaderV3.initializeBuffer, LoaderV3.write, LoaderV3.deployWithMaxDataLen, LoaderV3.upgrade, LoaderV3.setAuthority, LoaderV3.setAuthorityChecked, LoaderV3.closeAccount, LoaderV3.close
still LoaderV3.extendProgram, LoaderV3.process
end Native_

theorem proofs_still {ix : InstrInfo} (far : Far k ix) (cu : Nat) : ∀ (ws : List ZkElGamal.Write) (t : TxnCtx), Still K I k v t → Still K I k v (ZkElGamal.writeAll ix cu t ws).txn
  | [], _, h => h
  | w :: ws, t, h => by
    unfold ZkElGamal.writeAll
    split
    · exact h
    · rename_i t' e
      refine proofs_still far cu ws t' ?_
      cases w with
      | lamports => exact h.setLamports far e
      | data => exact h.setDataFromSlice far e
      | truncate => exact h.setDataLength far e
      | owner => exact h.setOwner far e

theorem proof_still {ix : InstrInfo} (far : Far k ix) (f : FeatureSet) (t : TxnCtx) (cu : Nat) (h : Still K I k v t) : Still K I k v (ZkElGamal.execute f t ix cu).txn := by
  unfold ZkElGamal.execute
  simp only [Id.run, pure]
  repeat' split
  all_goals first | exact h | exact proofs_still far _ _ t h

/-! ## Any instruction -/

variable {invoke : Invoker} {instr : InstrInfo}

theorem bpf_still (sp : Spares K I k v invoke) (far : Far k instr) (env : ExecEnv) (t : TxnCtx) (cu : Nat) (rp : ReadyProgram) (old : Bool) (h : Still K I k v t) : Still K I k v (bpfExecute invoke env t instr cu rp old).txn := by
  unfold bpfExecute
  simp only [bpfReturn, Id.run, bind, pure]
  split
  · rename_i sr _
    have hk : ∀ (s : VmState) (e : InvokeCtx), e.txn = t → e.instr = instr → Still K I k v (run rp.program (syscallHandler env.features rp.program.memCfg invoke) s e).env.txn := fun s e a b =>
      (Calls.run_on far sp rp.program env.features rp.program.memCfg s e ⟨a ▸ h, b⟩).1
    repeat' split
    all_goals first
      | exact h
      | exact (hk _ _ rfl rfl).pull far _ _
      | exact deserialize_still far _ _ _ ((hk _ _ rfl rfl).pull far _ _)
  · exact h

theorem loader_still (sp : Spares K I k v invoke) (far : Far k instr) (env : ExecEnv) (t : TxnCtx) (cu : Nat) (h : Still K I k v t) : Still K I k v (bpfLoaderExecute invoke env t instr cu).txn := by
  unfold bpfLoaderExecute
  simp only [Id.run, pure, executeImage]
  repeat' split
  all_goals first
    | exact h
    | exact bpf_still sp far _ _ _ _ _ h
    | exact (Native_.LoaderV3_process_on instr { features := env.features, slot := env.slot, sysvars := env.sysvars, invoke } far sp).keep_of_eq (s := ⟨t, _⟩) (by assumption) h

theorem dispatch_still (sp : Spares K I k v invoke) (far : Far k instr) (env : ExecEnv) (t : TxnCtx) (cu : Nat) (h : Still K I k v t) : Still K I k v (dispatch invoke env t instr cu).txn := by
  have h' : Still K I k v { t with returnData := {} } := h.frame rfl rfl rfl
  have sys : ∀ (e : System.Env) (r : Except InstrError Unit) (t' : TxnCtx) (i : InstrInfo), (System.execute e instr.data).run.run ({ t with returnData := {} }, instr) = (r, (t', i)) → Still K I k v t' := fun e r t' i q =>
    ((System_.execute_on (K := K) (I := I) (v := v) far e instr.data).keep_of_eq q ⟨h', rfl⟩).1
  have vote : ∀ (e : Vote.Env) (n : Nat) (p : Except (Halt InstrError) Unit × Native.St), (Vote.process instr e).run.run ⟨{ t with returnData := {} }, n⟩ = p → Still K I k v p.2.txn := fun e n p q =>
    (Native_.Vote_process_on (K := K) (I := I) (v := v) instr e far).keep_of_eq (r := p.1) (s' := p.2) q h'
  unfold dispatch
  simp only []
  repeat' split
  all_goals first
    | exact h
    | exact h'
    | exact loader_still sp far _ _ _ h'
    | exact proof_still far _ _ _ h'
    | exact sys _ _ _ _ (by assumption)
    | exact vote _ _ _ (by assumption)

/-- **An instruction, with all that it invokes, leaves the account in a place that it does not name.** -/
theorem executeInstrN_spares (m : Marked K I k v) (env : ExecEnv) : ∀ n, Spares K I k v (executeInstrN n env)
  | 0, t, i, cu, _, h => by unfold executeInstrN; split <;> exact h
  | n + 1, t, i, cu, far, h => by
    unfold executeInstrN
    split
    · exact h
    · rename_i t₁ p
      have h₁ : Still K I k v t₁ := by
        rw [TxnCtx.push_ok p]
        exact Still.mark m (t := { t with stack := _ }) (h.frame rfl rfl rfl)
      have h₂ := (dispatch_still (executeInstrN_spares m env n) far env t₁ cu h₁).pop
      simp only []
      split <;> exact h₂
end

#assert_std_axioms executeInstrN_spares
end SolanaLift.Ran
