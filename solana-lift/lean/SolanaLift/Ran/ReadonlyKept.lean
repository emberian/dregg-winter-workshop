-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeLooks
import SolanaLift.Ran.OutputFar
import SolanaLift.Ran.Told
import SolanaLift.Layout.Cut
import Svm.Proof.TxnExecution
import Dsig.Tooth

/-!
# What an instruction keeps of an account that it may not write

An instruction, with everything that it invokes, leaves the owner, the length and the data of an account that it has no right to write (`KeptAt`, `ReadonlyG`), and the transaction's keys and instruction data. Of the account of
the instructions, whose last two bytes the runtime writes itself, it leaves all bytes before those. `executeTopLevel_spares` is this for whatever program the instruction runs: the System program, the loaders, the vote program,
the proof program, the precompiles, or a program in sBPF with its syscalls.
-/

namespace SolanaLift.Ran
open SolanaLift.Layout

set_option autoImplicit false

/-! ## What read-only instructions keep of the instructions sysvar and `txnInstrData` -/

/-- The table has keys `K`, top-level instruction payloads `D`, and at every guarded instructions-sysvar slot `i` (`G i`)
an account with the same owner, length, and prefix (before the trailing two-byte `currentIdx`) as `sys`. -/
structure KeptAt (K : Array Svm.Pubkey) (D : Array ByteArray) (G : Nat → Prop) (sys : Svm.Account) (t : Svm.TxnCtx) : Prop where
  keys : t.keys = K
  datas : t.txnInstrData = D
  sysvar : ∀ i, G i → K[i]? = some Svm.Pubkey.sysvarInstructions →
    ∃ a, t.accounts[i]? = some a ∧ a.owner = sys.owner ∧ a.data.size = sys.data.size ∧
      ∀ o, o + 2 < sys.data.size → a.data.get! o = sys.data.get! o

/-- The instruction marks no guarded slot writable. -/
structure ReadonlyG (G : Nat → Prop) (instr : Svm.InstrInfo) : Prop where
  ro : ∀ a ∈ instr.accounts, G a.indexInTxn → a.isWritable = false

/-- An invoker that preserves `KeptAt` under `ReadonlyG`. -/
def SparesAt (K : Array Svm.Pubkey) (D : Array ByteArray) (G : Nat → Prop) (sys : Svm.Account) (invoke : Svm.Invoker) : Prop :=
  ∀ t i cu, ReadonlyG G i → KeptAt K D G sys t → KeptAt K D G sys (invoke t i cu).txn

namespace KeptAt
open Svm

section
variable {K : Array Pubkey} {D : Array ByteArray} {G : Nat → Prop} {sys : Account}
variable {t t' : TxnCtx} {instr : InstrInfo}

theorem frame (h : KeptAt K D G sys t) (a : t'.accounts = t.accounts) (b : t'.keys = t.keys) (d : t'.txnInstrData = t.txnInstrData) :
    KeptAt K D G sys t' :=
  ⟨b.trans h.keys, d.trans h.datas, by rw [a]; exact h.sysvar⟩

theorem set (h : KeptAt K D G sys t) {idx : Nat} (ng : ¬ G idx) (a : Account) :
    KeptAt K D G sys (t.setAccount idx a) :=
  ⟨h.keys, h.datas, fun i hg hk => by
    have ne : i ≠ idx := fun e => ng (e ▸ hg)
    rw [TxnCtx.setAccount_get_ne t a ne]
    exact h.sysvar i hg hk⟩

theorem not_guarded {pos idx : Nat} {a : Account} (ro : ReadonlyG G instr)
    (ha : t.instrAcct? instr pos = some (idx, a)) (hw : TxnCtx.isWritableIdx instr pos = true) : ¬ G idx := by
  unfold TxnCtx.instrAcct? at ha
  unfold TxnCtx.isWritableIdx at hw
  cases ia : instr.accounts[pos]? with
  | none => simp [ia] at ha
  | some x =>
    simp only [ia, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at ha
    simp only [ia, Option.map_some, Option.getD_some] at hw
    obtain ⟨_, _, rfl, _⟩ := ha
    exact fun hg => Bool.false_ne_true ((ro.ro x (Array.mem_of_getElem? ia) hg).symm.trans hw)

theorem writable_of_canChange {pos : Nat} (hc : t.canDataBeChanged instr pos = .ok ()) :
    TxnCtx.isWritableIdx instr pos = true := by
  unfold TxnCtx.canDataBeChanged at hc
  unfold TxnCtx.isWritableIdx
  cases ia : instr.accounts[pos]? with
  | none => simp [ia] at hc
  | some x =>
    cases hw : x.isWritable
    · rw [ia] at hc
      revert hc
      cases t.instrAccount? instr pos <;> cases t.programKey? instr <;> simp [hw]
    · simp [hw]

theorem writable_of_canResize {pos n : Nat} (hr : t.canDataBeResized instr pos n = .ok ()) :
    TxnCtx.isWritableIdx instr pos = true := by
  unfold TxnCtx.canDataBeResized at hr
  cases ha : t.instrAcct? instr pos with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at hr
  | some p =>
    simp only [ha, bind, Except.bind] at hr
    repeat' split at hr
    all_goals first
      | (cases hr; done)
      | exact writable_of_canChange hr

theorem setLamports (ro : ReadonlyG G instr) {pos n : Nat} (h : KeptAt K D G sys t)
    (e : t.setLamports instr pos n = .ok t') : KeptAt K D G sys t' := by
  unfold TxnCtx.setLamports at e
  cases ha : t.instrAcct? instr pos with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    simp only [ha] at e
    split at e
    · cases e
    · split at e
      · cases e
      · rename_i hnw
        have hw : TxnCtx.isWritableIdx instr pos = true := by simpa using hnw
        split at e
        · cases e; exact h
        · cases e; exact h.set (not_guarded ro ha hw) _

theorem setOwner (ro : ReadonlyG G instr) {pos : Nat} {o : Pubkey} (h : KeptAt K D G sys t)
    (e : t.setOwner instr pos o = .ok t') : KeptAt K D G sys t' := by
  unfold TxnCtx.setOwner at e
  cases ha : t.instrAcct? instr pos with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    simp only [ha] at e
    split at e
    · cases e
    · split at e
      · cases e
      · rename_i hnw
        have hw : TxnCtx.isWritableIdx instr pos = true := by simpa using hnw
        repeat' split at e
        all_goals first
          | (cases e; done)
          | (cases e; exact h)
          | (cases e; exact h.set (not_guarded ro ha hw) _)

theorem setExecutable (ro : ReadonlyG G instr) {pos : Nat} {m : Nat → Nat} {b : Bool} (h : KeptAt K D G sys t)
    (e : t.setExecutable instr pos m b = .ok t') : KeptAt K D G sys t' := by
  unfold TxnCtx.setExecutable at e
  cases ha : t.instrAcct? instr pos with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    simp only [ha] at e
    split at e
    · cases e
    · split at e
      · cases e
      · rename_i hperm
        have hw : TxnCtx.isWritableIdx instr pos = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hperm
          exact hperm.2
        split at e
        · cases e; exact h
        · cases e; exact h.set (not_guarded ro ha hw) _

theorem setDataFromSlice (ro : ReadonlyG G instr) {pos : Nat} {d : ByteArray} (h : KeptAt K D G sys t)
    (e : t.setDataFromSlice instr pos d = .ok t') : KeptAt K D G sys t' := by
  unfold TxnCtx.setDataFromSlice at e
  cases hr : t.canDataBeResized instr pos d.size with
  | error x => simp [hr, bind, Except.bind] at e
  | ok u =>
    cases ha : t.instrAcct? instr pos with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
    | some p =>
      simp only [hr, ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
      subst e
      refine KeptAt.set ?_ (not_guarded ro ha (writable_of_canResize hr)) _
      exact h.frame rfl rfl rfl

theorem setDataLength (ro : ReadonlyG G instr) {pos n : Nat} (h : KeptAt K D G sys t)
    (e : t.setDataLength instr pos n = .ok t') : KeptAt K D G sys t' := by
  unfold TxnCtx.setDataLength at e
  cases hr : t.canDataBeResized instr pos n with
  | error x => simp [hr, bind, Except.bind] at e
  | ok u =>
    cases ha : t.instrAcct? instr pos with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
    | some p =>
      simp only [hr, ha, bind, Except.bind, pure, Except.pure] at e
      split at e
      · cases e; exact h
      · cases e
        refine KeptAt.set ?_ (not_guarded ro ha (writable_of_canResize hr)) _
        exact h.frame rfl rfl rfl

theorem writeDataAt (ro : ReadonlyG G instr) {pos o : Nat} {d : ByteArray} (h : KeptAt K D G sys t)
    (e : t.writeDataAt instr pos o d = .ok t') : KeptAt K D G sys t' := by
  obtain ⟨_, _, ha, hc, -, rfl⟩ := TxnCtx.writeDataAt_ok e
  exact h.set (not_guarded ro ha (writable_of_canChange hc)) _

theorem mark (h : KeptAt K D G sys t) (idx : Nat) : KeptAt K D G sys (t.markCurrentInstr idx) := by
  unfold TxnCtx.markCurrentInstr
  split
  · exact h
  · rename_i j hj
    split
    · exact h
    · rename_i a ha
      split
      · exact h
      · rename_i long
        refine ⟨h.keys, h.datas, fun i hg hk => ?_⟩
        by_cases e : i = j
        · subst e
          obtain ⟨a', ha', ho, hsz, hpre⟩ := h.sysvar i hg hk
          rw [ha] at ha'; cases ha'
          have lt := (Array.getElem?_eq_some_iff.1 ha).1
          have w := wrote_store a.data (a.data.size - 2) 2 (idx % 65536) (by omega)
          refine ⟨{ a with data := storeLE a.data (a.data.size - 2) (idx % 65536) 2 }, ?_, ho, w.size.trans hsz, fun o ho' => ?_⟩
          · show (t.accounts.set! i _)[i]? = _
            rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt lt]
          · rw [w.get o (by omega), ite_eq_right (by omega)]
            exact hpre o ho'
        · rw [TxnCtx.setAccount_get_ne t _ e]
          exact h.sysvar i hg hk

theorem pull (ro : ReadonlyG G instr) (regions : Array RegionDesc) (mem : Memory) (h : KeptAt K D G sys t) :
    KeptAt K D G sys (pullAccounts regions instr t mem) := by
  unfold pullAccounts
  apply Array.foldl_induction (motive := fun _ t => KeptAt K D G sys t)
  · exact h.frame rfl rfl rfl
  · intro i t ht
    obtain ⟨d, r⟩ := (regions.zip mem.input)[i]
    dsimp only
    cases d.account with
    | none => exact ht
    | some pos =>
      dsimp only
      unfold TxnCtx.syncMappedData
      by_cases perm : r.writable && (t.canDataBeChanged instr pos).isOk
      · simp only [perm, ite_true]
        have hc : t.canDataBeChanged instr pos = .ok () := by
          cases eq : t.canDataBeChanged instr pos <;> simp_all [Except.isOk, Except.toBool]
        split
        · rename_i idx a ha
          have ng := not_guarded ro ha (writable_of_canChange hc)
          repeat' split
          all_goals first
            | exact ht
            | exact ht.set ng _
        · exact ht
      · simp [perm, ht]

theorem pop (h : KeptAt K D G sys t) : KeptAt K D G sys t.pop.1 := by
  unfold TxnCtx.pop
  split
  · exact h
  · exact h.frame rfl rfl rfl

end
end KeptAt

namespace PrecompileKeep
open Svm

section
variable {G : Nat → Prop}

theorem readonly_callee {t : TxnCtx} {caller callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray}
    (ro : ReadonlyG G caller) (h : prepareInstruction t caller ci signers = .ok callee) : ReadonlyG G callee :=
  ⟨fun a ha hg => by
    cases hw : a.isWritable with
    | false => rfl
    | true =>
      obtain ⟨g1, g2, -⟩ := prepareInstruction_no_escalation h a (Array.mem_toList_iff.2 ha)
      obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 g1
      simp only [beq_iff_eq] at hp
      have hw' := g2 hw
      unfold TxnCtx.isWritableIdx at hw'
      rw [Array.getElem?_eq_getElem hlt] at hw'
      simp only [Option.map_some, Option.getD_some] at hw'
      exact absurd (hw'.symm.trans (ro.ro caller.accounts[a.indexInCaller] (Array.getElem_mem hlt) (hp ▸ hg))) (by decide)⟩

end

namespace Calls
open Svm.Sys

def On (K : Array Pubkey) (D : Array ByteArray) (G : Nat → Prop) (sys : Account) (i0 : InstrInfo) (s : SysState) : Prop :=
  KeptAt K D G sys s.ctx.txn ∧ s.ctx.instr = i0

section
variable {K : Array Pubkey} {D : Array ByteArray} {G : Nat → Prop} {sys : Account} {i0 : InstrInfo}

@[inv] theorem modifyCtx_on (f : InvokeCtx → InvokeCtx)
    (a : ∀ c, (f c).txn.accounts = c.txn.accounts)
    (b : ∀ c, (f c).txn.keys = c.txn.keys)
    (d : ∀ c, (f c).txn.txnInstrData = c.txn.txnInstrData)
    (e : ∀ c, (f c).instr = c.instr) :
    Inv (On K D G sys i0) (modifyCtx f) := by
  unfold modifyCtx
  apply Inv.modify
  exact fun s h => ⟨h.1.frame (a _) (b _) (d _), (e _).trans h.2⟩

@[inv] theorem getCtx_on {β : Type} {f : InvokeCtx → SysM β}
    (h : ∀ c, KeptAt K D G sys c.txn → c.instr = i0 → Inv (On K D G sys i0) (f c)) :
    Inv (On K D G sys i0) (getCtx >>= f) := by
  unfold getCtx
  simp only [bind_assoc, pure_bind]
  exact Inv.bind_get fun s hs => h s.ctx hs.1 hs.2

local macro "still " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => `(derive_inv_for (On K D G sys i0) on $f)
  return ⟨Lean.mkNullNode cmds⟩

still charge, chargeMemOp, setR0, getMem, setMem, checkAlign, finishTranslate, ld, touchSt, st, sliceLd, sliceSt, translateMut, readBytes, readSlice, writeBytes, writeSlice, readSliceDescs, readDescBytes
still abort, translateString, Sys.panic, log, log64, logComputeUnits, logPubkey, logData, allocFree, memmoveCore, memmove, memcpy, memcmp, memset, hashSyscall, sha256, keccak256, sha512, secp256k1Recover
still curveGroup, writeCurveResult, readCurveBytes, curveValidatePoint, curveGroupOp, curveMultiscalarMul, curveDecompress, curvePairingMap, bnSyscall, altBn128GroupOp, altBn128Compression, poseidon, bigModExp
still sysvarOut, getClock, getEpochSchedule, getRent, getLastRestartSlot, getEpochRewards, getEpochStake, getSysvar, getStackHeight, getProcessedSiblingInstruction, getReturnData, setReturnData
still translatePdaInputs, createProgramAddress, tryFindProgramAddress, pubkeyOf, readPubkey, loadU64, storeU64, translateInstruction, translateSigners, readSerialized, writeSerialized, zeroSerialized
set_option maxHeartbeats 1000000 in
still translateCallerAccount
still translateAccounts, updateCallerAccount, updateCallerRegion

theorem liftTxn_on {f : TxnCtx → Except InstrError TxnCtx}
    (h : ∀ t t', KeptAt K D G sys t → f t = .ok t' → KeptAt K D G sys t') :
    Inv (On K D G sys i0) (liftTxn f) := by
  unfold liftTxn
  refine getCtx_on fun c hc _ => ?_
  split
  · rename_i t ht
    unfold modifyCtx
    apply Inv.modify
    exact fun s hs => ⟨h c.txn t hc ht, hs.2⟩
  · exact Inv.throw _

variable (ro : ReadonlyG G i0)
include ro

@[inv] theorem lamports_on {i : InstrInfo} (e : i = i0) (j n : Nat) : Inv (On K D G sys i0) (liftTxn (·.setLamports i j n)) :=
  liftTxn_on fun _ _ h h' => h.setLamports (e ▸ ro) h'
@[inv] theorem slice_on {i : InstrInfo} (e : i = i0) (j : Nat) (d : ByteArray) : Inv (On K D G sys i0) (liftTxn (·.setDataFromSlice i j d)) :=
  liftTxn_on fun _ _ h h' => h.setDataFromSlice (e ▸ ro) h'
@[inv] theorem length_on {i : InstrInfo} (e : i = i0) (j n : Nat) : Inv (On K D G sys i0) (liftTxn (·.setDataLength i j n)) :=
  liftTxn_on fun _ _ h h' => h.setDataLength (e ▸ ro) h'
@[inv] theorem owner_on {i : InstrInfo} (e : i = i0) (j : Nat) (o : Pubkey) : Inv (On K D G sys i0) (liftTxn (·.setOwner i j o)) :=
  liftTxn_on fun _ _ h h' => h.setOwner (e ▸ ro) h'

@[inv] theorem callee_on (ca : CallerAccount) : Inv (On K D G sys i0) (updateCalleeAccount ca) := by
  unfold updateCalleeAccount
  inv_auto

omit ro in
theorem bind_callee {β : Type} {m : SysM InstrInfo} {f : InstrInfo → SysM β}
    (g : SolanaLift.Ran.Calls.Gives (ReadonlyG G) m)
    (h : Inv (On K D G sys i0) m) (hf : ∀ i, ReadonlyG G i → Inv (On K D G sys i0) (f i)) :
    Inv (On K D G sys i0) (m >>= f) :=
  .of_wp fun s hs => Wp.bind.mpr <| by
    have kp := h.keep s hs
    unfold Wp
    rcases e : m.run.run s with ⟨r, s'⟩
    rw [e] at kp
    cases r with
    | ok a => exact (hf a (g.so _ _ _ e)).wp _ kp
    | error x => exact kp

open Lean Elab Tactic Meta in
local elab_rules : tactic
  | `(tactic| inv_let) => withMainContext do
    let g ← getMainGoal
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    unless tgt.isAppOf ``Svm.Inv do throwUnsupportedSyntax
    let args := tgt.getAppArgs
    let .letE n T v b _ := args[4]!.consumeMData | throwUnsupportedSyntax
    let .forallE _ (.const ``Svm.InstrInfo _) _ _ := T | throwUnsupportedSyntax
    let some d := (← getLCtx).findDecl? fun d => if d.type.isAppOf ``ReadonlyG then some d.type.getAppArgs else none | throwUnsupportedSyntax
    let keeps (k : Expr) : MetaM Expr := forallTelescope T fun xs _ => do mkForallFVars xs (← mkArrow (mkApp2 (mkConst ``ReadonlyG) d[0]! xs[0]!) (← mkAppM ``Svm.Inv #[args[3]!, mkAppN k xs]))
    let rest ← withLocalDeclD n T fun k => do withLocalDeclD `hk (← keeps k) fun hk => do mkForallFVars #[k, hk] (mkAppN tgt.getAppFn (args.set! 4 (b.instantiate1 k)))
    let g1 ← mkFreshExprSyntheticOpaqueMVar (← keeps v)
    let g2 ← mkFreshExprSyntheticOpaqueMVar rest
    g.assign (mkApp2 g2 v g1)
    replaceMainGoal [g1.mvarId!, g2.mvarId!]

theorem core_on {invoke : Invoker} (sp : SparesAt K D G sys invoke) (abi : CpiAbi) (a b c d e : Nat) :
    Inv (On K D G sys i0) (invokeSignedCore abi invoke a b c d e) := by
  unfold invokeSignedCore
  inv_auto [bind_callee]
  · rename_i s h
    exact ⟨sp _ _ _ ‹_› (h.1.frame rfl rfl rfl), h.2⟩
  · refine ⟨fun s x s' h => ?_⟩
    cases h
    exact readonly_callee (‹_ = i0› ▸ ro) ‹_›
  · exact ⟨fun _ _ _ h => by cases h⟩

theorem invoke_on {invoke : Invoker} (sp : SparesAt K D G sys invoke) (abi : CpiAbi) (a b c d e : Nat) :
    Inv (On K D G sys i0) (invokeSigned abi invoke a b c d e) := by
  unfold invokeSigned
  have sync : ∀ toMemory : Bool, Inv (On K D G sys i0) ((modify fun s : SysState =>
      if toMemory then { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem (pushAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem) } }
      else { s with ctx := { s.ctx with txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } }) : SysM PUnit) := fun toMemory => by
    apply Inv.modify
    intro s hs
    split
    · exact hs
    · exact ⟨hs.1.pull (hs.2 ▸ ro) _ _, hs.2⟩
  have core := core_on ro sp abi a b c d e
  inv_auto [sync, core]

theorem table_on {invoke : Invoker} (sp : SparesAt K D G sys invoke) :
    ∀ p ∈ table invoke, ∀ a b c d e, Inv (On K D G sys i0) (p.2 a b c d e) := by
  intro p hp a b c d e
  unfold table at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with hp | hp
  all_goals try subst hp
  all_goals first
    | exact invoke_on ro sp _ _ _ _ _ _
    | inv_leaf

theorem handler_on {invoke : Invoker} (sp : SparesAt K D G sys invoke) (f : FeatureSet) (m : MemCfg)
    (key : U32) (s : VmState) (e : InvokeCtx) (h : KeptAt K D G sys e.txn ∧ e.instr = i0) :
    KeptAt K D G sys (syscallHandler f m invoke key s e).env.txn ∧ (syscallHandler f m invoke key s e).env.instr = i0 := by
  unfold syscallHandler
  split
  · exact h
  · rename_i name _
    split
    · exact h
    · rename_i sc hsc
      unfold Sys.byName? at hsc
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hsc
      exact (table_on ro sp p (List.mem_of_find?_eq_some hp) _ _ _ _ _).keep { vm := s, ctx := e, memCfg := m } h

theorem run_on {invoke : Invoker} (sp : SparesAt K D G sys invoke) (p : Program) (f : FeatureSet) (m : MemCfg)
    (s : VmState) (e : InvokeCtx) (h : KeptAt K D G sys e.txn ∧ e.instr = i0) :
    KeptAt K D G sys (run p (syscallHandler f m invoke) s e).env.txn ∧ (run p (syscallHandler f m invoke) s e).env.instr = i0 :=
  runFuel_env (Q := fun e : InvokeCtx => KeptAt K D G sys e.txn ∧ e.instr = i0) p _
    (fun key s e h => handler_on ro sp f m key s e h) _ s e h

omit ro in
theorem asked_on (abi : CpiAbi) (a b c d e : Nat) : Inv (On K D G sys i0) (SolanaLift.Ran.asked abi a b c d e) := by
  unfold SolanaLift.Ran.asked SolanaLift.Ran.askedK
  inv_auto

theorem given_on (cas : Array CallerAccount) : Inv (On K D G sys i0) (SolanaLift.Layout.given cas) := by
  have one := fun ca => callee_on (K := K) (D := D) (sys := sys) ro ca
  unfold SolanaLift.Layout.given
  inv_auto [one]

theorem asked_readonly (abi : CpiAbi) (a b c d e : Nat) {s s' : SysState} {callee : InstrInfo} {cas : Array CallerAccount}
    (hs : s.ctx.instr = i0) (ok : SolanaLift.Cpi.exec (SolanaLift.Ran.asked abi a b c d e) s = (.ok (callee, cas), s')) :
    ReadonlyG G callee := by
  unfold SolanaLift.Ran.asked SolanaLift.Ran.askedK at ok
  obtain ⟨_, s1, h1, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
  have f1 := (Sys.charge_regs s.ctx.regions i0 invokeUnits).keep_of_eq h1 ⟨rfl, hs⟩
  obtain ⟨ci, s2, h2, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
  have f2 := (Sys.translateInstruction_regs s.ctx.regions i0 abi a).keep_of_eq h2 f1
  obtain ⟨ctx, s3, h3, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
  have hctx : ctx = s2.ctx := by cases h3; rfl
  dsimp only at ok
  cases hcp : ctx.txn.programKey? ctx.instr with
  | none => rw [hcp] at ok; cases ok
  | some cp =>
    rw [hcp] at ok
    obtain ⟨signers, s4, _, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
    split at ok
    · cases ok
    · cases hp : prepareInstruction ctx.txn ctx.instr ci signers with
      | error _ => rw [hp] at ok; cases ok
      | ok cal =>
        rw [hp] at ok
        obtain ⟨cal', s5, h5, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
        cases h5
        split at ok
        · cases ok
        · obtain ⟨_, _, _, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
          split at ok
          · cases ok
          · obtain ⟨_, _, _, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
            obtain ⟨_, _, _, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
            obtain ⟨_, _, _, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
            obtain ⟨_, _, _, ok⟩ := SolanaLift.Cpi.Kept.ok_bind ok
            cases ok
            exact readonly_callee (by rw [hctx, f2.2]; exact ro) hp

end
end Calls

section
variable {K : Array Pubkey} {D : Array ByteArray} {G : Nat → Prop} {sys : Account}

namespace Reads_
open Svm.Deserialize

theorem upd_kept {f : TxnCtx → Except InstrError TxnCtx}
    (h : ∀ t t', KeptAt K D G sys t → f t = .ok t' → KeptAt K D G sys t') : Inv (KeptAt K D G sys) (upd f) := by
  unfold upd
  apply Inv.bind_get
  intro s hs
  split
  · rename_i t ht; exact Inv.set (h s t hs ht)
  · exact Inv.throw _

@[inv] theorem lamports_kept (i : InstrInfo) (ro : ReadonlyG G i) (j n : Nat) : Inv (KeptAt K D G sys) (upd (·.setLamports i j n)) :=
  upd_kept fun _ _ h e => h.setLamports ro e
@[inv] theorem slice_kept (i : InstrInfo) (ro : ReadonlyG G i) (j : Nat) (d : ByteArray) : Inv (KeptAt K D G sys) (upd (·.setDataFromSlice i j d)) :=
  upd_kept fun _ _ h e => h.setDataFromSlice ro e
@[inv] theorem length_kept (i : InstrInfo) (ro : ReadonlyG G i) (j n : Nat) : Inv (KeptAt K D G sys) (upd (·.setDataLength i j n)) :=
  upd_kept fun _ _ h e => h.setDataLength ro e
@[inv] theorem owner_kept (i : InstrInfo) (ro : ReadonlyG G i) (j : Nat) (o : Pubkey) : Inv (KeptAt K D G sys) (upd (·.setOwner i j o)) :=
  upd_kept fun _ _ h e => h.setOwner ro e

@[inv] theorem acctOf_kept : still_stmt% (KeptAt K D G sys) (ReadonlyG G) (SparesAt K D G sys) acctOf := by intros; unfold acctOf; inv_auto
theorem abiV1_kept : still_stmt% (KeptAt K D G sys) (ReadonlyG G) (SparesAt K D G sys) abiV1 := by intros; unfold abiV1; inv_auto
theorem abiV0_kept : still_stmt% (KeptAt K D G sys) (ReadonlyG G) (SparesAt K D G sys) abiV0 := by intros; unfold abiV0; inv_auto
end Reads_

theorem deserialize_kept {cfg : SerializeCfg} {t : TxnCtx} {instr : InstrInfo} (ro : ReadonlyG G instr)
    (old : Bool) (pre : Array Nat) (buf : ByteArray) (h : KeptAt K D G sys t) :
    KeptAt K D G sys (deserializeParameters cfg t instr old pre buf).2 := by
  unfold deserializeParameters
  split
  · exact (Reads_.abiV0_kept cfg instr pre buf ro).keep t h
  · exact (Reads_.abiV1_kept cfg instr pre buf ro).keep t h

namespace System_
open Svm.System

def On (K : Array Pubkey) (D : Array ByteArray) (G : Nat → Prop) (sys : Account) (i₀ : InstrInfo) (s : TxnCtx × InstrInfo) : Prop :=
  KeptAt K D G sys s.1 ∧ s.2 = i₀

variable {i0 : InstrInfo}

theorem lift_on {f : TxnCtx → InstrInfo → Except InstrError TxnCtx}
    (h : ∀ t t', KeptAt K D G sys t → f t i0 = .ok t' → KeptAt K D G sys t') : Inv (On K D G sys i0) (lift f) := by
  constructor
  intro ⟨t, i⟩ ⟨hs, hi⟩
  cases hi
  show On K D G sys i ((match f t i with | .ok t => setTxn t | .error e => throw e : M Unit).run.run (t, i)).2
  cases e : f t i with
  | ok t' => exact ⟨h t t' hs e, rfl⟩
  | error x => exact ⟨hs, rfl⟩

variable (ro : ReadonlyG G i0)
include ro

@[inv] theorem lamports_on (i l : Nat) : Inv (On K D G sys i0) (lift fun t ins => t.setLamports ins i l) :=
  lift_on fun _ _ h e => h.setLamports ro e
@[inv] theorem owner_on (i : Nat) (o : Pubkey) : Inv (On K D G sys i0) (lift fun t ins => t.setOwner ins i o) :=
  lift_on fun _ _ h e => h.setOwner ro e
@[inv] theorem length_on (i n : Nat) : Inv (On K D G sys i0) (lift fun t ins => t.setDataLength ins i n) :=
  lift_on fun _ _ h e => h.setDataLength ro e
@[inv] theorem write_on (i o : Nat) (d : ByteArray) : Inv (On K D G sys i0) (lift fun t ins => t.writeDataAt ins i o d) :=
  lift_on fun _ _ h e => h.writeDataAt ro e
omit ro in
@[inv] theorem same_on (i : Nat) : Inv (On K D G sys i0) (lift fun t ins => (t.canDataBeChanged ins i).map fun _ => t) :=
  lift_on fun t t' h e => by
    cases c : t.canDataBeChanged i0 i with
    | error x => simp [c, Except.map] at e
    | ok u => simp only [c, Except.map, Except.ok.injEq] at e; subst e; exact h

local macro "still " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => `(derive_inv_for (On K D G sys i0) on $f)
  return ⟨Lean.mkNullNode cmds⟩

omit ro in
still txn, instr, custom, keyAt, acctAt, requireAccts, isSigner, anySigned, createWithSeed, verifySeedAddress, requireKey, requireRecentBlockhashes, requireRent, decodeNonce
set_option linter.unusedSectionVars false in
still setLamports, checkedAdd, checkedSub, transferVerified, transfer, allocate, assign, allocateAndAssign, createAccount, setNonceState, advanceNonce, withdrawNonce, initializeNonce, authorizeNonce, upgradeNonce
set_option linter.unusedSectionVars false in
derive_inv_for (On K D G sys i0) on execute
end System_

namespace Native_
open Svm.Native

def On (K : Array Pubkey) (D : Array ByteArray) (G : Nat → Prop) (sys : Account) (s : St) : Prop :=
  KeptAt K D G sys s.txn

/-- Dispatch clears return data and supplies the native program's compute budget.
Neither changes the protected instruction bytes. -/
theorem dispatch_on {t : TxnCtx} (h : KeptAt K D G sys t) (cu : Nat) :
    On K D G sys ⟨{ t with returnData := {} }, cu⟩ :=
  h.frame rfl rfl rfl

/-- Changing a guarded byte before the two-byte instruction cursor breaks the invariant. -/
#tooth altered_instruction_byte : ∀ {s : St} {i o : Nat} {a : Account}, G i →
    K[i]? = some Pubkey.sysvarInstructions → s.txn.accounts[i]? = some a →
    o + 2 < sys.data.size → a.data.get! o ≠ sys.data.get! o → ¬ On K D G sys s := by
  intro s i o a guarded key at_ before changed kept
  obtain ⟨b, hb, _, _, same⟩ := kept.sysvar i guarded key
  cases Option.some.inj (at_.symm.trans hb)
  exact changed (same o before)

theorem upd_on {f : TxnCtx → Except InstrError TxnCtx}
    (h : ∀ t t', KeptAt K D G sys t → f t = .ok t' → KeptAt K D G sys t') : Inv (On K D G sys) (upd f) := by
  unfold upd
  apply Inv.bind_get
  intro s hs
  split
  · rename_i t e
    apply Inv.modify
    exact fun _ _ => h s.txn t hs e
  · exact Inv.throw _

@[inv] theorem lamports_on (i : InstrInfo) (ro : ReadonlyG G i) (j n : Nat) : Inv (On K D G sys) (upd (·.setLamports i j n)) :=
  upd_on fun _ _ h e => h.setLamports ro e
@[inv] theorem slice_on (i : InstrInfo) (ro : ReadonlyG G i) (j : Nat) (d : ByteArray) : Inv (On K D G sys) (upd (·.setDataFromSlice i j d)) :=
  upd_on fun _ _ h e => h.setDataFromSlice ro e
@[inv] theorem length_on (i : InstrInfo) (ro : ReadonlyG G i) (j n : Nat) : Inv (On K D G sys) (upd (·.setDataLength i j n)) :=
  upd_on fun _ _ h e => h.setDataLength ro e
@[inv] theorem owner_on (i : InstrInfo) (ro : ReadonlyG G i) (j : Nat) (o : Pubkey) : Inv (On K D G sys) (upd (·.setOwner i j o)) :=
  upd_on fun _ _ h e => h.setOwner ro e
@[inv] theorem write_on (i : InstrInfo) (ro : ReadonlyG G i) (j o : Nat) (d : ByteArray) : Inv (On K D G sys) (upd (·.writeDataAt i j o d)) :=
  upd_on fun _ _ h e => h.writeDataAt ro e
@[inv] theorem flag_on (i : InstrInfo) (ro : ReadonlyG G i) (j : Nat) (m : Nat → Nat) (b : Bool) : Inv (On K D G sys) (upd (·.setExecutable i j m b)) :=
  upd_on fun _ _ h e => h.setExecutable ro e
@[inv] theorem resized_on {s : St} {i : InstrInfo} (ro : ReadonlyG G i) {j n : Nat} {t : TxnCtx}
    (e : s.txn.setDataLength i j n = .ok t) (h : On K D G sys s) :
    Inv (On K D G sys) (modify fun st : St => { st with txn := t } : M PUnit) := by
  apply Inv.modify
  exact fun _ _ => KeptAt.setDataLength ro h e

local macro "still " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => `(@[inv] theorem $(derivedName f "on") : still_stmt% (On K D G sys) (ReadonlyG G) (SparesAt K D G sys) $f := by intros; unfold $f; inv_auto)
  return ⟨Lean.mkNullNode cmds⟩

still Native.gap, Native.liftE, Native.charge, Native.keyAt, Native.acctAt, Native.requireAccts
still Vote.requireSysvarAcct, Vote.sysvar, Vote.signers, Vote.requireSigned, Vote.loadState, Vote.storeState, Vote.authorize, Vote.authorizeWithSeed, Vote.requireSignerAcct, Vote.beginVote, Vote.updateTower, Vote.withdraw, Vote.process
still LoaderV3.requireSigner, LoaderV3.requireDistinct, LoaderV3.writeData, LoaderV3.stateOf, LoaderV3.requireDataMut, LoaderV3.setState, LoaderV3.setLamports, LoaderV3.checkedAddLamports, LoaderV3.setDataLength
still LoaderV3.requireSysvarAccount, LoaderV3.rentOf, LoaderV3.clockSlot, LoaderV3.setExecutable

@[inv] theorem invokes_on : still_stmt% (On K D G sys) (ReadonlyG G) (SparesAt K D G sys) LoaderV3.invokeSystem := by
  intro instr env data metas signers ro sp
  unfold LoaderV3.invokeSystem
  inv_auto
  rename_i s h _ _ p
  exact sp _ _ _ (readonly_callee ro p) (h.frame rfl rfl rfl)

still LoaderV3.deployProgram, LoaderV3.checkBuffer, LoaderV3.initializeBuffer, LoaderV3.write, LoaderV3.deployWithMaxDataLen, LoaderV3.upgrade, LoaderV3.setAuthority, LoaderV3.setAuthorityChecked, LoaderV3.closeAccount, LoaderV3.close
still LoaderV3.extendProgram, LoaderV3.process
end Native_

theorem proofs_kept {ix : InstrInfo} (ro : ReadonlyG G ix) (cu : Nat) :
    ∀ (ws : List ZkElGamal.Write) (t : TxnCtx), KeptAt K D G sys t → KeptAt K D G sys (ZkElGamal.writeAll ix cu t ws).txn
  | [], _, h => h
  | w :: ws, t, h => by
    unfold ZkElGamal.writeAll
    split
    · exact h
    · rename_i t' e
      refine proofs_kept ro cu ws t' ?_
      cases w with
      | lamports => exact h.setLamports ro e
      | data => exact h.setDataFromSlice ro e
      | truncate => exact h.setDataLength ro e
      | owner => exact h.setOwner ro e

theorem proof_kept {ix : InstrInfo} (ro : ReadonlyG G ix) (f : FeatureSet) (t : TxnCtx) (cu : Nat) (h : KeptAt K D G sys t) :
    KeptAt K D G sys (ZkElGamal.execute f t ix cu).txn := by
  unfold ZkElGamal.execute
  simp only [Id.run, pure]
  repeat' split
  all_goals first | exact h | exact proofs_kept ro _ _ t h

variable {invoke : Invoker} {instr : InstrInfo}

theorem bpf_kept (sp : SparesAt K D G sys invoke) (ro : ReadonlyG G instr) (env : ExecEnv) (t : TxnCtx)
    (cu : Nat) (rp : ReadyProgram) (old : Bool) (h : KeptAt K D G sys t) :
    KeptAt K D G sys (bpfExecute invoke env t instr cu rp old).txn := by
  unfold bpfExecute
  simp only [bpfReturn, Id.run, bind, pure]
  split
  · rename_i sr _
    have hk : ∀ (s : VmState) (e : InvokeCtx), e.txn = t → e.instr = instr →
        KeptAt K D G sys (run rp.program (syscallHandler env.features rp.program.memCfg invoke) s e).env.txn := fun s e a b =>
      (Calls.run_on ro sp rp.program env.features rp.program.memCfg s e ⟨a ▸ h, b⟩).1
    repeat' split
    all_goals first
      | exact h
      | exact (hk _ _ rfl rfl).pull ro _ _
      | exact deserialize_kept ro _ _ _ ((hk _ _ rfl rfl).pull ro _ _)
  · exact h

theorem loader_kept (sp : SparesAt K D G sys invoke) (ro : ReadonlyG G instr) (env : ExecEnv) (t : TxnCtx)
    (cu : Nat) (h : KeptAt K D G sys t) :
    KeptAt K D G sys (bpfLoaderExecute invoke env t instr cu).txn := by
  unfold bpfLoaderExecute
  simp only [Id.run, pure, executeImage]
  repeat' split
  all_goals first
    | exact h
    | exact bpf_kept sp ro _ _ _ _ _ h
    | exact (Native_.LoaderV3_process_on instr { features := env.features, slot := env.slot, sysvars := env.sysvars, invoke } ro sp).keep_of_eq (s := ⟨t, _⟩) (by assumption) h

theorem dispatch_kept (sp : SparesAt K D G sys invoke) (ro : ReadonlyG G instr) (env : ExecEnv) (t : TxnCtx)
    (cu : Nat) (h : KeptAt K D G sys t) :
    KeptAt K D G sys (dispatch invoke env t instr cu).txn := by
  have h' : KeptAt K D G sys { t with returnData := {} } := h.frame rfl rfl rfl
  have sys_ : ∀ (e : System.Env) (r : Except InstrError Unit) (t' : TxnCtx) (i : InstrInfo),
      (System.execute e instr.data).run.run ({ t with returnData := {} }, instr) = (r, (t', i)) → KeptAt K D G sys t' := fun e r t' i q =>
    ((System_.execute_on (K := K) (D := D) (sys := sys) ro e instr.data).keep_of_eq q ⟨h', rfl⟩).1
  have vote_ : ∀ (e : Vote.Env) (n : Nat) (p : Except (Halt InstrError) Unit × Native.St),
      (Vote.process instr e).run.run ⟨{ t with returnData := {} }, n⟩ = p → KeptAt K D G sys p.2.txn := fun e n p q =>
    (Native_.Vote_process_on instr e ro).keep_of_eq (r := p.1) (s' := p.2) q (Native_.dispatch_on h n)
  unfold dispatch
  simp only []
  repeat' split
  all_goals first
    | exact h
    | exact h'
    | exact loader_kept sp ro _ _ _ h'
    | exact proof_kept ro _ _ _ h'
    | exact sys_ _ _ _ _ (by assumption)
    | exact vote_ _ _ _ (by assumption)

theorem executeInstrN_spares (env : ExecEnv) : ∀ n, SparesAt K D G sys (executeInstrN n env)
  | 0, t, _, _, _, h => by unfold executeInstrN; split <;> exact h
  | n + 1, t, i, cu, ro, h => by
    unfold executeInstrN
    split
    · exact h
    · rename_i t₁ p
      have h₁ : KeptAt K D G sys t₁ := by
        rw [TxnCtx.push_ok p]
        refine KeptAt.mark ?_ _
        exact h.frame rfl rfl rfl
      have h₂ := (dispatch_kept (executeInstrN_spares env n) ro env t₁ cu h₁).pop
      simp only []
      split <;> exact h₂

theorem executeTopLevel_spares (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (cu index : Nat)
    (ro : ReadonlyG G instr) (h : KeptAt K D G sys t) :
    KeptAt K D G sys (executeTopLevel env t instr cu index).txn :=
  executeInstrN_spares env _ (t.beginTopLevel instr index) instr cu ro (h.frame rfl rfl rfl)

end
#assert_std_axioms Native_.dispatch_on Native_.altered_instruction_byte dispatch_kept executeInstrN_spares
end PrecompileKeep

end SolanaLift.Ran
