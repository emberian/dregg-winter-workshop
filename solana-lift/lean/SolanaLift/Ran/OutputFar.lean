-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvLeaf
import SolanaLift.Ran.Defs
import Svm.Proof.Exec.Executor

/-!
# An account that an instruction does not name

What a program of Solana does to the table of accounts it does by a place in its own instruction, and the instruction that it invokes names none but accounts of its own. So an account that an instruction does not name is after
it as it was before, whatever programs run for it: programs on the machine, the System program, the vote program, the loader (`OutputRest`; here are the functions that a program on the machine calls). The one place that the
runtime writes by itself is its account of the instructions, where it notes which one is running, and that is noted there already (`Marked`).
-/

namespace SolanaLift.Ran
open Svm SolanaLift.Refine

set_option autoImplicit false

/-- The table has these addresses, the transaction is at this instruction, and in the place `k` there is `v`. -/
structure Still (K : Array Pubkey) (I k : Nat) (v : Option Account) (t : TxnCtx) : Prop where
  keys : t.keys = K
  current : t.currentIdx = I
  here : t.accounts[k]? = v

/-- The instruction does not name the place `k`. -/
structure Far (k : Nat) (i : InstrInfo) : Prop where
  no : ∀ a ∈ i.accounts, a.indexInTxn ≠ k

/-- If `k` is the place of the runtime's account of the instructions, it says there that this one is running. -/
def Marked (K : Array Pubkey) (I k : Nat) (v : Option Account) : Prop :=
  K.findIdx? (· = Pubkey.sysvarInstructions) = some k → ∀ x, v = some x → 2 ≤ x.data.size → storeLE x.data (x.data.size - 2) (I % 65536) 2 = x.data

/-- What is invoked by an instruction that does not name `k` leaves it. -/
def Spares (K : Array Pubkey) (I k : Nat) (v : Option Account) (invoke : Invoker) : Prop := ∀ t i cu, Far k i → Still K I k v t → Still K I k v (invoke t i cu).txn

section
variable {K : Array Pubkey} {I k : Nat} {v : Option Account}

theorem far_of {i : InstrInfo} (h : ∀ j, j < i.accounts.size → idxOf i j ≠ k) : Far k i := .mk fun a ha => by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 ha
  have := h j hj
  simpa [idxOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj] using this

namespace Still
variable {t t' : TxnCtx} {instr : InstrInfo}

theorem frame (h : Still K I k v t) (a : t'.accounts = t.accounts) (b : t'.keys = t.keys) (c : t'.currentIdx = t.currentIdx) : Still K I k v t' := ⟨b.trans h.keys, c.trans h.current, by rw [a]; exact h.here⟩

theorem set (h : Still K I k v t) {idx : Nat} (ne : idx ≠ k) (a : Account) : Still K I k v (t.setAccount idx a) :=
  ⟨h.keys, h.current, (TxnCtx.setAccount_get_ne t a (Ne.symm ne)).trans h.here⟩

theorem named {i idx : Nat} {a : Account} (f : Far k instr) (h : t.instrAcct? instr i = some (idx, a)) : idx ≠ k := by
  unfold TxnCtx.instrAcct? at h
  cases ia : instr.accounts[i]? with
  | none => simp [ia] at h
  | some x =>
    simp only [ia, Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    exact f.no x (Array.mem_of_getElem? ia)

/-- A change of one account of the instruction. -/
theorem setLamports (f : Far k instr) {i n : Nat} (h : Still K I k v t) (e : t.setLamports instr i n = .ok t') : Still K I k v t' := by
  unfold TxnCtx.setLamports at e
  cases ha : t.instrAcct? instr i with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    simp only [ha] at e
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (cases e; exact h)
      | (cases e; exact h.set (named f ha) _)

theorem setOwner (f : Far k instr) {i : Nat} {o : Pubkey} (h : Still K I k v t) (e : t.setOwner instr i o = .ok t') : Still K I k v t' := by
  unfold TxnCtx.setOwner at e
  cases ha : t.instrAcct? instr i with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    simp only [ha] at e
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (cases e; exact h)
      | (cases e; exact h.set (named f ha) _)

theorem setExecutable (f : Far k instr) {i : Nat} {m : Nat → Nat} {b : Bool} (h : Still K I k v t) (e : t.setExecutable instr i m b = .ok t') : Still K I k v t' := by
  unfold TxnCtx.setExecutable at e
  cases ha : t.instrAcct? instr i with
  | none => simp [ha, throw, throwThe, MonadExceptOf.throw] at e
  | some p =>
    simp only [ha] at e
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (cases e; exact h)
      | (cases e; exact h.set (named f ha) _)

theorem setDataFromSlice (f : Far k instr) {i : Nat} {d : ByteArray} (h : Still K I k v t) (e : t.setDataFromSlice instr i d = .ok t') : Still K I k v t' := by
  unfold TxnCtx.setDataFromSlice at e
  cases hr : t.canDataBeResized instr i d.size with
  | error x => simp [hr, bind, Except.bind] at e
  | ok u =>
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
    | some p =>
      simp only [hr, ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
      subst e
      refine Still.set (t := { t with resizeDelta := _ }) ?_ (named f ha) _
      exact h.frame rfl rfl rfl

theorem setDataLength (f : Far k instr) {i n : Nat} (h : Still K I k v t) (e : t.setDataLength instr i n = .ok t') : Still K I k v t' := by
  unfold TxnCtx.setDataLength at e
  cases hr : t.canDataBeResized instr i n with
  | error x => simp [hr, bind, Except.bind] at e
  | ok u =>
    cases ha : t.instrAcct? instr i with
    | none => simp [hr, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e
    | some p =>
      simp only [hr, ha, bind, Except.bind, pure, Except.pure] at e
      split at e
      · cases e; exact h
      · cases e
        refine Still.set (t := { t with resizeDelta := _ }) ?_ (named f ha) _
        exact h.frame rfl rfl rfl

theorem writeDataAt (f : Far k instr) {i o : Nat} {d : ByteArray} (h : Still K I k v t) (e : t.writeDataAt instr i o d = .ok t') : Still K I k v t' := by
  obtain ⟨_, _, ha, -, -, rfl⟩ := TxnCtx.writeDataAt_ok e
  exact h.set (named f ha) _

theorem mark (m : Marked K I k v) (h : Still K I k v t) : Still K I k v (t.markCurrentInstr t.currentIdx) := by
  unfold TxnCtx.markCurrentInstr
  split
  · exact h
  · rename_i i hi
    split
    · exact h
    · rename_i a ha
      split
      · exact h
      · rename_i long
        by_cases e : i = k
        · subst e
          have := m (by rw [← h.keys]; exact hi) a (h.here.symm.trans ha) (by omega)
          rw [h.current, this]
          have lt := (Array.getElem?_eq_some_iff.1 ha).1
          refine ⟨h.keys, h.current, ?_⟩
          show (t.accounts.set! i a)[i]? = v
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt lt, ← ha]; exact h.here
        · exact h.set e _

theorem pull (f : Far k instr) (regions : Array RegionDesc) (mem : Memory) (h : Still K I k v t) : Still K I k v (pullAccounts regions instr t mem) := by
  unfold pullAccounts
  apply Array.foldl_induction (motive := fun _ t => Still K I k v t)
  · exact h.frame rfl rfl rfl
  · intro i t ht
    obtain ⟨d, r⟩ := (regions.zip mem.input)[i]
    dsimp only
    cases d.account with
    | none => exact ht
    | some pos =>
      dsimp only
      unfold TxnCtx.syncMappedData
      split
      · split
        · rename_i idx a ha
          repeat' split
          all_goals first
            | exact ht
            | exact ht.set (named f ha) _
        · exact ht
      · exact ht

theorem pop (h : Still K I k v t) : Still K I k v t.pop.1 := by
  unfold TxnCtx.pop
  split
  · exact h
  · exact h.frame rfl rfl rfl
end Still

/-- What an instruction invokes names accounts of the instruction alone. -/
theorem far_callee {t : TxnCtx} {caller callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray} (f : Far k caller) (h : prepareInstruction t caller ci signers = .ok callee) : Far k callee := .mk fun a ha e => by
  obtain ⟨g, -⟩ := prepareInstruction_no_escalation h a (Array.mem_toList_iff.2 ha)
  obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 g
  simp only [beq_iff_eq] at hp
  exact f.no _ (Array.getElem_mem hlt) (hp.trans e)
end

/-! ## Functions of the runtime -/

open Lean Elab Term Meta in
/-- That a program that has the instruction, or the loader's surroundings, for an argument keeps `q`, if the instruction is `far` and what the loader invokes is `kind`. -/
elab "still_stmt% " q:term:max far:term:max kind:term:max f:ident : term => do
  let Q ← elabTerm q none
  let far ← elabTerm far none
  let kind ← elabTerm kind none
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let e ← mkConstWithFreshMVarLevels c
  let ty ← inferType e
  withReducible <| forallTelescopeReducing ty fun xs _ => withDefault do
    let mut stmt ← mkAppM ``Svm.Inv #[Q, mkAppN e xs]
    for x in xs.reverse do
      if (← inferType x).isConstOf ``Svm.LoaderV3.Env then stmt ← mkArrow (mkApp kind (← mkAppM ``Svm.LoaderV3.Env.invoke #[x])) stmt
      if (← inferType x).isConstOf ``Svm.InstrInfo then stmt ← mkArrow (mkApp far x) stmt
    mkForallFVars xs stmt

namespace Calls
open Svm.Sys

/-- While a program runs whose instruction is `i0`. -/
def On (K : Array Pubkey) (I k : Nat) (v : Option Account) (i0 : InstrInfo) (s : SysState) : Prop := Still K I k v s.ctx.txn ∧ s.ctx.instr = i0

section
variable {K : Array Pubkey} {I k : Nat} {v : Option Account} {i0 : InstrInfo}

@[inv] theorem modifyCtx_on (f : InvokeCtx → InvokeCtx) (a : ∀ c, (f c).txn.accounts = c.txn.accounts) (b : ∀ c, (f c).txn.keys = c.txn.keys) (d : ∀ c, (f c).txn.currentIdx = c.txn.currentIdx) (e : ∀ c, (f c).instr = c.instr) :
    Inv (On K I k v i0) (modifyCtx f) := by
  unfold modifyCtx
  apply Inv.modify
  exact fun s h => ⟨h.1.frame (a _) (b _) (d _), (e _).trans h.2⟩

@[inv] theorem getCtx_on {β : Type} {f : InvokeCtx → SysM β} (h : ∀ c, Still K I k v c.txn → c.instr = i0 → Inv (On K I k v i0) (f c)) : Inv (On K I k v i0) (getCtx >>= f) := by
  unfold getCtx
  simp only [bind_assoc, pure_bind]
  exact Inv.bind_get fun s hs => h s.ctx hs.1 hs.2

local macro "still " fs:ident,+ : command => do
  let cmds ← fs.getElems.mapM fun f => `(derive_inv_for (On K I k v i0) on $f)
  return ⟨Lean.mkNullNode cmds⟩

still charge, chargeMemOp, setR0, getMem, setMem, checkAlign, finishTranslate, ld, touchSt, st, sliceLd, sliceSt, translateMut, readBytes, readSlice, writeBytes, writeSlice, readSliceDescs, readDescBytes
still abort, translateString, Sys.panic, log, log64, logComputeUnits, logPubkey, logData, allocFree, memmoveCore, memmove, memcpy, memcmp, memset, hashSyscall, sha256, keccak256, sha512, secp256k1Recover
still curveGroup, writeCurveResult, readCurveBytes, curveValidatePoint, curveGroupOp, curveMultiscalarMul, curveDecompress, curvePairingMap, bnSyscall, altBn128GroupOp, altBn128Compression, poseidon, bigModExp
still sysvarOut, getClock, getEpochSchedule, getRent, getLastRestartSlot, getEpochRewards, getEpochStake, getSysvar, getStackHeight, getProcessedSiblingInstruction, getReturnData, setReturnData
still translatePdaInputs, createProgramAddress, tryFindProgramAddress, pubkeyOf, readPubkey, loadU64, storeU64, translateInstruction, translateSigners, readSerialized, writeSerialized, zeroSerialized
set_option maxHeartbeats 1000000 in
still translateCallerAccount
still translateAccounts, updateCallerAccount, updateCallerRegion

theorem liftTxn_on {f : TxnCtx → Except InstrError TxnCtx} (h : ∀ t t', Still K I k v t → f t = .ok t' → Still K I k v t') : Inv (On K I k v i0) (liftTxn f) := by
  unfold liftTxn
  refine getCtx_on fun c hc _ => ?_
  split
  · rename_i t ht
    unfold modifyCtx
    apply Inv.modify
    exact fun s hs => ⟨h c.txn t hc ht, hs.2⟩
  · exact Inv.throw _

variable (far : Far k i0)
include far

@[inv] theorem lamports_on {i : InstrInfo} (e : i = i0) (j n : Nat) : Inv (On K I k v i0) (liftTxn (·.setLamports i j n)) := liftTxn_on fun _ _ h h' => h.setLamports (e ▸ far) h'
@[inv] theorem slice_on {i : InstrInfo} (e : i = i0) (j : Nat) (d : ByteArray) : Inv (On K I k v i0) (liftTxn (·.setDataFromSlice i j d)) := liftTxn_on fun _ _ h h' => h.setDataFromSlice (e ▸ far) h'
@[inv] theorem length_on {i : InstrInfo} (e : i = i0) (j n : Nat) : Inv (On K I k v i0) (liftTxn (·.setDataLength i j n)) := liftTxn_on fun _ _ h h' => h.setDataLength (e ▸ far) h'
@[inv] theorem owner_on {i : InstrInfo} (e : i = i0) (j : Nat) (o : Pubkey) : Inv (On K I k v i0) (liftTxn (·.setOwner i j o)) := liftTxn_on fun _ _ h h' => h.setOwner (e ▸ far) h'

@[inv] theorem callee_on (ca : CallerAccount) : Inv (On K I k v i0) (updateCalleeAccount ca) := by
  unfold updateCalleeAccount
  inv_auto

/-- When it goes through, what it gives is so. -/
structure Gives {σ ε α : Type} (Q : α → Prop) (m : ExceptT ε (StateM σ) α) : Prop where
  so : ∀ s a s', m.run.run s = (.ok a, s') → Q a

omit far in
theorem bind_callee {β : Type} {m : SysM InstrInfo} {f : InstrInfo → SysM β} (g : Gives (Far k) m) (h : Inv (On K I k v i0) m) (hf : ∀ i, Far k i → Inv (On K I k v i0) (f i)) : Inv (On K I k v i0) (m >>= f) :=
  .of_wp fun s hs => Wp.bind.mpr <| by
    have kp := h.keep s hs
    unfold Wp
    rcases e : m.run.run s with ⟨r, s'⟩
    rw [e] at kp
    cases r with
    | ok a => exact (hf a (g.so _ _ _ e)).wp _ kp
    | error x => exact kp

open Lean Elab Tactic Meta in
/-- Where a program goes on with the instruction that it made, what is so of that is known: that it does not name the place either. -/
local elab_rules : tactic
  | `(tactic| inv_let) => withMainContext do
    let g ← getMainGoal
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    unless tgt.isAppOf ``Svm.Inv do throwUnsupportedSyntax
    let args := tgt.getAppArgs
    let .letE n T v b _ := args[4]!.consumeMData | throwUnsupportedSyntax
    let .forallE _ (.const ``Svm.InstrInfo _) _ _ := T | throwUnsupportedSyntax
    let some d := (← getLCtx).findDecl? fun d => if d.type.isAppOf ``Far then some d.type.getAppArgs else none | throwUnsupportedSyntax
    let keeps (k : Expr) : MetaM Expr := forallTelescope T fun xs _ => do mkForallFVars xs (← mkArrow (mkApp2 (mkConst ``Far) d[0]! xs[0]!) (← mkAppM ``Svm.Inv #[args[3]!, mkAppN k xs]))
    let rest ← withLocalDeclD n T fun k => do withLocalDeclD `hk (← keeps k) fun hk => do mkForallFVars #[k, hk] (mkAppN tgt.getAppFn (args.set! 4 (b.instantiate1 k)))
    let g1 ← mkFreshExprSyntheticOpaqueMVar (← keeps v)
    let g2 ← mkFreshExprSyntheticOpaqueMVar rest
    g.assign (mkApp2 g2 v g1)
    replaceMainGoal [g1.mvarId!, g2.mvarId!]

theorem core_on {invoke : Invoker} (sp : Spares K I k v invoke) (abi : CpiAbi) (a b c d e : Nat) : Inv (On K I k v i0) (invokeSignedCore abi invoke a b c d e) := by
  unfold invokeSignedCore
  inv_auto [bind_callee]
  · rename_i s h
    exact ⟨sp _ _ _ ‹_› (h.1.frame rfl rfl rfl), h.2⟩
  · refine ⟨fun s x s' h => ?_⟩
    cases h
    exact far_callee (‹_ = i0› ▸ far) ‹_›
  · exact ⟨fun _ _ _ h => by cases h⟩

theorem invoke_on {invoke : Invoker} (sp : Spares K I k v invoke) (abi : CpiAbi) (a b c d e : Nat) : Inv (On K I k v i0) (invokeSigned abi invoke a b c d e) := by
  unfold invokeSigned
  have sync : ∀ toMemory : Bool, Inv (On K I k v i0) ((modify fun s : SysState =>
      if toMemory then { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem (pushAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem) } }
      else { s with ctx := { s.ctx with txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } }) : SysM PUnit) := fun toMemory => by
    apply Inv.modify
    intro s hs
    split
    · exact hs
    · exact ⟨hs.1.pull (hs.2 ▸ far) _ _, hs.2⟩
  have core := core_on far sp abi a b c d e
  inv_auto [sync, core]

theorem table_on {invoke : Invoker} (sp : Spares K I k v invoke) : ∀ p ∈ table invoke, ∀ a b c d e, Inv (On K I k v i0) (p.2 a b c d e) := by
  intro p hp a b c d e
  unfold table at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with hp | hp
  all_goals try subst hp
  all_goals first
    | exact invoke_on far sp _ _ _ _ _ _
    | inv_leaf

/-- **A function of the runtime leaves the account**, if what is invoked does. -/
theorem handler_on {invoke : Invoker} (sp : Spares K I k v invoke) (f : FeatureSet) (m : MemCfg) (key : U32) (s : VmState) (e : InvokeCtx) (h : Still K I k v e.txn ∧ e.instr = i0) :
    Still K I k v (syscallHandler f m invoke key s e).env.txn ∧ (syscallHandler f m invoke key s e).env.instr = i0 := by
  unfold syscallHandler
  split
  · exact h
  · rename_i name _
    split
    · exact h
    · rename_i sc hsc
      unfold Sys.byName? at hsc
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hsc
      exact (table_on far sp p (List.mem_of_find?_eq_some hp) _ _ _ _ _).keep { vm := s, ctx := e, memCfg := m } h

/-- **So does a run of a program**, for as long as it runs. -/
theorem run_on {invoke : Invoker} (sp : Spares K I k v invoke) (p : Program) (f : FeatureSet) (m : MemCfg) (s : VmState) (e : InvokeCtx) (h : Still K I k v e.txn ∧ e.instr = i0) :
    Still K I k v (run p (syscallHandler f m invoke) s e).env.txn ∧ (run p (syscallHandler f m invoke) s e).env.instr = i0 :=
  runFuel_env (Q := fun e : InvokeCtx => Still K I k v e.txn ∧ e.instr = i0) p _ (fun key s e h => handler_on far sp f m key s e h) _ s e h
end
end Calls

#assert_std_axioms Calls.handler_on Calls.run_on
end SolanaLift.Ran
