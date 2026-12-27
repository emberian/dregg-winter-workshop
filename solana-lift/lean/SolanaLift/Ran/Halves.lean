-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvLeaf
import SolanaLift.Layout.Invoked
import SolanaLift.Ran.Others

/-!
# An invocation in two halves

A program invokes another by a call with the arguments in C's form or in Rust's. Before the other runs, the caller's changes to its accounts go to the transaction's table by the rules for the caller; after it, the table goes
to the caller's memory and stays as it is. So what the caller's rules keep holds of the table that the invoked instruction finds (`halves`), and the table after the call is the one that it left.
-/

namespace SolanaLift.Ran
open Svm hiding exec
open SolanaLift.Layout
open SolanaLift.Cpi (exec)

set_option autoImplicit false

section
open Svm.Sys

/-- What is read before the accounts are brought up to date (`Layout.askedK`, for both forms). -/
def askedK {β : Type} (abi : CpiAbi) (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) (k : InstrInfo → Array CallerAccount → SysM β) : SysM β := do
  charge invokeUnits
  let ci ← translateInstruction abi instrVa
  let ctx ← getCtx
  let some callerProgram := ctx.txn.programKey? ctx.instr | fail (.instr .unsupportedProgramId)
  let signers ← translateSigners seedsVa seedsCnt callerProgram
  if !authorizedProgram ci.programId ci.data then fail .syscall
  let callee ← match prepareInstruction ctx.txn ctx.instr ci signers with
    | .ok callee => pure callee
    | .error e => fail (.instr e)
  let infosSz := satMul infoCnt abi.infoSize
  if satAdd infosVa infosSz ≥ inputRegionStart.toNat then fail .syscall
  let infosLoc ← sliceLd infosVa 8 infosSz
  if infoCnt > maxCpiAccountInfos then fail .syscall
  charge (satMul infoCnt accountInfoByteSize / cpiBytesPerUnit)
  let rawInfos ← readSlice infosLoc infosSz
  let mut infoKeys : Array ByteArray := #[]
  for j in [0:infoCnt] do
    let keyAddr := Bincode.Codec.u64.readAt 8 rawInfos (j * abi.infoSize)
    infoKeys := infoKeys.push (← readBytes (← ld keyAddr 1 32) 32)
  let accounts ← translateAccounts abi infosVa rawInfos infoKeys callee
  k callee accounts

theorem core_eq (abi : CpiAbi) (invoke : Invoker) (a b c d e : Nat) : Sys.invokeSignedCore abi invoke a b c d e = askedK abi a b c d e (second invoke) := by
  unfold invokeSignedCore askedK second
  rfl

/-- What is invoked, and the caller's copies of its accounts. -/
abbrev asked (abi : CpiAbi) (a b c d e : Nat) : SysM (InstrInfo × Array CallerAccount) := askedK abi a b c d e fun x y => pure (x, y)

theorem asked_leads (abi : CpiAbi) (a b c d e : Nat) {β : Type} (k : InstrInfo → Array CallerAccount → SysM β) : askedK abi a b c d e k = asked abi a b c d e >>= fun x => k x.1 x.2 := by
  have : Leads fun β k => askedK (β := β) abi a b c d e k := by
    unfold askedK
    refine .bind _ fun _ => .bind _ fun ci => .bind _ fun ctx => ?_
    dsimp only
    cases ctx.txn.programKey? ctx.instr with
    | none => exact .fail _
    | some p =>
      refine .bind _ fun signers => .ite (.fail_bind _ _) ?_
      cases prepareInstruction ctx.txn ctx.instr ci signers with
      | error e => exact .fail_bind _ _
      | ok callee =>
        refine .bind _ fun _ => .ite (.fail_bind _ _) (.bind _ fun _ => .ite (.fail_bind _ _) (.bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .last _ _))
  exact this β k

variable {W : StoreRule} {P : TxnCtx → Prop} {r : Array RegionDesc} {i0 : InstrInfo}

theorem asked_keeps (hP : CtxInv W P) (abi : CpiAbi) (a b c d e : Nat) : Inv (SyscallInv P r i0) (asked abi a b c d e) := by
  unfold asked askedK
  inv_auto

theorem given_keeps (hP : CtxInv W P) (top : Running P i0) (cas : Array CallerAccount) : Inv (SyscallInv P r i0) (given cas) := by
  have one := fun ca => updateCalleeAccount_J (r := r) hP top ca
  unfold given
  inv_auto [one]

theorem writes_keeps (hP : CtxInv W P) (cas : Array CallerAccount) (fl : Array Bool) : Inv (SyscallInv P r i0) (writes cas fl) := by
  unfold writes
  inv_auto

theorem asked_regs (abi : CpiAbi) (a b c d e : Nat) : Inv (FixedCtx r i0) (asked abi a b c d e) := by
  unfold asked askedK
  inv_auto
theorem given_regs (cas : Array CallerAccount) : Inv (FixedCtx r i0) (given cas) := by
  unfold given
  inv_auto
theorem writes_regs (cas : Array CallerAccount) (fl : Array Bool) : Inv (FixedCtx r i0) (writes cas fl) := by
  unfold writes
  inv_auto
end

/-- **The program at `t` invokes `callee`**, by a call whose arguments have the form `abi`; it begins with the accounts `U` and `u` units. -/
def Calls (abi : Sys.CpiAbi) (a b c d e : Nat) (t : SysState) (callee : InstrInfo) (U : TxnCtx) (u : Nat) : Prop :=
  ∃ cas t₁ fl t₂, exec (asked abi a b c d e) (pulled t) = (.ok (callee, cas), t₁) ∧ exec (given cas) t₁ = (.ok fl, t₂) ∧ U = traced t₂.ctx.txn callee ∧ u = t₂.vm.cu

/-- A call invokes one thing. -/
theorem calls_one {abi : Sys.CpiAbi} {a b c d e : Nat} {t : SysState} {callee callee' : InstrInfo} {U U' : TxnCtx} {u u' : Nat} (h : Calls abi a b c d e t callee U u) (h' : Calls abi a b c d e t callee' U' u') : callee = callee' ∧ U = U' ∧ u = u' := by
  obtain ⟨cas, t₁, fl, t₂, h1, h2, rfl, rfl⟩ := h
  obtain ⟨cas', t₁', fl', t₂', h1', h2', rfl, rfl⟩ := h'
  cases h1.symm.trans h1'
  cases h2.symm.trans h2'
  exact ⟨rfl, rfl, rfl⟩

section
variable {W W' : StoreRule} {P Q : TxnCtx → Prop} {i0 : InstrInfo}

/-- **The two halves of an invocation that comes back.** What the caller's rules keep holds of the accounts that the invoked instruction begins with; that instruction went through; and what holds of the accounts that it left, and is
kept by the caller's rules, holds afterwards. -/
theorem halves {abi : Sys.CpiAbi} {invoke : Invoker} {a b c d e : Nat} {t t' : SysState} (h : exec (Sys.invokeSigned abi invoke a b c d e) t = (.ok (), t')) :
    ∃ callee U u, Calls abi a b c d e t callee U u ∧ (invoke U callee u).result = .ok () ∧
      (∀ {W : StoreRule} {P : TxnCtx → Prop}, CtxInv W P → Running P t.ctx.instr → P t.ctx.txn → P U) ∧
      (∀ {W : StoreRule} {P : TxnCtx → Prop}, CtxInv W P → Running P t.ctx.instr → P (invoke U callee u).txn → P t'.ctx.txn) ∧
      t'.ctx.instr = t.ctx.instr ∧ t'.ctx.regions = t.ctx.regions := by
  rw [Cpi.invokeSigned_run] at h
  dsimp only at h
  rw [show ({ t with ctx := { t.ctx with txn := pullAccounts t.ctx.regions t.ctx.instr t.ctx.txn t.vm.mem } } : SysState) = pulled t from rfl] at h
  rcases hx : exec (Sys.invokeSignedCore abi invoke a b c d e) (pulled t) with ⟨rr, x⟩
  rw [hx] at h
  obtain ⟨⟩ | ⟨⟨⟩⟩ := rr
  · rename_i q; cases q <;> cases h
  have h : Cpi.withMemory x (pushAccounts x.ctx.regions x.ctx.instr x.ctx.txn x.vm.mem) = t' := (Prod.mk.inj h).2
  subst h
  rw [core_eq, asked_leads] at hx
  obtain ⟨⟨callee, cas⟩, t₁, h1, h2⟩ := Cpi.Kept.ok_bind hx
  rw [second_eq] at h2
  obtain ⟨fl, t₂, h3, h4⟩ := Cpi.Kept.ok_bind h2
  have run := runs_run invoke callee cas fl t₂ t₂.vm.cu t₂.ctx.txn t₂.vm.mem
  rw [show at_ t₂ t₂.vm.cu t₂.ctx.txn t₂.vm.mem = t₂ from rfl] at run
  rw [run] at h4
  cases hr : (invoke (traced t₂.ctx.txn callee) callee t₂.vm.cu).result with
  | error q => rw [hr] at h4; cases h4
  | ok u =>
  rw [hr] at h4
  dsimp only at h4
  -- The instruction and the regions stay.
  have always : ∀ {P : TxnCtx → Prop} {W : StoreRule}, CtxInv W P → Running P t.ctx.instr → P (pulled t).ctx.txn → Sys.SyscallInv P t.ctx.regions t.ctx.instr t₂ := fun hP top hp => by
    have a1 := (asked_keeps hP (r := t.ctx.regions) (i0 := t.ctx.instr) abi a b c d e).keep_of_eq h1 ⟨hp, rfl, rfl⟩
    exact (given_keeps hP top cas).keep_of_eq h3 a1
  have fixed : Sys.FixedCtx t.ctx.regions t.ctx.instr t₂ := (given_regs cas).keep_of_eq h3 ((asked_regs abi a b c d e).keep_of_eq h1 ⟨rfl, rfl⟩)
  have fixed' : Sys.FixedCtx t.ctx.regions t.ctx.instr x := (writes_regs cas fl).keep_of_eq h4 fixed
  refine ⟨callee, _, _, ⟨cas, t₁, fl, t₂, h1, h3, rfl, rfl⟩, hr, fun hP top hp => ?_, fun hP top hp => ?_, fixed'.2, fixed'.1⟩
  · have := (always hP top (pullAccounts_keep hP _ _ _ top hp)).1
    exact hP.frame t₂.ctx.txn _ rfl rfl rfl this
  · exact ((writes_keeps hP cas fl).keep_of_eq h4 ⟨hp, fixed⟩).1
end

#assert_std_axioms halves
end SolanaLift.Ran
