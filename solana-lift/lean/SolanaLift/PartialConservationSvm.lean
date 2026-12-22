-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.TokenCheckedRows
import SolanaLift.Cpi.CloseRows
import SolanaLift.Refine.Bank

/-!
# A satisfied conservation step is what the runtime does

`PartialConservation.Step` states one instruction of a built-in program, or a transaction's fee, in the circuit's own
port words. This file says which words of the runtime those are (`SentAs`, one constructor per kind of instruction) and
proves that the runtime's execution of the instruction (`Svm.executeInstrN`) succeeds and leaves exactly the accounts
the step's words after state (`Settles`): the two accounts' lamports, their token balances, and every other account as
it was. The executor is the runtime's own at any depth: `free = 4` on the context `Svm.executeTopLevel` begins with is
a transaction's instruction (`step_is_topLevel`), a smaller `free` an invoked one.

* `step_is_execution`: System `Transfer` (the runtime's built-in), a compute budget instruction, and SPL Token's
  `Transfer`, `TransferChecked` and `CloseAccount` (wrapped SOL included), which are the deployed bytecode's execution
  (`SplToken.Certificate`, `SplToken.CheckedCertificate`, `Path.ClosePath`: checks of the program's bytes).
* `feeStep_charges`: a fee step is `Svm.validateFeePayer`'s answer for the payer, the balance the instructions start
  from.

Not covered, as in `Cpi.TokenRows` and `Cpi.TokenCheckedRows`: a delegate's transfer, wrapped SOL's, a transfer of
nothing or from an account to itself, and Token-2022's, whose deployed bytecode has no certificate in this tree.
-/

namespace SolanaLift.PartialConservation
open Svm SolanaLift.Refine SolanaLift.Cpi
open SolanaLift.Transfer (view at!)
open SolanaLift.Checked (checkedView)
open Trjitt.Decompile

set_option autoImplicit false

/-- The amount field of a token account's data. -/
def tokenBalance (a : Account) : BitVec 64 := (Trjitt.Sbpf.readU64LE a.data 64).toBitVec

/-- **The accounts after an instruction are the ones the step's words state**, for a source at `src` and a destination
at `dst` of the transaction's table. -/
structure Settles (w : Nat → BitVec 64) (t : TxnCtx) (src dst : Nat) (o : InstrOutcome) : Prop where
  ok : o.result = .ok ()
  srcLamports : (o.txn.accounts[src]?.map fun a : Account => a.lamports) = some (w srcLampPostW).toNat
  dstLamports : (o.txn.accounts[dst]?.map fun a : Account => a.lamports) = some (w dstLampPostW).toNat
  /-- A token step's balances. -/
  srcBalance : w kindW = 1#64 → o.txn.accounts[src]?.map tokenBalance = some (w srcBalPostW)
  dstBalance : w kindW = 1#64 → o.txn.accounts[dst]?.map tokenBalance = some (w dstBalPostW)
  /-- Every other account is as it was. -/
  others : ∀ j, j ≠ src → j ≠ dst → o.txn.accounts[j]? = t.accounts[j]?
  keys : o.txn.keys = t.keys
  stack : o.txn.stack = t.stack

/-! ## Writing accounts back -/

theorem kept_account {a : Account} {d : ByteArray} (h : d = a.data) : { a with data := d } = a := by subst h; rfl

/-! ## Compute budget instructions -/

/-- **A compute budget instruction at any depth** charges its units and changes no account. -/
theorem budget_runs {t t₁ : TxnCtx} {instr : InstrInfo} (ix : BudgetIx t instr) (env : ExecEnv) (free : Nat) {cu : Nat}
    (hcu : computeBudgetUnits ≤ cu) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    executeInstrN (free + 1) env t instr cu = ⟨{ t with returnData := {} }, cu - computeBudgetUnits, .ok ()⟩ := by
  have e := push_spec push noSysvar
  obtain ⟨p, hp, howner⟩ := ix.account
  have hp₁ : t₁.accounts[instr.programIdx]? = some p := by rw [e]; exact hp
  have prog₁ : t₁.programKey? instr = some Pubkey.computeBudgetProgram := by rw [e]; exact ix.prog
  have enough : ¬ computeBudgetUnits > cu := Nat.not_lt.2 hcu
  have run : dispatch (executeInstrN free env) env t₁ instr cu =
      ⟨{ t₁ with returnData := {} }, cu - computeBudgetUnits, .ok ()⟩ := by
    simp [dispatch, prog₁, hp₁, computeBudget_not_precompile, howner, computeBudget_not_loader, consumeCu, enough]
  rw [executeInstrN_pushed push noSysvar run rfl rfl (by rw [e]; rfl), e]

/-- The port words of a compute budget instruction: it moves nothing, so its account is any one of the transaction's. -/
structure BudgetPorts (t : TxnCtx) (instr : InstrInfo) (w : Nat → BitVec 64) (i : Nat) (a : Account) : Prop where
  kind : w kindW = 3#64
  ix : BudgetIx t instr
  acc : t.accounts[i]? = some a
  srcLamports : a.lamports = (w srcLampPreW).toNat
  dstLamports : a.lamports = (w dstLampPreW).toNat

/-! ## The kinds of instruction, and what each reads -/

/-- **What the words of a step are in the runtime**, per kind: an instruction `instr` sent with `cu` units in the context
`t`, its source and destination at positions `src` and `dst` of the transaction's accounts. Every field is a fact of the
transaction, the accounts it loaded, the bank's features and the deployed program's bytes; none is about the
instruction's outcome. -/
inductive SentAs (env : ExecEnv) (w : Nat → BitVec 64) : TxnCtx → InstrInfo → Nat → Nat → Nat → Prop where
  | system {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {k₀ k₁ : Pubkey} {a₀ a₁ : Account}
      (ports : SystemPorts t instr w k₀ k₁ a₀ a₁) (hcu : System.computeUnits ≤ cu) :
      SentAs env w t instr cu (idxOf instr 0) (idxOf instr 1)
  | budget {t : TxnCtx} {instr : InstrInfo} {cu i : Nat} {a : Account} (ports : BudgetPorts t instr w i a)
      (hcu : computeBudgetUnits ≤ cu) : SentAs env w t instr cu i i
  | transfer {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {s x : List (BitVec 64)} (hs : s.length = 62) (hx : x.length = 6)
      (ports : TokenPorts (view s x) w) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
      (tc : SplToken.Certificate elf) {pk k₀ k₁ k₂ : Pubkey} {a₀ a₁ a₂ : Account} {n : UInt64}
      (prog : t.programKey? instr = some pk) (dep : Deployed env t instr elf)
      (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
      (src : AccountWords k₀ a₀ (view s x) 0) (dst : AccountWords k₁ a₁ (view s x) 31)
      (rules : TransferRules t instr pk a₂) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
      (heapMax : env.heapSize ≤ Svm.heapMax) (budget : heapCost env.heapSize + 76 ≤ cu)
      (copied : (SerializeCfg.ofFeatures env.features).vasAdjust = false) :
      SentAs env w t instr cu (idxOf instr 0) (idxOf instr 1)
  | transferChecked {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {s x : List (BitVec 64)} (hs : s.length = 83)
      (hx : x.length = 7) (ports : CheckedPorts (checkedView s x) w) (held : MintHeld (checkedView s x))
      {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (tc : SplToken.CheckedCertificate elf)
      {pk : Pubkey} {acc : Nat → Account} {key : Nat → Pubkey} {n : UInt64}
      (prog : t.programKey? instr = some pk) (dep : Deployed env t instr elf)
      (call : CheckedCall t instr acc key (checkedView s x) n)
      (src : AccountWords (key 0) (acc 0) (checkedView s x) 0) (mint : MintWords (key 1) (acc 1) (checkedView s x) 31)
      (dst : AccountWords (key 2) (acc 2) (checkedView s x) 52) (rules : CheckedRules t instr pk acc)
      (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
      (budget : heapCost env.heapSize + 105 ≤ cu) (layout : Path.InputLayout env.features) :
      SentAs env w t instr cu (idxOf instr 0) (idxOf instr 2)
  | close {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {acc : Nat → Account} {key : Nat → Pubkey}
      (ports : ClosePorts t instr acc key w) {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {units : Nat}
      (rules : CloseRules env t instr acc elf rc (closeKind w) units cu) :
      SentAs env w t instr cu (idxOf instr 0) (idxOf instr 1)

/-- A step of kind 1 that is not wrapped SOL moves no lamports. -/
theorem token_lamports {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) (kind : w kindW = 1#64)
    (nonNative : w nativeW = 0#64) :
    (w srcLampPostW).toNat = (w srcLampPreW).toNat ∧ (w dstLampPostW).toNat = (w dstLampPreW).toNat := by
  have S := partialConservationRows_sound sat
  have a := S.srcLamports
  have b := S.dstLamports
  simp [lampOut, lampIn, kind, nonNative] at a b
  omega

theorem budget_lamports {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) (kind : w kindW = 3#64) :
    (w srcLampPostW).toNat = (w srcLampPreW).toNat ∧ (w dstLampPostW).toNat = (w dstLampPreW).toNat := by
  have S := partialConservationRows_sound sat
  have a := S.srcLamports
  have b := S.dstLamports
  simp [lampOut, lampIn, kind] at a b
  omega

/-- **A satisfied conservation step is the runtime's execution of its instruction.** With the step's words read off the
transaction (`SentAs`), `Svm.executeInstrN` at any depth succeeds, and the accounts it leaves are the ones the step's
words state. The push succeeding is the runtime's check that the stack has room and the caller's lamports balance. -/
theorem step_is_execution {env : ExecEnv} {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w)
    {t t₁ : TxnCtx} {instr : InstrInfo} {cu src dst : Nat} (r : SentAs env w t instr cu src dst) (free : Nat)
    (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    Settles w t src dst (executeInstrN (free + 1) env t instr cu) := by
  have e := push_spec push noSysvar
  cases r with
  | @system k₀ k₁ a₀ a₁ p hcu =>
    have run := (systemStep_discharged p sat env free hcu push noSysvar).runs
    simp only at run
    rw [run]
    have acc₀ : ({ t with returnData := {} } : TxnCtx).accounts[idxOf instr 0]? = some a₀ := p.acc₀
    have ne := (systemStep_transfer p sat).1.ne
    have acc₁ : (({ t with returnData := {} } : TxnCtx).setAccount (idxOf instr 0)
        { a₀ with lamports := (w srcLampPostW).toNat }).accounts[idxOf instr 1]? = some a₁ := by
      rw [setAccount_get _ acc₀, ite_eq_right ne]; exact p.acc₁
    have at_ : ∀ j : Nat, (Cpi.moved t instr a₀ a₁ (w srcLampPostW).toNat (w dstLampPostW).toNat).accounts[j]? =
        if idxOf instr 1 = j then some { a₁ with lamports := (w dstLampPostW).toNat }
        else if idxOf instr 0 = j then some { a₀ with lamports := (w srcLampPostW).toNat } else t.accounts[j]? := by
      intro j
      unfold Cpi.moved
      rw [setAccount_get _ acc₁, setAccount_get _ acc₀]
    have k : w kindW ≠ 1#64 := by rw [p.kind]; decide
    exact {
      ok := rfl
      srcLamports := by simp only [at_, ite_eq_right (Ne.symm ne), ite_true]; rfl
      dstLamports := by simp only [at_, ite_true]; rfl
      srcBalance := fun h => absurd h k
      dstBalance := fun h => absurd h k
      others := fun j h₀ h₁ => by simp only [at_, ite_eq_right (Ne.symm h₀), ite_eq_right (Ne.symm h₁)]
      keys := rfl
      stack := rfl }
  | @budget i a p hcu =>
    rw [budget_runs p.ix env free hcu push noSysvar]
    obtain ⟨l₀, l₁⟩ := budget_lamports sat p.kind
    have k : w kindW ≠ 1#64 := by rw [p.kind]; decide
    have acc : ({ t with returnData := {} } : TxnCtx).accounts[src]? = some a := p.acc
    exact {
      ok := rfl
      srcLamports := by simp only [acc, Option.map_some, l₀, p.srcLamports]
      dstLamports := by simp only [acc, Option.map_some, l₁, p.dstLamports]
      srcBalance := fun h => absurd h k
      dstBalance := fun h => absurd h k
      others := fun _ _ _ => rfl
      keys := rfl
      stack := rfl }
  | @transfer s x hs hx p elf rc tc pk k₀ k₁ k₂ a₀ a₁ a₂ n prog dep call sw dw rules hcu heap heapMax budget copied =>
    obtain ⟨B', d, r₀, r₁, r₂, b₀, b₁⟩ := tokenStep_discharged hs hx p sat env rc tc prog dep call sw dw rules free cu hcu
      heap heapMax budget copied push noSysvar
    have run := d.runs
    simp only at run
    rw [run]
    obtain ⟨l₀, l₁⟩ := token_lamports sat p.kind p.nonNative
    have hacc : ∀ i, i < instr.accounts.size →
        ({ t₁ with returnData := {} } : TxnCtx).accounts[idxOf instr i]? = some (transferAcc a₀ a₁ a₂ i) := by
      intro i hi
      rw [e]
      have := call.count
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact call.acc₀
      · exact call.acc₁
      · exact call.acc₂
    have distinct := fresh_distinct (instr := instr) fun i hi => call.fresh i (by have := call.count; omega)
    have count := call.count
    have at_ := fun m hm => writeBack_written (buf := B') hacc distinct _ (Nat.le_refl _) m hm
    have a0 := at_ 0 (by omega)
    have a1 := at_ 1 (by omega)
    have a2 := at_ 2 (by omega)
    have o0 : recOff (transferAcc a₀ a₁ a₂) 0 = 8 := rfl
    have o1 : recOff (transferAcc a₀ a₁ a₂) 1 = 10512 := by
      show 8 + (Layout.aligned a₀.data.size + 10336) = 10512
      rw [sw.size]; rfl
    rw [o0, show (transferAcc a₀ a₁ a₂ 0) = a₀ from rfl, sw.size] at a0
    rw [o1, show (transferAcc a₀ a₁ a₂ 1) = a₁ from rfl, dw.size] at a1
    rw [show (transferAcc a₀ a₁ a₂ 2) = a₂ from rfl, kept_account r₂] at a2
    refine { ok := rfl, srcLamports := ?_, dstLamports := ?_, srcBalance := fun _ => ?_, dstBalance := fun _ => ?_,
             others := fun j h₀ h₁ => ?_, keys := ?_, stack := rfl }
    · show ((writeBack _ _ _ _ _).accounts[idxOf instr 0]?.map _) = _
      rw [a0, Option.map_some, l₀, p.srcLamports]; exact congrArg some sw.lamports
    · show ((writeBack _ _ _ _ _).accounts[idxOf instr 1]?.map _) = _
      rw [a1, Option.map_some, l₁, p.dstLamports]; exact congrArg some dw.lamports
    · show (writeBack _ _ _ _ _).accounts[idxOf instr 0]?.map _ = _
      rw [a0, Option.map_some, ← b₀]
      exact congrArg (fun z => some z.toBitVec) (r₀.data 8 (by decide))
    · show (writeBack _ _ _ _ _).accounts[idxOf instr 1]?.map _ = _
      rw [a1, Option.map_some, ← b₁]
      exact congrArg (fun z => some z.toBitVec) (r₁.data 8 (by decide))
    · show (writeBack _ _ _ _ _).accounts[j]? = _
      by_cases h₂ : idxOf instr 2 = j
      · subst h₂; rw [a2]; exact call.acc₂.symm
      · rw [writeBack_other j _ fun m hm => ?_, e]
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · exact Ne.symm h₀
        · exact Ne.symm h₁
        · exact h₂
    · show (writeBack _ _ _ _ _).keys = _
      rw [(writeBack_keys _ _ _ _ _).1, e]
  | @transferChecked s x hs hx p held elf rc tc pk acc key n prog dep call sw mw dw rules hcu heap heapMax budget layout =>
    obtain ⟨B', d, post, k₁, k₃, b₀, b₁⟩ := checkedStep_discharged hs hx p held sat env rc tc prog dep call sw mw dw rules
      free cu hcu heap heapMax budget layout push noSysvar
    have run := d.runs
    simp only at run
    rw [run]
    obtain ⟨l₀, l₁⟩ := token_lamports sat p.kind p.nonNative
    have hacc : ∀ i, i < instr.accounts.size →
        ({ t₁ with returnData := {} } : TxnCtx).accounts[idxOf instr i]? = some (acc i) := by
      intro i hi; rw [e]; exact call.hacc i hi
    have distinct := fresh_distinct call.fresh
    have count := call.count
    have at_ := fun m hm => writeBack_written (buf := B') hacc distinct _ (Nat.le_refl _) m hm
    have a0 := at_ 0 (by omega)
    have a1 := at_ 1 (by omega)
    have a2 := at_ 2 (by omega)
    have a3 := at_ 3 (by omega)
    have o1 : recOff acc 1 = 10512 := by
      show 8 + (Layout.aligned (acc 0).data.size + 10336) = 10512
      rw [sw.size]; rfl
    have o2 : recOff acc 2 = 20936 := by
      rw [show recOff acc 2 = recOff acc 1 + (Layout.aligned (acc 1).data.size + 10336) from rfl, o1, mw.size]; rfl
    rw [show recOff acc 0 = 8 from rfl, sw.size] at a0
    rw [kept_account k₁] at a1
    rw [o2, dw.size] at a2
    rw [kept_account k₃] at a3
    -- The balance words of the records left.
    have bal : ∀ h (_ : h + 88 + 165 ≤ B'.size), Trjitt.Sbpf.readU64LE (recordData B' h 165) 64 = Trjitt.Sbpf.readU64LE B' (h + 152) := by
      intro h fits
      refine read64_congr fun i hi => ?_
      show (B'.extract (h + 88) (h + 88 + 165)).get! _ = _
      rw [Path.extract_get!' fits (by omega)]
      congr 1; omega
    have size : 41784 + 10 ≤ B'.size := by
      have := post.size; unfold SolanaLift.Checked.checkedIx at this; omega
    refine { ok := rfl, srcLamports := ?_, dstLamports := ?_, srcBalance := fun _ => ?_, dstBalance := fun _ => ?_,
             others := fun j h₀ h₁ => ?_, keys := ?_, stack := rfl }
    · show ((writeBack _ _ _ _ _).accounts[idxOf instr 0]?.map _) = _
      rw [a0, Option.map_some, l₀, p.srcLamports]; exact congrArg some sw.lamports
    · show ((writeBack _ _ _ _ _).accounts[idxOf instr 2]?.map _) = _
      rw [a2, Option.map_some, l₁, p.dstLamports]; exact congrArg some dw.lamports
    · show (writeBack _ _ _ _ _).accounts[idxOf instr 0]?.map _ = _
      rw [a0, Option.map_some, ← b₀]
      show some (Trjitt.Sbpf.readU64LE (recordData B' 8 165) 64).toBitVec = _
      rw [bal 8 (by omega)]
      exact congrArg (fun z => some z.toBitVec) (post.src.data 8 (by decide))
    · show (writeBack _ _ _ _ _).accounts[idxOf instr 2]?.map _ = _
      rw [a2, Option.map_some, ← b₁]
      show some (Trjitt.Sbpf.readU64LE (recordData B' 20936 165) 64).toBitVec = _
      rw [bal 20936 (by omega)]
      exact congrArg (fun z => some z.toBitVec) (post.dst.data 8 (by decide))
    · show (writeBack _ _ _ _ _).accounts[j]? = _
      by_cases h1 : idxOf instr 1 = j
      · subst h1; rw [a1]; exact (call.hacc 1 (by omega)).symm
      by_cases h3 : idxOf instr 3 = j
      · subst h3; rw [a3]; exact (call.hacc 3 (by omega)).symm
      rw [writeBack_other j _ fun m hm => ?_, e]
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
      · exact Ne.symm h₀
      · exact h1
      · exact Ne.symm h₁
      · exact h3
    · show (writeBack _ _ _ _ _).keys = _
      rw [(writeBack_keys _ _ _ _ _).1, e]
  | @close acc key p elf rc units rules =>
    have run := (closeStep_discharged p sat rules free push noSysvar).runs
    simp only at run
    rw [run]
    obtain ⟨l₀, l₁⟩ := closeStep_lamports p.kind sat
    have count := p.count
    have k : w kindW ≠ 1#64 := by rw [p.kind]; decide
    have ne := fresh_distinct p.fresh 0 1 (by omega) (by omega)
    have h₀ : ({ t₁ with returnData := {} } : TxnCtx).accounts[idxOf instr 0]? = some (acc 0) := by
      rw [e]; exact p.hacc 0 (by omega)
    have h₁ : ({ t₁ with returnData := {} } : TxnCtx).accounts[idxOf instr 1]? = some (acc 1) := by
      rw [e]; exact p.hacc 1 (by omega)
    have at_ := Path.closedTable_get h₀ h₁ ne
    exact {
      ok := rfl
      srcLamports := by
        show ((Path.closedTable _ _ _ _).accounts[_]?.map _) = _
        rw [at_, ite_eq_right (Ne.symm ne), ite_eq_left rfl, l₀]; rfl
      dstLamports := by
        show ((Path.closedTable _ _ _ _).accounts[_]?.map _) = _
        rw [at_, ite_eq_left rfl, l₁, ← p.lam₀, ← p.lam₁]; rfl
      srcBalance := fun h => absurd h k
      dstBalance := fun h => absurd h k
      others := fun j n₀ n₁ => by
        show (Path.closedTable _ _ _ _).accounts[_]? = _
        rw [at_, ite_eq_right (Ne.symm n₁), ite_eq_right (Ne.symm n₀), e]
      keys := by rw [e]; rfl
      stack := rfl }

/-- The same for a transaction's own instruction: `Svm.executeTopLevel` is `executeInstrN` at the full depth. -/
theorem step_is_topLevel {env : ExecEnv} {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w)
    {t t₁ : TxnCtx} {instr : InstrInfo} {cu src dst index : Nat} (stack : t.stack = [])
    (r : SentAs env w (t.beginTopLevel instr index) instr cu src dst)
    (push : (t.beginTopLevel instr index).push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    Settles w (t.beginTopLevel instr index) src dst (executeTopLevel env t instr cu index) := by
  have h := step_is_execution sat r 4 push noSysvar
  have e : executeTopLevel env t instr cu index = executeInstrN (4 + 1) env (t.beginTopLevel instr index) instr cu := by
    show executeInstrN (maxInstructionStackDepth - (t.beginTopLevel instr index).stack.length) _ _ _ _ = _
    rw [show (t.beginTopLevel instr index).stack = [] from stack]; rfl
  rw [e]; exact h

/-! ## The fee -/

/-- The port words of a fee: the payer's account before the transaction, and what the transaction pays. -/
structure FeePorts (w : Nat → BitVec 64) (payer : Account) (fee : Nat) : Prop where
  kind : w kindW = 4#64
  amount : fee = (w amountW).toNat
  lamports : payer.lamports = (w srcLampPreW).toNat
  owner : ∀ i, i < 4 → Trjitt.Sbpf.readU64LE payer.owner.bytes (8 * i) = U (w (srcProgW + i))
  /-- The payer is not a nonce account. -/
  plain : payer.data.size = 0
  /-- The payer holds something: the runtime charges no empty account. -/
  live : payer.lamports ≠ 0

/-- **A fee step is the runtime's charge**: `Svm.validateFeePayer` accepts the payer and leaves it the step's balance,
which `Svm.executeAdmitted` starts the instructions from, whatever becomes of them. `rent`: the payer's rent state may
make the change (`Svm.staticRentTransitionAllowed`), which the bank's rent decides. -/
theorem feeStep_charges {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) {payer : Account} {fee : Nat}
    (p : FeePorts w payer fee) (bank : Bank) (rent : RentSysvar)
    (allowed : staticRentTransitionAllowed rent payer.lamports (payer.lamports - fee) payer.data.size
      (bank.features.active .relax_post_exec_min_balance_check) = true) :
    validateFeePayer bank rent payer fee = .ok (w srcLampPostW).toNat ∧ (w srcLampPostW).toNat + fee = payer.lamports := by
  have S := partialConservationRows_sound sat
  have k1 : w kindW ≠ 1#64 := by rw [p.kind]; decide
  have debit := S.srcLamports
  simp only [lampOut, p.kind, show ¬ (4#64 = 0#64) by decide, show ¬ (4#64 = 1#64) by decide,
    show ¬ (4#64 = 2#64) by decide, false_and, or_false, ite_false, ite_true, ← p.amount, ← p.lamports] at debit
  have owned : payer.owner = Pubkey.systemProgram := by
    apply pubkey_of_words
    intro i hi
    rw [p.owner i hi, is4_at (S.program.2.1 (.inr p.kind)) i hi]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, debit⟩
  have funds : ¬ (fee > payer.lamports - 0) := by omega
  simp only [validateFeePayer, p.live, owned, p.plain, ite_true, ite_false, ne_eq, not_true_eq_false]
  rw [p.plain] at allowed
  simp only [allowed, Nat.sub_zero, show ¬ (0 > payer.lamports) by omega, show ¬ (fee > payer.lamports) by omega,
    decide_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ite_false]
  congr 1; omega

end SolanaLift.PartialConservation

#assert_std_axioms SolanaLift.PartialConservation.step_is_execution SolanaLift.PartialConservation.step_is_topLevel
  SolanaLift.PartialConservation.feeStep_charges
