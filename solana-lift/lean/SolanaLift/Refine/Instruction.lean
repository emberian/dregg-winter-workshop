import SolanaLift.Refine.Account

/-!
# From `bpfExecute` to a top-level instruction

`Svm.executeTopLevel` records the instruction in the trace, pushes it on the
instruction stack, dispatches on the program's loader, pops, and checks that
the instruction left the lamports of its accounts balanced. This file walks
that path for a program held in a BPFLoader2 account whose bytes a
`RuntimeCertificate` certifies:

* `dispatch_certified`: `Svm.dispatch` is `Svm.bpfExecute` of the certified
  program on the transaction with its return data cleared;
* `executeTopLevel_of_dispatch`: a top-level instruction whose dispatch
  succeeds, keeps the stack and the lamports of its accounts, succeeds with
  the stack popped. Program-independent;
* `transfer_executeTopLevel`: a step of the Transfer circuit is
  `Svm.executeTopLevel` of the instruction, and the leaf's published effect
  is the change it makes to the account table.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## The loader path -/

theorem bpfLoader_ne_upgradeable : Svm.Pubkey.bpfLoader ≠ Svm.Pubkey.bpfLoaderUpgradeable := by
  decide

theorem bpfLoader_ne_native : Svm.Pubkey.bpfLoader ≠ Svm.Pubkey.nativeLoader := by decide

theorem bpfLoader_ne_deprecated : Svm.Pubkey.bpfLoader ≠ Svm.Pubkey.bpfLoaderDeprecated := by
  decide

theorem bpfLoaders_bpfLoader : Svm.bpfLoaders.contains Svm.Pubkey.bpfLoader = true := by decide

theorem token_not_precompile : Svm.precompiles.contains Svm.Pubkey.tokenProgram = false := by
  decide

/-- The program account of a certified BPFLoader2 program: owned by that
    loader, holding the certified bytes.

    Discharged by: the bank's account at the program's address. -/
structure ProgramAccount (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (elf : ByteArray) : Prop where
  account : ∃ p, t.accounts[instr.programIdx]? = some p ∧ p.owner = Svm.Pubkey.bpfLoader ∧
    p.data = elf

/-- **Dispatch runs the certified program.** For a program in a BPFLoader2
    account whose key is not a precompile, `Svm.dispatch` is `Svm.bpfExecute`
    of the certified program, on the transaction with its return data
    cleared. -/
theorem dispatch_certified (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk : Svm.Pubkey} (prog : t.programKey? instr = some pk)
    (plain : Svm.precompiles.contains pk = false) (pa : ProgramAccount t instr elf) (cu : Nat) :
    Svm.dispatch invoke env t instr cu =
      Svm.bpfExecute invoke env { t with returnData := {} } instr cu
        ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false := by
  obtain ⟨p, hp, howner, hdata⟩ := pa.account
  have prog' : Svm.TxnCtx.programKey? { t with returnData := {} } instr = some pk := prog
  have ready : Svm.readyProgram env.features p =
      some ⟨rc.loaded, rc.loaded.toProgram env.features⟩ := by
    simp [Svm.readyProgram, Svm.loadProgram, howner, hdata, bpfLoader_ne_upgradeable, rc.load,
      rc.valid, Except.toOption]
  have image : Svm.ExecEnv.bpfImage? env { t with returnData := {} } p = some p := by
    simp [Svm.ExecEnv.bpfImage?, howner, bpfLoader_ne_upgradeable]
  have loader : Svm.bpfLoaderExecute invoke env { t with returnData := {} } instr cu =
      Svm.bpfExecute invoke env { t with returnData := {} } instr cu
        ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false := by
    simp [Svm.bpfLoaderExecute, prog', hp, howner, bpfLoader_ne_native,
      bpfLoader_ne_deprecated, image, Svm.executeImage, ready]
  have plain' : pk ∉ Svm.precompiles := by simpa using plain
  have mem : Svm.Pubkey.bpfLoader ∈ Svm.bpfLoaders := by decide
  simp [Svm.dispatch, prog, hp, plain', howner, bpfLoader_ne_native, mem, loader]

/-! ## Push, pop and the lamport balance -/

/-- The transaction as `executeTopLevel` hands it to dispatch: the
    instruction recorded in the trace and alone on the stack. -/
def pushed (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (index : Nat) : Svm.TxnCtx :=
  { t with trace := t.trace.push { instr, stackHeight := 1 }, currentIdx := index,
           stack := [{ instr, startLamports := t.instrLamports instr }] }

/-- The sum of an instruction's account lamports depends on the account table
    only through the lamports. -/
theorem instrLamports_congr {t t' : Svm.TxnCtx} (instr : Svm.InstrInfo)
    (h : ∀ j : Nat, (t'.accounts[j]?.map fun (x : Svm.Account) => x.lamports) =
      t.accounts[j]?.map fun (x : Svm.Account) => x.lamports) :
    t'.instrLamports instr = t.instrLamports instr := by
  simp only [Svm.TxnCtx.instrLamports, h]

/-- **A top-level instruction around a successful dispatch.** With an empty
    instruction stack, room in the trace and no instructions sysvar among the
    transaction's keys: if dispatch on the pushed transaction succeeds, leaves
    the stack as it was and the lamports of the instruction's accounts
    unchanged, then `Svm.executeTopLevel` succeeds with the same accounts and
    the stack popped.

    Discharged by: the transaction (a top-level instruction starts with an
    empty stack; its trace has fewer than 64 entries; its key list). -/
theorem executeTopLevel_of_dispatch (env : Svm.ExecEnv) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (cu index : Nat) (hstack : t.stack = []) (hkey : (t.programKey? instr).isSome = true)
    (htrace : t.trace.size < Svm.maxInstructionTraceLength)
    (hsys : t.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none) {t₂ : Svm.TxnCtx}
    {cu' : Nat}
    (hd : Svm.dispatch (Svm.executeInstrN 4 env) env (pushed t instr index) instr cu =
      ⟨t₂, cu', .ok ()⟩)
    (hst : t₂.stack = (pushed t instr index).stack)
    (hlam : t₂.instrLamports instr = t.instrLamports instr) :
    Svm.executeTopLevel env t instr cu index = ⟨{ t₂ with stack := [] }, cu', .ok ()⟩ := by
  have push : (t.beginTopLevel instr index).push instr = .ok (pushed t instr index) := by
    have hk : ¬ t.keys[instr.programIdx]? = none := by
      intro h
      rw [show t.programKey? instr = t.keys[instr.programIdx]? from rfl, h] at hkey
      cases hkey
    have tr : ¬ Svm.maxInstructionTraceLength < t.trace.size + 1 := by omega
    simp [Svm.TxnCtx.push, Svm.TxnCtx.programKey?, hk, Svm.TxnCtx.beginTopLevel, hstack, tr,
      Svm.TxnCtx.markCurrentInstr, hsys, pushed, Svm.maxInstructionStackDepth]
    rfl
  show Svm.executeInstrN (Svm.maxInstructionStackDepth - (t.beginTopLevel instr index).stack.length)
    env (t.beginTopLevel instr index) instr cu = _
  rw [show (t.beginTopLevel instr index).stack = [] from hstack,
    show Svm.maxInstructionStackDepth - ([] : List Svm.InstrFrame).length = 4 + 1 from rfl,
    Svm.executeInstrN, push]
  simp only [hd]
  have pop : t₂.pop = ({ t₂ with stack := [] }, .ok ()) := by
    simp [Svm.TxnCtx.pop, hst, pushed, hlam]
  rw [pop]

/-! ## The Transfer instruction at the top level -/

/-- What a top-level instruction finds: an empty instruction stack, room in
    the trace, and no instructions sysvar among the transaction's keys (so
    pushing the instruction rewrites no account).

    Discharged by: the transaction loop (`Svm.runInstructions` starts each
    instruction on the empty stack) and the transaction's key list. -/
structure TopLevel (t : Svm.TxnCtx) : Prop where
  stack : t.stack = []
  trace : t.trace.size < Svm.maxInstructionTraceLength
  noSysvar : t.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none

/-- The transaction after the top-level Transfer: the two data fields
    replaced, the instruction in the trace, the return data cleared. -/
def afterTransfer (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (index : Nat) (a₀ a₁ : Svm.Account)
    (d₀ d₁ : ByteArray) : Svm.TxnCtx :=
  { transferred t instr a₀ a₁ d₀ d₁ with
    returnData := {}, trace := t.trace.push { instr, stackHeight := 1 }, currentIdx := index,
    stack := [] }

theorem setAccount_lamports {t : Svm.TxnCtx} {idx : Nat} {a v : Svm.Account}
    (hacc : t.accounts[idx]? = some a) (hv : v.lamports = a.lamports) (j : Nat) :
    ((t.setAccount idx v).accounts[j]?.map fun (x : Svm.Account) => x.lamports) =
      t.accounts[j]?.map fun (x : Svm.Account) => x.lamports := by
  rw [setAccount_get v hacc]
  split
  · rename_i h
    subst h
    rw [hacc]
    simp [hv]
  · rfl

/-- A `TransferCall` depends on the transaction only through its accounts
    and keys. -/
theorem TransferCall.of_accounts {t t' : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {w : Nat → Word} {n : UInt64}
    (ha : t'.accounts = t.accounts) (hk : t'.keys = t.keys)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ w n) :
    TransferCall t' instr k₀ k₁ k₂ a₀ a₁ a₂ w n :=
  { call with
    acc₀ := by rw [ha]; exact call.acc₀
    acc₁ := by rw [ha]; exact call.acc₁
    acc₂ := by rw [ha]; exact call.acc₂
    key₀ := by rw [hk]; exact call.key₀
    key₁ := by rw [hk]; exact call.key₁
    key₂ := by rw [hk]; exact call.key₂ }

set_option maxHeartbeats 1000000 in
/-- **A step of the Transfer circuit is `Svm.executeTopLevel` of the
    instruction.** For a step `(s, x, t)` of the registered relation and an
    owner `Transfer` whose accounts are the images of `s`, sent at the top
    level to the certified SPL Token program held in a BPFLoader2 account:
    the runtime records, pushes, dispatches, runs, reads back, pops and
    balances the instruction, and returns result ok, the meter less the heap
    cost and 76, and the account table with the source's and destination's
    data replaced. The leaf's published effect is those two changes. -/
theorem transfer_executeTopLevel {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (env : Svm.ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (tc : Decompile.SplToken.Certificate elf)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account}
    {n : UInt64} (prog : t.programKey? instr = some pk)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules t instr pk a₂) (pa : ProgramAccount t instr elf) (top : TopLevel t)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + 76 ≤ cu)
    (index : Nat) :
    ∃ d₀ d₁,
      Svm.executeTopLevel env t instr cu index =
        ⟨afterTransfer t instr index a₀ a₁ d₀ d₁, cu - Svm.heapCost env.heapSize - 76, .ok ()⟩ ∧
      effect s tt = ⟨[⟨keyOf k₀, some (ofSvm a₀), some (ofSvm { a₀ with data := d₀ })⟩,
        ⟨keyOf k₁, some (ofSvm a₁), some (ofSvm { a₁ with data := d₁ })⟩]⟩ ∧
      d₀.size = 165 ∧ d₁.size = 165 := by
  have call' : TransferCall { pushed t instr index with returnData := {} } instr k₀ k₁ k₂ a₀ a₁ a₂
      (view s x) n := TransferCall.of_accounts (t := t) rfl rfl call
  have rules' : TransferRules { pushed t instr index with returnData := {} } instr pk a₂ :=
    ⟨rules.writable₀, rules.writable₁, rules.program, rules.growth, rules.authLamports⟩
  obtain ⟨d₀, d₁, run, eff, sz₀, sz₁⟩ := transfer_effect rel (Svm.executeInstrN 4 env) env rc tc
    (t := { pushed t instr index with returnData := {} }) prog call' src dst rules' cu hcu heap
    heapMax budget
  have pa' : ProgramAccount (pushed t instr index) instr elf := ⟨pa.account⟩
  have hd := dispatch_certified (Svm.executeInstrN 4 env) env rc
    (t := pushed t instr index) prog (rules.program ▸ token_not_precompile) pa' cu
  rw [run] at hd
  refine ⟨d₀, d₁, ?_, eff, sz₀, sz₁⟩
  have count := call.count
  have ne₀₁ := fresh_ne instr.accounts 1 0 (by decide) (by omega) (call.fresh 1 (by decide))
  have acc₁ : (Svm.TxnCtx.setAccount { pushed t instr index with returnData := {} }
      (instr.accounts.getD 0 default).indexInTxn { a₀ with data := d₀ }).accounts[
        (instr.accounts.getD 1 default).indexInTxn]? = some a₁ := by
    rw [setAccount_get _ call'.acc₀, ite_eq_right ne₀₁]
    exact call.acc₁
  have key : (t.programKey? instr).isSome = true := by rw [prog]; rfl
  rw [executeTopLevel_of_dispatch env t instr cu index top.stack key top.trace top.noSysvar hd rfl
    (instrLamports_congr instr fun j => by
      unfold transferred
      rw [setAccount_lamports (v := { a₁ with data := d₁ }) acc₁ rfl,
        setAccount_lamports (v := { a₀ with data := d₀ }) call'.acc₀ rfl]
      rfl)]
  rfl

end SolanaLift.Refine
