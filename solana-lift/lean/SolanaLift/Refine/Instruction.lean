import SolanaLift.Refine.Account

/-!
# From `bpfExecute` to a top-level instruction

`Svm.executeTopLevel` records the instruction in the trace, pushes it on the
instruction stack, dispatches on the program's loader, pops, and checks that
the instruction left the lamports of its accounts balanced. This file walks
that path for a deployed program (`Deployed`: held in a BPFLoader2 account,
or in the program-data account of an upgradeable program) whose bytes a
`RuntimeCertificate` certifies:

* `dispatch_deployed`: `Svm.dispatch` is `Svm.bpfExecute` of the certified
  program on the transaction with its return data cleared;
* `executeTopLevel_of_dispatch`: a top-level instruction whose dispatch
  succeeds, keeps the stack and the lamports of its accounts, succeeds with
  the stack popped. Program-independent; `dataLeaf_executeTopLevel` is the
  certified-program leaf on it.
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

theorem upgradeable_ne_native : Svm.Pubkey.bpfLoaderUpgradeable ≠ Svm.Pubkey.nativeLoader := by decide

theorem upgradeable_ne_deprecated : Svm.Pubkey.bpfLoaderUpgradeable ≠ Svm.Pubkey.bpfLoaderDeprecated := by
  decide

/-- The program account of a deployed program whose ELF is `elf`: a BPFLoader2 account holding
    the ELF, or an upgradeable program whose program-data account was deployed before this slot
    and holds it after its metadata. Mainnet's SPL Token is the second since slot 419,472,000
    (SIMD-0266 installed the certified `spl_token.so` under the upgradeable loader).

    Discharged by: the bank's accounts at the program's address and its program data
    (`executableAccount_held` finds the latter). -/
inductive Deployed (env : Svm.ExecEnv) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (elf : ByteArray) :
    Prop where
  | v2 (p : Svm.Account) (hp : t.accounts[instr.programIdx]? = some p)
      (owner : p.owner = Svm.Pubkey.bpfLoader) (hdata : p.data = elf)
  | v3 (p pda : Svm.Account) (pd : Svm.Pubkey) (slot : Nat) (auth : Option Svm.Pubkey)
      (hp : t.accounts[instr.programIdx]? = some p) (owner : p.owner = Svm.Pubkey.bpfLoaderUpgradeable)
      (hprog : Svm.LoaderState.decode p.data = some (.program pd))
      (hpda : env.executableAccount t pd = some pda)
      (powner : pda.owner = Svm.Pubkey.bpfLoaderUpgradeable)
      (hmeta : Svm.programdataMetadataSize ≤ pda.data.size)
      (hdata : Svm.LoaderState.decode pda.data = some (.programData slot auth))
      (hslot : slot < env.slot)
      (helf : pda.data.extract Svm.programdataMetadataSize pda.data.size = elf)

/-- `Deployed` reads only the transaction's accounts and keys. -/
theorem Deployed.congr {env : Svm.ExecEnv} {t t' : Svm.TxnCtx} {instr : Svm.InstrInfo} {elf : ByteArray}
    (d : Deployed env t instr elf) (ha : t'.accounts = t.accounts) (hk : t'.keys = t.keys) :
    Deployed env t' instr elf := by
  cases d with
  | v2 p hp owner hdata => exact .v2 p (by rw [ha]; exact hp) owner hdata
  | v3 p pda pd slot auth hp owner hprog hpda powner hmeta hdata hslot helf =>
    exact .v3 p pda pd slot auth (by rw [ha]; exact hp) owner hprog
      (by simp only [Svm.ExecEnv.executableAccount, ha, hk]; exact hpda) powner hmeta hdata hslot helf

/-- **Dispatch runs the certified program.** For a deployed program whose key is not a
    precompile, `Svm.dispatch` is `Svm.bpfExecute` of the certified program on the transaction
    with its return data cleared. -/
theorem dispatch_deployed (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk : Svm.Pubkey} (prog : t.programKey? instr = some pk)
    (plain : Svm.precompiles.contains pk = false) (d : Deployed env t instr elf) (cu : Nat) :
    Svm.dispatch invoke env t instr cu =
      Svm.bpfExecute invoke env { t with returnData := {} } instr cu
        ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false := by
  have prog' : Svm.TxnCtx.programKey? { t with returnData := {} } instr = some pk := prog
  have plain' : pk ∉ Svm.precompiles := by simpa using plain
  cases d with
  | v2 p hp howner hdata =>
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
    have mem : Svm.Pubkey.bpfLoader ∈ Svm.bpfLoaders := by decide
    simp [Svm.dispatch, prog, hp, plain', howner, bpfLoader_ne_native, mem, loader]
  | v3 p pda pd slot auth hp owner hprog hpda powner hmeta hdata hslot helf =>
    have ready : Svm.readyProgram env.features pda =
        some ⟨rc.loaded, rc.loaded.toProgram env.features⟩ := by
      have hm : ¬ pda.data.size < Svm.programdataMetadataSize := by omega
      simp [Svm.readyProgram, Svm.loadProgram, powner, hm, hdata, helf, rc.load, rc.valid,
        Except.toOption]
    have hpda' : env.executableAccount { t with returnData := {} } pd = some pda := hpda
    have hm : ¬ pda.data.size < Svm.programdataMetadataSize := by omega
    have image : Svm.ExecEnv.bpfImage? env { t with returnData := {} } p = some pda := by
      simp [Svm.ExecEnv.bpfImage?, owner, hprog, hpda', hm, hdata, hslot]
    have loader : Svm.bpfLoaderExecute invoke env { t with returnData := {} } instr cu =
        Svm.bpfExecute invoke env { t with returnData := {} } instr cu
          ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false := by
      simp [Svm.bpfLoaderExecute, prog', hp, owner, upgradeable_ne_native,
        upgradeable_ne_deprecated, image, Svm.executeImage, ready]
    have mem : Svm.Pubkey.bpfLoaderUpgradeable ∈ Svm.bpfLoaders := by decide
    simp [Svm.dispatch, prog, hp, plain', owner, upgradeable_ne_native, mem, loader]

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

/-! ## The top level -/

/-- What a top-level instruction finds: an empty instruction stack, room in
    the trace, and no instructions sysvar among the transaction's keys (so
    pushing the instruction rewrites no account).

    Discharged by: the transaction loop (`Svm.runInstructions` starts each
    instruction on the empty stack) and the transaction's key list. -/
structure TopLevel (t : Svm.TxnCtx) : Prop where
  stack : t.stack = []
  trace : t.trace.size < Svm.maxInstructionTraceLength
  noSysvar : t.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none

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

end SolanaLift.Refine
