-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Child
import SolanaLift.Refine.SystemTransfer
import SolanaLift.Refine.DataLeaf
import SolanaLift.Refine.Instruction
import PanZk.ZkLean.VkRefinement

/-!
# What answers for a callee

A `Callee` is one instruction the runtime is asked to execute and what came of it. `Discharged` says the
runtime's executor gives exactly that, established in one of three ways, chosen for each callee:

* `system`: the System program's Transfer, whose step is a theorem about the runtime.
* `admitted`: the program's effect is a canonical program's (`CanonProg`, tied to the instruction by a
  `Meaning`), and a circuit admitted for that program by a proof of `VkAdmits` is satisfied.
  `systemMeaning` is one: a System transfer is a debit.
* `bytecode`: what the deployed bytecode does, from a run of the word machine with its own invocations
  joined (`bpfExecute_of_tape`), or with no run from a satisfied circuit proved equal to the bytecode
  (`tokenTransfer_discharged`, SPL Token's Transfer).

`Discharged.runs` turns each into `Svm.executeInstrN`, push, pop and lamport balance included, and
`Callee.answers` is the hypothesis `runRec_refines` has for each record of a caller's tape.
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt Svm

set_option autoImplicit false

deriving instance DecidableEq for Account, InstrAccount, InstrInfo, ReturnData, InstrFrame, TraceEntry, TxnCtx

structure Callee where
  /-- The transaction with the instruction in its trace, before it is pushed. -/
  txn : TxnCtx
  instr : InstrInfo
  cu : Nat
  out : InstrOutcome

/-- The executor that knows the one callee. -/
def Callee.answer (c : Callee) : Invoker := fun t i cu =>
  if t = c.txn ∧ i = c.instr ∧ cu = c.cu then c.out
  else { txn := t, cu, result := .fail .unsupportedProgramId }

theorem Callee.answers {c : Callee} {invoke : Invoker} (h : invoke c.txn c.instr c.cu = c.out) :
    Sim.Answers c.answer invoke := by
  intro t i cu ok
  unfold Callee.answer at ok ⊢
  split at ok
  · rename_i e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [h, ite_eq_left ⟨rfl, rfl, rfl⟩]
  · cases ok

/-! ## Push, dispatch, pop -/

/-- An instruction that pushes (so the stack has room, the program is no reentered one and the caller's
lamports balance), runs, and pops with its own lamports balanced. -/
theorem executeInstrN_of_dispatch {free : Nat} {env : ExecEnv} {t t₁ t₂ : TxnCtx} {instr : InstrInfo} {cu : Nat}
    {o : InstrOutcome} (push : t.push instr = .ok t₁)
    (run : dispatch (executeInstrN free env) env t₁ instr cu = o) (ok : o.result = .ok ())
    (pop : o.txn.pop = (t₂, .ok ())) :
    executeInstrN (free + 1) env t instr cu = { o with txn := t₂ } := by
  rw [executeInstrN, push]
  simp only [run, pop, ok]

/-- What a successful push leaves, when the transaction does not name the instructions sysvar. -/
theorem push_spec {t t₁ : TxnCtx} {instr : InstrInfo} (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    t₁ = { t with stack := { instr, startLamports := t.instrLamports instr } :: t.stack } := by
  have mark : ∀ (x : TxnCtx) n, x.keys = t.keys → x.markCurrentInstr n = x := by
    intro x n h
    unfold TxnCtx.markCurrentInstr
    rw [h, noSysvar]
  unfold TxnCtx.push at push
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at push
  repeat' split at push
  all_goals first
    | cases push; done
    | (injection push with push; exact push.symm.trans (mark _ _ rfl))

/-- An instruction whose dispatch leaves the stack as it was and its accounts' lamports the same sum pops. -/
theorem pop_spec {t t₁ t₂ : TxnCtx} {instr : InstrInfo} (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) (stack : t₂.stack = t₁.stack)
    (lam : t₂.instrLamports instr = t.instrLamports instr) :
    t₂.pop = ({ t₂ with stack := t.stack }, .ok ()) := by
  rw [push_spec push noSysvar] at stack
  unfold TxnCtx.pop
  rw [stack]
  simp [lam]

/-- An instruction with a dispatch known on its pushed transaction. -/
theorem executeInstrN_pushed {free : Nat} {env : ExecEnv} {t t₁ : TxnCtx} {instr : InstrInfo} {cu : Nat}
    {o : InstrOutcome} (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (run : dispatch (executeInstrN free env) env t₁ instr cu = o) (ok : o.result = .ok ())
    (stack : o.txn.stack = t₁.stack) (lam : o.txn.instrLamports instr = t.instrLamports instr) :
    executeInstrN (free + 1) env t instr cu = { o with txn := { o.txn with stack := t.stack } } :=
  executeInstrN_of_dispatch push run ok (pop_spec push noSysvar stack lam)

/-! ## Built-in programs -/

section
open SolanaLift.Refine

/-- A System transfer an instruction asks for, on the accounts `t` holds. -/
structure SystemAsk (t : TxnCtx) (instr : InstrInfo) (amt : Nat) (a₀ a₁ : Account) : Prop where
  dec : System.decode instr.data = some (.transfer amt)
  count : instr.accounts.size = 2
  prog : t.programKey? instr = some Pubkey.systemProgram
  native : ∃ p, t.accounts[instr.programIdx]? = some p ∧ p.owner = Pubkey.nativeLoader
  signer : (instr.accounts.getD 0 default).isSigner = true
  w₀ : (instr.accounts.getD 0 default).isWritable = true
  w₁ : (instr.accounts.getD 1 default).isWritable = true
  acc₀ : t.accounts[idxOf instr 0]? = some a₀
  acc₁ : t.accounts[idxOf instr 1]? = some a₁
  ne : idxOf instr 0 ≠ idxOf instr 1
  empty : a₀.data.size = 0
  owned : a₀.owner = Pubkey.systemProgram
  fits : a₁.lamports + amt < 2 ^ 64

/-- ... which the source can pay. -/
structure SystemTransfer (t : TxnCtx) (instr : InstrInfo) (amt : Nat) (a₀ a₁ : Account) : Prop
    extends SystemAsk t instr amt a₀ a₁ where
  funds : amt ≤ a₀.lamports

/-- The two balances moved, the return data cleared. -/
def moved (t : TxnCtx) (instr : InstrInfo) (a₀ a₁ : Account) (from' to' : Nat) : TxnCtx :=
  ({ t with returnData := {} } : TxnCtx).setAccount (idxOf instr 0) { a₀ with lamports := from' }
    |>.setAccount (idxOf instr 1) { a₁ with lamports := to' }

theorem SystemAsk.congr {t t' : TxnCtx} {instr : InstrInfo} {amt : Nat} {a₀ a₁ : Account}
    (h : SystemAsk t instr amt a₀ a₁) (ha : t'.accounts = t.accounts) (hk : t'.keys = t.keys) :
    SystemAsk t' instr amt a₀ a₁ :=
  { h with
    prog := by have := h.prog; unfold TxnCtx.programKey? at this ⊢; rw [hk]; exact this
    native := by rw [ha]; exact h.native
    acc₀ := by rw [ha]; exact h.acc₀
    acc₁ := by rw [ha]; exact h.acc₁ }

theorem SystemTransfer.dispatch {t : TxnCtx} {instr : InstrInfo} {amt : Nat} {a₀ a₁ : Account}
    (h : SystemTransfer t instr amt a₀ a₁) (invoke : Invoker) (env : ExecEnv) {cu : Nat}
    (hcu : System.computeUnits ≤ cu) :
    Svm.dispatch invoke env t instr cu =
      ⟨moved t instr a₀ a₁ (a₀.lamports - amt) (a₁.lamports + amt), cu - System.computeUnits, .ok ()⟩ := by
  obtain ⟨p, hp, howner⟩ := h.native
  have exec := systemTransfer_execute (t := { t with returnData := {} }) (sysEnv env) instr h.dec h.count h.prog
    h.signer h.w₀ h.w₁ h.acc₀ h.acc₁ h.ne h.empty h.owned h.funds h.fits
  have enough : ¬ System.computeUnits > cu := Nat.not_lt.2 hcu
  simp [Svm.dispatch, h.prog, hp, system_not_precompile, howner, system_not_loader,
    system_ne_computeBudget, consumeCu, enough]
  erw [exec]
  rfl

theorem moved_lamports {t : TxnCtx} {instr : InstrInfo} {a₀ a₁ : Account} {x y : Nat}
    (count : instr.accounts.size = 2) (acc₀ : t.accounts[idxOf instr 0]? = some a₀)
    (acc₁ : t.accounts[idxOf instr 1]? = some a₁) (ne : idxOf instr 0 ≠ idxOf instr 1)
    (sum : x + y = a₀.lamports + a₁.lamports) :
    (moved t instr a₀ a₁ x y).instrLamports instr = t.instrLamports instr := by
  have acc₀' : ({ t with returnData := {} } : TxnCtx).accounts[idxOf instr 0]? = some a₀ := acc₀
  have acc₁' : (({ t with returnData := {} } : TxnCtx).setAccount (idxOf instr 0)
      { a₀ with lamports := x }).accounts[idxOf instr 1]? = some a₁ := by
    rw [setAccount_get _ acc₀', ite_eq_right ne]; exact acc₁
  unfold moved
  rw [instrLamports_two _ instr count ne, instrLamports_two t instr count ne,
    setAccount_get _ acc₁', setAccount_get _ acc₁', setAccount_get _ acc₀', acc₀, acc₁]
  simp only [Ne.symm ne, ite_true, ite_false, Option.map_some, Option.getD_some]
  omega

/-- **An invoked System transfer.** -/
theorem systemTransfer_runs {t t₁ : TxnCtx} {instr : InstrInfo} {amt : Nat} {a₀ a₁ : Account}
    (h : SystemTransfer t instr amt a₀ a₁) (env : ExecEnv) (free : Nat) {cu : Nat}
    (hcu : System.computeUnits ≤ cu) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    executeInstrN (free + 1) env t instr cu =
      ⟨moved t instr a₀ a₁ (a₀.lamports - amt) (a₁.lamports + amt), cu - System.computeUnits, .ok ()⟩ := by
  have e := push_spec push noSysvar
  have h' : SystemTransfer t₁ instr amt a₀ a₁ := { h.toSystemAsk.congr (by rw [e]) (by rw [e]) with funds := h.funds }
  have fund := h.funds
  rw [executeInstrN_pushed push noSysvar (h'.dispatch _ env hcu) rfl rfl
    (by
      show (moved t₁ instr a₀ a₁ _ _).instrLamports instr = _
      rw [moved_lamports h'.count h'.acc₀ h'.acc₁ h'.ne (by omega), e]; rfl)]
  rw [e]; rfl

end

/-! ## Admitted circuits -/

section
open PanZk.ZkLean.VkRefinement (CanonProg CircuitDesc Claim CircuitSat ExecCanon VkAdmits)

/-- What a canonical program says about an instruction of an on-chain program: on the instructions `here`
holds of, the runtime's dispatch succeeds with the accounts `after` makes of the canonical program's
output on `input`, for `units`. -/
structure Meaning (env : ExecEnv) (prog : CanonProg) where
  here : TxnCtx → InstrInfo → Prop
  input : TxnCtx → InstrInfo → Nat
  units : Nat
  after : TxnCtx → InstrInfo → Nat → TxnCtx
  runs : ∀ (invoke : Invoker) (t : TxnCtx) (instr : InstrInfo) (cu out : Nat), here t instr → units ≤ cu →
    ExecCanon prog (input t instr) = some out →
    dispatch invoke env t instr cu = ⟨after t instr out, cu - units, .ok ()⟩
  stack : ∀ t instr out, (after t instr out).stack = t.stack
  lamports : ∀ t instr out, here t instr → ExecCanon prog (input t instr) = some out →
    (after t instr out).instrLamports instr = t.instrLamports instr

/-- An admitted circuit's satisfying assignment is the program's output. -/
theorem admitted_output {prog : CanonProg} {vk : CircuitDesc} (h : VkAdmits (.mk prog vk)) {input out : Nat}
    {wit : Nat → Nat → Nat} (sat : CircuitSat vk input out wit) : ExecCanon prog input = some out := by
  obtain ⟨sound, -⟩ := h
  exact sound input out wit sat

/-- **A callee whose circuit is admitted.** -/
theorem admitted_runs {env : ExecEnv} {prog : CanonProg} (m : Meaning env prog) {vk : CircuitDesc}
    (adm : VkAdmits (.mk prog vk)) {t t₁ : TxnCtx} {instr : InstrInfo} {cu out free : Nat}
    {wit : Nat → Nat → Nat} (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) (here : m.here t₁ instr)
    (hcu : m.units ≤ cu) (sat : CircuitSat vk (m.input t₁ instr) out wit) :
    executeInstrN (free + 1) env t instr cu =
      ⟨{ m.after t₁ instr out with stack := t.stack }, cu - m.units, .ok ()⟩ := by
  have ran := admitted_output adm sat
  refine executeInstrN_pushed push noSysvar (m.runs _ t₁ instr cu out here hcu ran) rfl (m.stack _ _ _) ?_
  rw [show (InstrOutcome.mk (m.after t₁ instr out) (cu - m.units) (.ok ())).txn = m.after t₁ instr out from rfl,
    m.lamports t₁ instr out here ran, push_spec push noSysvar]
  rfl

end

section
open PanZk.ZkLean.VkRefinement

/-- One debit of `amt`: `assert amt ≤ balance; balance := balance - amt`. -/
def debitOnce (amt : Nat) : CanonProg :=
  .mk (.loop (.lit (.succ .zero)) (.seq (.assertLe (.lit amt) (.reg .r0))
    (.set .r0 (.sub (.reg .r0) (.lit amt))))) (.reg .r0)

/-- Its circuit: `amt * 1 = w`, `w + out = balance`. -/
def debitOnceVk (amt : Nat) : CircuitDesc :=
  .mk (.succ .zero) (.cons (.mul (.lit amt) (.lit (.succ .zero)) (.wit .zero))
    (.cons (.add (.wit .zero) .out .inp) .nil))

theorem debitOnce_admitted (amt : Nat) : VkAdmits (.mk (debitOnce amt) (debitOnceVk amt)) :=
  Proofs.debit_admitted (.succ .zero) amt

theorem add_eq (a : Nat) : ∀ b, PanZk.ZkLean.VkRefinement.add a b = a + b
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (add_eq a b)

theorem mul_one_eq (a : Nat) : PanZk.ZkLean.VkRefinement.mul a (.succ .zero) = a := by
  show PanZk.ZkLean.VkRefinement.add .zero a = a
  rw [add_eq]; exact Nat.zero_add a

theorem debitOnce_out {amt bal out : Nat} (h : ExecCanon (debitOnce amt) bal = some out) :
    amt + out = bal := by
  have := Proofs.debit_exec_inv (.succ .zero) amt bal out h
  rwa [mul_one_eq, add_eq] at this

/-- The source's balance decides a System transfer of `amt`: the canonical program is one debit of it, and
the destination takes what the debit gave up. -/
def systemMeaning (env : ExecEnv) (amt : Nat) : Meaning env (debitOnce amt) where
  here t instr := ∃ a₀ a₁, SystemAsk t instr amt a₀ a₁
  input t instr := (t.accounts.getD (Refine.idxOf instr 0) default).lamports
  units := System.computeUnits
  after t instr out := moved t instr (t.accounts.getD (Refine.idxOf instr 0) default)
    (t.accounts.getD (Refine.idxOf instr 1) default) out
    ((t.accounts.getD (Refine.idxOf instr 1) default).lamports + amt)
  runs invoke t instr cu out := by
    rintro ⟨a₀, a₁, h⟩ hcu ran
    have e₀ : t.accounts.getD (Refine.idxOf instr 0) default = a₀ := by
      rw [Array.getD_eq_getD_getElem?, h.acc₀]; rfl
    have e₁ : t.accounts.getD (Refine.idxOf instr 1) default = a₁ := by
      rw [Array.getD_eq_getD_getElem?, h.acc₁]; rfl
    rw [e₀] at ran
    have sum := debitOnce_out ran
    have full : SystemTransfer t instr amt a₀ a₁ := { h with funds := by omega }
    rw [full.dispatch invoke env hcu, e₀, e₁, show a₀.lamports - amt = out by omega]
  stack _ _ _ := rfl
  lamports t instr out := by
    rintro ⟨a₀, a₁, h⟩ ran
    have e₀ : t.accounts.getD (Refine.idxOf instr 0) default = a₀ := by
      rw [Array.getD_eq_getD_getElem?, h.acc₀]; rfl
    have e₁ : t.accounts.getD (Refine.idxOf instr 1) default = a₁ := by
      rw [Array.getD_eq_getD_getElem?, h.acc₁]; rfl
    rw [e₀] at ran
    have sum := debitOnce_out ran
    rw [e₀, e₁]
    exact moved_lamports h.count h.acc₀ h.acc₁ h.ne (by omega)

end

/-! ## The three ways -/

open PanZk.ZkLean.VkRefinement (CanonProg CircuitDesc CircuitSat VkAdmits) in
/-- How a callee was established, for an executor with `free` stack slots below it. -/
inductive Discharged (env : ExecEnv) (free : Nat) : Callee → Prop where
  /-- The System program's Transfer. Nothing was run. -/
  | system {t t₁ : TxnCtx} {instr : InstrInfo} {amt cu : Nat} {a₀ a₁ : Account}
      (h : SystemTransfer t instr amt a₀ a₁) (hcu : System.computeUnits ≤ cu) (push : t.push instr = .ok t₁)
      (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
      Discharged env free ⟨t, instr, cu,
        ⟨moved t instr a₀ a₁ (a₀.lamports - amt) (a₁.lamports + amt), cu - System.computeUnits, .ok ()⟩⟩
  /-- A satisfied circuit, admitted for the canonical program that gives the instruction its meaning. -/
  | admitted {prog : CanonProg} (m : Meaning env prog) {vk : CircuitDesc} (adm : VkAdmits (.mk prog vk))
      {t t₁ : TxnCtx} {instr : InstrInfo} {cu out : Nat} {wit : Nat → Nat → Nat}
      (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
      (here : m.here t₁ instr) (hcu : m.units ≤ cu) (sat : CircuitSat vk (m.input t₁ instr) out wit) :
      Discharged env free
        ⟨t, instr, cu, ⟨{ m.after t₁ instr out with stack := t.stack }, cu - m.units, .ok ()⟩⟩
  /-- What the deployed bytecode does: from a run of the word machine (`bpfExecute_of_tape`), or with no
  run at all from a satisfied circuit proved equal to the bytecode (`Refine.transfer_bpfExecute`). -/
  | bytecode {elf : ByteArray} (rc : Refine.RuntimeCertificate env.features elf) {t t₁ : TxnCtx}
      {instr : InstrInfo} {pk : Pubkey} {cu : Nat} {o : InstrOutcome} (push : t.push instr = .ok t₁)
      (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
      (prog : t₁.programKey? instr = some pk) (plain : precompiles.contains pk = false)
      (dep : Refine.Deployed env t₁ instr elf)
      (run : bpfExecute (executeInstrN free env) env { t₁ with returnData := {} } instr cu
        ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false = o)
      (ok : o.result = .ok ()) (stack : o.txn.stack = t₁.stack)
      (lam : o.txn.instrLamports instr = t.instrLamports instr) :
      Discharged env free ⟨t, instr, cu, { o with txn := { o.txn with stack := t.stack } }⟩

theorem Discharged.runs {env : ExecEnv} {free : Nat} {c : Callee} (h : Discharged env free c) :
    executeInstrN (free + 1) env c.txn c.instr c.cu = c.out := by
  cases h with
  | system h hcu push noSysvar => exact systemTransfer_runs h env free hcu push noSysvar
  | admitted m adm push noSysvar here hcu sat => exact admitted_runs m adm push noSysvar here hcu sat
  | bytecode rc push noSysvar prog plain dep run ok stack lam =>
    exact executeInstrN_pushed push noSysvar
      ((Refine.dispatch_deployed _ env rc prog plain dep _).trans run) ok stack lam

/-- **A discharged callee answers for the runtime's executor.** -/
theorem Discharged.answers {env : ExecEnv} {free : Nat} {c : Callee} (h : Discharged env free c) :
    Sim.Answers c.answer (executeInstrN (free + 1) env) := Callee.answers h.runs

/-- **A discharged callee leaves the instruction stack as it was.** -/
theorem Discharged.keeps {env : ExecEnv} {free : Nat} {c : Callee} (h : Discharged env free c) : KeepsStack c.answer := by
  intro t i cu ok
  unfold Callee.answer at ok ⊢
  split at ok
  · rename_i e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
    cases h <;> rfl
  · cases ok

section
open SolanaLift.Refine Trjitt.Decompile SolanaLift.Transfer PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

/-- **An invoked transfer of the deployed SPL Token bytecode is discharged by a satisfied Transfer
circuit**, with no run: the accounts before and after are the ones the circuit's words state, and the units
are the bytecode's. -/
theorem tokenTransfer_discharged {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (env : ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (tc : SplToken.Certificate elf)
    {t t₁ : TxnCtx} {instr : InstrInfo} {pk k₀ k₁ k₂ : Pubkey} {a₀ a₁ a₂ : Account} {n : UInt64}
    (prog : t.programKey? instr = some pk) (dep : Deployed env t instr elf)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules t instr pk a₂) (free cu : Nat) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : heapCost env.heapSize + 76 ≤ cu)
    (hvas : (SerializeCfg.ofFeatures env.features).vasAdjust = false) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    ∃ B' : ByteArray,
      Discharged env free ⟨t, instr, cu,
        ⟨{ writeBack { t₁ with returnData := {} } instr B' (transferAcc a₀ a₁ a₂) instr.accounts.size with
            stack := t.stack }, cu - heapCost env.heapSize - 76, .ok ()⟩⟩ ∧
      AccountWords k₀ { a₀ with data := recordData B' 8 165 } (view tt x) srcW ∧
      AccountWords k₁ { a₁ with data := recordData B' 10512 165 } (view tt x) dstW ∧
      recordData B' (recOff (transferAcc a₀ a₁ a₂) 2) a₂.data.size = a₂.data := by
  have e := push_spec push noSysvar
  have ha : ({ t₁ with returnData := {} } : TxnCtx).accounts = t.accounts := by rw [e]
  have hk : ({ t₁ with returnData := {} } : TxnCtx).keys = t.keys := by rw [e]
  have hz : ({ t₁ with returnData := {} } : TxnCtx).resizeDelta = t.resizeDelta := by rw [e]
  have prog₁ : t₁.programKey? instr = some pk := by
    rw [e]; exact prog
  have call' := call.of_accounts ha hk
  obtain ⟨B', hrun, h₀, h₁, -, h₂⟩ := transfer_bpfExecute rel (executeInstrN free env) env rc tc
    (t := { t₁ with returnData := {} }) prog₁ call' src dst
    { rules with growth := by rw [hz]; exact rules.growth } cu hcu heap heapMax budget hvas
  have plain : precompiles.contains pk = false := by rw [rules.program]; decide
  have count := call.count
  refine ⟨B', .bytecode rc push noSysvar prog₁ plain (dep.congr (by rw [e]) (by rw [e])) hrun rfl
    (writeBack_stack _ _ _ _ _) ?_, h₀, h₁, h₂⟩
  refine instrLamports_congr instr fun j => ?_
  have hacc : ∀ i, i < instr.accounts.size →
      ({ t₁ with returnData := {} } : TxnCtx).accounts[idxOf instr i]? = some (transferAcc a₀ a₁ a₂ i) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact call'.acc₀
    · exact call'.acc₁
    · exact call'.acc₂
  have := writeBack_lamports (buf := B') hacc
    (fresh_distinct fun i hi => call.fresh i (by omega)) _ (Nat.le_refl _) j
  exact this.trans (by rw [ha])

end

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.Discharged.answers SolanaLift.Cpi.tokenTransfer_discharged
  SolanaLift.Cpi.systemMeaning
