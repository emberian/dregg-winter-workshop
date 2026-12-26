-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.CpiBridge
import SolanaLift.SolanaSquaredRun
import SolanaLift.Layout.Same
import SolanaLift.Layout.Invoked

/-!
# Venue leaves and calls with directly mapped accounts

An implementation certificate belongs to an ELF and an instruction ABI. It must
give the whole successful effect on its domain, including the exact meter.
At a call we use it with the step extracted from the venue book.

For mapped callers the checker below walks the caller with Svm.step. It uses
the recorded callee answer at a CPI and never steps the child. It keeps the
runtime's region metadata, including shrinkage, growth and changed permissions.
A proof of the copied-input book alone cannot certify such a trace.
-/

namespace SolanaLift.Cpi
open Svm SolanaLift.Refine PanZk.Zkvm
open PanZk.Zkvm.ProofFission (Venue)
open PanZk.Zkvm.ProofFission.CpiBridge (Step)

set_option autoImplicit false

variable {S I R : Type} {E : Venue S I R} {env : ExecEnv} {elf : ByteArray}
  {rc : RuntimeCertificate env.features elf}

/-- A partial decoder restricts the implementation theorem to its proved domain.
The encoder specifies the complete returned table, including return data.
The cost includes heap setup. -/
structure VenueAbi (S I R : Type) where
  decode : TxnCtx → InstrInfo → Option (S × I)
  write : TxnCtx → InstrInfo → S → R → TxnCtx
  cost : S → I → Nat

def VenueAbi.out (a : VenueAbi S I R) (t : TxnCtx) (ix : InstrInfo) (cu : Nat)
    (s : S) (i : I) (q : S) (r : R) : InstrOutcome :=
  ⟨a.write t ix q r, cu - a.cost s i, .ok ()⟩

/-- Proved once per supported implementation. In particular, a theorem about
only the prices of successful swaps does not establish this contract. -/
structure ImplementsVenue (E : Venue S I R) (env : ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (a : VenueAbi S I R) : Prop where
  execute : ∀ (invoke : Invoker) (t : TxnCtx) (ix : InstrInfo) (cu : Nat) (s : S) (i : I),
    a.decode t ix = some (s, i) → E.Ok s → a.cost s i ≤ cu →
    let o := a.out t ix cu s i (E.step s i).1 (E.step s i).2
    bpfExecute invoke env t ix cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false = o ∧
      o.txn.stack = t.stack ∧ o.txn.instrLamports ix = t.instrLamports ix

/-- A venue step answers a pushed instruction. The ELF used in the implementation
theorem must be deployed at the invoked program, and the decoded pre-state and
order must be the ones in the proved row. -/
theorem fissionStep_discharged {a : VenueAbi S I R} (impl : ImplementsVenue E env rc a)
    {s q : S} {i : I} {r : R} (row : Step E s i q r)
    {t t₁ : TxnCtx} {ix : InstrInfo} {pk : Pubkey} {cu : Nat} (free : Nat)
    (push : t.push ix = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (prog : t.programKey? ix = some pk) (plain : precompiles.contains pk = false)
    (dep : Deployed env t ix elf) (read : a.decode { t₁ with returnData := {} } ix = some (s, i))
    (budget : a.cost s i ≤ cu) :
    Discharged env free ⟨t, ix, cu,
      ⟨{ a.write { t₁ with returnData := {} } ix q r with stack := t.stack }, cu - a.cost s i, .ok ()⟩⟩ := by
  have e := push_spec push noSysvar
  have run := impl.execute (executeInstrN free env) _ _ _ _ _ read row.valid budget
  rw [row.result] at run
  obtain ⟨ran, stack, lam⟩ := run
  have prog₁ : t₁.programKey? ix = some pk := by rw [e]; exact prog
  exact .bytecode rc push noSysvar prog₁ plain (dep.congr (by rw [e]) (by rw [e])) ran rfl stack
    (lam.trans (by rw [e]; rfl))

/-! ## A tracked invocation on the caller's real mapped memory -/

/-- On identical initial memory, the two executions agree everywhere, even
after resizing. The off-footprint case refers to one and the same old byte. -/
theorem Agree.from_same {K : Footprint} {m x y : Memory} (h : Agree K m m x y) : x = y := by
  have sh := h.shape
  have bytes : ∀ r, x.bytes r = y.bytes r := by
    intro r
    refine Cpi.ba_ext (sh.size r) fun i hi => ?_
    rcases (h.near r).byte i (by rwa [← sh.size]) with eq | ⟨_, _, left, right⟩
    · exact eq
    · exact right.trans left.symm
  have hin : x.input = y.input := by
    apply Array.ext_getElem?
    intro i
    have e1 := sh.at_ i
    have e2 := bytes (.input i)
    simp only [Memory.bytes] at e2
    cases hx : x.input[i]? with
    | none => cases hy : y.input[i]? with
      | none => rfl
      | some _ => simp [hx, hy] at e1
    | some u => cases hy : y.input[i]? with
      | none => simp [hx, hy] at e1
      | some v =>
        obtain ⟨uv, ud, ur, uw, uh⟩ := u
        obtain ⟨vv, vd, vr, vw, vh⟩ := v
        simp_all [meta_]
  have e1 := bytes .rodata; have e2 := bytes .stack; have e3 := bytes .heap; have e4 := sh.resize
  cases x; cases y
  simp only [Memory.bytes] at e1 e2 e3 hin e4
  subst e1 e2 e3 hin e4
  rfl

/-- The reference syscall preserves the caller's pc and frames. -/
def resumed (s u : SysState) : SysState :=
  ⟨⟨⟨u.vm.reg, s.vm.pc, s.vm.frames, u.vm.mem⟩, u.vm.cu⟩, u.ctx, s.memCfg⟩

theorem tracked_mapped {K : Footprint} {o invoke : Invoker} (ho : Sim.Answers o invoke)
    {abi : Sys.CpiAbi} {a b c d e : Nat} {s u : SysState}
    (h : exec (Tracked.invokeSignedCore K abi o a b c d e) s = (.ok (), u)) :
    exec (Sys.invokeSignedCore abi invoke a b c d e) s = (.ok (), resumed s u) := by
  have init : Rel K s s s s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, Agree.start (.refl _) (fun _ _ _ _ _ => rfl)⟩
  obtain ⟨v, hv, rel⟩ := Sim.invokeSignedCore ho abi a b c d e s s init () u h
  have reg : u.vm.reg = v.vm.reg := by
    rcases rel.reg with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ <;> exact h1.trans h2.symm
  have eq : resumed s u = v := by
    unfold resumed
    rw [reg, ← rel.pc, ← rel.frames, rel.mem.from_same, rel.cu, rel.ctx, ← rel.memCfg₀]
  rw [eq, hv]

/-- Bytes still live after a CPI agree with the old bytes wherever the
post-layout writes do not reach. Shrunk-away bytes are inaccessible. -/
def writesMapped (cfg : MemCfg) (before after : Memory) (chunks : List Chunk) : Bool :=
  match readSlices cfg after chunks with
  | none => false
  | some slices =>
    let K : Footprint := ⟨slices, true⟩
    let same (r : RegionId) :=
      (List.range (after.bytes r).size).all fun j =>
        K.covers r j 1 || (before.bytes r).data[j]? == (after.bytes r).data[j]?
    same .stack && same .heap && same .rodata &&
      (List.range after.input.size).all fun j => same (.input j)

def refreshed (u : SysState) : SysState :=
  withMemory u (pushAccounts u.ctx.regions u.ctx.instr u.ctx.txn u.vm.mem)

/-- Both CPI ABIs. Validate reads against the pre-layout, track the runtime's
accesses there, and check writes in the refreshed layout. The meter at entry
already includes the call instruction. -/
def joinMapped (budget : Nat) (r : SbpfWordSem.CallRecord) (callee : Callee) (s : SysState) :
    Option (VmState × InvokeCtx) :=
  match abiOf r.hash, readSlices s.memCfg s.vm.mem r.reads with
  | some abi, some sl =>
    if r.args = [(s.vm.getReg 1).toBitVec, (s.vm.getReg 2).toBitVec, (s.vm.getReg 3).toBitVec,
        (s.vm.getReg 4).toBitVec, (s.vm.getReg 5).toBitVec] ∧ s.vm.cu + r.spent.toNat = budget then
      match exec (Tracked.invokeSignedCore ⟨sl, true⟩ abi callee.answer (s.vm.getReg 1).toNat
          (s.vm.getReg 2).toNat (s.vm.getReg 3).toNat (s.vm.getReg 4).toNat (s.vm.getReg 5).toNat)
          (Layout.pulled s) with
      | (.ok (), u) =>
        let z := refreshed (resumed (Layout.pulled s) u)
        if z.vm.cu + r.units.toNat = s.vm.cu ∧ (z.vm.getReg 0).toBitVec = r.r0 ∧
            writesMapped s.memCfg s.vm.mem z.vm.mem r.writes then some (z.vm, z.ctx) else none
      | _ => none
    else none
  | _, _ => none

theorem joinMapped_sound {free budget : Nat} {r : SbpfWordSem.CallRecord} {c : Callee}
    {cfg : MemCfg} {v w : VmState} {x y : InvokeCtx} (d : Discharged env free c)
    (h : joinMapped budget r c ⟨v, x, cfg⟩ = some (w, y)) :
    syscallHandler env.features cfg (executeInstrN (free + 1) env) (UInt32.ofBitVec r.hash) v x =
      .exit w y ∧ w.cu + r.units.toNat = v.cu ∧ (w.getReg 0).toBitVec = r.r0 ∧
      writesMapped cfg v.mem w.mem r.writes = true := by
  unfold joinMapped at h
  split at h
  case h_2 => cases h
  rename_i abi sl habi _
  split at h
  case isFalse => cases h
  split at h
  case h_2 => cases h
  rename_i u hu
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i checks
  cases h
  refine ⟨handler_invoke habi ?_, checks⟩
  have run := tracked_mapped d.answers hu
  rw [invokeSigned_run]
  dsimp only
  unfold Layout.pulled at run
  rw [run]
  rfl

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.fissionStep_discharged SolanaLift.Cpi.Agree.from_same
  SolanaLift.Cpi.tracked_mapped SolanaLift.Cpi.joinMapped_sound

namespace SolanaLift.SbpfZkExec
open Svm SolanaLift.Cpi SolanaLift.Refine PanZk.Zkvm
open PanZk.Zkvm.SbpfChipletSound (Stmt)
open SolanaLift.SolanaSquared (Answered)

set_option autoImplicit false

abbrev MappedTape := List (SbpfWordSem.CallRecord × Callee)

/-- Check the caller's instructions, consuming exactly one record at each CPI.
Other syscalls, faults, a short tape and trailing records are rejected. -/
def replayMapped (p : Program) (budget : Nat) :
    Nat → VmState → InvokeCtx → MappedTape → Option (VmState × InvokeCtx)
  | 0, _, _, _ => none
  | fuel + 1, v, x, tape =>
    match Svm.step p v with
    | .next w => replayMapped p budget fuel w x tape
    | .exit w => if tape.isEmpty then some (w, x) else none
    | .fault .. => none
    | .syscall key w =>
      match tape with
      | [] => none
      | (r, c) :: rest =>
        if key = UInt32.ofBitVec r.hash then
          (joinMapped budget r c ⟨w, x, p.memCfg⟩).bind fun z =>
            replayMapped p budget fuel z.1 z.2 rest
        else none

variable {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf}
  {t : TxnCtx} {ix : InstrInfo} {cu : Nat} {sr : Serialized} {tape : MappedTape}
  {last : InvokeCtx} {final : VmState}

theorem replayMapped_sound {p : Program} {budget fuel : Nat} {v : VmState} {x : InvokeCtx}
    (d : ∀ z ∈ tape, Discharged env free z.2)
    (h : replayMapped p budget fuel v x tape = some (final, last)) :
    Svm.runFuel p (syscallHandler env.features p.memCfg (executeInstrN (free + 1) env))
      fuel v x = .exit final last := by
  induction fuel generalizing v x tape with
  | zero => cases h
  | succ fuel ih =>
    rw [replayMapped] at h
    rw [Refine.runFuel_succ]
    cases hs : Svm.step p v with
    | fault f w => rw [hs] at h; cases h
    | exit w =>
      rw [hs] at h
      dsimp only at h
      split at h
      · cases h; rfl
      · cases h
    | next w =>
      rw [hs] at h
      exact ih d h
    | syscall key w =>
      rw [hs] at h
      cases tape with
      | nil => cases h
      | cons z rest =>
        obtain ⟨r, c⟩ := z
        dsimp only at h
        split at h
        case isFalse => cases h
        rename_i keyEq
        obtain ⟨⟨u, y⟩, joined, more⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨call, units, _⟩ := joinMapped_sound (d _ (List.mem_cons_self ..)) joined
        have clamp : ({ u with cu := min u.cu w.cu } : VmState) = u := by
          rw [Nat.min_eq_left (by omega)]
        simp only [keyEq, call, clamp]
        exact ih (fun a ha => d a (List.mem_cons_of_mem _ ha)) more

/-- The mapped counterpart to StatesRun. The caller evidence is a replay with
the actual serialized regions. In particular the tape carries no authority to
supply a post-call machine state, or to choose the callee dynamically. -/
structure StatesRunMapped (env : ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (t : TxnCtx) (ix : InstrInfo) (cu : Nat) (sr : Serialized) (tape : MappedTape)
    (final : VmState) (last : InvokeCtx) : Prop where
  mapped : Path.Mapped env.features
  serialized : serializeParameters (.ofFeatures env.features) t ix false = .ok sr
  budget : heapCost env.heapSize ≤ cu
  heapMax : env.heapSize ≤ Svm.heapMax
  replay :
    let rp : ReadyProgram := ⟨rc.loaded, rc.loaded.toProgram env.features⟩
    let b := cu - heapCost env.heapSize
    let start := Layout.startVm env t ix b rp sr
    replayMapped rp.program b (start.cu + 1) start (Layout.startCtx env t ix sr) tape = some (final, last)

/-- TransferChecked and CloseAccount already have conservation proofs for this
layout. Venue answers enter the same tape via Answered.discharged. -/
theorem proved_invoking_mapped {sts : List Stmt} (pf : ∀ st ∈ sts, st.Proves)
    (callees : ∀ z ∈ tape, Answered env sts free z.2)
    (r : StatesRunMapped env rc t ix cu sr tape final last) :
    bpfExecute (executeInstrN (free + 1) env) env t ix cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      bpfReturn (.ofFeatures env.features) sr last.txn ix false final := by
  have run := replayMapped_sound (fun z hz => (callees z hz).discharged' pf) r.replay
  rw [Layout.execute_eq _ _ _ _ _ _ r.serialized, ite_eq_right (Nat.not_lt.mpr r.budget),
    ite_eq_right (Nat.not_lt.mpr r.heapMax)]
  unfold Svm.run
  rw [run]
  rfl

/-- The mapped caller can in turn answer another CPI. The executor checks the
push, dispatch, successful pop and lamport balance at this depth as well. -/
theorem mapped_discharged {sts : List Stmt} (pf : ∀ st ∈ sts, st.Proves)
    (callees : ∀ z ∈ tape, Answered env sts free z.2)
    {t₁ : TxnCtx} {pk : Pubkey} (push : t.push ix = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (prog : t₁.programKey? ix = some pk) (plain : precompiles.contains pk = false)
    (dep : Deployed env t₁ ix elf)
    (r : StatesRunMapped env rc { t₁ with returnData := {} } ix cu sr tape final last)
    (good : let o := bpfReturn (.ofFeatures env.features) sr last.txn ix false final
            o.result = .ok () ∧ o.txn.stack = t₁.stack ∧ o.txn.instrLamports ix = t.instrLamports ix) :
    let o := bpfReturn (.ofFeatures env.features) sr last.txn ix false final
    Discharged env (free + 1) ⟨t, ix, cu, { o with txn := { o.txn with stack := t.stack } }⟩ :=
  .bytecode rc push noSysvar prog plain dep (proved_invoking_mapped pf callees r)
    good.1 good.2.1 good.2.2

open SolanaLift.PartialConservation

/-- A venue, a checked transfer, and a close in one mapped invocation. The
venue answer is supplied by fissionStep_discharged. Both SPL steps give
their actual account balances, even when the last one closes an account. -/
theorem mapped_three_calls {v : Callee} (venue : Discharged env free v)
    {a b c : SbpfWordSem.CallRecord} {w z : Nat → BitVec 64}
    {u u₁ x x₁ : TxnCtx} {j k : InstrInfo} {m n s d i l : Nat}
    (sat : partialConservationStep.Sat w) (checked : w checkedW = 1#64)
    (send : SentAs env w u j m s d) (push : u.push j = .ok u₁)
    (noSys : u.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (sat' : partialConservationStep.Sat z) (close : z kindW = 2#64)
    (send' : SentAs env z x k n i l) (push' : x.push k = .ok x₁)
    (noSys' : x.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (run : StatesRunMapped env rc t ix cu sr
      [(a, v), (b, ⟨u, j, m, executeInstrN (free + 1) env u j m⟩),
        (c, ⟨x, k, n, executeInstrN (free + 1) env x k n⟩)] final last) :
    bpfExecute (executeInstrN (free + 1) env) env t ix cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      bpfReturn (.ofFeatures env.features) sr last.txn ix false final ∧
    Settles w u s d (executeInstrN (free + 1) env u j m) ∧
    Settles z x i l (executeInstrN (free + 1) env x k n) := by
  refine ⟨proved_invoking_mapped (sts := []) (fun _ h => by cases h) ?_ run,
    step_is_execution sat send _ push noSys, step_is_execution sat' send' _ push' noSys'⟩
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact .discharged venue
  · exact .step sat (by rw [(partialConservationRows_sound sat).modes.2.1 checked]; decide) send push noSys
  · exact .step sat' (by rw [close]; decide) send' push' noSys'

end SolanaLift.SbpfZkExec

#assert_std_axioms SolanaLift.SbpfZkExec.replayMapped_sound SolanaLift.SbpfZkExec.proved_invoking_mapped
  SolanaLift.SbpfZkExec.mapped_discharged SolanaLift.SbpfZkExec.mapped_three_calls

/-! ## The benchmark's twelve-instruction swap

A deliberately small deployment. Only this buy against this initial account is
admitted. The implementation proof quantifies over all sufficient CU budgets
and all nested executors. No oracle is called by the twelve instructions.
-/
namespace SolanaLift.Cpi.SwapExample
open Svm SolanaLift.Refine PanZk.Zkvm.ProofFission
open PanZk.Zkvm.ProofFission.CpiBridge

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- Strict v3, one PT_LOAD, text at offset 120. The instruction word list is
also assembled by swap() in tests/sbpf_cpi_join/fission.rs. -/
def elf : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,
  3,0,247,0,1,0,0,0,0,0,0,0,1,0,0,0,
  64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3,0,0,0,64,0,56,0,1,0,0,0,0,0,0,0,
  1,0,0,0,1,0,0,0,120,0,0,0,0,0,0,0,
  0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,
  96,0,0,0,0,0,0,0,96,0,0,0,0,0,0,0,
  8,0,0,0,0,0,0,0,
  0x79,0x12,96,0,0,0,0,0, 0x79,0x13,104,0,0,0,0,0,
  0x79,0x14,0x90,0x28,0,0,0,0, 0x0f,0x42,0,0,0,0,0,0,
  0xbf,0x35,0,0,0,0,0,0, 0x2f,0x45,0,0,0,0,0,0,
  0x3f,0x25,0,0,0,0,0,0, 0x1f,0x53,0,0,0,0,0,0,
  0x7b,0x21,96,0,0,0,0,0, 0x7b,0x31,104,0,0,0,0,0,
  0xb7,0,0,0,0,0,0,0, 0x95,0,0,0,0,0,0,0]⟩

def accepted : Bool :=
  match certifyRuntime .all elf with
  | .ok _ => true
  | .error _ => false

theorem accepted_eq : accepted = true := by decide +kernel

def cert : RuntimeCertificate .all elf :=
  match h : certifyRuntime .all elf with
  | .ok c => c
  | .error _ => False.elim (by
      have ha := accepted_eq
      unfold accepted at ha
      rw [h] at ha
      contradiction)

def env : ExecEnv := { features := .all, sysvars := {}, epochStakes := .unavailable, slot := 1 }
def key (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩
def ix : InstrInfo := ⟨0, #[⟨1, 0, true, false⟩], Bytes.u64le 1000⟩
def router : InstrInfo := ⟨2, #[⟨1, 0, true, false⟩, ⟨0, 1, false, false⟩], .empty⟩

def reserves (p : Pool) : Account :=
  ⟨10, Bytes.u64le p.lamports ++ Bytes.u64le p.tokens ++ Bytes.u64le p.fees ++
    Bytes.u64le p.withheld, key 0xc0, false⟩

def before : Pool := ⟨3000, 1000, 0, 0⟩
def after : Pool := ⟨4000, 750, 0, 0⟩
def order : Order := ⟨false, 1000, 1⟩
def venue := cpmm ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ ⟨by decide, by decide⟩

def txn : TxnCtx :=
  { keys := #[key 0xc0, key 4, key 0xcd]
    accounts := #[⟨1, elf, .bpfLoader, true⟩, reserves before, ⟨1, .empty, .bpfLoader, true⟩]
    stack := [⟨router, 11⟩]
    trace := #[⟨router, 1⟩, ⟨ix, 2⟩] }

def entered : TxnCtx := { txn with stack := ⟨ix, 10⟩ :: txn.stack }

def abi : VenueAbi Pool Order Nat where
  decode t j := if t = entered ∧ j = ix then some (before, order) else none
  write t _ q _ := t.setAccount 1 (reserves q)
  cost _ _ := 12

open Lean Meta Elab Tactic in
/-- Leave only the conversion of the two sides to the kernel. -/
elab "swap_refl" : tactic => do
  let g ← getMainGoal
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq? | throwError "expected an equation"
  g.assign (← mkEqRefl lhs)

theorem implements : ImplementsVenue venue env cert abi := by
  constructor
  intro invoke t j cu p i read _ budget
  change (if t = entered ∧ j = ix then some (before, order) else none) = some (p, i) at read
  split at read
  case isFalse => cases read
  rename_i here
  obtain ⟨rfl, rfl⟩ := here
  cases read
  change 12 ≤ cu at budget
  obtain ⟨k, rfl⟩ : ∃ k, cu = k + 12 := ⟨cu - 12, by omega⟩
  refine ⟨?_, rfl, ?_⟩
  · swap_refl
  · swap_refl

theorem discharged (free cu : Nat) (budget : 12 ≤ cu) :
    Discharged env free ⟨txn, ix, cu, ⟨txn.setAccount 1 (reserves after), cu - 12, .ok ()⟩⟩ := by
  have row : Step venue before order after 250 := fixture_step
  have read : abi.decode { entered with returnData := {} } ix = some (before, order) :=
    by
      change (if entered = entered ∧ ix = ix then some (before, order) else none) = _
      exact ite_eq_left ⟨rfl, rfl⟩
  exact fissionStep_discharged implements row (t := txn) (t₁ := entered) (pk := key 0xc0)
    free (by swap_refl) (by decide +kernel) rfl (by decide +kernel)
    (.v2 ⟨1, elf, .bpfLoader, true⟩ rfl rfl rfl) read budget

theorem mapped : Path.Mapped env.features := ⟨rfl, rfl⟩

theorem executes (free cu : Nat) (budget : 12 ≤ cu) :
    executeInstrN (free + 1) env txn ix cu =
      ⟨txn.setAccount 1 (reserves after), cu - 12, .ok ()⟩ :=
  (discharged free cu budget).runs

#assert_std_axioms cert implements discharged mapped executes
end SolanaLift.Cpi.SwapExample
