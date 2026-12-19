import SolanaLift.Path.ShapeBuffer
import SolanaLift.Path.CheckedPath

/-!
# A path of an instruction's shape runs on the buffer the runtime serializes

`path_run` and `lowerPath_run` hold on every input of a path's size that holds its known
bytes. For the shape of an instruction (`Shape.of cfg t instr`), the buffer
`Svm.serializeParameters` builds is such an input (`shape_size`, `shape_known`), so:

* `shape_path_run`: a path the executor accepts for the instruction's shape is a run of the
  machine from `scenarioVm` on the serialized buffer, under the path's conditions.
* `shape_lowerPath_run`: a satisfied circuit of that path is such a run.

`checkedShape` is the shape of the four-account TransferChecked of `CheckedPath`: its size
is `checkedSize`, its known bytes cover every offset of `checkedKnown` (`shapeOffsets`), and
`checked_shape` states the layout of every instruction of that shape. That the values
`checkedKnown` takes from trjitt's example input are the shape's is an evaluation of the
example, which needs trjitt's native `zeroByteArray` and is not done here.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile SolanaLift.Refine
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- **A path of the instruction's shape runs on the runtime's buffer.** `ran` is the
executor's run for inputs of the shape of `instr` (`Shape.of cfg t instr`). For the buffer
of any successful serialization of `instr` (`ok`) on which the path's conditions hold
(`hcond`), the machine halts successfully from the runtime's entry state, as in `path_run`.

Who discharges the hypotheses: `slots`, `hsys` as in `path_run` (the program certificate,
the syscall handler); `ran` is a computation; `hc` is the layout of the feature set;
`count`, `hpk` and `res` are transaction loading (at most 255 accounts, the program key, every
first reference resolving); `hbud` and `hcond` are the receiver's, of its units and of the
buffer. -/
theorem shape_path_run {loaded : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} (hsys : Sym.SysOk prog.cfg sv 1 {} sys) {cfg : Svm.SerializeCfg}
    (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk : Svm.Pubkey}
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (hpk : t.programKey? instr = some pk)
    (res : Resolves t instr) {budget fuel : Nat} {hints rest : List Bool} {final : Sym.St}
    {conds : List Sym.Cond}
    (ran : Sym.run (entryCtx loaded prog (Shape.of cfg t instr).size (Shape.of cfg t instr).known)
      none (fun _ => false) budget fuel (entrySt loaded prog) hints [] = .ok (.exit final, rest, conds))
    {sr : Svm.Serialized} (ok : Svm.serializeParameters cfg t instr false = .ok sr)
    (cu : Int64) (r2 : UInt64) (hbud : (budget : Int) ≤ cu.toInt)
    (hcond : ∀ x ∈ conds, x.holds (envOf prog sr.buffer r2)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (scenarioVm loaded prog sr.buffer cu r2) = .halt .ok out) ∧
      out.regs[0]! = (final.regs[0]!).eval (envOf prog sr.buffer r2) ∧
      out.cu.toInt = cu.toInt - final.used ∧
      out.mem.input.data.size = (Shape.of cfg t instr).size ∧
      ∀ j, j < (Shape.of cfg t instr).size → out.mem.input.data.get! j =
        ((final.cell (entryCtx loaded prog (Shape.of cfg t instr).size (Shape.of cfg t instr).known)
          .input j).eval (envOf prog sr.buffer r2)).toUInt8 :=
  path_run slots hsys ran cu r2 (shape_size hc count hpk res ok) (shape_known hc count hpk res ok)
    hbud hcond

/-- **A satisfied path circuit of the instruction's shape is a run on the runtime's buffer.**
As `lowerPath_run`, with the input the buffer of any successful serialization of `instr`
(`ok`) and its size and known bytes those of `Shape.of cfg t instr`. `hc'` (the lowering built
the circuit), `hsat` (the proof system's verifier) and `hreq` (the coprocessors' proofs) are as
in `lowerPath_run`; `hin` is the
receiver's: the first public words are the path's atoms on the buffer (`shape_words`,
`shape_ix` say what each atom is). The other hypotheses are discharged as in
`shape_path_run`. -/
theorem shape_lowerPath_run {loaded : LoadedElf} {prog : VerifiedProgram} {sys : SyscallHandler}
    (slots : prog.insns.size = prog.numSlots) {sv : Trjitt.SvmSyscalls.SysvarTable} (hsys : Sym.SysOk prog.cfg sv 1 {} sys) {cfg : Svm.SerializeCfg}
    (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk : Svm.Pubkey}
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (hpk : t.programKey? instr = some pk)
    (res : Resolves t instr) {budget fuel : Nat} {hints rest : List Bool} {final : Sym.St}
    {conds : List Sym.Cond}
    (ran : Sym.run (entryCtx loaded prog (Shape.of cfg t instr).size (Shape.of cfg t instr).known)
      none (fun _ => false) budget fuel (entrySt loaded prog) hints [] = .ok (.exit final, rest, conds))
    {c : SlabCircuit}
    (hc' : pathCircuit? (runSpec (entryCtx loaded prog (Shape.of cfg t instr).size
      (Shape.of cfg t instr).known) final conds) = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w)
    {sr : Svm.Serialized} (ok : Svm.serializeParameters cfg t instr false = .ok sr)
    (cu : Int64) (r2 : UInt64) (hbud : (budget : Int) ≤ cu.toInt)
    (hin : AtomsHold pubIo (envOf prog sr.buffer r2)
      (runSpec (entryCtx loaded prog (Shape.of cfg t instr).size (Shape.of cfg t instr).known)
        final conds).atoms)
    (hreq : ReqsHold {} pubIo (runSpec (entryCtx loaded prog (Shape.of cfg t instr).size (Shape.of cfg t instr).known)
        final conds)) :
    ∃ out k, (∀ F, runFuel prog sys (k + F) (scenarioVm loaded prog sr.buffer cu r2) = .halt .ok out) ∧
      out.regs[0]!.toBitVec =
        ((runSpec (entryCtx loaded prog (Shape.of cfg t instr).size (Shape.of cfg t instr).known)
          final conds).outputs pubIo).getD 0 0#64 ∧
      out.cu.toInt = cu.toInt - final.used ∧
      out.mem.input.data.size = (Shape.of cfg t instr).size ∧
      (∀ k, k < (writes final).length → ∀ i, i < ((writes final).getD k (0, .b1)).2.bytes.toNat →
        ((writes final).getD k (0, .b1)).1 + i < (Shape.of cfg t instr).size →
        (out.mem.input.data.get! (((writes final).getD k (0, .b1)).1 + i)).toBitVec =
          (((runSpec (entryCtx loaded prog (Shape.of cfg t instr).size (Shape.of cfg t instr).known)
            final conds).outputs pubIo).getD (k + 1) 0#64).extractLsb' (8 * i) 8) ∧
      (∀ j, j < (Shape.of cfg t instr).size →
        (∀ p ∈ writes final, ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) →
        out.mem.input.data.get! j = sr.buffer.get! j) :=
  lowerPath_run slots hsys ran hc' hsat cu r2 (shape_size hc count hpk res ok)
    (shape_known hc count hpk res ok) hbud hin hreq

/-! ## The TransferChecked shape -/

/-- Source, mint and destination (writable, 165, 82 and 165 data bytes), the signing owner
with no data, and instruction data of ten bytes, without account pointers. -/
def checkedShape : Shape :=
  { accounts := [.acct false true false 165, .acct false true false 82, .acct false true false 165,
      .acct true false false 0]
    ixLen := 10, pointers := false }

example : checkedShape.size = checkedSize := by decide

example : shapeOffsets.all (fun j => (Sym.lookup checkedShape.known j).isSome) = true := by decide

/-- **The TransferChecked layout of every instruction of that shape.** For an instruction
whose shape is `checkedShape`, the runtime's buffer has `checkedSize` bytes and holds every
byte of `checkedShape.known`. Hypotheses as `shape_size`; `shape` is the instruction's
(four first references with those flags and lengths, ten bytes of instruction data). -/
theorem checked_shape {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr)
    (shape : Shape.of cfg t instr = checkedShape) :
    sr.buffer.size = checkedSize ∧
      ∀ j v, Sym.lookup checkedShape.known j = some v → sr.buffer.get! j = v := by
  refine ⟨?_, fun j v h => ?_⟩
  · rw [shape_size hc count hpk res ok, shape]
    decide
  · rw [← shape] at h
    exact shape_known hc count hpk res ok j v h

end SolanaLift.Path
