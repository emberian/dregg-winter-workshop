import SolanaLift.Path.LowerRun
import Trjitt.Decompile.CheckedToken

/-!
# The circuit of the mainnet TransferChecked path

The four-account TransferChecked of the pinned SPL Token program (source, mint, destination, a
single signing owner with no data; trjitt's `transferCheckedInput`), lifted with only its shape
fixed: `checkedKnown` holds the account count, each header's marker and flag bytes, the four
data lengths and the instruction length, and every other byte (keys, owners, balances, the
account flags in the data, the amount) is a variable of the path. `checkedHints` are the
directions of the path's 25 branches on those variables.

`checkedPath_run`: for an ELF the TransferChecked certificate accepts, the circuit the lowering
builds from the executor's run with these known bytes and directions (`ran`, `hc`) has, for
every satisfying witness, the reference machine's run from the runtime's entry state as its
meaning (`lowerPath_run` under trjitt's built-in syscall handler).

The run itself is not evaluated by the kernel here: the program is the certificate's image of
the ELF bytes, which this module does not hold. `solana-lift-path` evaluates `ran`, `hc` and
`slots` compiled on `programs/spl_token.so`, with exactly these definitions, and refuses
otherwise.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open Trjitt.Decompile.SplToken Trjitt.Decompile.Layout
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- Offset of the instruction data when the owner account carries no data. -/
def checkedIx : Nat := after checkedAuthority 0 + 8

/-- The example input the directions were taken from. -/
def checkedExample : ByteArray := transferCheckedInput .empty

/-- The shape bytes: account count, each header's marker and flags, each data length, the
instruction length. -/
def shapeOffsets : List Nat :=
  let hdrs := [first, mintAccount, checkedDestination, checkedAuthority]
  List.range 8 ++
    hdrs.flatMap (fun h => [h, h + 1, h + 2, h + 3] ++ (List.range 8).map (lengthField h + ·)) ++
    (List.range 8).map (checkedIx - 8 + ·)

def checkedKnown : List (Nat × UInt8) := shapeOffsets.map fun j => (j, checkedExample.get! j)

/-- The example's size (`solana-lift-path` checks it). -/
def checkedSize : Nat := 41826

/-- The 25 branch directions of the path, oldest first. -/
def checkedHints : List Bool :=
  List.replicate 18 false ++ [true] ++ List.replicate 5 false ++ [true]

def checkedBudget : Nat := 200000
def checkedFuel : Nat := 20000

def checkedCtx {elf : ByteArray} (c : CheckedCertificate elf) : Ctx :=
  entryCtx c.image c.prog checkedSize checkedKnown

/-- The executor's run of the path. -/
def checkedRun {elf : ByteArray} (c : CheckedCertificate elf) :
    Except String (Out × List Bool × List Cond) :=
  run (checkedCtx c) none (fun _ => false) checkedBudget checkedFuel (entrySt c.image c.prog)
    checkedHints []

/-- **A satisfied TransferChecked circuit is a run of the certified program.** For an ELF the
certificate accepts (`c`, from `certifyChecked`), whose verified program has one slot entry per
slot (`slots`), whose executor run succeeds (`ran`), and whose path circuit the lowering built
(`hc`): every witness `w` and public words `pubIo` satisfying the circuit (`hsat`, the proof
system's verifier), on an input `b` of the shape's size holding the shape bytes (`hsize`,
`hknown`), with units covering the budget (`hbud`) and first public words the path's atoms on
`b` and `r2` (`hin`) — these four the receiver checks of its input — and the published requests
meeting the hash and curve decision (`hreq`, `ReqsHold`: the coprocessors' proofs) give a successful run of
the reference machine from `scenarioVm c.image c.prog b cu r2` under trjitt's built-in syscall
handler, with register 0 and the written regions read from the public words and every other
input byte `b`'s. `slots`, `ran` and `hc` are computations; `solana-lift-path` evaluates them. -/
theorem checkedPath_run {elf : ByteArray} (c : CheckedCertificate elf)
    (slots : c.prog.insns.size = c.prog.numSlots) {final : St} {rest : List Bool}
    {conds : List Cond} (ran : checkedRun c = .ok (.exit final, rest, conds))
    {circ : SlabCircuit} (hc : pathCircuit? (runSpec (checkedCtx c) final conds) = some circ)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : circ.Sat pubIo w)
    {b : ByteArray} (cu : Int64) (r2 : UInt64) (hsize : b.size = checkedSize)
    (hknown : ∀ j v, lookup checkedKnown j = some v → b.get! j = v)
    (hbud : (checkedBudget : Int) ≤ cu.toInt)
    (hin : AtomsHold pubIo (envOf c.prog b r2) (runSpec (checkedCtx c) final conds).atoms)
    (hreq : ReqsHold {} pubIo (runSpec (checkedCtx c) final conds)) :
    ∃ out k, (∀ F, runFuel c.prog (SvmSyscalls.solanaBuiltinSyscallHandler (.ofProgram c.prog)) (k + F)
        (scenarioVm c.image c.prog b cu r2) = .halt .ok out) ∧
      out.regs[0]!.toBitVec = ((runSpec (checkedCtx c) final conds).outputs pubIo).getD 0 0#64 ∧
      out.cu.toInt = cu.toInt - final.used ∧
      out.mem.input.data.size = checkedSize ∧
      (∀ k, k < (writes final).length → ∀ i, i < ((writes final).getD k (0, .b1)).2.bytes.toNat →
        ((writes final).getD k (0, .b1)).1 + i < checkedSize →
        (out.mem.input.data.get! (((writes final).getD k (0, .b1)).1 + i)).toBitVec =
          (((runSpec (checkedCtx c) final conds).outputs pubIo).getD (k + 1) 0#64).extractLsb'
            (8 * i) 8) ∧
      (∀ j, j < checkedSize → (∀ p ∈ writes final, ¬ (p.1 ≤ j ∧ j < p.1 + p.2.bytes.toNat)) →
        out.mem.input.data.get! j = b.get! j) :=
  lowerPath_run (size := checkedSize) (known := checkedKnown) (budget := checkedBudget)
    (fuel := checkedFuel) (hints := checkedHints) slots (sys_ok_builtin (.ofProgram c.prog) rfl) ran hc hsat cu r2 hsize
    hknown hbud hin hreq

end SolanaLift.Path
