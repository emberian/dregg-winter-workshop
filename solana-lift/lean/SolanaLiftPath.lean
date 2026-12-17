import SolanaLift.Path.LowerRun
import Trjitt.Decompile.CheckedToken

/-!
Run the symbolic executor on the mainnet SPL Token TransferChecked path of
`programs/spl_token.so` and lower it with the path compiler.

The input is the four-account TransferChecked shape (source, mint, destination,
a single signing owner with no data) of trjitt's `transferCheckedInput`. Only its
shape bytes are fixed (`shapeOffsets`): the account count, each record's
duplicate marker and three flag bytes, the four data lengths and the instruction
length. Every key, owner, balance, flag of the account data and the amount is
symbolic. The branch directions are found once by the executor's oracle on the
example input, then the run is repeated without the oracle, from the recorded
directions alone, which is the run `SolanaLift.Path.lowerPath_run` takes as its
hypothesis `ran`.

`lake exe solana-lift-path ../programs/spl_token.so` prints the run (steps,
units, conditions, branch directions), the path's atoms and outputs, whether the
lowering accepts it (`PathSpec.Ok`) and its cost (`PathSpec.cost`: committed
words, AND rows, multiplication rows).
-/

open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open Trjitt.Decompile.SplToken Trjitt.Decompile.Layout SolanaLift.Path

/-- Offset of the instruction data when the owner account carries no data. -/
def checkedIx : Nat := after checkedAuthority 0 + 8

/-- The shape bytes: account count, each header's marker and flags, each data
length, the instruction length. -/
def shapeOffsets : List Nat :=
  let hdrs := [first, mintAccount, checkedDestination, checkedAuthority]
  List.range 8 ++
    hdrs.flatMap (fun h => [h, h + 1, h + 2, h + 3] ++ (List.range 8).map (lengthField h + ·)) ++
    (List.range 8).map (checkedIx - 8 + ·)

def budget : Nat := 200000
def fuel : Nat := 20000

def taken : Cond → Bool
  | .jcc _ _ _ _ t => t

def eStr : E → String
  | .k v => s!"{v}"
  | .rd w o => s!"rd{w.bytes * 8} {o}"
  | .byte j => s!"byte {j}"
  | .var i => s!"var {i}"
  | .bsel i v => s!"bsel {i} ({eStr v})"
  | .alu w32 imm op a b =>
    s!"{reprStr op}{if w32 then "32" else ""}{if imm then "i" else ""} ({eStr a}) ({eStr b})"
  | .endian k a => s!"{reprStr k} ({eStr a})"
  | .cat w .. => s!"cat{w.bytes * 8} …"

def condStr : Cond → String
  | .jcc w32 c a b t =>
    s!"{if w32 then "jmp32" else "jmp64"} {reprStr c} ({eStr a}) ({eStr b}) taken={t}"


def main (args : List String) : IO UInt32 := do
  let elfPath ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "usage: solana-lift-path <spl_token.so>")
  let elf ← IO.FS.readBinFile elfPath
  let c ← match certifyChecked elf with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"TransferChecked certificate: {e}")
  let b := transferCheckedInput .empty
  let known := shapeOffsets.map fun j => (j, b.get! j)
  let cx := entryCtx c.image c.prog b.size known
  let σ0 := entrySt c.image c.prog
  IO.println s!"input {b.size} bytes, {known.length} known, instruction data at {checkedIx}"
  let probe := run cx (some (envOf c.prog b 0)) (fun _ => false) budget fuel σ0 [] []
  let hints ← match probe with
    | .ok (.exit _, _, conds) => pure (conds.reverse.map taken)
    | .ok (.next σ, _, _) => do
      IO.println s!"oracle run stopped at pc {σ.pc}"; return 1
    | .error e => do
      IO.println s!"oracle run: {e}"; return 1
  IO.println s!"hints ({hints.length}): {hints}"
  match run cx none (fun _ => false) budget fuel σ0 hints [] with
  | .error e => IO.println s!"run from hints: {e}"; return 1
  | .ok (.next σ, _, _) => IO.println s!"run from hints stopped at pc {σ.pc}"; return 1
  | .ok (.exit final, rest, conds) =>
    IO.println s!"exit: steps {final.steps}, units {final.used}, conditions {conds.length}, hints left {rest.length}"
    for x in conds.reverse do IO.println s!"  condition {condStr x}"
    let P := runSpec cx final conds
    IO.println s!"writes {(repr (writes final)).pretty}"
    IO.println s!"atoms ({P.atoms.length}): {P.atoms.map eStr}"
    IO.println s!"outputs {P.outs.length}"
    for e in P.outs do IO.println s!"  {eStr e}"
    for x in conds.reverse do
      unless CondSupported P.atoms x do IO.println s!"  condition not lowered: {condStr x}"
    for e in P.outs do
      unless Supported P.atoms e do IO.println s!"  output not lowered: {eStr e}"
    IO.println s!"Ok {P.Ok}"
    IO.println s!"cost (words, AND rows, multiplication rows) {P.cost}"
    return 0
