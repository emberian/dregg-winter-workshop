import SolanaLift.Path.CheckedPath

/-!
Run the symbolic executor on the mainnet SPL Token TransferChecked path of
`programs/spl_token.so` and lower it with the path compiler.

The path is `SolanaLift.Path.CheckedPath`'s: the four-account TransferChecked
shape with only its shape bytes known (`checkedKnown`). This executable evaluates
the computations `checkedPath_run` takes as hypotheses, on the given ELF: the
certificate (`certifyChecked`), `slots`, `ran` (`checkedRun` from `checkedHints`
succeeds to the exit) and `hc` (`pathCircuit?` builds the circuit), and refuses
otherwise. It also rediscovers the directions with the executor's oracle on
`checkedExample` and requires them to be `checkedHints`.

`lake exe solana-lift-path ../programs/spl_token.so` prints the run (steps,
units, conditions, branch directions), the path's atoms and outputs, whether the
lowering accepts it (`PathSpec.Ok`) and its cost (`PathSpec.cost`: committed
words, AND rows, multiplication rows).
-/

open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open Trjitt.Decompile.SplToken Trjitt.Decompile.Layout SolanaLift.Path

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
  let b := checkedExample
  unless b.size == checkedSize do
    IO.println s!"example input has {b.size} bytes, not {checkedSize}"; return 1
  unless c.prog.insns.size == c.prog.numSlots do
    IO.println "verified program: slot table size differs from the slot count"; return 1
  let cx := checkedCtx c
  let σ0 := entrySt c.image c.prog
  IO.println s!"input {b.size} bytes, {checkedKnown.length} known, instruction data at {checkedIx}"
  let probe := run cx (some (envOf c.prog b 0)) (fun _ => false) checkedBudget checkedFuel σ0 [] []
  let hints ← match probe with
    | .ok (.exit _, _, conds) => pure (conds.reverse.map taken)
    | .ok (.next σ, _, _) => do
      IO.println s!"oracle run stopped at pc {σ.pc}"; return 1
    | .error e => do
      IO.println s!"oracle run: {e}"; return 1
  IO.println s!"oracle directions ({hints.length}): {hints}"
  unless hints == checkedHints do
    IO.println "the oracle's directions differ from checkedHints"; return 1
  match checkedRun c with
  | .error e => IO.println s!"run from checkedHints: {e}"; return 1
  | .ok (.next σ, _, _) => IO.println s!"run from checkedHints stopped at pc {σ.pc}"; return 1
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
    match pathCircuit? P with
    | none => IO.println "the lowering built no circuit"; return 1
    | some circ =>
      IO.println s!"circuit: {circ.numWords} words, {circ.pubIoWords.length} public, {circ.andRows.length} AND rows, {circ.mulRows.length} multiplication rows (hand-written CheckedRows: 180 words, 131 rows)"
      return 0
