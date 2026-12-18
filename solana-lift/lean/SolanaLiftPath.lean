import SolanaLift.Path.CheckedLane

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

`lake exe solana-lift-path ../programs/spl_token.so [OUT_DIR]` prints the run
(steps, units, conditions, branch directions), the path's atoms and outputs, whether
the lowering accepts it (`PathSpec.Ok`) and its cost (`PathSpec.cost`: committed
words, AND rows, multiplication rows).

It then evaluates what `lane_run_sat` and `checkedLane_run`
(`SolanaLift.Path.CheckedLane`) take as computations: for
both lanes (`withOne` of the circuit, and its linear witness elimination,
`laneElim`) `laneOk`. It runs each lane's definitions on a chain of sixteen
TransferChecked lanes (lane `u` moves `1 + u % 8` from the source balance to the
destination balance, and lane `u + 1` starts from the balances lane `u` wrote) and
checks each run's rows, atom words and held word. With `OUT_DIR` it writes, for the
lane tests of `panzk-zkvm/tests/checked_lanes.rs`:

* `spl_token_checked_path.slbc`, `.slrn`: `laneBytes` of `withOne` of the circuit;
* `spl_token_checked_path_elim.slbc`, `.slrn`: `laneBytes` of the eliminated lane;
* `spl_token_checked_path.lanes`: little-endian `u64`s `A P S amount in_1..in_S
  out_1..out_S x_1..x_A`: `A` atoms, `P` public words before the held word, `S`
  written balances, the position of the amount among the atoms, for each written
  balance the position of the atom that reads it and the position of the public word
  that holds its new value, and the atoms' values on the example input (the first
  lane's).
-/

open Trjitt Trjitt.Sbpf Trjitt.MainnetBench Trjitt.Decompile Trjitt.Decompile.Sym
open Trjitt.Decompile.SplToken Trjitt.Decompile.Layout SolanaLift.Path

/-- The direction a branch condition records; a call record is not a branch. -/
def taken : Cond → Option Bool
  | .jcc _ _ _ _ t => some t
  | .call _ => none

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
  | .call c => s!"call record: {c.msg.length} message bytes, results from var {c.out}"


def condHolds (ρ : Env) : Cond → Bool
  | .jcc w32 jc a b t => evalJcc w32 jc (a.eval ρ) (b.eval ρ) == t
  | .call c => (ρ.crypto.sha256 (c.msgBytes ρ)).data == (c.digest ρ).data &&
      c.curve.eval ρ == (if ρ.crypto.onCurve (c.digest ρ) then 1 else 0)

/-- The words of lane `L` its definitions compute from the atom values `xs`: the steps of
`Circuit.run`, each value kept in an array as `LoadedSlabCircuit::run` keeps them. Each step's
values are `Step.exec`'s at the step's own `dsts`, so every kind of step `Circuit.run` takes is
taken here too. (`Circuit.run` itself, compiled, nests one closure per step and recomputes each
value at every read.) -/
def runLane (L : Dsig.Compiler.SlabCircuit.SlabCircuit) (xs : List UInt64) : Array (BitVec 64) :=
  let init := ((laneInputs L xs.length).zip xs).foldl (fun a p => a.set! p.1 p.2.toBitVec)
    (Array.replicate L.numWords 0#64)
  match (Dsig.Compiler.SlabCall.Circuit.mk L []).steps (fun _ => none) (laneDefs L xs.length) with
  | none => init
  | some ss => ss.foldl (fun a s =>
      let w' := s.exec (fun i => a.getD i 0#64)
      let vs := s.dsts.map fun d => (d, w' d)
      vs.foldl (fun a (d, v) => a.set! d v) a) init

def rowHolds (w : Nat → BitVec 64) (r : Dsig.Compiler.SlabCircuit.SlabAndRow) : Bool :=
  ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w) == 0#64

/-- The public words of the run of lane `L` on `xs`, when its rows hold, its atom words
are `xs` and its last public word is `1`. -/
def checkLane (L : Dsig.Compiler.SlabCircuit.SlabCircuit) (xs : List UInt64) :
    Option (List (BitVec 64)) :=
  let arr := runLane L xs
  let w := fun i => arr.getD i 0#64
  let pub := L.pubIoWords.map w
  if L.andRows.all (rowHolds w) && L.mulRows.isEmpty &&
      pub.take xs.length == xs.map (·.toBitVec) && pub.getLast? == some 1#64
  then some pub else none

/-- Lane `u`'s atom values: `xs` with the amount `1 + u % 8`. -/
def withAmount (xs : List UInt64) (amount u : Nat) : List UInt64 :=
  xs.set amount (1 + (u % 8)).toUInt64

/-- Run `n` chained lanes of `L` from the atom values `start`: lane `u + 1` reads, at atom
`p.1` of each pair, the public word `p.2` of lane `u`. -/
def chainLanes (L : Dsig.Compiler.SlabCircuit.SlabCircuit) (start : List UInt64) (amount : Nat)
    (pairs : List (Nat × Nat)) (n : Nat) : Except String Unit := do
  let mut xs := start
  for u in [0:n] do
    let ys := withAmount xs amount u
    match checkLane L ys with
    | none => throw s!"lane {u}: the run does not satisfy the lane"
    | some pub => xs := pairs.foldl (fun a p => a.set p.1 (pub.getD p.2 0#64).toNat.toUInt64) ys

def u64Bytes (ws : List UInt64) : ByteArray :=
  ws.foldl (fun b v => Dsig.Compiler.SlabCircuit.pushU64LE b v.toBitVec) ByteArray.empty

def laneSize (L : Dsig.Compiler.SlabCircuit.SlabCircuit) : String :=
  s!"{L.numWords} words, {L.pubIoWords.length} public, {L.andRows.length} AND rows"

def main (args : List String) : IO UInt32 := do
  let (elfPath, outDir) ← match args with
    | [p] => pure (p, none)
    | [p, o] => pure (p, some o)
    | _ => throw (IO.userError "usage: solana-lift-path <spl_token.so> [OUT_DIR]")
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
    | .ok (.exit _, _, conds) => pure (conds.reverse.filterMap taken)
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
      let A := P.atoms.length
      let plain := withOne circ
      let some (elim, _) := laneElim circ
        | IO.println "linear witness elimination refused the lane"; return 1
      IO.println s!"lane: {laneSize plain}; eliminated lane: {laneSize elim}"
      for (name, L) in [("lane", plain), ("eliminated lane", elim)] do
        unless laneOk L A do
          IO.println s!"{name}: laneOk fails (scope or definitions)"; return 1
        IO.println s!"{name}: {(laneDefs L A).length} definitions from {A} atom words"
      -- The written balances: the atom reading each, the public word holding its new value.
      let pubOuts := published P.outs
      let pairs := (writes final).map fun p =>
        (P.atoms.idxOf (.rd p.2 p.1), A + pubOuts.idxOf (pieceE cx final p))
      unless pairs.all (fun p => p.1 < A && p.2 < A + pubOuts.length) do
        IO.println s!"a written region has no atom or no public word: {pairs}"; return 1
      let amount := P.atoms.idxOf (.rd .b8 (checkedIx + 1))
      unless amount < A do
        IO.println "the amount is not an atom"; return 1
      let ρ := envOf c.prog b 0
      unless conds.all (condHolds ρ) do
        IO.println "the example does not take the path"; return 1
      let start := P.atoms.map fun e => e.eval ρ
      IO.println s!"balances (atom, public word): {pairs}, amount atom {amount}, example values {pairs.map fun p => start.getD p.1 0}"
      for (name, L) in [("lane", plain), ("eliminated lane", elim)] do
        match chainLanes L start amount pairs 16 with
        | .error e => IO.println s!"{name}: {e}"; return 1
        | .ok () => IO.println s!"{name}: 16 chained lanes run and satisfy the lane"
      if let some dir := outDir then
        for (stem, L) in [("spl_token_checked_path", plain), ("spl_token_checked_path_elim", elim)] do
          let (slbc, slrn) := laneBytes L A
          IO.FS.writeBinFile s!"{dir}/{stem}.slbc" slbc
          IO.FS.writeBinFile s!"{dir}/{stem}.slrn" slrn
        let head := [A, A + pubOuts.length, pairs.length, amount].map Nat.toUInt64
        IO.FS.writeBinFile s!"{dir}/spl_token_checked_path.lanes"
          (u64Bytes (head ++ pairs.map (·.1.toUInt64) ++ pairs.map (·.2.toUInt64) ++ start))
        IO.println s!"wrote the two lanes' SLBC and SLRN files and the lane description to {dir}"
      return 0
