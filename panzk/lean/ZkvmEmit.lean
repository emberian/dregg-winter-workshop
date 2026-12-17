import PanZk.Zkvm.Slice
import PanZk.Zkvm.BinaryCircuit
import PanZk.Zkvm.WordCompile
import PanZk.Zkvm.SemVmRegionsEmit
import PanZk.Zkvm.SortedGapNftSlabEmit
import PanZk.Zkvm.GatesXorAnd
import PanZk.Zkvm.ProgramBundle
import PanZk.Zkvm.ProgramSexp
import PanZk.Compile.Recognize
import PanZk.Pancake.Codec
import PanZk.Layerless.WprgEmit
import PanZk.Layerless.PermutedConservationSlab
import PanZk.Bushel.CompiledExamples
import PanZk.Bushel.TabStepEmit
import PanZk.Bushel.SaltedLeafSlab
import PanZk.ZkTls.ChaChaPolyEmit
import PanZk.Zkvm.SemVmChaChaBook
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.SemVmTabTurnSound
import PanZk.Zkvm.SemVmTranscript
import PanZk.Zkvm.SemVmQueryPhase
import PanZk.ZkLean.SemVmBook
import PanZk.ZkLean.ReflectiveTacticRegions
import PanZk.Zkvm.EqSatAndCfgBooks
import PanZk.Zkvm.DagPcdAndMegacircuit
import PanZk.Zkvm.FixedPointSemVmVerifier
import PanZk.Zkvm.GigacircuitSparseRam
import PanZk.WitnessedCall.CallBook
import PanZk.WitnessedCall.RunBook
import PanZk.WitnessedCall.RunExample

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.BinaryCircuit PanZk.Zkvm.WordCompile
open PanZk.Zkvm.ProgramBundle PanZk.Zkvm.ProgramSexp
open Dsig.Compiler.RegionDescriptor

/-! `panzk-zkvm-emit`

* `panzk-zkvm-emit program [K]`: print the externalized slice for a payload of `K` words
  (default `4`, 32 bytes) as a crepLang program, in the S-expression syntax of `spec/FORMAT.md`.
* `panzk-zkvm-emit gates VECTOR`: print the binary gate table of a `crep-eval` vector.
* `panzk-zkvm-emit xorand VECTOR`: print the lowered XOR-AND circuit of a `crep-eval` vector.
* `panzk-zkvm-emit dump-sexp (slice_k4 | kv_commit_blake3 | merkle_update_sha256)`:
  print the canonical `.sexp` of a built-in `ZkvmProgram`.
* `panzk-zkvm-emit emit-bundle PROGRAM.sexp OUT_DIR`:
  parse ANY `.sexp` `ZkvmProgram`, verify `P.wfB = true` (matching `wiringSpec_sound` and
  `wiringSpec_xorand_sound`), and emit `<name>.{wiring,gates,xorand,pnk}` into `OUT_DIR`.
* `panzk-zkvm-emit check-bundle PROGRAM.sexp OUT_DIR`:
  verify byte-for-byte that `<OUT_DIR>/<name>.{wiring,gates,xorand,pnk}` matches what Lean emits.
* `panzk-zkvm-emit wprog VECTOR OUT.wprog`:
  compile a `crep-eval` vector directly into a 64-bit `WordCircuit`, write deterministic binary
  `WPRG` v1 bytes to `OUT.wprog`, and print row reduction stats versus `regionGatesBit`.
* `panzk-zkvm-emit bundle-wprog PROGRAM.sexp OUT.wprog`:
  parse a `.sexp` `ZkvmProgram`, verify `P.wfB = true`, compile directly into a 64-bit
  `WordCircuit`, write binary `WPRG` v1 bytes to `OUT.wprog`, and print row reduction stats versus
  `regionGatesBit`.
* `panzk-zkvm-emit layerless-conservation OUT.wprog`:
  write the compiled `K = 4` multi-asset conservation kernel (`PanZk.Layerless.WprgEmit`)
  as `WPRG` v1 bytes; `conservationWprg_sound_iff` and `conservationKernelWprg_decode` cover them.
* `panzk-zkvm-emit layerless-permuted-conservation OUT.slbc`:
  write the `2K = 8`-leg multiset-permuted conservation circuit (`PanZk.Layerless.PermutedConservation`)
  as `SLBC` v1 bytes; `permutedConservationSlab_sat_iff` and `permutedConservationSlab_roundtrip` cover them.
* `panzk-zkvm-emit bushel-tab OUT.wprog`:
  write the compiled circuit of the tab escrow (`PanZk.Bushel.Examples.tabProg`, through
  `PanZk.Bushel.Compiler`) as `WPRG` v1 bytes; `tabProgCert` and `tab_prog_fits` cover them.
* `panzk-zkvm-emit bushel-tab-step OUT.wprog`:
  write the compiled circuit of the whole tab escrow step, refusal reason included
  (`PanZk.Bushel.Examples.tabStepProg`, the total step `TabStepTotal`) as `WPRG` v1 bytes;
  `tabStepCert`, `tab_step_fits` and `tab_step_circuit_refines` cover them. The host computes every
  tab step by evaluating these bytes (no Rust transcription of `tabStep`).
* `panzk-zkvm-emit bushel-salted-cell-op OUT.slbc`:
  write the hidden-value balance operation on one cell of a shared salted object
  (`PanZk.Bushel.SaltedLeafSlab.cellOpLeg`) as `SLBC` bytes; `cellOpLeg_sound` and
  `cellOpTurn_sound` cover them.
* `panzk-zkvm-emit sorted-gap-nft-artifacts OUT_DIR`:
  write the sorted-gap nullifier tree circuits (`PanZk.Zkvm.SortedGapNftSlabEmit`) as `SLBC`:
  `gap_frame.slbc`, `gap_bridge_{leaf,node}.slbc` and `gap_lane_d{1..40}.slbc`;
  `gapLane_sat_implies_update`, `gapFrame_sound` and `gapBridge_sound` cover them.
* `panzk-zkvm-emit sem-vm-artifacts OUT_DIR`:
  write all 6 fixed `SemVm` infrastructure `.wprog` circuits (`keccak256_64b`,
  `turboshake12_64b`, `entry_{retword,arenahash}_{plain,oblivious}`) and all 7
  `SemVm` region-book `.sembook` artifacts (`PanZk.Zkvm.SemVmRegionsEmit`) into `OUT_DIR`, and
  `chacha20_block.sembook` (`PanZk.Zkvm.SemVmChaCha.chachaBook`, a region hosting the ChaCha20 block).
* `panzk-zkvm-emit witnessed-call-artifacts OUT_DIR`:
  write `witnessed_records.sembook` (`PanZk.WitnessedCall.RecordBook.recordBook`: one direction of a
  witnessed call's TLS 1.3 records opened under a hidden traffic secret), `witnessed_call.sembook`
  (`PanZk.WitnessedCall.RecordBook.callBook`: both directions and the request check from one root)
  and `witnessed_run.sembook` (`PanZk.WitnessedCall.Run.runBook`: the call book's regions and the
  two that run its entry once a call of a run and fold the calls' roots) into `OUT_DIR`, and the
  three-call example run (`PanZk.WitnessedCall.Run.Example.emitRunExample`: each call's request,
  private ranges, layout, salts and server response, the run's identifier and a known answer of
  its context) into `OUT_DIR/witnessed_run_example/`.
* `panzk-zkvm-emit sem-vm-state-artifacts OUT_DIR`:
  write `tab_turn.semstate` (`PanZk.Zkvm.SemVmTabTurn.tabTurnStateBook`: the tab escrow turn as an
  `SVS1` state book with its two state entries) and `state_book_digests.txt` into `OUT_DIR`.
* `panzk-zkvm-emit zktls-chacha-poly-artifacts OUT_DIR`:
  write all 5 `ChaCha20-Poly1305` word-spine CSR `WPRG` v1 sub-circuits (`chacha20_otk.wprog`,
  `chacha20_enc_block.wprog`, `poly1305_step0.wprog`, `poly1305_step.wprog`, `poly1305_finalize.wprog`)
  from `PanZk.ZkTls.ChaChaPolyEmit` into `OUT_DIR`.
* `panzk-zkvm-emit (bundle-wiring | bundle-gates | bundle-xorand | bundle-pancake) PROGRAM.sexp`:
  print a single bundle artifact to stdout. -/

def bitStr (b : Bool) : String := if b then "1" else "0"

def renderRow (g : GateRow) : String :=
  s!"{bitStr g.live} {bitStr g.c0} {bitStr g.c1x} {bitStr g.c1y} {bitStr g.c2} {g.opx} {g.opy}"

def gateRowsOf (text : String) : Except String (List GateRow × Nat) := do
  let forms ← (Sexp.parse text).mapError toString
  let [form] := forms | throw "expected exactly one vector"
  match decodeVector form with
  | .error e => throw (toString e)
  | .ok (.crepEval _ prog initial _ _) =>
    let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
    let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
    let L := layoutOf base sIn
    return (rows (regionGatesBit (fragRegion L p)), 64 * nPorts L)
  | .ok _ => throw "expected a crep-eval vector"

def gatesOf (text : String) : Except String String := do
  let forms ← (Sexp.parse text).mapError toString
  let [form] := forms | throw "expected exactly one vector"
  match decodeVector form with
  | .error e => throw (toString e)
  | .ok (.crepEval _ prog initial _ _) =>
    let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
    let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
    let L := layoutOf base sIn
    let gs := regionGatesBit (fragRegion L p)
    let header := s!"gates {gs.length} inputs {64 * nPorts L} outputs {64 * nPorts L}"
    return String.intercalate "\n" (header :: (rows gs).map renderRow) ++ "\n"
  | .ok _ => throw "expected a crep-eval vector"

def formatRatio (num den : Nat) : String :=
  if den = 0 then "inf"
  else
    let scaled := (num * 100) / den
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else toString frac
    s!"{whole}.{fracStr}x"

def wprogOf (text : String) : Except String (WordCircuit × Nat) := do
  let forms ← (Sexp.parse text).mapError toString
  let [form] := forms | throw "expected exactly one vector"
  match decodeVector form with
  | .error e => throw (toString e)
  | .ok (.crepEval _ prog initial _ _) =>
    let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
    let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
    let L := layoutOf base sIn
    let r := fragRegion L p
    let wc := compileWordRegion r
    let bitGates := (regionGatesBitFast r).length
    return (wc, bitGates)
  | .ok _ => throw "expected a crep-eval vector"

def loadCheckedProgram (path : String) : IO (Except String ZkvmProgram) := do
  let text ← IO.FS.readFile path
  match parseProgramText text with
  | .error e => return .error e
  | .ok P =>
    if !P.wfB then
      return .error s!"program '{P.name}' failed static well-formedness check ZkvmProgram.wfB"
    return .ok P

def bundleGatesFrom (L : Layout) (gs : List Gate) : String :=
  let header := s!"gates {gs.length} inputs {64 * nPorts L} outputs {64 * nPorts L}"
  String.intercalate "\n" (header :: (rows gs).map renderRow) ++ "\n"

def bundleXorAndFrom (L : Layout) (gs : List Gate) : String :=
  PanZk.Zkvm.XorAnd.renderCircuit (PanZk.Zkvm.GatesXorAnd.lower (rows gs) (64 * nPorts L))

def bundleGatesText (P : ZkvmProgram) : String :=
  let L := P.extLayout0
  bundleGatesFrom L (regionGatesBitFast (fragRegion L P.externalize))

def bundleXorAndText (P : ZkvmProgram) : String :=
  let L := P.extLayout0
  bundleXorAndFrom L (regionGatesBitFast (fragRegion L P.externalize))

def bundleWiringText (P : ZkvmProgram) : String :=
  renderWiringSpec P.wiringSpec

def builtinProgram? : String → Option ZkvmProgram
  | "slice_k4" => some slice4Program
  | "kv_commit_blake3" => some kvCommitBlake3Program
  | "merkle_update_sha256" => some merkleUpdateSha256Program
  | _ => none

def checkFileExact (path expected : String) : IO Bool := do
  let got ← IO.FS.readFile path
  if got == expected then
    IO.println s!"OK {path}"
    return true
  else
    IO.eprintln s!"DIFFERS {path}"
    return false

def main (args : List String) : IO UInt32 := do
  match args with
  | ["program"] =>
    IO.println (Sexp.render (Crep.encodeProg sliceExt.toCrep))
    return 0
  | ["program", k] =>
    match k.toNat? with
    | some k =>
      IO.println (Sexp.render (Crep.encodeProg (externalize (sliceK k)).toCrep))
      return 0
    | none => IO.eprintln "K must be a natural number"; return 2
  | ["xorand", path] =>
    match gateRowsOf (← IO.FS.readFile path) with
    | .ok (rs, inputs) =>
      IO.print (PanZk.Zkvm.XorAnd.renderCircuit (PanZk.Zkvm.GatesXorAnd.lower rs inputs)); return 0
    | .error e => IO.eprintln e; return 1
  | ["gates", path] =>
    match gatesOf (← IO.FS.readFile path) with
    | .ok s => IO.print s; return 0
    | .error e => IO.eprintln e; return 1
  | ["wprog", path, outPath] =>
    match wprogOf (← IO.FS.readFile path) with
    | .ok (wc, bitGates) =>
      let bytes := encodeWordCircuitWprg wc
      IO.FS.writeBinFile outPath bytes
      let totalRows := wc.andRows.length + wc.mulRows.length
      IO.println s!"WPROG {path} -> {outPath} (words={wc.numWords}, inputs={wc.inputWords}, outputs={wc.outputWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, totalRows={totalRows}, bitGates={bitGates}, reduction={formatRatio bitGates totalRows}, bytes={bytes.size})"
      return 0
    | .error e => IO.eprintln e; return 1
  | ["layerless-conservation", outPath] =>
    let bytes := PanZk.Layerless.WprgEmit.conservationKernelWprg
    let wc := PanZk.Layerless.WprgEmit.conservationCircuit
    IO.FS.writeBinFile outPath bytes
    IO.println s!"LAYERLESS-CONSERVATION -> {outPath} (words={wc.numWords}, inputs={wc.inputWords}, outputs={wc.outputWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, bytes={bytes.size})"
    return 0
  | ["layerless-permuted-conservation", outPath] =>
    let bytes := PanZk.Layerless.PermutedConservation.permutedConservationSlbc
    let sc := PanZk.Layerless.PermutedConservation.permutedConservationSlab
    IO.FS.writeBinFile outPath bytes
    IO.println s!"LAYERLESS-PERMUTED-CONSERVATION -> {outPath} (words={sc.numWords}, pubIo={sc.pubIoWords.length}, andRows={sc.andRows.length}, mulRows={sc.mulRows.length}, tables={sc.shoutTables.length}, reads={sc.shoutReads.length}, bytes={bytes.size})"
    return 0
  | ["bushel-tab", outPath] =>
    let src := PanZk.Bushel.Examples.tabProgSrc
    let wc := PanZk.Bushel.opCircuit src PanZk.Bushel.Examples.tabProgBody
    IO.FS.writeBinFile outPath PanZk.Bushel.Examples.tabWprg
    IO.println s!"BUSHEL-TAB -> {outPath} (words={wc.numWords}, inputs={wc.inputWords}, outputOffset={wc.outputOffset}, outputs={wc.outputWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, nvars={src.L.nvars}, ncells={src.L.ncells})"
    return 0
  | ["bushel-tab-step", outPath] =>
    let src := PanZk.Bushel.Examples.tabStepSrc
    let wc := PanZk.Bushel.opCircuit src PanZk.Bushel.Examples.tabStepBody
    IO.FS.writeBinFile outPath PanZk.Bushel.Examples.tabStepWprg
    IO.println s!"BUSHEL-TAB-STEP -> {outPath} (words={wc.numWords}, inputs={wc.inputWords}, outputOffset={wc.outputOffset}, outputs={wc.outputWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, nvars={src.L.nvars}, ncells={src.L.ncells})"
    return 0
  | ["bushel-salted-cell-op", outPath] =>
    let sc := PanZk.Bushel.SaltedLeafSlab.cellOpLeg
    let bytes := PanZk.Bushel.SaltedLeafSlab.cellOpLegSlbc
    IO.FS.writeBinFile outPath bytes
    IO.println s!"BUSHEL-SALTED-CELL-OP -> {outPath} (words={sc.numWords}, pubIo={sc.pubIoWords.length}, andRows={sc.andRows.length}, bytes={bytes.size})"
    return 0
  | ["sorted-gap-nft-artifacts", outDir] =>
    PanZk.Zkvm.SortedGapNftSlabEmit.writeArtifacts outDir
    return 0
  | ["sem-vm-artifacts", outDir] =>
    PanZk.Zkvm.SemVmRegionsEmit.emitAllSemVmArtifacts outDir
    PanZk.Zkvm.SemVmChaCha.emitChaChaBook outDir
    PanZk.Zkvm.SemVmBookDigest.emitBookDigests outDir
      (PanZk.Zkvm.SemVmRegionsEmit.allSemBookArtifacts ++ [("chacha20_block.sembook", PanZk.Zkvm.SemVmChaCha.chachaBook)])
    return 0
  | ["witnessed-call-artifacts", outDir] =>
    PanZk.WitnessedCall.RecordBook.emitRecordBook outDir
    PanZk.WitnessedCall.RecordBook.emitCallBook outDir
    PanZk.WitnessedCall.Run.emitRunBook outDir
    PanZk.WitnessedCall.Run.Example.emitRunExample outDir
    return 0
  | ["sem-vm-state-artifacts", outDir] =>
    PanZk.Zkvm.SemVmTabTurn.emitTabTurn outDir
    return 0
  | ["sem-vm-tx-artifacts", outDir] =>
    PanZk.Zkvm.SemVmTranscript.emitTxArtifacts outDir
    return 0
  | "sem-vm-vp-artifacts" :: outDir :: only =>
    PanZk.Zkvm.SemVmQueryPhase.emitQpArtifacts outDir only
    return 0
  | ["zktls-chacha-poly-artifacts", outDir] =>
    PanZk.ZkTls.ChaChaPolyEmit.writeChaChaPolyArtifacts outDir
    return 0
  | ["zolean-artifacts", outDir] =>
    PanZk.ZkLean.SemVmBook.emitZoleanSemBooks outDir
    return 0
  | ["reflective-tactics-artifacts", outDir] =>
    PanZk.ZkLean.ReflectiveTacticBooks.emitReflectiveTacticsSemBook outDir
    return 0
  | ["eqsat-cfg-artifacts", outDir] =>
    PanZk.Zkvm.EqSatAndCfgBooks.emitEqSatAndCfgSemBooks outDir
    return 0
  | ["dag-pcd-artifacts", outDir] =>
    PanZk.Zkvm.DagPcdAndMegacircuit.emitDagPcdAndMegacircuitArtifacts outDir
    return 0
  | ["fixed-point-and-gigacircuit-artifacts", outDir] =>
    PanZk.Zkvm.FixedPointSemVmVerifier.emitFixedPointSemVmVerifierArtifacts outDir
    PanZk.Zkvm.GigacircuitSparseRam.emitGigacircuitSparseRamArtifacts outDir
    return 0
  | ["bundle-wprog", path, outPath] =>
    match ← loadCheckedProgram path with
    | .ok P =>
      let L := P.extLayout0
      let r := fragRegion L P.externalize
      let wc := compileWordRegion r
      let bitGates := (regionGatesBitFast r).length
      let bytes := encodeWordCircuitWprg wc
      IO.FS.writeBinFile outPath bytes
      let totalRows := wc.andRows.length + wc.mulRows.length
      IO.println s!"BUNDLE-WPROG {P.name} -> {outPath} (words={wc.numWords}, inputs={wc.inputWords}, outputs={wc.outputWords}, andRows={wc.andRows.length}, mulRows={wc.mulRows.length}, totalRows={totalRows}, bitGates={bitGates}, reduction={formatRatio bitGates totalRows}, bytes={bytes.size})"
      return 0
    | .error e => IO.eprintln e; return 1
  | ["dump-sexp", name] =>
    match builtinProgram? name with
    | some P =>
      IO.println (Sexp.render (encodeProgram P))
      return 0
    | none =>
      IO.eprintln s!"unknown built-in program '{name}' (expected slice_k4 | kv_commit_blake3 | merkle_update_sha256)"
      return 2
  | ["bundle-wiring", path] =>
    match ← loadCheckedProgram path with
    | .ok P => IO.print (bundleWiringText P); return 0
    | .error e => IO.eprintln e; return 1
  | ["bundle-gates", path] =>
    match ← loadCheckedProgram path with
    | .ok P => IO.print (bundleGatesText P); return 0
    | .error e => IO.eprintln e; return 1
  | ["bundle-xorand", path] =>
    match ← loadCheckedProgram path with
    | .ok P => IO.print (bundleXorAndText P); return 0
    | .error e => IO.eprintln e; return 1
  | ["bundle-pancake", path] =>
    match ← loadCheckedProgram path with
    | .ok P =>
      match toPancake P with
      | .ok src => IO.print src; return 0
      | .error e => IO.eprintln e; return 1
    | .error e => IO.eprintln e; return 1
  | ["emit-bundle", path, outDir] =>
    match ← loadCheckedProgram path with
    | .error e => IO.eprintln e; return 1
    | .ok P =>
      match toPancake P with
      | .error e => IO.eprintln e; return 1
      | .ok pnk =>
        IO.FS.createDirAll outDir
        let L := P.extLayout0
        let gs := regionGatesBitFast (fragRegion L P.externalize)
        let wiringPath := s!"{outDir}/{P.name}.wiring"
        let gatesPath := s!"{outDir}/{P.name}.gates"
        let xorandPath := s!"{outDir}/{P.name}.xorand"
        let pnkPath := s!"{outDir}/{P.name}.pnk"
        IO.FS.writeFile wiringPath (bundleWiringText P)
        IO.FS.writeFile gatesPath (bundleGatesFrom L gs)
        IO.FS.writeFile xorandPath (bundleXorAndFrom L gs)
        IO.FS.writeFile pnkPath pnk
        IO.println s!"EMITTED {P.name} -> {outDir} (nvars={P.nvars}, gates={gs.length}, ramCycles={P.wiringSpec.ramCycles.length}, hashCalls={P.wiringSpec.hashCalls.length})"
        return 0
  | ["check-bundle", path, outDir] =>
    match ← loadCheckedProgram path with
    | .error e => IO.eprintln e; return 1
    | .ok P =>
      match toPancake P with
      | .error e => IO.eprintln e; return 1
      | .ok pnk =>
        let L := P.extLayout0
        let gs := regionGatesBitFast (fragRegion L P.externalize)
        let ok1 ← checkFileExact s!"{outDir}/{P.name}.wiring" (bundleWiringText P)
        let ok2 ← checkFileExact s!"{outDir}/{P.name}.gates" (bundleGatesFrom L gs)
        let ok3 ← checkFileExact s!"{outDir}/{P.name}.xorand" (bundleXorAndFrom L gs)
        let ok4 ← checkFileExact s!"{outDir}/{P.name}.pnk" pnk
        return if ok1 && ok2 && ok3 && ok4 then 0 else 1
  | _ =>
    IO.eprintln "usage: panzk-zkvm-emit program [K] | gates VECTOR | xorand VECTOR | wprog VECTOR OUT.wprog | dump-sexp NAME | emit-bundle PROG.sexp OUT_DIR | check-bundle PROG.sexp OUT_DIR | bundle-{wiring,gates,xorand,pancake} PROG.sexp | bundle-wprog PROG.sexp OUT.wprog | layerless-conservation OUT.wprog"
    return 2
