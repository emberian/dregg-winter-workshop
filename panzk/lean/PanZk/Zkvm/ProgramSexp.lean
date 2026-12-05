import PanZk.Zkvm.ProgramBundle
import PanZk.Pancake.Codec

/-! # S-Expression Codec, `WiringSpec` Text Emitter, CakeML `.pnk` Emitter, and Canonical Programs

Provides:
1. Canonical S-expression encoding and decoding (`encodeProgram` / `decodeProgram`) so
   `panzk-zkvm-emit` compiles ANY `.sexp` `ZkvmProgram` into a verified `(wiring, gates, xorand, pnk)`
   bundle after checking `P.wfB = true`.
2. Text serialization of Lean-emitted `WiringSpec` (`renderWiringSpec`), consumed directly by
   `crates/panzk-zkvm::bundle::CompiledZkvmProgram` with zero hand-maintained register IDs in Rust.
3. Canonical CakeML Pancake source emitter (`toPancake`) for dual-target `Target A` (`cake --pancake`)
   ↔ `Target B` (`panzk-zkvm` hiding ZK spine) bit-exact verification.
4. Three canonical programs with kernel-checked `wfB = true` and `.sexp` roundtrip theorems:
   - `slice4Program`: the original `"panzkv01"` 32-byte SHA-256 slice;
   - `kvCommitBlake3Program`: dynamic Twist-RAM KV lookup + `ite` conditional update + dynamic store
     + dual `@blake3` state-root commitments (`old_root` → `new_root`);
   - `merkleUpdateSha256Program`: Merkle-authenticated account-state update with guarded secret
     direction bit, branchless conditional swap, overflow check, 18 Twist-RAM stores, and dual
     2-block chained `@sha256` root checks. -/

namespace PanZk.Zkvm.ProgramSexp

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.ProgramBundle

set_option autoImplicit false

/-! ## 1. S-Expression Codec (`FExp`, `FStmt`, `ProgStmt`, `ZkvmProgram`) -/

def encodeFExp : FExp → Sexp
  | .const w => ctor "Const" [word w]
  | .var i => ctor "Var" [nat i]
  | .load a => ctor "Load" [encodeFExp a]
  | .op o a b => ctor "Op" [encodeBinop o, encodeFExp a, encodeFExp b]
  | .mul a b => ctor "Mul" [encodeFExp a, encodeFExp b]
  | .cmp c a b => ctor "Cmp" [encodeCmp c, encodeFExp a, encodeFExp b]
  | .shift sh a n => ctor "Shift" [encodeShift sh, encodeFExp a, nat n]

partial def decodeFExp (s : Sexp) : Decode FExp := do
  let (name, args) ← asCtor s
  match name, args with
  | "Const", [w] => .ok (.const (← decodeWord 64 w))
  | "Var", [i] => .ok (.var (← decodeNat i))
  | "Load", [a] => .ok (.load (← decodeFExp a))
  | "Op", [o, a, b] => .ok (.op (← decodeBinop o) (← decodeFExp a) (← decodeFExp b))
  | "Mul", [a, b] => .ok (.mul (← decodeFExp a) (← decodeFExp b))
  | "Cmp", [c, a, b] => .ok (.cmp (← decodeCmp c) (← decodeFExp a) (← decodeFExp b))
  | "Shift", [sh, a, n] => .ok (.shift (← decodeShift sh) (← decodeFExp a) (← decodeNat n))
  | _, _ => .error s!"invalid FExp form: {name}"

def encodeFStmt : FStmt → Sexp
  | .skip => ctor "Skip" []
  | .assign i e => ctor "Assign" [nat i, encodeFExp e]
  | .store a v => ctor "Store" [encodeFExp a, encodeFExp v]
  | .seq a b => ctor "Seq" [encodeFStmt a, encodeFStmt b]
  | .ite c t e => ctor "Ite" [encodeFExp c, encodeFStmt t, encodeFStmt e]
  | .while n c b => ctor "While" [nat n, encodeFExp c, encodeFStmt b]

partial def decodeFStmt (s : Sexp) : Decode FStmt := do
  let (name, args) ← asCtor s
  match name, args with
  | "Skip", [] => .ok .skip
  | "Assign", [i, e] => .ok (.assign (← decodeNat i) (← decodeFExp e))
  | "Store", [a, v] => .ok (.store (← decodeFExp a) (← decodeFExp v))
  | "Seq", [a, b] => .ok (.seq (← decodeFStmt a) (← decodeFStmt b))
  | "Ite", [c, t, e] => .ok (.ite (← decodeFExp c) (← decodeFStmt t) (← decodeFStmt e))
  | "While", [n, c, b] => .ok (.while (← decodeNat n) (← decodeFExp c) (← decodeFStmt b))
  | _, _ => .error s!"invalid FStmt form: {name}"

def encodeHashKind : HashKind → Sexp
  | .sha256 n => ctor "Sha256" [nat n]
  | .blake3 n => ctor "Blake3" [nat n]

def decodeHashKind (s : Sexp) : Decode HashKind := do
  let (name, args) ← asCtor s
  match name, args with
  | "Sha256", [n] => .ok (.sha256 (← decodeNat n))
  | "Blake3", [n] => .ok (.blake3 (← decodeNat n))
  | _, _ => .error s!"invalid HashKind form: {name}"

def encodeProgStmt : ProgStmt → Sexp
  | .pure s => ctor "Pure" [encodeFStmt s]
  | .load dst a => ctor "Load" [nat dst, encodeFExp a]
  | .store a v => ctor "Store" [encodeFExp a, encodeFExp v]
  | .callHash k ins outs =>
    ctor "CallHash" [encodeHashKind k, list (ins.map encodeFExp), list (outs.map encodeFExp)]

def decodeProgStmt (s : Sexp) : Decode ProgStmt := do
  let (name, args) ← asCtor s
  match name, args with
  | "Pure", [st] => .ok (.pure (← decodeFStmt st))
  | "Load", [dst, a] => .ok (.load (← decodeNat dst) (← decodeFExp a))
  | "Store", [a, v] => .ok (.store (← decodeFExp a) (← decodeFExp v))
  | "CallHash", [k, ins, outs] =>
    .ok (.callHash (← decodeHashKind k)
      (← (← asList ins).mapM decodeFExp)
      (← (← asList outs).mapM decodeFExp))
  | _, _ => .error s!"invalid ProgStmt form: {name}"

def encodeNamedVar (v : NamedVar) : Sexp :=
  .list [nat v.idx, str v.name]

def decodeNamedVar (s : Sexp) : Decode NamedVar := do
  let (idx, name) ← decodePair decodeNat asString s
  .ok { idx, name }

def encodeProgram (P : ZkvmProgram) : Sexp :=
  ctor "ZkvmProgram" [
    ctor "Name" [str P.name],
    ctor "BaseVar" [nat P.baseVar],
    ctor "ResultVar" [nat P.resultVar],
    ctor "PubInputs" [list (P.pubInputs.map encodeNamedVar)],
    ctor "SecInputs" [list (P.secInputs.map encodeNamedVar)],
    ctor "PubOutputs" [list (P.pubOutputs.map encodeNamedVar)],
    ctor "InputCells" [nat P.inputCells],
    ctor "CellsUsed" [nat P.cellsUsed],
    ctor "InitClock" [nat P.initClock],
    ctor "FirstReq" [nat P.firstReq],
    ctor "Body" [list (P.body.map encodeProgStmt)]
  ]

def decodeField (expected : String) (s : Sexp) : Decode Sexp := do
  let (name, args) ← asCtor s
  match args with
  | [v] => if name == expected then .ok v else .error s!"expected field {expected}, got {name}"
  | _ => .error s!"field {expected} expects exactly one value"

def decodeProgram (s : Sexp) : Decode ZkvmProgram := do
  let (name, args) ← asCtor s
  if name != "ZkvmProgram" then
    .error s!"expected ZkvmProgram, got {name}"
  else
    match args with
    | [fName, fBase, fRes, fPubIn, fSecIn, fPubOut, fInCells, fCells, fClk, fReq, fBody] =>
      let pname ← asString (← decodeField "Name" fName)
      let baseVar ← decodeNat (← decodeField "BaseVar" fBase)
      let resultVar ← decodeNat (← decodeField "ResultVar" fRes)
      let pubInputs ← (← asList (← decodeField "PubInputs" fPubIn)).mapM decodeNamedVar
      let secInputs ← (← asList (← decodeField "SecInputs" fSecIn)).mapM decodeNamedVar
      let pubOutputs ← (← asList (← decodeField "PubOutputs" fPubOut)).mapM decodeNamedVar
      let inputCells ← decodeNat (← decodeField "InputCells" fInCells)
      let cellsUsed ← decodeNat (← decodeField "CellsUsed" fCells)
      let initClock ← decodeNat (← decodeField "InitClock" fClk)
      let firstReq ← decodeNat (← decodeField "FirstReq" fReq)
      let body ← (← asList (← decodeField "Body" fBody)).mapM decodeProgStmt
      .ok {
        name := pname, baseVar, resultVar, pubInputs, secInputs, pubOutputs,
        inputCells, cellsUsed, initClock, firstReq, body
      }
    | _ => .error "ZkvmProgram expects 11 fields"

def parseProgramText (text : String) : Except String ZkvmProgram := do
  let forms ← (Sexp.parse text).mapError toString
  match forms with
  | [form] => decodeProgram form
  | _ => .error "expected exactly one ZkvmProgram S-expression form"

/-! ## 2. `WiringSpec` Text Renderer (consumed by Rust `CompiledZkvmProgram`) -/

def renderHashKind : HashKind → String
  | .sha256 n => s!"sha256 {n}"
  | .blake3 n => s!"blake3 {n}"

def renderRamCycle : RamCycleKind → String
  | .input cell => s!"ram input {cell}"
  | .load req resp => s!"ram load {req} {resp}"
  | .store req val => s!"ram store {req} {val}"
  | .callRead cid wid req => s!"ram call-read {cid} {wid} {req}"
  | .callWrite cid wid req => s!"ram call-write {cid} {wid} {req}"

def renderHashCall (hc : HashCallSpec) : String :=
  s!"hash-call {hc.callIdx} {renderHashKind hc.kind} {hc.readCycleStart} {hc.inWords} {hc.writeCycleStart} {hc.outWords}"

def renderWiringSpec (spec : WiringSpec) : String :=
  let header := [
    "wiring-spec v1",
    s!"name {spec.name}",
    s!"layout {spec.nvars} {spec.ioWords} {spec.baseVar} {spec.resultVar} {spec.clockPort} {spec.okPort} {spec.initClock} {spec.inputCells} {spec.cellsUsed} {spec.logCells}"
  ]
  let pubIns := spec.pubInputs.map fun v => s!"pub-in {v.idx} {v.name}"
  let secIns := spec.secInputs.map fun v => s!"sec-in {v.idx} {v.name}"
  let pubOuts := spec.pubOutputs.map fun v => s!"pub-out {v.idx} {v.name}"
  let zeros :=
    if spec.zeroInputs.isEmpty then ["zero-in"]
    else ["zero-in " ++ String.intercalate " " (spec.zeroInputs.map toString)]
  let calls := spec.hashCalls.map renderHashCall
  let cycles := spec.ramCycles.map renderRamCycle
  String.intercalate "\n" (header ++ pubIns ++ secIns ++ pubOuts ++ zeros ++ calls ++ cycles) ++ "\n"

/-! ## 3. Canonical CakeML Pancake (`.pnk`) Source Emitter (Target A) -/

private structure PnkState where
  nextTmp : Nat := 0
  lines : List String := []

private abbrev PnkM := EStateM String PnkState

private def emitLine (line : String) : PnkM Unit :=
  modify fun st => { st with lines := st.lines ++ [line] }

private def freshTmp : PnkM String := do
  let st ← get
  set { st with nextTmp := st.nextTmp + 1 }
  return s!"_t{st.nextTmp}"

private def pnkBinop : Binop → String
  | .Add => "+"
  | .Sub => "-"
  | .And => "&"
  | .Or => "|"
  | .Xor => "^"

private def pnkShift : Shift → Except String String
  | .Lsl => .ok "<<"
  | .Lsr => .ok ">>>"
  | .Asr => .ok ">>"
  | .Ror => .error "Ror shift not supported in CakeML Pancake emitter"

private def emitPnkExp (indent : String) : FExp → PnkM String
  | .const w => return toString w.toNat
  | .var i => return s!"v{i}"
  | .load _ => throw "memory load inside pure expression"
  | .op o a b => do
    let ea ← emitPnkExp indent a
    let eb ← emitPnkExp indent b
    return s!"({ea} {pnkBinop o} {eb})"
  | .mul a b => do
    let ea ← emitPnkExp indent a
    let eb ← emitPnkExp indent b
    return s!"({ea} * {eb})"
  | .shift sh a n => do
    let ea ← emitPnkExp indent a
    match pnkShift sh with
    | .ok op => return s!"({ea} {op} {n})"
    | .error e => throw e
  | .cmp c a b => do
    let ea ← emitPnkExp indent a
    let eb ← emitPnkExp indent b
    let t ← freshTmp
    match c with
    | .Equal =>
      emitLine s!"{indent}var {t} = 0;"
      emitLine s!"{indent}if {ea} == {eb} \{ {t} = 1; }"
    | .NotEqual =>
      emitLine s!"{indent}var {t} = 0;"
      emitLine s!"{indent}if {ea} != {eb} \{ {t} = 1; }"
    | .Lower =>
      emitLine s!"{indent}var {t} = 0;"
      emitLine s!"{indent}if {ea} <+ {eb} \{ {t} = 1; }"
    | .Less =>
      emitLine s!"{indent}var {t} = 0;"
      emitLine s!"{indent}if {ea} < {eb} \{ {t} = 1; }"
    | .NotLower =>
      emitLine s!"{indent}var {t} = 1;"
      emitLine s!"{indent}if {ea} <+ {eb} \{ {t} = 0; }"
    | .NotLess =>
      emitLine s!"{indent}var {t} = 1;"
      emitLine s!"{indent}if {ea} < {eb} \{ {t} = 0; }"
    | .Test =>
      emitLine s!"{indent}var {t} = 0;"
      emitLine s!"{indent}if ({ea} & {eb}) == 0 \{ {t} = 1; }"
    | .NotTest =>
      emitLine s!"{indent}var {t} = 0;"
      emitLine s!"{indent}if ({ea} & {eb}) != 0 \{ {t} = 1; }"
    return t

private def emitPnkFStmt (indent : String) : FStmt → PnkM Unit
  | .skip => emitLine s!"{indent}skip;"
  | .assign i e => do
    let ee ← emitPnkExp indent e
    emitLine s!"{indent}v{i} = {ee};"
  | .store _ _ => throw "memory store inside pure FStmt"
  | .seq a b => do
    emitPnkFStmt indent a
    emitPnkFStmt indent b
  | .ite c t e => do
    let ec ← emitPnkExp indent c
    emitLine s!"{indent}if {ec} != 0 \{"
    emitPnkFStmt (indent ++ "  ") t
    emitLine s!"{indent}} else \{"
    emitPnkFStmt (indent ++ "  ") e
    emitLine s!"{indent}}"
  | .while _ c b => do
    let ec ← emitPnkExp indent c
    let condVar ← freshTmp
    emitLine s!"{indent}var {condVar} = {ec};"
    emitLine s!"{indent}while {condVar} != 0 \{"
    emitPnkFStmt (indent ++ "  ") b
    let ec2 ← emitPnkExp (indent ++ "  ") c
    emitLine s!"{indent}  {condVar} = {ec2};"
    emitLine s!"{indent}}"

private def emitPnkProgStmt (indent : String) : ProgStmt → PnkM Unit
  | .pure s => emitPnkFStmt indent s
  | .load dst a => do
    let ea ← emitPnkExp indent a
    emitLine s!"{indent}v{dst} = lds 1 {ea};"
  | .store a v => do
    let ea ← emitPnkExp indent a
    let ev ← emitPnkExp indent v
    emitLine s!"{indent}st {ea}, {ev};"
  | .callHash kind ins outs => do
    let some in0 := ins.head? | throw "hash call requires non-empty input addresses"
    let some out0 := outs.head? | throw "hash call requires non-empty output addresses"
    let eIn ← emitPnkExp indent in0
    let eOut ← emitPnkExp indent out0
    let ffiName := match kind with | .sha256 _ => "sha256" | .blake3 _ => "blake3"
    emitLine s!"{indent}@{ffiName}({eIn}, {kind.inBytes}, {eOut}, 32);"

/-- Emit canonical CakeML Pancake (`.pnk`) source for `P`.
Heap convention matching `target_a::c_generic_heap_harness`:
- cells `0 .. P.cellsUsed - 1`: program RAM (first `P.inputCells` loaded from CLI args);
- cells `P.cellsUsed .. P.cellsUsed + args.length - 1`: `pubInputs` then `secInputs`;
- cell `P.cellsUsed + args.length`: return mismatch word (`0` iff all checks pass). -/
def toPancake (P : ZkvmProgram) : Except String String := do
  let argVars := P.pubInputs ++ P.secInputs
  let paramDecls :=
    s!"1 v{P.baseVar}" :: argVars.map (fun v => s!"1 v{v.idx}")
  let initArgIdxs := P.baseVar :: argVars.map NamedVar.idx
  let localZeros := (List.range P.firstReq).filter fun v => !initArgIdxs.contains v
  let action : PnkM Unit := do
    for v in localZeros do
      emitLine s!"  var v{v} = 0;"
    for st in P.body do
      emitPnkProgStmt "  " st
    emitLine s!"  return v{P.resultVar};"
  match action.run {} with
  | .error e _ => .error e
  | .ok () st =>
    let funHdr := s!"fun {P.name}(" ++ String.intercalate ", " paramDecls ++ ") {"
    let funBlock := String.intercalate "\n" (funHdr :: st.lines ++ ["}"])
    let loadArgs := argVars.zipIdx.map fun (_, i) =>
      let off := 8 * (P.cellsUsed + i)
      s!"  var a{i} = lds 1 (base + {off});"
    let callArgs := "base" :: (List.range argVars.length).map (fun i => s!"a{i}")
    let resOff := 8 * (P.cellsUsed + argVars.length)
    let mainLines :=
      ["", "fun main() {", "  var base = @base;"] ++
      loadArgs ++
      [s!"  var res = {P.name}(" ++ String.intercalate ", " callArgs ++ ");",
       s!"  st (base + {resOff}), res;",
       "  return 0;",
       "}"]
    .ok (funBlock ++ "\n" ++ String.intercalate "\n" mainLines ++ "\n")

/-! ## 4. Three Canonical Programs (including TWO non-`sliceK` applications) -/

private def cellAddrF (baseVar c : Nat) : FExp :=
  if c = 0 then .var baseVar
  else .op .Or (.var baseVar) (.const (BitVec.ofNat 64 (8 * c)))

private def cellAddrsF (baseVar start count : Nat) : List FExp :=
  (List.range count).map fun i => cellAddrF baseVar (start + i)

private def orAll : List FExp → FExp
  | [] => .const 0
  | [e] => e
  | e :: es => .op .Or e (orAll es)

/-- **Program 0 (`slice_k4`):** The original `"panzkv01"` 32-byte SHA-256 vertical slice, now
emitted through the exact same general `ZkvmProgram` / `WiringSpec` pipeline with zero hardcoded
Rust register IDs. -/
def slice4Program : ZkvmProgram where
  name := "slice_k4"
  baseVar := 0
  resultVar := 5
  pubInputs := [⟨1, "d0"⟩, ⟨2, "d1"⟩, ⟨3, "d2"⟩, ⟨4, "d3"⟩]
  secInputs := []
  pubOutputs := []
  inputCells := 6
  cellsUsed := 10
  initClock := 0
  firstReq := 12
  body := [
    .load 6 (cellAddrF 0 0),
    .load 7 (cellAddrF 0 1),
    .callHash (.sha256 32) (cellAddrsF 0 2 4) (cellAddrsF 0 6 4),
    .load 8 (cellAddrF 0 6),
    .load 9 (cellAddrF 0 7),
    .load 10 (cellAddrF 0 8),
    .load 11 (cellAddrF 0 9),
    .pure (.assign 5 (orAll [
      .op .Xor (.var 6) (.const 0x3130766b7a6e6170),
      .op .Xor (.var 7) (.const 32),
      .op .Xor (.var 8) (.var 1),
      .op .Xor (.var 9) (.var 2),
      .op .Xor (.var 10) (.var 3),
      .op .Xor (.var 11) (.var 4)
    ]))
  ]

/-- **Program 1 (`kv_commit_blake3`):** Private dynamic Key-Value table lookup + conditional
update (`ite` → RVSDG `γ`-region) + dynamic Twist-RAM store + dual `@blake3` state-root
commitments (`old_root` → `new_root`).

Memory layout (cells `0..15`, `inputCells = 8`, `cellsUsed = 16`):
- cells `0..7`: 8-entry secret key-value table (`64 B`);
- cells `8..11`: computed `old_root = @blake3(table_before)`;
- cells `12..15`: computed `new_root = @blake3(table_after)`.

Public inputs: `base` (v0), `old_root[0..3]` (v1..v4), `new_root[0..3]` (v5..v8), `delta` (v9),
`threshold` (v10). Secret input: `idx` (v11, guarded `< 8`). Result mismatch word: `v12`. -/
def kvCommitBlake3Program : ZkvmProgram where
  name := "kv_commit_blake3"
  baseVar := 0
  resultVar := 12
  pubInputs := [
    ⟨1, "old0"⟩, ⟨2, "old1"⟩, ⟨3, "old2"⟩, ⟨4, "old3"⟩,
    ⟨5, "new0"⟩, ⟨6, "new1"⟩, ⟨7, "new2"⟩, ⟨8, "new3"⟩,
    ⟨9, "delta"⟩, ⟨10, "threshold"⟩
  ]
  secInputs := [⟨11, "idx"⟩]
  pubOutputs := []
  inputCells := 8
  cellsUsed := 16
  initClock := 0
  firstReq := 26
  body := [
    -- 1. Commit to initial 8-word table with `@blake3` -> cells 8..11
    .callHash (.blake3 64) (cellAddrsF 0 0 8) (cellAddrsF 0 8 4),
    .load 13 (cellAddrF 0 8),
    .load 14 (cellAddrF 0 9),
    .load 15 (cellAddrF 0 10),
    .load 16 (cellAddrF 0 11),
    -- 2. Range-guard secret `idx < 8` (`v17 = (idx <u 8) ^ 1`), clamp `safeIdx = idx & 7` (`v18`)
    --    and compute dynamic slot address `v19 = base + (safeIdx << 3)`.
    .pure (.seq (.assign 17 (.op .Xor (.cmp .Lower (.var 11) (.const 8)) (.const 1)))
          (.seq (.assign 18 (.op .And (.var 11) (.const 7)))
                (.assign 19 (.op .Or (.var 0) (.shift .Lsl (.var 18) 3))))),
    -- 3. Dynamic Twist-RAM load from `base + 8 * safeIdx` -> `v20` (`old_val`)
    .load 20 (.var 19),
    -- 4. Conditional update (`ite` -> RVSDG `γ`-region):
    --    if `old_val <u threshold` then `new_val := old_val + delta`
    --    else `new_val := old_val + (delta << 1)`
    .pure (.ite (.cmp .Lower (.var 20) (.var 10))
      (.assign 21 (.op .Add (.var 20) (.var 9)))
      (.assign 21 (.op .Add (.var 20) (.shift .Lsl (.var 9) 1)))),
    -- 5. Dynamic Twist-RAM store of `new_val` back to `base + 8 * safeIdx`
    .store (.var 19) (.var 21),
    -- 6. Re-commit mutated 8-word table with `@blake3` -> cells 12..15
    .callHash (.blake3 64) (cellAddrsF 0 0 8) (cellAddrsF 0 12 4),
    .load 22 (cellAddrF 0 12),
    .load 23 (cellAddrF 0 13),
    .load 24 (cellAddrF 0 14),
    .load 25 (cellAddrF 0 15),
    -- 7. Accumulate all checks into `resultVar = v12`
    .pure (.assign 12 (orAll [
      .var 17,
      .op .Xor (.var 13) (.var 1),
      .op .Xor (.var 14) (.var 2),
      .op .Xor (.var 15) (.var 3),
      .op .Xor (.var 16) (.var 4),
      .op .Xor (.var 22) (.var 5),
      .op .Xor (.var 23) (.var 6),
      .op .Xor (.var 24) (.var 7),
      .op .Xor (.var 25) (.var 8)
    ]))
  ]

/-- **Program 2 (`merkle_update_sha256`):** Merkle-authenticated account-state transition over
Twist RAM + dual 2-block chained `@sha256` coprocessor calls!

Memory layout (cells `0..23`, `inputCells = 8`, `cellsUsed = 24`):
- cells `0..3`: secret 32-byte `leaf` (updated in-place by Twist-RAM stores!);
- cells `4..7`: secret 32-byte `sibling`;
- cells `8..15`: 64-byte hash scratch buffer `left || right` populated by branchless swap;
- cells `16..19`: computed `old_root = @sha256(old_left || old_right)`;
- cells `20..23`: computed `new_root = @sha256(new_left || new_right)`.

Public inputs: `base` (v0), `old_root[0..3]` (v1..v4), `new_root[0..3]` (v5..v8), `delta` (v9),
`tag` (v10). Secret input: `dir` (v11, guarded boolean `dir >>> 1 == 0`). Result mismatch: `v12`. -/
def merkleUpdateSha256Program : ZkvmProgram where
  name := "merkle_update_sha256"
  baseVar := 0
  resultVar := 12
  pubInputs := [
    ⟨1, "old0"⟩, ⟨2, "old1"⟩, ⟨3, "old2"⟩, ⟨4, "old3"⟩,
    ⟨5, "new0"⟩, ⟨6, "new1"⟩, ⟨7, "new2"⟩, ⟨8, "new3"⟩,
    ⟨9, "delta"⟩, ⟨10, "tag"⟩
  ]
  secInputs := [⟨11, "dir"⟩]
  pubOutputs := []
  inputCells := 8
  cellsUsed := 24
  initClock := 0
  firstReq := 38
  body := [
    -- 1. Guard boolean `dir ∈ {0, 1}` (`v13 = dir >>> 1`) and compute swap mask `v14 = 0 - (dir & 1)`
    .pure (.seq (.assign 13 (.shift .Lsr (.var 11) 1))
                (.assign 14 (.op .Sub (.const 0) (.op .And (.var 11) (.const 1))))),
    -- 2. Load `old_leaf` (`v15..v18`) and `sibling` (`v19..v22`)
    .load 15 (cellAddrF 0 0),
    .load 16 (cellAddrF 0 1),
    .load 17 (cellAddrF 0 2),
    .load 18 (cellAddrF 0 3),
    .load 19 (cellAddrF 0 4),
    .load 20 (cellAddrF 0 5),
    .load 21 (cellAddrF 0 6),
    .load 22 (cellAddrF 0 7),
    -- 3. Branchless conditional swap `(old_leaf, sibling)` -> scratch cells `8..15` (8 Twist stores)
    .store (cellAddrF 0 8)  (.op .Xor (.var 15) (.op .And (.op .Xor (.var 15) (.var 19)) (.var 14))),
    .store (cellAddrF 0 9)  (.op .Xor (.var 16) (.op .And (.op .Xor (.var 16) (.var 20)) (.var 14))),
    .store (cellAddrF 0 10) (.op .Xor (.var 17) (.op .And (.op .Xor (.var 17) (.var 21)) (.var 14))),
    .store (cellAddrF 0 11) (.op .Xor (.var 18) (.op .And (.op .Xor (.var 18) (.var 22)) (.var 14))),
    .store (cellAddrF 0 12) (.op .Xor (.var 19) (.op .And (.op .Xor (.var 15) (.var 19)) (.var 14))),
    .store (cellAddrF 0 13) (.op .Xor (.var 20) (.op .And (.op .Xor (.var 16) (.var 20)) (.var 14))),
    .store (cellAddrF 0 14) (.op .Xor (.var 21) (.op .And (.op .Xor (.var 17) (.var 21)) (.var 14))),
    .store (cellAddrF 0 15) (.op .Xor (.var 22) (.op .And (.op .Xor (.var 18) (.var 22)) (.var 14))),
    -- 4. Call 2-block chained `@sha256` on 64-byte buffer -> `old_root` at cells `16..19`
    .callHash (.sha256 64) (cellAddrsF 0 8 8) (cellAddrsF 0 16 4),
    .load 23 (cellAddrF 0 16),
    .load 24 (cellAddrF 0 17),
    .load 25 (cellAddrF 0 18),
    .load 26 (cellAddrF 0 19),
    -- 5. Compute overflow-checked state update:
    --    `v27 = l0 + delta`, `v28 = (v27 <u l0)` (must be 0!), `v29 = l1 ^ tag`
    .pure (.seq (.assign 27 (.op .Add (.var 15) (.var 9)))
          (.seq (.assign 28 (.cmp .Lower (.var 27) (.var 15)))
                (.assign 29 (.op .Xor (.var 16) (.var 10))))),
    -- 6. Store updated leaf words into cells `0..1` and branchless-swap updated leaf with sibling
    .store (cellAddrF 0 0) (.var 27),
    .store (cellAddrF 0 1) (.var 29),
    .store (cellAddrF 0 8)  (.op .Xor (.var 27) (.op .And (.op .Xor (.var 27) (.var 19)) (.var 14))),
    .store (cellAddrF 0 9)  (.op .Xor (.var 29) (.op .And (.op .Xor (.var 29) (.var 20)) (.var 14))),
    .store (cellAddrF 0 10) (.op .Xor (.var 17) (.op .And (.op .Xor (.var 17) (.var 21)) (.var 14))),
    .store (cellAddrF 0 11) (.op .Xor (.var 18) (.op .And (.op .Xor (.var 18) (.var 22)) (.var 14))),
    .store (cellAddrF 0 12) (.op .Xor (.var 19) (.op .And (.op .Xor (.var 27) (.var 19)) (.var 14))),
    .store (cellAddrF 0 13) (.op .Xor (.var 20) (.op .And (.op .Xor (.var 29) (.var 20)) (.var 14))),
    .store (cellAddrF 0 14) (.op .Xor (.var 21) (.op .And (.op .Xor (.var 17) (.var 21)) (.var 14))),
    .store (cellAddrF 0 15) (.op .Xor (.var 22) (.op .And (.op .Xor (.var 18) (.var 22)) (.var 14))),
    -- 7. Call 2-block chained `@sha256` on updated 64-byte buffer -> `new_root` at cells `20..23`
    .callHash (.sha256 64) (cellAddrsF 0 8 8) (cellAddrsF 0 20 4),
    .load 30 (cellAddrF 0 20),
    .load 31 (cellAddrF 0 21),
    .load 32 (cellAddrF 0 22),
    .load 33 (cellAddrF 0 23),
    -- 8. Accumulate all checks into `resultVar = v12`
    .pure (.assign 12 (orAll [
      .var 13,
      .var 28,
      .op .Xor (.var 23) (.var 1),
      .op .Xor (.var 24) (.var 2),
      .op .Xor (.var 25) (.var 3),
      .op .Xor (.var 26) (.var 4),
      .op .Xor (.var 30) (.var 5),
      .op .Xor (.var 31) (.var 6),
      .op .Xor (.var 32) (.var 7),
      .op .Xor (.var 33) (.var 8)
    ]))
  ]

/-! ## 5. Kernel-Checked Well-Formedness Proofs (no `native_decide`) -/

theorem slice4Program_wf : slice4Program.wfB = true := by decide
theorem kvCommitBlake3Program_wf : kvCommitBlake3Program.wfB = true := by decide
theorem merkleUpdateSha256Program_wf : merkleUpdateSha256Program.wfB = true := by decide

end PanZk.Zkvm.ProgramSexp
