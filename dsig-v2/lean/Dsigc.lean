import Dsig.Hypergraph.WeldCheck
import Dsig.Hypergraph.WeldEmit
import Dsig.Hypergraph.OpticSound
import Dsig.Hypergraph.TrainingStep
import Dsig.Hypergraph.ChainStep
import Dsig.Hypergraph.ModelEmit
import Dsig.Hypergraph.DcborFast
import Dsig.Compiler.Coeffects
import Dsig.Compiler.WRegion
import Dsig.Compiler.CatenaLower
import Dsig.Compiler.LoopSupercompile
import Dsig.Compiler.SlabRunArray
import Dsig.Tooth
import Dsig.Emit.NfaSpec
import Dsig.Emit.DatalogDescriptor
import Dsig.Emit.FarkasSpec
import Dsig.Emit.StratDescriptor
import Dsig.Policy.AgentPolicy
import Dsig.Horn.Emit
import Dsig.Horn.LinearEmit
import Dsig.Ir.EvalCheck
import Dsig.Ir.SecondPhase

/-! # `dsigc`: the Lean compilers as a command

Runs the Lean compilers of this project on regions, optics, training steps, chain links, model
circuits, coeffect checks, certificates, Pancake programs and Catena programs given at run time.

## Subcommands (canonical RFC 8949 §4.2 dCBOR on stdin -> stdout)
- `dsigc lower-region`    : `[region, input_bits]` -> `[hg, n_public, n_outputs, output_bits, input_tys, output_tys, range_lookups, hints]`
- `dsigc to-optic`        : `hg` -> `[fwd_hg, rev_hg, residuals]`
- `dsigc training-step`   : `[hg, n_params, eta]` -> `step_hg`
- `dsigc chain-link`      : `[hg, n_params, eta]` -> `link_hg`
- `dsigc compile-cert`    : `[kind, spec]` -> `[descriptor_bytes, manifest, pin_hex]` (`nfa`: an `SLBC` circuit)
- `dsigc compile-model`   : model spec -> `hg`
- `dsigc check-coeffects` : `[0, hg, input_grades, budget]` | `[1, region, input_grades, budget]` -> `[grades...]`
- `dsigc eval-pan`        : `[prog, entry, flat_inputs]` -> `[flat_outputs...]`
- `dsigc lower-catena-region`  : `[prog, def]` -> the `Weld.Region` as a Lean term
- `dsigc lower-catena-wregion` : `[prog, def, allow_ram]` -> `[wregion, n_inputs, n_outputs, n_nodes, has_ram, has_shout]`
- `dsigc lower-catena-slab`    : `[prog, def, public_inputs]` -> `[slbc, slrn, n_inputs, n_outputs, n_words, n_and, n_mul]`
- `dsigc eval-catena`     : `[prog, def, inputs, memory]` -> `[outputs, memory]` (memory: `[[address, value]...]`)
- `dsigc eval-wregion`    : `[wregion, inputs, tables, angelic, memory]` -> `[outputs, angelic, n_ram, n_shout, memory]`
- `dsigc serve`           : persistent stdio server: 4-byte LE length-prefixed `[cmd_tag, payload_cbor]`
                            -> 4-byte LE length-prefixed `[0, resp_cbor]` or `[1, err_utf8]`.
-/

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit
open Dsig.Emit.Dcbor
open Dsig.Hypergraph
open Dsig.Hypergraph.Weld
open Dsig.Compiler.Coeffects
open Dsig.Compiler.WRegion
open Dsig.Compiler.CatenaLower

namespace Dsigc

/-! ## Fast canonical RFC 8949 §4.2 dCBOR ByteArray encoder & decoder -/

private def pushBe (buf : ByteArray) (k : Nat) (n : Nat) : ByteArray :=
  Id.run do
    let mut b := buf
    for i in [0:k] do
      let shift := (k - 1 - i) * 8
      b := b.push (UInt8.ofNat ((n >>> shift) &&& 0xFF))
    pure b

private def pushHead (buf : ByteArray) (maj n : Nat) : ByteArray :=
  if n < 24 then buf.push (UInt8.ofNat (maj * 32 + n))
  else if n < 256 then pushBe (buf.push (UInt8.ofNat (maj * 32 + 24))) 1 n
  else if n < 65536 then pushBe (buf.push (UInt8.ofNat (maj * 32 + 25))) 2 n
  else if n < 4294967296 then pushBe (buf.push (UInt8.ofNat (maj * 32 + 26))) 4 n
  else pushBe (buf.push (UInt8.ofNat (maj * 32 + 27))) 8 n

private partial def pushCbor (buf : ByteArray) : Cbor → ByteArray
  | .uint n => pushHead buf 0 n
  | .nint n => pushHead buf 1 n
  | .bytes bs =>
    let b := pushHead buf 2 bs.length
    bs.foldl ByteArray.push b
  | .text bs =>
    let b := pushHead buf 3 bs.length
    bs.foldl ByteArray.push b
  | .array xs =>
    let b := pushHead buf 4 xs.length
    xs.foldl pushCbor b
  | .map kvs =>
    let b := pushHead buf 5 kvs.length
    kvs.foldl (fun acc (k, v) => pushCbor (pushCbor acc k) v) b

private def encFast (c : Cbor) : ByteArray := pushCbor ByteArray.empty c

private def bytesSliceLt (a : ByteArray) (aLo aHi bLo bHi : Nat) : Bool :=
  Id.run do
    let aLen := aHi - aLo
    let bLen := bHi - bLo
    let m := min aLen bLen
    for i in [0:m] do
      let x := a.get! (aLo + i)
      let y := a.get! (bLo + i)
      if x < y then return true
      if x > y then return false
    return aLen < bLen

private def readBe (bs : ByteArray) (pos k : Nat) : Nat :=
  Id.run do
    let mut acc := 0
    for i in [0:k] do
      acc := (acc <<< 8) ||| (bs.get! (pos + i)).toNat
    pure acc

private def decHeadBA (bs : ByteArray) (pos : Nat) : Option (Nat × Nat × Nat) :=
  if pos ≥ bs.size then none
  else
    let b := (bs.get! pos).toNat
    let maj := b / 32
    let ai := b % 32
    let p1 := pos + 1
    if ai < 24 then some (maj, ai, p1)
    else if ai == 24 then
      if p1 + 1 > bs.size then none
      else let n := readBe bs p1 1; if n < 24 then none else some (maj, n, p1 + 1)
    else if ai == 25 then
      if p1 + 2 > bs.size then none
      else let n := readBe bs p1 2; if n < 256 then none else some (maj, n, p1 + 2)
    else if ai == 26 then
      if p1 + 4 > bs.size then none
      else let n := readBe bs p1 4; if n < 65536 then none else some (maj, n, p1 + 4)
    else if ai == 27 then
      if p1 + 8 > bs.size then none
      else let n := readBe bs p1 8; if n < 4294967296 then none else some (maj, n, p1 + 8)
    else none

private partial def decAt (bs : ByteArray) (pos : Nat) : Option (Cbor × Nat) := do
  let (maj, n, p) ← decHeadBA bs pos
  if maj == 0 then
    pure (.uint n, p)
  else if maj == 1 then
    pure (.nint n, p)
  else if maj == 2 then
    if p + n > bs.size then none
    else pure (.bytes (bs.extract p (p + n)).data.toList, p + n)
  else if maj == 3 then
    if p + n > bs.size then none
    else pure (.text (bs.extract p (p + n)).data.toList, p + n)
  else if maj == 4 then
    let mut acc : Array Cbor := Array.mkEmpty (min n 4096)
    let mut cur := p
    for _ in [0:n] do
      let (x, nxt) ← decAt bs cur
      acc := acc.push x
      cur := nxt
    pure (.array acc.toList, cur)
  else if maj == 5 then
    let mut acc : Array (Cbor × Cbor) := Array.mkEmpty (min n 64)
    let mut cur := p
    let mut prevKey : Option (Nat × Nat) := none
    for _ in [0:n] do
      let kStart := cur
      let (k, kEnd) ← decAt bs cur
      if let some (pLo, pHi) := prevKey then
        unless bytesSliceLt bs pLo pHi kStart kEnd do none
      prevKey := some (kStart, kEnd)
      let (v, vEnd) ← decAt bs kEnd
      acc := acc.push (k, v)
      cur := vEnd
    pure (.map acc.toList, cur)
  else
    none

private def decFast (bs : ByteArray) : Option Cbor :=
  match decAt bs 0 with
  | some (v, p) => if p == bs.size then some v else none
  | none => none

private def cborTextToString (bs : List UInt8) : Option String :=
  String.fromUTF8? (ByteArray.mk bs.toArray)

/-! ## Fast linear-time `Hg -> Net` conversion -/

private def hgToNetFast (g : Hg) : Net :=
  let sw := g.sWires.toArray
  let tw := g.tWires.toArray
  let so := g.sOffsets.toArray
  let to := g.tOffsets.toArray
  let pa := g.params.toArray
  let oa := g.ops.toArray
  let edges := Id.run do
    let mut acc : Array Edge := Array.mkEmpty oa.size
    for e in [0:oa.size] do
      let op := oa.getD e .add
      let ss := (sw.extract (so.getD e 0) (so.getD (e + 1) 0)).toList
      let ts := (tw.extract (to.getD e 0) (to.getD (e + 1) 0)).toList
      let pl := if op.payloadLen == 0 then []
                else (pa.extract op.payloadAt (op.payloadAt + op.payloadLen)).toList
      acc := acc.push ⟨op, pl, ss, ts⟩
    pure acc.toList
  { wires := g.wires, edges := edges, inputs := g.inputs, outputs := g.outputs }

/-! ## Canonical dCBOR codec for `Weld.Region` -/

private def decodeTy : Cbor → Option Ty
  | .uint 0 => some .word
  | .uint 1 => some .field
  | .uint 2 => some .index
  | _ => none

private def decodePort : Cbor → Option Port
  | .array [.uint 0, .uint i] => some (.inp i)
  | .array [.uint 1, .uint n, .uint k] => some (.out n k)
  | _ => none

private def decodePBin : Nat → Option PBin
  | 0 => some .add | 1 => some .sub | 2 => some .mul
  | 3 => some .and | 4 => some .or | 5 => some .xor
  | _ => none

private def decodePCmp : Nat → Option PCmp
  | 0 => some .equal | 1 => some .notEqual | 2 => some .less
  | 3 => some .notLess | 4 => some .lower | 5 => some .notLower
  | _ => none

private def decodePShift : Nat → Option PShift
  | 0 => some .lsl | 1 => some .lsr | 2 => some .asr
  | _ => none

private def decodeWOp : Cbor → Option WOp
  | .array [.uint 0, .uint b] => (decodePBin b).map .bin
  | .array [.uint 1, .uint c] => (decodePCmp c).map .cmp
  | .array [.uint 2] => some .div
  | .array [.uint 3] => some .rem
  | _ => none

private partial def decodeRegion : Cbor → Option Region
  | .array [.array tysC, .array nodesC, .array outsC] => do
    let tys ← tysC.mapM decodeTy
    let nodes ← nodesC.mapM decodeNode
    let outs ← outsC.mapM decodePort
    pure (.mk tys nodes outs)
  | _ => none
where
  decodeNode : Cbor → Option Node
    | .array [.uint 0, .uint c] => some (.const c)
    | .array [.uint 1, wopC, aC, bC] => do
      let op ← decodeWOp wopC
      let a ← decodePort aC
      let b ← decodePort bC
      pure (.word op a b)
    | .array [.uint 2, .uint s, aC, .uint k] => do
      let sh ← decodePShift s
      let a ← decodePort aC
      pure (.shift sh a k)
    | .array [.uint 3, predC, .array argsC, tC, eC] => do
      let pred ← decodePort predC
      let args ← argsC.mapM decodePort
      let t ← decodeRegion tC
      let e ← decodeRegion eC
      pure (.gamma pred args t e)
    | .array [.uint 4, .uint trip, .array argsC, bodyC] => do
      let args ← argsC.mapM decodePort
      let body ← decodeRegion bodyC
      pure (.theta trip args body)
    | .array [.uint 5, aC] => do
      let a ← decodePort aC
      pure (.embed a)
    | .array [.uint 6, .uint bits, aC] => do
      let a ← decodePort aC
      pure (.narrow bits a)
    | .array [.uint 7, hgC, .array argsC] => do
      let g ← decodeHg hgC
      let args ← argsC.mapM decodePort
      pure (.box (hgToNetFast g) args)
    | _ => none

/-! ## Command 1: `lower-region` -/

private def encodeSingleWeld (c : RegionCircuit) : Cbor :=
  .array [
    encodeHg c.hg,
    .uint c.nPublic,
    .uint c.nOutputs,
    .array (c.outputBits.map fun b => .array (b.toList.map .uint)),
    .array (c.inputTys.map (.uint ∘ tyCode)),
    .array (c.outputTys.map (.uint ∘ tyCode)),
    .uint c.rangeLookups,
    .array (c.hints.map encodeHint)
  ]

private def cmdLowerRegion (req : Cbor) : Except String Cbor := do
  let .array [rC, .array bitsC] := req | throw "lower-region: expected [region, input_bits]"
  let some r := decodeRegion rC | throw "lower-region: invalid region dCBOR"
  let some bits := decodeUints bitsC | throw "lower-region: invalid input_bits"
  let c ← lowerChecked r bits
  unless c.net.ordered do throw "lower-region: lowered netlist is not ordered"
  unless c.hg.wf do throw "lower-region: lowered hypergraph fails wf"
  unless c.hintsOk do throw "lower-region: witness hints check failed"
  pure (encodeSingleWeld c)

/-! ## Command 2: `to-optic` -/

private def cmdToOptic (req : Cbor) : Except String Cbor := do
  let some g := decodeHg req | throw "to-optic: invalid hypergraph dCBOR"
  unless g.wf do throw "to-optic: input hypergraph fails wf"
  let net := hgToNetFast g
  unless net.payloadsOk do throw "to-optic: input netlist payload length mismatch"
  unless opticHyps net do throw "to-optic: input hypergraph fails opticHyps"
  let o := toOptic net
  let fwdHg := o.fwd.toHg
  let revHg := o.rev.toHg
  unless o.fwd.payloadsOk && o.fwd.ordered && fwdHg.wf do
    throw "to-optic: forward leg failed emission checks"
  unless o.rev.payloadsOk && o.rev.ordered && revHg.wf do
    throw "to-optic: reverse leg failed emission checks"
  unless o.fwd.outputs == net.outputs ++ o.residuals &&
      o.rev.inputs.length == o.residuals.length + net.outputs.length &&
      o.rev.outputs.length == net.inputs.length do
    throw "to-optic: optic leg boundary mismatch"
  pure (.array [encodeHg fwdHg, encodeHg revHg, .array (o.residuals.map .uint)])

/-! ## Command 3: `training-step` -/

private def cmdTrainingStep (req : Cbor) : Except String Cbor := do
  let .array [hgC, .uint nP, etaC] := req | throw "training-step: expected [hg, n_params, eta]"
  let some g := decodeHg hgC | throw "training-step: invalid hypergraph dCBOR"
  let some eta := decodeFp etaC | throw "training-step: non-canonical eta"
  unless g.wf do throw "training-step: input hypergraph fails wf"
  let net := hgToNetFast g
  unless nP ≤ net.inputs.length do throw "training-step: n_params exceeds input count"
  unless stepHyps net do throw "training-step: input hypergraph fails stepHyps"
  let st := trainingStep net nP eta
  let stHg := st.toHg
  unless st.payloadsOk && st.ordered && stHg.wf do
    throw "training-step: generated step failed emission checks"
  pure (encodeHg stHg)

/-! ## Command 4: `chain-link` -/

private def cmdChainLink (req : Cbor) : Except String Cbor := do
  let .array [hgC, .uint nP, etaC] := req | throw "chain-link: expected [hg, n_params, eta]"
  let some g := decodeHg hgC | throw "chain-link: invalid hypergraph dCBOR"
  let some eta := decodeFp etaC | throw "chain-link: non-canonical eta"
  unless g.wf do throw "chain-link: input hypergraph fails wf"
  let net := hgToNetFast g
  unless nP ≤ net.inputs.length do throw "chain-link: n_params exceeds input count"
  unless stepHyps net do throw "chain-link: input hypergraph fails stepHyps"
  let st := trainingStep net nP eta
  unless linkHyps st do throw "chain-link: training step fails linkHyps"
  let lk := chainLink st nP (net.inputs.length - nP) net.outputs.length
  let lkHg := lk.toHg
  unless lk.payloadsOk && lk.ordered && lkHg.wf do
    throw "chain-link: generated link failed emission checks"
  pure (encodeHg lkHg)

/-! ## Command 5: `compile-cert` -/

private def validatedDescriptor (name : String) (desc : CanonicalDescriptor) :
    Except String (List UInt8 × String) := do
  match validateDescriptor desc with
  | .error err => throw s!"schema error in {name}: {err}"
  | .ok () => pure ()
  match validateEvalChecks desc with
  | .error err => throw s!"eval check error in {name}: {err}"
  | .ok () => pure ()
  match validateSecondPhase desc with
  | .error err => throw s!"second phase error in {name}: {err}"
  | .ok () => pure ()
  unless Dcbor.WF (encodeDescriptor desc) do
    throw s!"non-canonical CBOR in {name}"
  let (bytes, pin) := descriptorCborBytesAndPin desc
  if bytes.size > maxCanonBytes then
    throw s!"descriptor {name} exceeds size limit"
  pure (bytes.data.toList, pin)

private def cmdCompileCert (req : Cbor) : Except String Cbor := do
  let .array [.text kindBs, .text specBs] := req | throw "compile-cert: expected [kind, spec]"
  let some kind := cborTextToString kindBs | throw "compile-cert: invalid kind UTF-8"
  let some spec := cborTextToString specBs | throw "compile-cert: invalid spec UTF-8"
  if kind == "nfa" then
    let (bytes, pin) := (← Dsig.Emit.NfaSlab.parseNfaSpec spec).artifact
    return .array [.bytes bytes.data.toList, text "", text pin]
  let (desc, manifest) ← match kind with
    | "farkas" => do
      let s ← Dsig.Emit.Certs.parseFarkasSpec spec
      pure (s.descriptor, "")
    | "datalog" => do
      let s ← Dsig.Emit.Datalog.parseDatalog spec
      pure (Dsig.Emit.Datalog.compileDatalogDescriptor s.circuit, s.manifest)
    | "stratified" => do
      let s ← Dsig.Emit.Strat.parseStratified spec
      pure (Dsig.Emit.Strat.compileStratDescriptor s.circuit, s.manifest)
    | "policy" => do
      let s ← Dsig.Policy.Agent.parsePolicy spec
      pure (Dsig.Emit.Strat.compileStratDescriptor s.strat.circuit, s.manifest)
    | "linear" => do
      let c ← Dsig.Horn.Linear.parseLinearSpec spec
      pure (Dsig.Horn.Linear.compileLinearDescriptor c, Dsig.Horn.Linear.linearManifest c)
    | "parity" | "ctl" | "ctl-nu" | "cfg" | "egraph" => do
      let a ← Dsig.Horn.Emit.hornSpec kind spec
      pure (a.descriptor, a.spec.manifest)
    | _ => throw s!"compile-cert: unknown certificate kind `{kind}`"
  let (bytes, pin) ← validatedDescriptor kind desc
  pure (.array [.bytes bytes, text manifest, text pin])

/-! ## Command 6: `compile-model` (dynamic model & bench circuit generation) -/

private def namedModelOrBench (name : String) : Except String Net :=
  match name with
  | "hadamard_1024_s2026" => .ok (hadamardNet 10 (splitmixSigns 2026 1024))
  | "lora_8x128_s77_r2_b64" => .ok (bonsaiLora 8 128 77 2 6 false)
  | "lora_8x128_s77_r2_b64_sq" => .ok (bonsaiLora 8 128 77 2 6 true)
  | "lora_8x128_s77_r1_b64_sq" => .ok (bonsaiLora 8 128 77 1 6 true)
  | "lora_64x256_s3_r4_b256_sq" => .ok (bonsaiLora 64 256 3 4 8 true)
  | "lora_256x1024_s3_r16_b1024_sq" => .ok (bonsaiLora 256 1024 3 16 10 true)
  | "agentic_lora_w0" => .ok (agenticLoraNet agenticW0)
  | "bench_recurrence_t256_d32" => .ok (recurrenceNet 256 32 (Fp61.ofNat 3) false)
  | "bench_recurrence_t256_d32_readout" => .ok (recurrenceNet 256 32 (Fp61.ofNat 3) true)
  | "bench_layered_w4096_d16" => .ok (runBld 5 (benchLayered 4096 16)).1
  | _ =>
    match egraphNets.find? (·.1 == name) with
    | some (_, net) => .ok net
    | none => .error s!"compile-model: unknown circuit `{name}`"

private def cmdCompileModel (req : Cbor) : Except String Cbor := do
  let net ← match req with
    | .array [.uint 0, .uint rows, .uint cols, .uint seed, .uint rank, .uint k, .uint sq] => do
      unless k % 2 == 0 do throw "compile-model: Hadamard block exponent must be even"
      unless cols > 0 && cols % 128 == 0 && cols % (2 ^ k) == 0 do
        throw "compile-model: cols must be positive and divisible by 128 and 2^k"
      unless rows > 0 && rank > 0 do throw "compile-model: rows and rank must be positive"
      pure (bonsaiLora rows cols seed.toUInt64 rank k (sq != 0))
    | .array [.uint 1, .uint k, .uint seed] => do
      unless k % 2 == 0 do throw "compile-model: Hadamard exponent must be even"
      pure (hadamardNet k (splitmixSigns seed.toUInt64 (2 ^ k)))
    | .array [.uint 2, .array w0C] => do
      let some w0 := Dsig.Ir.mapListOpt decodeFp w0C | throw "compile-model: invalid w0 field elements"
      unless w0.length == 8 do throw "compile-model: agentic lora expects 8 w0 entries"
      pure (agenticLoraNet w0)
    | .array [.uint 3, .text nameBs] => do
      let some name := cborTextToString nameBs | throw "compile-model: invalid name UTF-8"
      namedModelOrBench name
    | .array [.uint 4, .uint t, .uint d, alphaC, .uint readout] => do
      let some alpha := decodeFp alphaC | throw "compile-model: invalid alpha"
      pure (recurrenceNet t d alpha (readout != 0))
    | .array [.uint 5, .uint width, .uint depth, .uint seed] =>
      pure (runBld seed.toUInt64 (benchLayered width depth)).1
    | _ => throw "compile-model: invalid model specification"
  let hg := net.toHg
  unless net.payloadsOk && net.ordered && hg.wf do
    throw "compile-model: generated circuit failed emission checks"
  pure (encodeHg hg)

/-! ## Command 7: `check-coeffects` -/

private def decodeUsage : Cbor → Option Usage
  | .uint 0 => some .zero
  | .uint 1 => some .one
  | .uint 2 => some .many
  | _ => none

private def encodeUsage : Usage → Cbor
  | .zero => .uint 0
  | .one => .uint 1
  | .many => .uint 2

private def decodeWidthGrade : Cbor → Option WidthGrade
  | .array [] => some .inf
  | .array [.uint b] => some (.finite b)
  | _ => none

private def encodeWidthGrade : WidthGrade → Cbor
  | .inf => .array []
  | .finite b => .array [.uint b]

private def decodeCoeffect : Cbor → Option Coeffect
  | .array [uC, wC] => do
    let u ← decodeUsage uC
    let w ← decodeWidthGrade wC
    pure ⟨u, w⟩
  | _ => none

private def encodeCoeffect (c : Coeffect) : Cbor :=
  .array [encodeUsage c.usage, encodeWidthGrade c.width]

private def coeffectErrMsg : CoeffectError → String
  | .malformedGraph msg => s!"malformed graph: {msg}"
  | .arityMismatch exp got => s!"arity mismatch: expected {exp}, found {got}"
  | .affineReuse w uses => s!"affine reuse of wire {w} ({uses} uses)"
  | .budgetExceeded w g b => s!"budget exceeded on wire {w}: grade {repr g} > {b}"
  | .portOutOfRange msg => s!"port out of range: {msg}"

private def cmdCheckCoeffects (req : Cbor) : Except String Cbor := do
  match req with
  | .array [.uint 0, hgC, .array gradesC, .uint budget] =>
    let some g := decodeHg hgC | throw "check-coeffects: invalid hg"
    let some gs := gradesC.mapM decodeCoeffect | throw "check-coeffects: invalid input grades"
    match checkHgCoeffects g gs budget with
    | .ok out => pure (.array (out.map encodeCoeffect))
    | .error e => throw (coeffectErrMsg e)
  | .array [.uint 1, regC, .array gradesC, .uint budget] =>
    let some r := decodeRegion regC | throw "check-coeffects: invalid region"
    let some gs := gradesC.mapM decodeCoeffect | throw "check-coeffects: invalid input grades"
    match checkRegionCoeffects r gs budget with
    | .ok out => pure (.array (out.map encodeCoeffect))
    | .error e => throw (coeffectErrMsg e)
  | _ => throw "check-coeffects: expected [0|1, target, input_grades, budget]"

/-! ## Command 8: `eval-pan` (64-bit `panSem` reference evaluator in Lean) -/

private inductive PanExp where
  | const (c : UInt64)
  | var (x : String)
  | base
  | struct (es : List PanExp)
  | field (i : Nat) (e : PanExp)
  | load (a : PanExp)
  | bin (op : PBin) (a b : PanExp)
  | cmp (op : PCmp) (a b : PanExp)
  | shift (op : PShift) (a : PanExp) (n : Nat)

private inductive PanStmt where
  | skip
  | dec (x : String) (sh : Nat) (e : PanExp)
  | decCall (x : String) (sh : Nat) (f : String) (args : List PanExp)
  | assign (x : String) (e : PanExp)
  | assignCall (x : String) (f : String) (args : List PanExp)
  | call (f : String) (args : List PanExp)
  | store (a v : PanExp)
  | ite (c : PanExp) (t e : List PanStmt)
  | while_ (c : PanExp) (b : List PanStmt)
  | break_
  | continue_
  | ret (e : PanExp)
  | raise (eid : String) (e : PanExp)
  | block (b : List PanStmt)

private structure PanFun where
  name : String
  params : List (String × Nat)
  retShape : Nat
  body : List PanStmt

private inductive PanVal where
  | w (v : UInt64)
  | s (vs : List PanVal)

private def PanVal.shape : PanVal → Nat
  | .w _ => 1
  | .s vs => vs.length

private def PanVal.asWord : PanVal → Except String UInt64
  | .w v => .ok v
  | .s _ => .error "panSem: expected word, found struct"

private partial def PanVal.flatten : PanVal → List UInt64
  | .w v => [v]
  | .s vs => vs.flatMap PanVal.flatten

private inductive PanFlow where
  | normal
  | break_
  | continue_
  | ret (v : PanVal)

private structure PanState where
  mem : Std.HashMap UInt64 UInt64 := {}
  base : UInt64 := (1 : UInt64) <<< 20
  fuel : Nat := 1 <<< 28
  depth : Nat := 0

private def evalPanBin (op : PBin) (a b : UInt64) : UInt64 :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b

private def toS64 (a : UInt64) : Int :=
  let n := a.toNat
  if n < 2 ^ 63 then (n : Int) else (n : Int) - (2 ^ 64 : Int)

private def evalPanCmp (op : PCmp) (a b : UInt64) : UInt64 :=
  let ok := match op with
    | .equal => a == b
    | .notEqual => a != b
    | .less => decide (toS64 a < toS64 b)
    | .notLess => decide (toS64 a ≥ toS64 b)
    | .lower => a < b
    | .notLower => a ≥ b
  if ok then 1 else 0

private def evalPanShift (op : PShift) (a : UInt64) (n : Nat) : Except String UInt64 :=
  if n ≥ 64 then .error s!"panSem: shift by {n} >= 64"
  else
    let k := n.toUInt64
    match op with
    | .lsl => .ok (a <<< k)
    | .lsr => .ok (a >>> k)
    | .asr =>
      if a.toNat < 2 ^ 63 then .ok (a >>> k)
      else .ok ((a >>> k) ||| (if n == 0 then 0 else ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - n).toUInt64)))

private def envLookup (env : List (String × PanVal)) (x : String) : Except String PanVal :=
  match env.reverse.find? (·.1 == x) with
  | some (_, v) => .ok v
  | none => .error s!"panSem: unbound {x}"

private def envAssign (env : List (String × PanVal)) (x : String) (v : PanVal) :
    Except String (List (String × PanVal)) :=
  let rec go : List (String × PanVal) → Except String (List (String × PanVal))
    | [] => .error s!"panSem: assign to undeclared {x}"
    | (n, old) :: rest =>
      if n == x then
        if old.shape != v.shape then .error s!"panSem: assign shape mismatch for {x}"
        else .ok ((n, v) :: rest)
      else do
        let r ← go rest
        .ok ((n, old) :: r)
  (go env.reverse).map List.reverse

private partial def evalPanExp (st : PanState) (env : List (String × PanVal)) : PanExp → Except String PanVal
  | .const c => .ok (.w c)
  | .var x => envLookup env x
  | .base => .ok (.w st.base)
  | .struct es => do .ok (.s (← es.mapM (evalPanExp st env)))
  | .field i e => do
    match ← evalPanExp st env e with
    | .s vs =>
      match vs[i]? with
      | some v => .ok v
      | none => .error "panSem: field out of range"
    | .w _ => .error "panSem: field of non-struct"
  | .load a => do
    let addr ← (← evalPanExp st env a).asWord
    if addr % 8 != 0 then .error s!"panSem: unaligned load {addr}"
    match st.mem.get? addr with
    | some v => .ok (.w v)
    | none => .error s!"panSem: load of unwritten {addr}"
  | .bin op a b => do
    let av ← (← evalPanExp st env a).asWord
    let bv ← (← evalPanExp st env b).asWord
    .ok (.w (evalPanBin op av bv))
  | .cmp op a b => do
    let av ← (← evalPanExp st env a).asWord
    let bv ← (← evalPanExp st env b).asWord
    .ok (.w (evalPanCmp op av bv))
  | .shift op a n => do
    let av ← (← evalPanExp st env a).asWord
    .ok (.w (← evalPanShift op av n))

private partial def evalPanCall (funs : Std.HashMap String PanFun) (name : String)
    (args : List PanVal) (st : PanState) : Except String (PanVal × PanState) := do
  let some f := funs.get? name | throw s!"panSem: no function {name}"
  if f.params.length != args.length ||
      (f.params.zip args).any (fun ((_, sh), a) => sh != a.shape) then
    throw s!"panSem: call shape mismatch for {name}"
  if st.depth ≥ 256 then throw "panSem: call depth"
  let env := (f.params.map (·.1)).zip args
  let (flow, _, st1) ← evalPanBlock funs f.body env { st with depth := st.depth + 1 }
  let st2 := { st1 with depth := st.depth }
  match flow with
  | .ret v =>
    if v.shape == f.retShape then .ok (v, st2)
    else throw s!"panSem: {name} returned wrong shape"
  | _ => throw s!"panSem: {name} fell off end without return"
where
  evalPanBlock (funs : Std.HashMap String PanFun) (stmts : List PanStmt)
      (env : List (String × PanVal)) (st : PanState) :
      Except String (PanFlow × List (String × PanVal) × PanState) := do
    let mark := env.length
    let (flow, env1, st1) ← evalPanStmts funs stmts env st
    .ok (flow, env1.take mark, st1)

  evalPanStmts (funs : Std.HashMap String PanFun) (stmts : List PanStmt)
      (env : List (String × PanVal)) (st : PanState) :
      Except String (PanFlow × List (String × PanVal) × PanState) := do
    let mut env := env
    let mut st := st
    for s in stmts do
      if st.fuel == 0 then throw "panSem: out of fuel"
      st := { st with fuel := st.fuel - 1 }
      match s with
      | .skip => pure ()
      | .dec x sh e =>
        let v ← evalPanExp st env e
        if v.shape != sh then throw s!"panSem: declared shape of {x}"
        env := env ++ [(x, v)]
      | .decCall x sh fn a =>
        let args ← a.mapM (evalPanExp st env)
        let (v, st') ← evalPanCall funs fn args st
        st := st'
        if v.shape != sh then throw s!"panSem: declared shape of {x}"
        env := env ++ [(x, v)]
      | .assign x e =>
        let v ← evalPanExp st env e
        env ← envAssign env x v
      | .assignCall x fn a =>
        let args ← a.mapM (evalPanExp st env)
        let (v, st') ← evalPanCall funs fn args st
        st := st'
        env ← envAssign env x v
      | .call fn a =>
        let args ← a.mapM (evalPanExp st env)
        let (_, st') ← evalPanCall funs fn args st
        st := st'
      | .store a v =>
        let addr ← (← evalPanExp st env a).asWord
        let val ← (← evalPanExp st env v).asWord
        if addr % 8 != 0 then throw s!"panSem: unaligned store {addr}"
        st := { st with mem := st.mem.insert addr val }
      | .ite c t e =>
        let cond ← (← evalPanExp st env c).asWord
        let branch := if cond != 0 then t else e
        let (flow, env', st') ← evalPanBlock funs branch env st
        env := env'; st := st'
        match flow with
        | .normal => pure ()
        | f => return (f, env, st)
      | .while_ c b =>
        let mut looping := true
        while looping do
          if st.fuel == 0 then throw "panSem: out of fuel"
          st := { st with fuel := st.fuel - 1 }
          let cond ← (← evalPanExp st env c).asWord
          if cond == 0 then
            looping := false
          else
            let (flow, env', st') ← evalPanBlock funs b env st
            env := env'; st := st'
            match flow with
            | .normal | .continue_ => pure ()
            | .break_ => looping := false
            | f@(.ret _) => return (f, env, st)
      | .break_ => return (.break_, env, st)
      | .continue_ => return (.continue_, env, st)
      | .ret e => return (.ret (← evalPanExp st env e), env, st)
      | .raise eid _ => throw s!"panSem: uncaught exception {eid}"
      | .block b =>
        let (flow, env', st') ← evalPanBlock funs b env st
        env := env'; st := st'
        match flow with
        | .normal => pure ()
        | f => return (f, env, st)
    return (.normal, env, st)

private partial def decodePanExp : Cbor → Option PanExp
  | .array [.uint 0, .uint c] => some (.const c.toUInt64)
  | .array [.uint 1, .text x] => (cborTextToString x).map .var
  | .array [.uint 2] => some .base
  | .array [.uint 3, .array es] => (es.mapM decodePanExp).map .struct
  | .array [.uint 4, .uint i, e] => (decodePanExp e).map (.field i)
  | .array [.uint 5, a] => (decodePanExp a).map .load
  | .array [.uint 6, .uint op, a, b] => do
    let op ← decodePBin op
    pure (.bin op (← decodePanExp a) (← decodePanExp b))
  | .array [.uint 7, .uint op, a, b] => do
    let op ← decodePCmp op
    pure (.cmp op (← decodePanExp a) (← decodePanExp b))
  | .array [.uint 8, .uint op, a, .uint n] => do
    let op ← decodePShift op
    pure (.shift op (← decodePanExp a) n)
  | _ => none

private partial def decodePanStmt : Cbor → Option PanStmt
  | .array [.uint 0] => some .skip
  | .array [.uint 1, .text x, .uint sh, e] => do
    pure (.dec (← cborTextToString x) sh (← decodePanExp e))
  | .array [.uint 2, .text x, .uint sh, .text f, .array args] => do
    pure (.decCall (← cborTextToString x) sh (← cborTextToString f) (← args.mapM decodePanExp))
  | .array [.uint 3, .text x, e] => do
    pure (.assign (← cborTextToString x) (← decodePanExp e))
  | .array [.uint 4, .text x, .text f, .array args] => do
    pure (.assignCall (← cborTextToString x) (← cborTextToString f) (← args.mapM decodePanExp))
  | .array [.uint 5, .text f, .array args] => do
    pure (.call (← cborTextToString f) (← args.mapM decodePanExp))
  | .array [.uint 6, a, v] => do
    pure (.store (← decodePanExp a) (← decodePanExp v))
  | .array [.uint 7, c, .array t, .array e] => do
    pure (.ite (← decodePanExp c) (← t.mapM decodePanStmt) (← e.mapM decodePanStmt))
  | .array [.uint 8, c, .array b] => do
    pure (.while_ (← decodePanExp c) (← b.mapM decodePanStmt))
  | .array [.uint 9] => some .break_
  | .array [.uint 10] => some .continue_
  | .array [.uint 11, e] => (decodePanExp e).map .ret
  | .array [.uint 12, .text eid, e] => do
    pure (.raise (← cborTextToString eid) (← decodePanExp e))
  | .array [.uint 13, .array b] => (b.mapM decodePanStmt).map .block
  | _ => none

private def decodePanFun : Cbor → Option PanFun
  | .array [.text nameBs, .array paramsC, .uint retSh, .array bodyC] => do
    let name ← cborTextToString nameBs
    let params ← paramsC.mapM fun
      | .array [.text pn, .uint sh] => do pure (← cborTextToString pn, sh)
      | _ => none
    let body ← bodyC.mapM decodePanStmt
    pure ⟨name, params, retSh, body⟩
  | _ => none

private def cmdEvalPan (req : Cbor) : Except String Cbor := do
  let .array [.array funsC, .text entryBs, .array insC] := req
    | throw "eval-pan: expected [funs, entry, inputs]"
  let some funsList := funsC.mapM decodePanFun | throw "eval-pan: invalid program dCBOR"
  let some entry := cborTextToString entryBs | throw "eval-pan: invalid entry name"
  let some flatIn := decodeUints insC | throw "eval-pan: invalid inputs"
  let mut funMap : Std.HashMap String PanFun := {}
  for f in funsList do
    funMap := funMap.insert f.name f
  let some ef := funMap.get? entry | throw s!"eval-pan: no function {entry}"
  let mut rem := flatIn.map Nat.toUInt64
  let mut args : List PanVal := []
  for (_, sh) in ef.params do
    if rem.length < sh then throw "eval-pan: argument count"
    let ws := rem.take sh
    rem := rem.drop sh
    args := args ++ [if sh == 1 then .w (ws.headD 0) else .s (ws.map .w)]
  if !rem.isEmpty then throw "eval-pan: argument count"
  let (res, _) ← evalPanCall funMap entry args {}
  pure (.array (res.flatten.map fun w => .uint w.toNat))

/-! ## Commands 9..13: Catena CSR OpenHypergraph -> `WRegion` / `Weld.Region` / Direct Eval -/

private partial def decodeCatenaObj : Cbor → Option CatenaObj
  | .array [.uint 0] => some .empty
  | .array [.uint 1, .uint i] => some (.leaf i)
  | .array [.uint 2, .text opBs, .uint ar, .array argsC] => do
    let op ← cborTextToString opBs
    let args ← argsC.mapM decodeCatenaObj
    pure (.node op ar args)
  | _ => none

private def decodeCatenaEdge : Cbor → Option CatenaEdge
  | .array [.text opBs, .array ssC, .array tsC, .array srcsC, .array tgtsC] => do
    let op ← cborTextToString opBs
    let ss ← decodeUints ssC
    let ts ← decodeUints tsC
    let srcs ← decodeUints srcsC
    let tgts ← decodeUints tgtsC
    pure ⟨op, ss, ts, srcs, tgts⟩
  | _ => none

private def decodeCatenaTerm : Cbor → Option CatenaTerm
  | .array [.text nameBs, .array nodesC, .array edgesC, .array srcsC, .array tgtsC, .uint qEmpty] => do
    let name ← cborTextToString nameBs
    let nodes ← nodesC.mapM decodeCatenaObj
    let edges ← edgesC.mapM decodeCatenaEdge
    let srcs ← decodeUints srcsC
    let tgts ← decodeUints tgtsC
    pure ⟨name, nodes, edges, srcs, tgts, qEmpty != 0⟩
  | _ => none

private def decodeCatenaProg : Cbor → Option CatenaProg
  | .array [.array defsC, .array entriesC] => do
    let terms ← defsC.mapM decodeCatenaTerm
    let entries ← entriesC.mapM fun
      | .text bs => cborTextToString bs
      | _ => none
    pure ⟨terms.map fun t => (t.name, t), entries⟩
  | _ => none

private def encodeWPort : WPort → Cbor
  | .inp i => .array [.uint 0, .uint i]
  | .out n k => .array [.uint 1, .uint n, .uint k]

private def decodeWPort : Cbor → Option WPort
  | .array [.uint 0, .uint i] => some (.inp i)
  | .array [.uint 1, .uint n, .uint k] => some (.out n k)
  | _ => none

private def encodeWBinOp : WBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .udiv => 3
  | .urem => 4 | .and => 5 | .or => 6 | .xor => 7

private def decodeWBinOp : Nat → Option WBinOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .udiv
  | 4 => some .urem | 5 => some .and | 6 => some .or | 7 => some .xor
  | _ => none

private def encodeWCmpOp : WCmpOp → Nat
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4
  | .uge => 5 | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9

private def decodeWCmpOp : Nat → Option WCmpOp
  | 0 => some .eq | 1 => some .ne | 2 => some .ult | 3 => some .ule | 4 => some .ugt
  | 5 => some .uge | 6 => some .slt | 7 => some .sle | 8 => some .sgt | 9 => some .sge
  | _ => none

private def encodeWShiftOp : WShiftOp → Nat
  | .lsl => 0 | .lsr => 1 | .asr => 2

private def decodeWShiftOp : Nat → Option WShiftOp
  | 0 => some .lsl | 1 => some .lsr | 2 => some .asr
  | _ => none

private def encodeWGuard : WGuard → Nat
  | .rangeOnly => 0 | .mulEq => 1 | .addEq => 2
  | .ultDep => 3 | .uleDep => 4 | .inBounds => 5

private def decodeWGuard : Nat → Option WGuard
  | 0 => some .rangeOnly | 1 => some .mulEq | 2 => some .addEq
  | 3 => some .ultDep | 4 => some .uleDep | 5 => some .inBounds
  | _ => none

private def encodeWRegSort : WRegSort → Cbor
  | .word64 => .array [.uint 0]
  | .bool => .array [.uint 1]
  | .slice len => .array [.uint 2, .uint len]
  | .fp61 => .array [.uint 3]

private def decodeWRegSort : Cbor → Option WRegSort
  | .array [.uint 0] => some .word64
  | .array [.uint 1] => some .bool
  | .array [.uint 2, .uint len] => some (.slice len)
  | .array [.uint 3] => some .fp61
  | _ => none

private local instance : Inhabited Cbor := ⟨.uint 0⟩

private partial def encodeWRegion : WRegion → Cbor
  | .mk ins nodes outs =>
    .array [.array (ins.map encodeWRegSort), .array (nodes.map encodeWNode), .array (outs.map encodeWPort)]
where
  encodeWNode : WNode → Cbor
    | .const64 c => .array [.uint 0, .uint c.toNat]
    | .binOp op a b => .array [.uint 1, .uint (encodeWBinOp op), encodeWPort a, encodeWPort b]
    | .cmpOp op a b => .array [.uint 2, .uint (encodeWCmpOp op), encodeWPort a, encodeWPort b]
    | .shiftConst op a k => .array [.uint 3, .uint (encodeWShiftOp op), encodeWPort a, .uint k]
    | .assertNz c => .array [.uint 4, encodeWPort c]
    | .gamma p args t e => .array [.uint 5, encodeWPort p, .array (args.map encodeWPort), encodeWRegion t, encodeWRegion e]
    | .theta trip args body => .array [.uint 6, .uint trip, .array (args.map encodeWPort), encodeWRegion body]
    | .angelicWitness w g deps => .array [.uint 7, .uint w, .uint (encodeWGuard g), .array (deps.map encodeWPort)]
    | .ramLoad lv av => .array [.uint 8, encodeWPort lv, encodeWPort av]
    | .ramStore lv av vv => .array [.uint 9, encodeWPort lv, encodeWPort av, encodeWPort vv]
    | .shoutRead tid lv iv => .array [.uint 10, .uint tid, encodeWPort lv, encodeWPort iv]
    | .coprocCall _ i o => .array [.uint 11, encodeWPort i, encodeWPort o]

private partial def decodeWRegion : Cbor → Option WRegion
  | .array [.array insC, .array nodesC, .array outsC] => do
    let ins ← insC.mapM decodeWRegSort
    let nodes ← nodesC.mapM decodeWNode
    let outs ← outsC.mapM decodeWPort
    pure (.mk ins nodes outs)
  | _ => none
where
  decodeWNode : Cbor → Option WNode
    | .array [.uint 0, .uint c] => some (.const64 (BitVec.ofNat 64 c))
    | .array [.uint 1, .uint op, aC, bC] => do
      pure (.binOp (← decodeWBinOp op) (← decodeWPort aC) (← decodeWPort bC))
    | .array [.uint 2, .uint op, aC, bC] => do
      pure (.cmpOp (← decodeWCmpOp op) (← decodeWPort aC) (← decodeWPort bC))
    | .array [.uint 3, .uint op, aC, .uint k] => do
      pure (.shiftConst (← decodeWShiftOp op) (← decodeWPort aC) k)
    | .array [.uint 4, cC] => (decodeWPort cC).map .assertNz
    | .array [.uint 5, pC, .array argsC, tC, eC] => do
      pure (.gamma (← decodeWPort pC) (← argsC.mapM decodeWPort) (← decodeWRegion tC) (← decodeWRegion eC))
    | .array [.uint 6, .uint trip, .array argsC, bodyC] => do
      pure (.theta trip (← argsC.mapM decodeWPort) (← decodeWRegion bodyC))
    | .array [.uint 7, .uint w, .uint g, .array depsC] => do
      pure (.angelicWitness w (← decodeWGuard g) (← depsC.mapM decodeWPort))
    | .array [.uint 8, lC, aC] => do
      pure (.ramLoad (← decodeWPort lC) (← decodeWPort aC))
    | .array [.uint 9, lC, aC, vC] => do
      pure (.ramStore (← decodeWPort lC) (← decodeWPort aC) (← decodeWPort vC))
    | .array [.uint 10, .uint tid, lC, iC] => do
      pure (.shoutRead tid (← decodeWPort lC) (← decodeWPort iC))
    | .array [.uint 11, iC, oC] => do
      pure (.coprocCall .intMul129 (← decodeWPort iC) (← decodeWPort oC))
    | _ => none

private partial def wregionStats : WRegion → Nat × Bool × Bool
  | .mk _ nodes _ =>
    nodes.foldl (fun (cnt, hasRam, hasShout) n =>
      match n with
      | .gamma _ _ t e =>
        let (ct, rt, st) := wregionStats t
        let (ce, re, se) := wregionStats e
        (cnt + 1 + ct + ce, hasRam || rt || re, hasShout || st || se)
      | .theta _ _ b =>
        let (cb, rb, sb) := wregionStats b
        (cnt + 1 + cb, hasRam || rb, hasShout || sb)
      | .ramLoad .. | .ramStore .. => (cnt + 1, true, hasShout)
      | .shoutRead .. => (cnt + 1, hasRam, true)
      | _ => (cnt + 1, hasRam, hasShout)) (0, false, false)

private def resolveProg (store : Std.HashMap Nat CatenaProg) (c : Cbor) : Except String CatenaProg :=
  match c with
  | .uint h =>
    match store.get? h with
    | some p => .ok p
    | none => .error s!"GRAPH|unknown catena program handle {h}"
  | other =>
    match decodeCatenaProg other with
    | some p => .ok p
    | none => .error "GRAPH|invalid CatenaProg dCBOR"

private def cmdLowerCatenaRegion (store : Std.HashMap Nat CatenaProg) (req : Cbor) : Except String Cbor := do
  let .array [progC, .text defBs] := req | throw "GRAPH|lower-catena-region: expected [prog_or_handle, def]"
  let prog ← resolveProg store progC
  let some defName := cborTextToString defBs | throw "GRAPH|invalid def UTF-8"
  match lowerCatenaProgToWeldRegion prog defName with
  | .ok r => pure (text r.term)
  | .error e => throw e.encodeMsg

private def cmdLowerCatenaWRegion (store : Std.HashMap Nat CatenaProg) (req : Cbor) : Except String Cbor := do
  let .array [progC, .text defBs, .uint allowRam] := req
    | throw "GRAPH|lower-catena-wregion: expected [prog_or_handle, def, allow_ram]"
  let prog ← resolveProg store progC
  let some defName := cborTextToString defBs | throw "GRAPH|invalid def UTF-8"
  match lowerCatenaProgToWRegion prog defName (allowRam != 0) with
  | .ok wr =>
    let (nodeCnt, hasRam, hasShout) := wregionStats wr
    pure (.array [
      encodeWRegion wr,
      .uint wr.inputs.length,
      .uint wr.outputs.length,
      .uint nodeCnt,
      .uint (if hasRam then 1 else 0),
      .uint (if hasShout then 1 else 0)
    ])
  | .error e => throw e.encodeMsg

namespace CatenaSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

/-- A flag can be unknown on both successor paths. Bound speculative expansion on untrusted
requests to at most 2⁸ paths per loop. Only the top-level loops visited by `superAll` count. -/
def eligible (r : WRegion) : Bool := Id.run do
  let mut found := false
  for node in r.nodes do
    if let .theta trip args body := node then
      if (Loop.Loop.of? args.length [] 8 body).isSome then
        if trip > 8 then return false
        found := true
  return found

def checked (r : WRegion) (c : SlabCircuit) : Option (SlabCircuit × List Def) :=
  let circuit : Circuit := ⟨c, []⟩
  let ins := List.range r.inputs.length
  let order := circuit.schedule ins
  if circuit.runOkFast (fun _ => none) ins order then some (c, order) else none

/-- The original compiler and schedule check. Its two errors are part of the command protocol. -/
def ordinary (pub : List Nat) (r : WRegion) : Except String (SlabCircuit × List Def) :=
  match Slab.compile [] pub r with
  | none => .error "a node without a circuit, or a public input out of range"
  | some a =>
    match checked r a with
    | none => .error "a word no row defines"
    | some p => .ok p

/-- The generic selector can swap equal-cost circuits. For Catena, require at least
one strict gain and no increase in any kind of row or in witness words. -/
abbrev Improves (b a : SlabCircuit) : Prop :=
  b.andRows.length ≤ a.andRows.length ∧ b.mulRows.length ≤ a.mulRows.length ∧
  b.shoutReads.length ≤ a.shoutReads.length ∧ b.numWords ≤ a.numWords ∧
  (b.andRows.length < a.andRows.length ∨ b.mulRows.length < a.mulRows.length ∨
    b.shoutReads.length < a.shoutReads.length ∨ b.numWords < a.numWords)

def scheduleBetter (r : WRegion) (a : SlabCircuit) (candidate : Option SlabCircuit) :=
  candidate.bind fun c => if Improves c a then checked r c else none

/-- Validate the ordinary plan first. Only a strict improvement with its own checked
schedule may replace it. A failed candidate reuses both the original circuit and order. -/
def select (pub : List Nat) (r : WRegion) (candidate : Unit → Option SlabCircuit) :
    Except String (SlabCircuit × List Def) :=
  match ordinary pub (Opt.optimize r) with
  | .error e => .error e
  | .ok p =>
    let better := if eligible r then scheduleBetter r p.1 (candidate ()) else none
    .ok (better.getD p)

def plan (pub : List Nat) (r : WRegion) :=
  select pub r fun _ => Loop.compileBest 8 [] pub r

/-- The ordinary plan has already been compiled and scheduled. Compute only the missing
candidate. `plan_eq_fast` justifies this even when `compileBest` would return the baseline. -/
def planFast (pub : List Nat) (r : WRegion) :=
  select pub r fun _ => Slab.compileOpt [] pub (Loop.superAll 8 r)

theorem plan_error (pub : List Nat) (r : WRegion) (e : String) :
    plan pub r = .error e ↔ ordinary pub (Opt.optimize r) = .error e := by
  unfold plan select
  cases ordinary pub (Opt.optimize r) <;> simp

private theorem checked_spec {r : WRegion} {a c : SlabCircuit} {ds : List Def}
    (h : checked r a = some (c, ds)) :
    c = a ∧ (Circuit.mk c []).runOk (fun _ => none) (List.range r.inputs.length) ds = true := by
  unfold checked at h
  dsimp only at h
  split at h
  · rename_i hok
    cases h
    exact ⟨rfl, Circuit.runOk_of_fast hok⟩
  · cases h

private theorem ordinary_spec {pub : List Nat} {r : WRegion} {a : SlabCircuit} {order : List Def}
    (h : ordinary pub (Opt.optimize r) = .ok (a, order)) :
    Slab.compileOpt [] pub r = some a ∧
    (Circuit.mk a []).runOk (fun _ => none) (List.range r.inputs.length) order = true := by
  unfold ordinary at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · cases h
    · rename_i p hp
      cases h
      obtain ⟨rfl, hok⟩ := checked_spec hp
      rw [Slab.optimize_inputs] at hok
      exact ⟨hc, hok⟩

private theorem scheduleBetter_best {pub : List Nat} {r : WRegion} {a : SlabCircuit}
    (ha : Slab.compileOpt [] pub r = some a) :
    scheduleBetter r a (Loop.compileBest 8 [] pub r) =
    scheduleBetter r a (Slab.compileOpt [] pub (Loop.superAll 8 r)) := by
  have tie : ¬ Improves a a := by simp [Improves]
  simp only [Loop.compileBest, ha]
  cases Slab.compileOpt [] pub (Loop.superAll 8 r) with
  | none => simp [scheduleBetter, tie]
  | some b =>
    by_cases le : b.andRows.length ≤ a.andRows.length ∧ b.mulRows.length ≤ a.mulRows.length ∧
        b.shoutReads.length ≤ a.shoutReads.length
    · simp [le]
    · have bad : ¬ Improves b a := fun h => le ⟨h.1, h.2.1, h.2.2.1⟩
      simp only [le, ↓reduceIte, scheduleBetter, Option.bind_some, tie, bad]

@[csimp] theorem plan_eq_fast : plan = planFast := by
  funext pub r
  unfold plan planFast select
  cases h : ordinary pub (Opt.optimize r) with
  | error _ => rfl
  | ok p =>
    obtain ⟨a, order⟩ := p
    dsimp only
    rw [scheduleBetter_best (ordinary_spec h).1]

/-- Every successful selection has a successful ordinary plan. It either retains that exact
circuit and order, or uses the result of `compileBest` with a strict gain. -/
theorem plan_spec {pub : List Nat} {r : WRegion} {c : SlabCircuit} {ds : List Def}
    (h : plan pub r = .ok (c, ds)) :
    Loop.Implements [] pub r c ∧
    (Circuit.mk c []).runOk (fun _ => none) (List.range r.inputs.length) ds = true ∧
    ∃ a order, ordinary pub (Opt.optimize r) = .ok (a, order) ∧
      ((c = a ∧ ds = order) ∨ (Loop.compileBest 8 [] pub r = some c ∧ Improves c a)) := by
  unfold plan select at h
  split at h
  · cases h
  · rename_i p hp
    obtain ⟨a, order⟩ := p
    obtain ⟨ha, hok⟩ := ordinary_spec hp
    dsimp only at h
    generalize hb : (if eligible r then scheduleBetter r a (Loop.compileBest 8 [] pub r)
      else none) = chosen at h
    cases chosen with
    | none =>
      simp only [Option.getD_none, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Loop.compileOpt_implements ha, hok, a, order, hp, .inl ⟨rfl, rfl⟩⟩
    | some p =>
      simp only [Option.getD_some, Except.ok.injEq] at h
      subst p
      split at hb
      · unfold scheduleBetter at hb
        obtain ⟨b, hbest, hd⟩ := Option.bind_eq_some_iff.mp hb
        split at hd
        · rename_i gain
          obtain ⟨rfl, horder⟩ := checked_spec hd
          exact ⟨Loop.compileBest_implements hbest, horder, a, order, hp, .inr ⟨hbest, gain⟩⟩
        · cases hd
      · cases hb

/-- Running the selected definitions from the original inputs computes precisely the
published words of every successful region execution, in order. -/
theorem plan_outputs {pub : List Nat} {r : WRegion} {c : SlabCircuit} {ds : List Def}
    (h : plan pub r = .ok (c, ds)) (start : Nat → Word64) (io : List Word64)
    (hr : Slab.Statement [] pub r ((List.range r.inputs.length).map start) io) :
    c.pubIoWords.map ((Circuit.mk c []).run (fun _ => none) ds start) = io := by
  obtain ⟨⟨wf, hs⟩, hok, _⟩ := plan_spec h
  obtain ⟨w, hw, sat⟩ := (hs _ io).mp hr
  have hfn : FnOk (Circuit.mk c []) (fun _ => none) := by
    intro k b f _ hf
    cases hf
  have agree := (Circuit.mk c []).run_eq _ hfn _ ds hok io w start
    ⟨sat, fun _ hmem => nomatch hmem⟩ (List.map_inj_left.mp hw.symm)
  rw [((Dsig.Compiler.SlabGadgets.sat_iff_pubIo c io w).mp sat).1]
  exact List.map_congr_left fun i hi => agree i (wf.1 i hi)

/-- Altering the published list cannot be repaired with a different witness while
holding the input words fixed, even when none of those words is public. -/
#tooth plan_rejects_changed_io :
    ∀ {pub : List Nat} {r : WRegion} {c : SlabCircuit} {ds : List Def} (start : Nat → Word64)
      (io changed : List Word64), plan pub r = .ok (c, ds) →
      Slab.Statement [] pub r ((List.range r.inputs.length).map start) io → changed ≠ io →
      ¬ ∃ w, (List.range r.inputs.length).map w = (List.range r.inputs.length).map start ∧ c.Sat changed w := by
  intro pub r c ds start io changed h hr hne hw
  have hr' := ((plan_spec h).1.2 _ changed).mpr hw
  exact hne ((plan_outputs h start changed hr').symm.trans (plan_outputs h start io hr))

/-- The ordinary command reports the arity after optimization. Output renaming can fail,
in which case the optimizer retains the input region, or it renames one port per output. -/
theorem optimize_outputs_length (r : WRegion) : (Opt.optimize r).outputs.length = r.outputs.length := by
  have len (f : WPort → Option WPort) (xs ys : List WPort) (h : xs.mapM f = some ys) :
      ys.length = xs.length := by
    induction xs generalizing ys with
    | nil => simp at h; subst ys; rfl
    | cons x xs ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, zs, hz, rfl⟩ := h
      exact congrArg Nat.succ (ih zs hz)
  have step (d : Bool) (u : WRegion) : (Opt.region d u).outputs.length = u.outputs.length := by
    cases u
    unfold Opt.region
    dsimp only
    split
    · rfl
    · split
      · rfl
      · rename_i _ h
        exact len _ _ _ h
  rw [Opt.optimize, step, step]

def response (r : WRegion) (c : SlabCircuit) (ds : List Def) : Cbor :=
  let ins := List.range r.inputs.length
  .array [.bytes (encodeSlabCircuitSlbc c).toList,
    .bytes (encodeRun (Circuit.mk c []) (ins.map fun i => (i, i)) ds).toList,
    .uint r.inputs.length, .uint r.outputs.length, .uint c.numWords, .uint c.andRows.length, .uint c.mulRows.length]

/-- All response bytes, including the run order and metadata, agree with ordinary lowering
unless the selected circuit strictly improves the original. -/
theorem plan_bytes {pub : List Nat} {r : WRegion} {c : SlabCircuit} {ds : List Def}
    (h : plan pub r = .ok (c, ds)) :
    ∃ a order, ordinary pub (Opt.optimize r) = .ok (a, order) ∧
      (encFast (response r c ds) = encFast (response (Opt.optimize r) a order) ∨ Improves c a) := by
  obtain ⟨a, order, ha, hc⟩ := (plan_spec h).2.2
  refine ⟨a, order, ha, ?_⟩
  rcases hc with ⟨rfl, rfl⟩ | ⟨_, gain⟩
  · left
    unfold response
    rw [Slab.optimize_inputs, optimize_outputs_length]
  · exact .inr gain

#assert_std_axioms plan_eq_fast plan_error plan_spec plan_outputs plan_rejects_changed_io optimize_outputs_length plan_bytes

end CatenaSlab

/-- The kernel as a slab circuit whose public words are the inputs at `public_inputs`, then the outputs, with the
order in which a prover computes its words from the inputs (`SLRN`). -/
private def cmdLowerCatenaSlab (store : Std.HashMap Nat CatenaProg) (req : Cbor) : Except String Cbor := do
  let .array [progC, .text defBs, .array pubC] := req
    | throw "GRAPH|lower-catena-slab: expected [prog_or_handle, def, public_inputs]"
  let prog ← resolveProg store progC
  let some defName := cborTextToString defBs | throw "GRAPH|invalid def UTF-8"
  let some pub := decodeUints pubC | throw "GRAPH|lower-catena-slab: invalid public inputs"
  match lowerCatenaProgRaw prog defName false with
  | .error e => throw e.encodeMsg
  | .ok wr =>
    let (c, order) ← (CatenaSlab.plan pub wr).mapError (fun msg => s!"UNSUPPORTED|{defName}|{msg}")
    pure (CatenaSlab.response wr c order)

namespace CatenaSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

/- A Catena fold carrying a flag and a sum. When enabled it adds the loop index on every
round. This goes through the graph walker, including the counter update after the gamma. -/
private def gatedSum (tripHex : String) : CatenaProg :=
  let u := CatenaObj.node "val" 0 [.node "u64" 0 []]
  let b := CatenaObj.node "val" 0 [.node "bool" 0 []]
  let fn := fun args => CatenaObj.node "->" 0 [.node "*" 0 args, .node "*" 0 [b, u]]
  let yes : CatenaTerm := ⟨"yes", [u, u, b, u],
    [⟨"bool.t", [], [1], [], [2]⟩, ⟨"stdlib.numeric.+", [1,1], [1], [0,1], [3]⟩], [0,1], [2,3], true⟩
  let no : CatenaTerm := ⟨"no", [u, u, b], [⟨"bool.f", [], [1], [], [2]⟩], [0,1], [2,1], true⟩
  let step : CatenaTerm := ⟨"step", [u, b, u, fn [u,u], fn [u,u], b, u],
    [⟨"name.yes", [], [1], [], [3]⟩, ⟨"name.no", [], [1], [], [4]⟩,
     ⟨"core.if", [1,2,0,1,0,1,0], [2], [1,0,2,3,4], [5,6]⟩], [0,1,2], [5,6], true⟩
  let entry : CatenaTerm := ⟨"sum", [b, u, u, fn [u,b,u], b, u],
    [⟨"const.u64.0x000000000000000" ++ tripHex, [], [1], [], [2]⟩, ⟨"name.step", [], [1], [], [3]⟩,
     ⟨"core.fold.bounded_u64", [1,2,0,1,0], [2], [2,0,1,3], [4,5]⟩], [0,1], [4,5], true⟩
  ⟨[entry, step, yes, no].map (fun t => (t.name, t)), ["sum"]⟩

#guard Id.run do
  let .ok r := lowerCatenaProgRaw (gatedSum "8") "sum" false | return false
  let some a := Slab.compileOpt [] [0, 1] r | return false
  let .ok (c, ds) := plan [0, 1] r | return false
  let run := fun flag x =>
    let w := (Circuit.mk c []).runArray (fun _ => none) ds [flag, x]
    c.pubIoWords.map (w.getD · 0#64)
  return eligible r && c.numWords < a.numWords && c.andRows.length < a.andRows.length &&
    run 0#64 11#64 == [0#64, 11#64, 0#64, 11#64] &&
    run 1#64 11#64 == [1#64, 11#64, 1#64, 39#64] &&
    run 9#64 0xFFFFFFFFFFFFFFFF#64 == [9#64, 0xFFFFFFFFFFFFFFFF#64, 1#64, 27#64]

/-- Compare both byte strings and the returned dimensions with a directly compiled circuit. -/
private def matchesCommand (prog : CatenaProg) (expected : SlabCircuit) : Bool := Id.run do
  let table : Std.HashMap Nat CatenaProg := ({} : Std.HashMap Nat CatenaProg).insert 1 prog
  let req : Cbor := .array [.uint 1, text "sum", .array [.uint 0, .uint 1]]
  let .ok got := cmdLowerCatenaSlab table req | return false
  let circuit := Circuit.mk expected []
  let order := circuit.schedule [0, 1]
  return circuit.runOkFast (fun _ => none) [0, 1] order &&
    encFast got == encFast (.array [
      .bytes (encodeSlabCircuitSlbc expected).toList,
      .bytes (encodeRun circuit [(0, 0), (1, 1)] order).toList,
      .uint 2, .uint 2, .uint expected.numWords, .uint expected.andRows.length, .uint expected.mulRows.length])

-- At nine rounds the speculation budget is exceeded. Both SLBC and SLRN must be the
-- original compiler's bytes. At eight rounds both must be the driven compiler's bytes.
#guard Id.run do
  let long := gatedSum "9"
  let .ok old := lowerCatenaProgToWRegion long "sum" false | return false
  let some baseline := Slab.compile [] [0, 1] old | return false
  let short := gatedSum "8"
  let .ok raw := lowerCatenaProgRaw short "sum" false | return false
  let some driven := Slab.compileOpt [] [0, 1] (Loop.superAll 8 raw) | return false
  return matchesCommand long baseline && matchesCommand short driven

-- The nested read needs an absent table, but can only run if the flag is both zero and
-- nonzero. Driving discovers this. Even a runnable candidate must leave the refusal intact.
#guard Id.run do
  let read : WRegion := .mk [.word64] [.shoutRead 0 (.inp 0) (.inp 0)] [.out 0 0]
  let idArm : WRegion := .mk [.word64] [] [.inp 0]
  let stop : WRegion := .mk [.word64] [.gamma (.inp 0) [.inp 0] read idArm] [.out 0 0]
  let body : WRegion := .mk [.word64] [.gamma (.inp 0) [.inp 0] idArm stop] [.out 0 0]
  let r : WRegion := .mk [.word64] [.theta 2 [.inp 0] body] [.out 0 0]
  let some c := Loop.compileBest 8 [] [] r | return false
  let .error e := plan [] r | return false
  return eligible r && (checked r c).isSome &&
    e == "a node without a circuit, or a public input out of range"

end CatenaSlab

/-- One memory cell, `[address, value]`. -/
private def decodeCell : Cbor → Option (Nat × Nat)
  | .array [.uint a, .uint v] => some (a, v)
  | _ => none

/-- Cells in address order. -/
private def encodeCells (cells : List (Nat × Nat)) : Cbor :=
  .array ((cells.toArray.qsort fun x y => x.1 < y.1).toList.map fun (a, v) => .array [.uint a, .uint v])

private def cmdEvalCatena (store : Std.HashMap Nat CatenaProg) (req : Cbor) : Except String Cbor := do
  let .array [progC, .text defBs, .array insC, .array ramC] := req
    | throw "GRAPH|eval-catena: expected [prog_or_handle, def, inputs, memory]"
  let prog ← resolveProg store progC
  let some defName := cborTextToString defBs | throw "GRAPH|invalid def UTF-8"
  let some insNat := decodeUints insC | throw "GRAPH|eval-catena: invalid inputs"
  let some cells := ramC.mapM decodeCell | throw "GRAPH|eval-catena: invalid memory"
  let mem : CellMem := cells.foldl (fun m (a, v) => m.insert a.toUInt64 v.toUInt64) {}
  match evalCatenaProgMem prog defName (insNat.map Nat.toUInt64) mem with
  | .ok (outs, mem) => pure (.array [.array (outs.map fun w => .uint w.toNat),
      encodeCells (mem.toList.map fun (a, v) => (a.toNat, v.toNat))])
  | .error e => throw e.encodeMsg

private def cmdEvalWRegion (req : Cbor) : Except String Cbor := do
  let .array [wrC, .array insC, .array tblsC, .array angC, .array ramC] := req
    | throw "eval-wregion: expected [wregion, inputs, tables, angelic, memory]"
  let some wr := decodeWRegion wrC | throw "eval-wregion: invalid wregion dCBOR"
  let some insNat := decodeUints insC | throw "eval-wregion: invalid inputs"
  let tblsOpt : Option (List (List Word64)) := tblsC.mapM fun c =>
    match c with
    | .array xs => (decodeUints xs).map (List.map fun x => BitVec.ofNat 64 x)
    | _ => none
  let some tbls := tblsOpt | throw "eval-wregion: invalid tables"
  let some angNat := decodeUints angC | throw "eval-wregion: invalid angelic tape"
  let ins : List WVal := insNat.map fun x => WVal.w64 (BitVec.ofNat 64 x)
  let ang : List Word64 := angNat.map fun x => BitVec.ofNat 64 x
  let some cells := ramC.mapM decodeCell | throw "eval-wregion: invalid memory"
  let mem : Std.HashMap Nat Nat := cells.foldl (fun m (a, v) => m.insert a v) {}
  let start := { WExecState.empty tbls ang with ram := fun a => BitVec.ofNat 64 (mem.getD a.toNat 0) }
  match wr.eval ins start with
  | some (outs, st') =>
    let outWs := outs.map fun (v : WVal) => Cbor.uint v.asWord64.toNat
    let extAng := (extractAngelicWitnesses st').map fun (w : Word64) => Cbor.uint w.toNat
    -- The cells given and those written, with the last value of each.
    let final := st'.ramTrace.foldl (fun m ev =>
      if ev.live && ev.isWrite then m.insert ev.addr.toNat ev.val.toNat else m) mem
    pure (.array [.array outWs, .array extAng, .uint st'.ramTrace.length, .uint st'.shoutTrace.length,
      encodeCells final.toList])
  | none => throw "eval-wregion: WRegion evaluation trapped or guard rejected"

/-! ## Dispatch & Framing -/

private def handleCmd (store : Std.HashMap Nat CatenaProg) (cmdTag : UInt8) (payload : ByteArray) :
    Except String ByteArray := do
  let some req := decFast payload | throw "invalid or non-canonical dCBOR request"
  let resp ← match cmdTag.toNat with
    | 1 => cmdLowerRegion req
    | 2 => cmdToOptic req
    | 3 => cmdTrainingStep req
    | 4 => cmdChainLink req
    | 5 => cmdCompileCert req
    | 6 => cmdCompileModel req
    | 7 => cmdCheckCoeffects req
    | 8 => cmdEvalPan req
    | 10 => cmdLowerCatenaRegion store req
    | 11 => cmdLowerCatenaWRegion store req
    | 12 => cmdEvalCatena store req
    | 13 => cmdEvalWRegion req
    | 14 => cmdLowerCatenaSlab store req
    | t => throw s!"unknown command tag {t}"
  pure (encFast resp)

private def readExact (s : IO.FS.Stream) (n : Nat) : IO (Option ByteArray) := do
  if n == 0 then return some ByteArray.empty
  let mut buf := ByteArray.empty
  while buf.size < n do
    let chunk ← s.read (USize.ofNat (n - buf.size))
    if chunk.isEmpty then
      if buf.isEmpty then return none
      else throw (IO.userError s!"unexpected EOF after {buf.size}/{n} bytes")
    buf := buf ++ chunk
  return some buf

private def readAll (s : IO.FS.Stream) : IO ByteArray := do
  let mut buf := ByteArray.empty
  repeat do
    let chunk ← s.read 65536
    if chunk.isEmpty then break
    buf := buf ++ chunk
  return buf

private def u32Le (n : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat (n &&& 0xFF),
    UInt8.ofNat ((n >>> 8) &&& 0xFF),
    UInt8.ofNat ((n >>> 16) &&& 0xFF),
    UInt8.ofNat ((n >>> 24) &&& 0xFF)
  ]

private def parseU32Le (b : ByteArray) : Nat :=
  (b.get! 0).toNat |||
  ((b.get! 1).toNat <<< 8) |||
  ((b.get! 2).toNat <<< 16) |||
  ((b.get! 3).toNat <<< 24)

private def serveLoop : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut store : Std.HashMap Nat CatenaProg := {}
  let mut nextHandle : Nat := 1
  repeat do
    let some hdr ← readExact stdin 4 | break
    let frameLen := parseU32Le hdr
    if frameLen == 0 then
      let err := "empty request frame".toUTF8
      stdout.write (u32Le (1 + err.size))
      stdout.write (ByteArray.mk #[1])
      stdout.write err
      stdout.flush
    else
      let some body ← readExact stdin frameLen | break
      let cmdTag := body.get! 0
      let payload := body.extract 1 body.size
      if cmdTag.toNat == 9 then
        match decFast payload >>= decodeCatenaProg with
        | some prog =>
          let h := nextHandle
          nextHandle := nextHandle + 1
          store := store.insert h prog
          let out := encFast (.uint h)
          stdout.write (u32Le (1 + out.size))
          stdout.write (ByteArray.mk #[0])
          stdout.write out
          stdout.flush
        | none =>
          let err := "GRAPH|load-catena: invalid CatenaProg dCBOR".toUTF8
          stdout.write (u32Le (1 + err.size))
          stdout.write (ByteArray.mk #[1])
          stdout.write err
          stdout.flush
      else
        match handleCmd store cmdTag payload with
        | .ok out =>
          stdout.write (u32Le (1 + out.size))
          stdout.write (ByteArray.mk #[0])
          stdout.write out
          stdout.flush
        | .error msg =>
          let err := msg.toUTF8
          stdout.write (u32Le (1 + err.size))
          stdout.write (ByteArray.mk #[1])
          stdout.write err
          stdout.flush
  return 0

private def runOne (cmdTag : UInt8) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let payload ← readAll stdin
  match handleCmd {} cmdTag payload with
  | .ok out =>
    stdout.write out
    stdout.flush
    return 0
  | .error msg =>
    IO.eprintln s!"dsigc: {msg}"
    return 1

end Dsigc

def main (args : List String) : IO UInt32 := do
  match args with
  | ["serve"] => Dsigc.serveLoop
  | ["lower-region"] => Dsigc.runOne 1
  | ["to-optic"] => Dsigc.runOne 2
  | ["training-step"] => Dsigc.runOne 3
  | ["chain-link"] => Dsigc.runOne 4
  | ["compile-cert"] => Dsigc.runOne 5
  | ["compile-model"] => Dsigc.runOne 6
  | ["check-coeffects"] => Dsigc.runOne 7
  | ["eval-pan"] => Dsigc.runOne 8
  | ["lower-catena-region"] => Dsigc.runOne 10
  | ["lower-catena-wregion"] => Dsigc.runOne 11
  | ["eval-catena"] => Dsigc.runOne 12
  | ["eval-wregion"] => Dsigc.runOne 13
  | ["lower-catena-slab"] => Dsigc.runOne 14
  | _ =>
    IO.eprintln "usage: dsigc <serve|lower-region|to-optic|training-step|chain-link|compile-cert|compile-model|check-coeffects|eval-pan|lower-catena-region|lower-catena-wregion|eval-catena|eval-wregion>"
    return 2
