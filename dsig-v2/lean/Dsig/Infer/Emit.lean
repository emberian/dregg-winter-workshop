import Dsig.Infer.Statement
import Dsig.Hypergraph.Encode
import Dsig.Emit.TurboShake

/-! # `Dsig.Infer.Emit`: the emitted circuits of a model

`inferBundle cfg seed k n` is the file `crates/dsig-hypergraph` loads (`clear_infer`): one
canonical CBOR map

| key | value |
|---|---|
| `"kat"` | `[invT, prompt tokens, draws, sampled tokens]`: one run of the program |
| `"step"` | the circuit of `stepProg cfg seed` |
| `"block"` | the circuit of `blockProg cfg seed k n` |
| `"version"` | `1` |

and a circuit is the map

| key | value |
|---|---|
| `"in"` | `[name, count, lo, hi]` per public input segment, in input order |
| `"net"` | `encodeHg` of the compiled net (`encodeHgIter_eq`) |
| `"out"` | `[name, count]` per output segment; the outputs after them must be zero |
| `"hints"` | one array per advice input: `[tag, fields..]`, tags `0..6` in the order of `Hint` |

Integers are CBOR integers (major type `0` or `1`).

`inferChecks` is what the emitter requires before it writes: both programs pass the interval
analysis, the step's state is closed, both nets are well formed and ordered, each net evaluated
with its hints gives the program's outputs and zero wires on the known-answer run, and the
block's tokens are the tokens of the chained steps on it; and the hypergraph written, which
stores equal payloads once, has the net's edges (`Compiled.faithful`).
-/
namespace Dsig.Infer

open Dsig.Hypergraph Dsig.Emit

set_option autoImplicit false

def encodeInt (z : Int) : Dcbor.Cbor := if 0 ≤ z then .uint z.toNat else .nint (-z - 1).toNat

private def txt (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

def encodeHint : Hint → Dcbor.Cbor
  | .limb src sh m => .array [.uint 0, .uint src, .uint sh, .uint m]
  | .shrLimb src s bias sh m => .array [.uint 1, .uint src, .uint s, .uint bias, .uint sh, .uint m]
  | .clampLimb src lo hi sh m => .array [.uint 2, .uint src, encodeInt lo, encodeInt hi, .uint sh, .uint m]
  | .flagGt src c => .array [.uint 3, .uint src, encodeInt c]
  | .flagLt src c => .array [.uint 4, .uint src, encodeInt c]
  | .sqrtLimb src sh m => .array [.uint 5, .uint src, .uint sh, .uint m]
  | .divLimb a b sh m => .array [.uint 6, .uint a, .uint b, .uint sh, .uint m]

theorem encodeNatList_eq_map : ∀ xs : List Nat, Dsig.Ir.encodeNatList xs = xs.map Dcbor.Cbor.uint
  | [] => rfl
  | x :: xs => by simp [Dsig.Ir.encodeNatList, encodeNatList_eq_map xs]

/-- `encodeHg` with its integer lists mapped in one pass: the list form recurses once per wire
id, which a circuit of a few million sources exceeds (`encodeHgIter_eq`). -/
def encodeHgIter (g : Hg) : Dcbor.Cbor :=
  .map [(txt "ops", .array (g.ops.map encodeOp)),
        (txt "wires", .array (g.wires.map encodeSort)),
        (txt "inputs", .array (g.inputs.map .uint)),
        (txt "params", .array (g.params.map encodeFp)),
        (txt "outputs", .array (g.outputs.map .uint)),
        (txt "s_wires", .array (g.sWires.map .uint)),
        (txt "t_wires", .array (g.tWires.map .uint)),
        (txt "version", .uint 1),
        (txt "s_offsets", .array (g.sOffsets.map .uint)),
        (txt "t_offsets", .array (g.tOffsets.map .uint))]

theorem encodeHgIter_eq (g : Hg) : encodeHgIter g = encodeHg g := by
  simp only [encodeHgIter, encodeHg, encodeNatList_eq_map]
  rfl

/-- The declared interval of each input segment: the interval of its first input. -/
def segBounds (s : Step) : List (String × Nat × Int × Int) :=
  let bs := s.prog.inputBounds
  (s.ins.foldl (fun (acc : List (String × Nat × Int × Int) × Nat) seg =>
    let b := bs.getD acc.2 (0, 0)
    (acc.1 ++ [(seg.1, seg.2, b.1, b.2)], acc.2 + seg.2)) ([], 0)).1

def encodeCircuit (s : Step) (c : Compiled) (g : Hg) : Dcbor.Cbor :=
  Dcbor.mkCanonicalMap
    [(txt "in", .array ((segBounds s).map fun (n, k, lo, hi) => .array [txt n, .uint k, encodeInt lo, encodeInt hi])),
     (txt "net", encodeHgIter g),
     (txt "out", .array (s.outs.map fun (n, k) => .array [txt n, .uint k])),
     (txt "hints", .array (c.hints.map encodeHint))]

/-! ## The known-answer run -/

structure Kat where
  invT : Int
  prompt : List Nat
  draws : List Int

def kat (k n : Nat) : Kat :=
  { invT := 256
    prompt := (List.range k).map fun i => 3 + 5 * i
    draws := (List.range n).map fun (i : Nat) => (2654435761 * (Int.ofNat i + 1)) % 2 ^ 32 }

structure Bundle where
  cbor : Dcbor.Cbor
  checks : List (String × Bool)
  report : List String

def inferBundle (cfg : Cfg) (seed : UInt64) (k n : Nat) : Bundle :=
  let step := stepProg cfg seed
  let block := blockProg cfg seed k n
  let cs := compile step.prog
  let cb := compile block.prog
  let gs := cs.toHg
  let gb := cb.toHg
  let kt := kat k n
  let prompt := kt.prompt.map (· % cfg.vocab)
  let toks := chain step step.prog.run kt.invT prompt kt.draws
  let netToks := chain step (fun ins => ((cs.runInt ins).map (·.1)).getD []) kt.invT prompt kt.draws
  let bIns := blockInputs cfg kt.invT prompt kt.draws
  let bRun := block.prog.run bIns
  let bNet := cb.runInt bIns
  let stepIn := stepInputs step (prompt.headD 0) 0 (kt.draws.headD 0) kt.invT []
  { cbor := Dcbor.mkCanonicalMap
      [(txt "kat", .array [encodeInt kt.invT, .array (prompt.map .uint), .array (kt.draws.map encodeInt),
          .array (toks.map .uint)]),
       (txt "step", encodeCircuit step cs gs),
       (txt "block", encodeCircuit block cb gb),
       (txt "version", .uint 1)]
    checks :=
      [("step program", step.err.isNone && step.prog.ok && step.closed),
       ("block program", block.err.isNone && block.prog.ok),
       ("step net", cs.net.payloadsOk && cs.net.ordered && gs.wf && cs.faithful gs),
       ("block net", cb.net.payloadsOk && cb.net.ordered && gb.wf && cb.faithful gb),
       ("step net computes the step", cs.runInt stepIn == some (step.prog.run stepIn, true)),
       ("chained nets give the chained tokens", netToks == toks),
       ("block net computes the block", bNet == some (bRun, true)),
       ("block tokens are the chained tokens", bRun.map (·.toNat) == toks)]
    report :=
      [s!"step: instrs={step.prog.code.length} wires={cs.net.wires.length} edges={cs.net.edges.length} advice={cs.hints.length} zero_wires={cs.net.outputs.length - cs.nOut} public_in={cs.nPub}",
       s!"block k={k} n={n}: instrs={block.prog.code.length} wires={cb.net.wires.length} edges={cb.net.edges.length} advice={cb.hints.length} zero_wires={cb.net.outputs.length - cb.nOut} public_in={cb.nPub}",
       s!"kat: prompt={prompt} draws={kt.draws} tokens={toks}",
       s!"errors: step={step.err} block={block.err}"] }

/-- The size of one step of a model, without compiling a file: instructions, wires, edges,
advice limbs (one table lookup each), zero wires, public inputs, and matrix entries. -/
def census (cfg : Cfg) (seed : UInt64) : String :=
  let step := stepProg cfg seed
  let c := compile step.prog
  let weights := step.prog.code.foldl (fun n i => match i with
    | .matvec _ _ m _ => n + m.length
    | _ => n) 0
  let muls := c.net.edges.foldl (fun n e => if e.op == .mul then n + 1 else n) 0
  s!"step: ok={step.err.isNone && step.prog.ok && step.closed} instrs={step.prog.code.length} wires={c.net.wires.length} edges={c.net.edges.length} advice={c.hints.length} zero_wires={c.net.outputs.length - c.nOut} public_in={c.nPub} matrix_entries={weights} products={muls}"

/-- `Dcbor.head` into a byte array. -/
def headInto (maj n : Nat) (out : ByteArray) : ByteArray :=
  (Dcbor.head maj n).foldl ByteArray.push out

/-- `Dcbor.enc` into a byte array, iterating over the items of an array or map (the list form
recurses once per item, which a circuit of a million wires exceeds). The loader re-encodes what
it decodes and compares, so it accepts these bytes only if they are the canonical encoding. -/
partial def encInto (c : Dcbor.Cbor) (out : ByteArray) : ByteArray :=
  match c with
  | .uint n => headInto 0 n out
  | .nint n => headInto 1 n out
  | .bytes b => b.foldl ByteArray.push (headInto 2 b.length out)
  | .text b => b.foldl ByteArray.push (headInto 3 b.length out)
  | .array xs => xs.foldl (fun o x => encInto x o) (headInto 4 xs.length out)
  | .map kvs => kvs.foldl (fun o kv => encInto kv.2 (encInto kv.1 o)) (headInto 5 kvs.length out)

/-- The bytes and pin of a bundle whose checks pass. With `pin := false` the pin is not
computed (the loader computes it from the bytes). -/
def bundleBytes (b : Bundle) (pin : Bool := true) : Except String (ByteArray × String) := do
  for (name, ok) in b.checks do
    unless ok do throw s!"clear_infer: {name} fails"
  unless Dcbor.WF b.cbor do throw "clear_infer: non-canonical CBOR"
  let bytes := encInto b.cbor ByteArray.empty
  pure (bytes, if pin then byteListToHexLower (turboShake256List bytes.data.toList pinDomain 32) else "-")

end Dsig.Infer
