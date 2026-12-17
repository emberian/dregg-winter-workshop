import Dsig.Infer.Statement
import Dsig.Hypergraph.Encode
import Dsig.Emit.TurboShake

/-! # `Dsig.Infer.Emit`: the model file

`writeModel` writes the file `crates/dsig-hypergraph` loads (`clear_infer`): the step program
of a model as templates and calls (`Dsig.Infer.templatize`), one canonical CBOR map

| key | value |
|---|---|
| `"in"` | `[name, count, lo, hi]` per public input segment, in input order |
| `"kat"` | `[invT, prompt tokens, draws, sampled tokens]`: one session of the program |
| `"out"` | `[name, count]` per output segment |
| `"code"` | one array per instruction: `[0, lo, hi]` an input, `[1, c]` a constant, `[2, rows, cols, matrix, sources]` a matvec, `[3, template, operand registers..]` a call |
| `"outs"` | the output registers |
| `"tabs"` | `[name, entries]` per table a template looks up |
| `"version"` | `2` |
| `"templates"` | `[operands, sorts, edges, advice, hints, zero wires, results]` per template |

A template's wires are numbered as in `Dsig.Infer.Template`: operands, the constant one, then
its own (whose sorts are listed). An edge is `[op, payload, sources, targets]` with `op` as
`Dsig.Hypergraph.encodeOp`; a lookup's offset field holds its table's name. A hint is
`[tag, fields..]`, tags `0..6` in the order of `Hint`. Integers are CBOR integers (major type
`0` or `1`); field elements are residues.

The file grows with the program, not with the circuit: the tiny stack's step is about a tenth
of its flat hypergraph. A block of tokens is not in the file: the loader instances the step once
per position.

`inferBundle` computes the checks the emitter requires before it writes. Always: the program
passes the interval analysis and its state is closed. With `full` (the pinned file): instancing
the templates gives the net `compile` gives (`expandsToCompile`), that net is well formed and
ordered, evaluated with its hints it gives the program's outputs and zero wires on the first
step of the known-answer session, and chaining it gives the session's tokens.
-/
namespace Dsig.Infer

open Dsig.Piop Dsig.Hypergraph Dsig.Emit

set_option autoImplicit false

def encodeInt (z : Int) : Dcbor.Cbor := if 0 ≤ z then .uint z.toNat else .nint (-z - 1).toNat

private def txt (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

private def nats (xs : List Nat) : Dcbor.Cbor := .array (xs.map .uint)

def encodeHint : Hint → Dcbor.Cbor
  | .limb src sh m => .array [.uint 0, .uint src, .uint sh, .uint m]
  | .shrLimb src s bias sh m => .array [.uint 1, .uint src, .uint s, .uint bias, .uint sh, .uint m]
  | .clampLimb src lo hi sh m => .array [.uint 2, .uint src, encodeInt lo, encodeInt hi, .uint sh, .uint m]
  | .flagGt src c => .array [.uint 3, .uint src, encodeInt c]
  | .flagLt src c => .array [.uint 4, .uint src, encodeInt c]
  | .sqrtLimb src sh m => .array [.uint 5, .uint src, .uint sh, .uint m]
  | .divLimb a b sh m => .array [.uint 6, .uint a, .uint b, .uint sh, .uint m]

/-- The declared interval of each input segment: the interval of its first input. -/
def segBounds (s : Step) : List (String × Nat × Int × Int) :=
  let bs := s.prog.inputBounds.toArray
  (s.ins.foldl (fun (acc : Array (String × Nat × Int × Int) × Nat) seg =>
    let b := bs.getD acc.2 (0, 0)
    (acc.1.push (seg.1, seg.2, b.1, b.2), acc.2 + seg.2)) (#[], 0)).1.toList

/-- A template edge; `name` is its table's name, or `0`. -/
def encodeTEdge (ed : Edge) (name : Nat) : Dcbor.Cbor :=
  match ed.op with
  | .lookup len _ => .array [encodeOp (.lookup len name), .array [], nats ed.srcs, nats ed.tgts]
  | op => .array [encodeOp (op.withAt 0), .array (ed.pl.map encodeFp), nats ed.srcs, nats ed.tgts]

def encodeTemplate (t : Template) : Dcbor.Cbor :=
  let m := t.nArgs
  .array [.uint m,
    .array ((t.st.wires.extract (m + 1) t.st.wires.size).toList.map encodeSort),
    .array ((t.st.edges.toList.zip t.st.plIds.toList).map fun (e, n) => encodeTEdge e n),
    nats t.st.adv.toList,
    .array (t.st.hints.toList.map encodeHint),
    nats t.st.zeros.toList,
    nats (t.st.regw.extract m t.st.regw.size).toList]

/-- The tables the templates look up, each once, by name. -/
def namedTables (tp : Templated) : List (Nat × List Fp61) := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array (Nat × List Fp61) := #[]
  for t in tp.templates do
    for (ed, name) in t.st.edges.toList.zip t.st.plIds.toList do
      if name != 0 && !seen.contains name then
        seen := seen.insert name
        out := out.push (name, ed.pl)
  return out.toList

/-- `Dcbor.head` pushed onto a byte array (`headInto_eq`). -/
def headInto (maj n : Nat) (out : ByteArray) : ByteArray :=
  if n < 24 then out.push (UInt8.ofNat (maj * 32 + n))
  else if n < 256 then (out.push (UInt8.ofNat (maj * 32 + 24))).push (UInt8.ofNat (n / 256 ^ 0 % 256))
  else if n < 65536 then
    ((out.push (UInt8.ofNat (maj * 32 + 25))).push (UInt8.ofNat (n / 256 ^ 1 % 256))).push (UInt8.ofNat (n / 256 ^ 0 % 256))
  else if n < 4294967296 then
    ((((out.push (UInt8.ofNat (maj * 32 + 26))).push (UInt8.ofNat (n / 256 ^ 3 % 256))).push
      (UInt8.ofNat (n / 256 ^ 2 % 256))).push (UInt8.ofNat (n / 256 ^ 1 % 256))).push (UInt8.ofNat (n / 256 ^ 0 % 256))
  else
    ((((((((out.push (UInt8.ofNat (maj * 32 + 27))).push (UInt8.ofNat (n / 256 ^ 7 % 256))).push
      (UInt8.ofNat (n / 256 ^ 6 % 256))).push (UInt8.ofNat (n / 256 ^ 5 % 256))).push
      (UInt8.ofNat (n / 256 ^ 4 % 256))).push (UInt8.ofNat (n / 256 ^ 3 % 256))).push
      (UInt8.ofNat (n / 256 ^ 2 % 256))).push (UInt8.ofNat (n / 256 ^ 1 % 256))).push (UInt8.ofNat (n / 256 ^ 0 % 256))

theorem headInto_eq (maj n : Nat) (out : ByteArray) :
    headInto maj n out = (Dcbor.head maj n).foldl ByteArray.push out := by
  unfold headInto Dcbor.head
  repeat' split
  all_goals simp only [Dcbor.be, List.foldl]

/-- The encoding of an integer (`encodeInt`), pushed. -/
def intInto (z : Int) (out : ByteArray) : ByteArray :=
  if 0 ≤ z then headInto 0 z.toNat out else headInto 1 (-z - 1).toNat out

def natsInto (xs : Array Nat) (out : ByteArray) : ByteArray :=
  xs.foldl (fun o x => headInto 0 x o) (headInto 4 xs.size out)

/-- One instruction of the code, pushed: `[0, lo, hi]`, `[1, c]`, `[2, rows, cols, matrix,
sources]` or `[3, template, operands..]`. -/
def callInto : Call → ByteArray → ByteArray
  | .prim (.input lo hi), o => intInto hi (intInto lo (headInto 0 0 (headInto 4 3 o)))
  | .prim (.const c), o => intInto c (headInto 0 1 (headInto 4 2 o))
  | .prim (.matvec r c m srcs), o =>
    let o := headInto 0 c (headInto 0 r (headInto 0 2 (headInto 4 5 o)))
    natsInto srcs (m.foldl (fun o z => intInto z o) (headInto 4 m.size o))
  | .prim _, o => headInto 4 0 o
  | .call tid args, o =>
    args.foldl (fun o a => headInto 0 a o) (headInto 0 tid (headInto 0 3 (headInto 4 (2 + args.length) o)))

/-! ## The known-answer session -/

structure Kat where
  invT : Int
  prompt : List Nat
  draws : List Int

def kat (cfg : Cfg) (k n : Nat) : Kat :=
  { invT := 256
    prompt := (List.range k).map fun i => (3 + 5 * i) % cfg.vocab
    draws := (List.range n).map fun (i : Nat) => (2654435761 * (Int.ofNat i + 1)) % 2 ^ 32 }

structure Bundle where
  step : Step
  tp : Templated
  kat : Kat
  tokens : List Nat
  checks : List (String × Bool)
  report : List String

def inferBundle (cfg : Cfg) (seed : UInt64) (k n : Nat) (full : Bool) : Bundle :=
  let step := stepProg cfg seed
  let tp := templatize step.prog
  let kt := kat cfg k n
  let toks := session step kt.invT kt.prompt kt.draws
  let weights := step.prog.code.foldl (fun n i => match i with
    | .matvec _ _ m _ => n + m.size
    | _ => n) 0
  let flat : List (String × Bool) :=
    if full then
      let cs := compile step.prog
      let gs := cs.toHg
      let stepIn := stepInputs step (kt.prompt.headD 0) 0 (if k = 1 then kt.draws.headD 0 else 0) kt.invT []
      [("templates instance to the compiled net", expandsToCompile step.prog),
       ("step net", cs.net.payloadsOk && cs.net.ordered && gs.wf && cs.faithful gs),
       ("step net computes the step", cs.runInt stepIn == some (step.prog.run stepIn, true)),
       ("chained nets give the session", chain step (fun ins => ((cs.runInt ins).map (·.1)).getD []) kt.invT kt.prompt kt.draws == toks)]
    else []
  { step, tp, kat := kt, tokens := toks
    checks :=
      ("step program", step.err.isNone && step.prog.ok && step.closed) ::
      ("one sampled token per draw", toks.length == n && decide (1 ≤ k ∧ 1 ≤ n ∧ k + n - 1 ≤ cfg.ctx)) :: flat
    report :=
      [s!"step: instrs={step.prog.code.size} templates={tp.templates.size} matrix_entries={weights} public_in={step.prog.inputBounds.length} outputs={step.prog.outs.size}",
       s!"kat: prompt={kt.prompt} draws={kt.draws} tokens={toks}",
       s!"errors: step={step.err}"] }

/-- The size of one step's flat circuit: wires, edges, advice limbs (one table lookup each),
zero wires and products. -/
def census (cfg : Cfg) (seed : UInt64) : String :=
  let step := stepProg cfg seed
  let c := compile step.prog
  let muls := c.net.edges.foldl (fun n e => if e.op == .mul then n + 1 else n) 0
  s!"step circuit: instrs={step.prog.code.size} wires={c.net.wires.length} edges={c.net.edges.length} advice={c.hints.length} zero_wires={c.net.outputs.length - c.nOut} public_in={c.nPub} products={muls}"

/-! ## Writing -/

/-- `Dcbor.enc` into a byte array, iterating over the items of an array or map. The loader
re-encodes what it decodes and compares, so it accepts these bytes only if they are the canonical
encoding. -/
partial def encInto (c : Dcbor.Cbor) (out : ByteArray) : ByteArray :=
  match c with
  | .uint n => headInto 0 n out
  | .nint n => headInto 1 n out
  | .bytes b => b.foldl ByteArray.push (headInto 2 b.length out)
  | .text b => b.foldl ByteArray.push (headInto 3 b.length out)
  | .array xs => xs.foldl (fun o x => encInto x o) (headInto 4 xs.length out)
  | .map kvs => kvs.foldl (fun o kv => encInto kv.2 (encInto kv.1 o)) (headInto 5 kvs.length out)

/-- Write the model file through `out`, section by section in canonical key order; the code is
written a block of calls at a time and never held whole. -/
def writeModel (b : Bundle) (out : ByteArray → IO Unit) : IO Unit := do
  let entry (k : String) (v : Dcbor.Cbor) : IO Unit := out (encInto v (encInto (txt k) ByteArray.empty))
  out (headInto 5 8 ByteArray.empty)
  entry "in" (.array ((segBounds b.step).map fun (n, k, lo, hi) => .array [txt n, .uint k, encodeInt lo, encodeInt hi]))
  entry "kat" (.array [encodeInt b.kat.invT, nats b.kat.prompt, .array (b.kat.draws.map encodeInt), nats b.tokens])
  entry "out" (.array (b.step.outs.map fun (n, k) => .array [txt n, .uint k]))
  out (headInto 4 b.tp.calls.size (encInto (txt "code") ByteArray.empty))
  let mut buf := ByteArray.empty
  for c in b.tp.calls do
    buf := callInto c buf
    if buf.size ≥ 1 <<< 20 then
      out buf
      buf := ByteArray.empty
  out buf
  out (natsInto b.step.prog.outs (encInto (txt "outs") ByteArray.empty))
  entry "tabs" (.array ((namedTables b.tp).map fun (name, t) => .array [.uint name, .array (t.map encodeFp)]))
  entry "version" (.uint 2)
  entry "templates" (.array (b.tp.templates.toList.map encodeTemplate))

/-- The first check that fails, if any. -/
def Bundle.failure (b : Bundle) : Option String := (b.checks.find? fun c => !c.2).map (·.1)

/-- The whole file and its pin: for the pinned artifact, which is small. -/
def bundleBytes (b : Bundle) : IO (ByteArray × String) := do
  let r ← IO.mkRef ByteArray.empty
  writeModel b fun chunk => r.modify (· ++ chunk)
  let bytes ← r.get
  pure (bytes, byteListToHexLower (turboShake256List bytes.data.toList pinDomain 32))

end Dsig.Infer
