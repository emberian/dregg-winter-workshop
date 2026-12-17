import Dsig.Infer.IntProg

/-! # `Dsig.Infer.Compile`: an integer program as an open hypergraph

`compile p` is the circuit an `Optic + Shout` proof of `p` is about (`crates/dsig-hypergraph`
`clear_infer`). Its inputs are the program's public inputs followed by advice: index wires, each
read through an identity table, so every advice value is a range-checked limb. Its outputs are
the program's outputs followed by wires a receiver requires to be zero.

Every register is a field wire holding the register's integer (`ofInt`). The polynomial
instructions are one edge each. The others define their result from advice limbs and tie it to
its definition by zero wires:

* `shr a s w`: `q = Σ limbs - 2^(8w-1)` over `8w` bits, and `a - 2^s q` is range-checked in
  `s` bits.
* `clamp a lo n k`: flags `hi, lo ∈ {0, 1}` and `o = lo + Σ limbs` over `n` bits with
  `o = a - hi a - lo a + hi MAX + lo MIN`; `hi (a - MAX - 1)` and `lo (MIN - 1 - a)` are
  range-checked in `8k` bits.
* `lut t a`: an index `i` with `id[i] = a`, and the result `T_t[i]`.
* `isqrt a k`: `s = Σ limbs` over `8k` bits; `a - s²` and `2s - (a - s²)` are range-checked.
* `divf a b w k`: `q = Σ limbs` over `8w` bits; `a - q b` and `b - 1 - (a - q b)` are
  range-checked in `8k` bits.

No field wire is advice, so every register is a linear function of table outputs and every
product is at most three edges above one: the depth of the circuit does not grow with the
program.

A `Hint` says how a prover computes one advice limb from wires already evaluated. Hints carry no
soundness: a wrong limb fails a zero wire or a lookup.
-/
namespace Dsig.Infer

open Dsig.Piop Dsig.Hypergraph

set_option autoImplicit false

/-- The field element of an integer. -/
def ofInt (z : Int) : Fp61 :=
  if 0 ≤ z then Fp61.ofNat z.toNat else Fp61.neg (Fp61.ofNat (-z).toNat)

/-- The integer of least absolute value a field element is the residue of. -/
def toInt (x : Fp61) : Int := if 2 * x.val < p61 then x.val else (x.val : Int) - p61

/-- How a prover computes one advice limb: bits `[sh, sh + m)` of a nonnegative integer. -/
inductive Hint where
  /-- Of the value of wire `src`. -/
  | limb (src sh m : Nat)
  /-- Of `⌊src / 2^s⌋ + bias`, `src` read as a signed integer. -/
  | shrLimb (src s bias sh m : Nat)
  /-- Of `clamp(src, lo, hi) - lo`. -/
  | clampLimb (src : Nat) (lo hi : Int) (sh m : Nat)
  /-- `1` when `src > c`, else `0`. -/
  | flagGt (src : Nat) (c : Int)
  /-- `1` when `src < c`, else `0`. -/
  | flagLt (src : Nat) (c : Int)
  /-- Of `⌊√src⌋`. -/
  | sqrtLimb (src sh m : Nat)
  /-- Of `⌊a / b⌋`. -/
  | divLimb (a b sh m : Nat)
  deriving Repr, DecidableEq, Inhabited

def bitsAt (v sh m : Nat) : Nat := (v / 2 ^ sh) % 2 ^ m

def Hint.eval (get : Nat → Fp61) : Hint → Nat
  | .limb src sh m => bitsAt (get src).val sh m
  | .shrLimb src s bias sh m => bitsAt (toInt (get src) / 2 ^ s + bias).toNat sh m
  | .clampLimb src lo hi sh m => bitsAt (clampInt lo hi (toInt (get src)) - lo).toNat sh m
  | .flagGt src c => if c < toInt (get src) then 1 else 0
  | .flagLt src c => if toInt (get src) < c then 1 else 0
  | .sqrtLimb src sh m => bitsAt (floorSqrt (get src).val) sh m
  | .divLimb a b sh m => bitsAt ((get a).val / (get b).val) sh m

structure CState where
  wires : Array WSort := #[]
  edges : Array Edge := #[]
  /-- Public input wires, one per `input`, in program order. -/
  pub : Array Nat := #[]
  /-- Advice wires, all of sort `index`, and the hint of each. -/
  adv : Array Nat := #[]
  hints : Array Hint := #[]
  /-- Wires a receiver requires to be zero. -/
  zeros : Array Nat := #[]
  /-- The wire of each register. -/
  regw : Array Nat := #[]
  /-- Per edge: `0`, or the name of its table. Lookups of one table carry one name, so the
  emitted hypergraph can store the table once without comparing payloads. -/
  plIds : Array Nat := #[]
  /-- The tables already built, by name. -/
  tabs : Std.HashMap Nat (List Fp61) := {}

abbrev CM := StateM CState

namespace CM

def wire (s : WSort) : CM Nat :=
  modifyGet fun st => (st.wires.size, { st with wires := st.wires.push s })

/-- `op` on `srcs`, with fresh field targets. -/
def edge (op : Op) (pl : List Fp61) (srcs : List Nat) : CM (List Nat) := do
  let outs ← (List.range op.arity.2).mapM fun _ => wire .field
  modify fun st => { st with edges := st.edges.push ⟨op, pl, srcs, outs⟩, plIds := st.plIds.push 0 }
  pure outs

def edge1 (op : Op) (pl : List Fp61) (srcs : List Nat) : CM Nat := do
  let outs ← edge op pl srcs
  pure (outs.headD 0)

/-- `Σ c_i w_i` as a one-row `MatVec`. -/
def lin (ts : List (Int × Nat)) : CM Nat :=
  edge1 (.matVec 1 ts.length 0) (ts.map fun t => ofInt t.1) (ts.map fun t => t.2)

/-- Read index wire `idx` in the table named `name ≥ 1`, built by `mk` the first time. -/
def lookup (name : Nat) (mk : Unit → List Fp61) (idx : Nat) : CM Nat := do
  let st ← get
  let tbl ← match st.tabs[name]? with
    | some t => pure t
    | none =>
      let t := mk ()
      set { st with tabs := st.tabs.insert name t }
      pure t
  let o ← wire .field
  modify fun st =>
    { st with edges := st.edges.push ⟨.lookup tbl.length 0, tbl, [idx], [o]⟩, plIds := st.plIds.push name }
  pure o

def advice (h : Hint) : CM Nat := do
  let w ← wire .index
  modify fun st => { st with adv := st.adv.push w, hints := st.hints.push h }
  pure w

def zero (w : Nat) : CM Unit := modify fun st => { st with zeros := st.zeros.push w }

def reg (w : Nat) : CM Unit := modify fun st => { st with regw := st.regw.push w }

def regWire (r : Nat) : CM Nat := do
  let st ← get
  pure (st.regw.getD r 0)

end CM

/-- `[0, 1, .., n - 1]`: reading index `i` gives the field element `i`, and only when `i < n`. -/
def idTable (n : Nat) : List Fp61 := (List.range n).map Fp61.ofNat

/-- Table names: the identity table of `n` entries, and table `t` of the program. -/
def idName (n : Nat) : Nat := 2 * n + 1
def lutName (t : Nat) : Nat := 2 * t + 2

/-- Limb `i` covers bits `[8 i, 8 i + limbBits bits i)` of a `bits`-bit value. -/
def limbCount (bits : Nat) : Nat := (bits + 7) / 8
def limbBits (bits i : Nat) : Nat := min 8 (bits - 8 * i)

/-- Advice limbs of a `bits`-bit value, each read through its identity table. The terms
`(2^(8 i), wire of limb i)`. -/
def limbsOf (mk : Nat → Nat → Hint) (bits : Nat) : CM (List (Int × Nat)) :=
  (List.range (limbCount bits)).mapM fun i => do
    let m := limbBits bits i
    let idx ← CM.advice (mk (8 * i) m)
    let o ← CM.lookup (idName (2 ^ m)) (fun _ => idTable (2 ^ m)) idx
    pure (((2 : Int) ^ (8 * i), o))

/-- Wire `v` holds an integer in `[0, 2^bits)`. -/
def rangeCheck (v bits : Nat) : CM Unit := do
  let ts ← limbsOf (fun sh m => .limb v sh m) bits
  let z ← CM.lin ((1, v) :: ts.map fun t => (-t.1, t.2))
  CM.zero z

/-- A `{0, 1}` advice flag as a field wire. -/
def flag (h : Hint) : CM Nat := do
  let idx ← CM.advice h
  CM.lookup (idName 2) (fun _ => idTable 2) idx

def compileInstr (tabs : Array (Array Int)) (one : Nat) : Instr → CM Unit
  | .input _ _ => do
    let w ← CM.wire .field
    modify fun st => { st with pub := st.pub.push w, regw := st.regw.push w }
  | .const c => do
    let w ← CM.edge1 (.const (ofInt c)) [] []
    CM.reg w
  | .matvec r c m srcs => do
    let ws ← srcs.toList.mapM CM.regWire
    let outs ← CM.edge (.matVec r c 0) (m.toList.map ofInt) ws
    for o in outs do
      CM.reg o
  | .mul a b => do
    let wa ← CM.regWire a
    let wb ← CM.regWire b
    let w ← CM.edge1 .mul [] [wa, wb]
    CM.reg w
  | .shr a s w => do
    let wa ← CM.regWire a
    let bias := 2 ^ (8 * w - 1)
    let qt ← limbsOf (fun sh m => .shrLimb wa s bias sh m) (8 * w)
    let q ← CM.lin (qt ++ [(-(bias : Int), one)])
    let r ← CM.lin [(1, wa), (-(2 : Int) ^ s, q)]
    rangeCheck r s
    CM.reg q
  | .clamp a lo n k => do
    let wa ← CM.regWire a
    let hi := lo + 2 ^ n - 1
    let fh ← flag (.flagGt wa hi)
    let fl ← flag (.flagLt wa lo)
    let ot ← limbsOf (fun sh m => .clampLimb wa lo hi sh m) n
    let o ← CM.lin (ot ++ [(lo, one)])
    let ah ← CM.edge1 .mul [] [wa, fh]
    let al ← CM.edge1 .mul [] [wa, fl]
    let z ← CM.lin [(1, o), (-1, wa), (1, ah), (1, al), (-hi, fh), (-lo, fl)]
    CM.zero z
    let above ← CM.lin [(1, ah), (-(hi + 1), fh)]
    rangeCheck above (8 * k)
    let below ← CM.lin [(lo - 1, fl), (-1, al)]
    rangeCheck below (8 * k)
    CM.reg o
  | .lut t a => do
    let wa ← CM.regWire a
    let tb := tabs.getD t #[]
    let idx ← CM.advice (.limb wa 0 61)
    let c ← CM.lookup (idName tb.size) (fun _ => idTable tb.size) idx
    let z ← CM.lin [(1, wa), (-1, c)]
    CM.zero z
    let o ← CM.lookup (lutName t) (fun _ => tb.toList.map ofInt) idx
    CM.reg o
  | .isqrt a k => do
    let wa ← CM.regWire a
    let st ← limbsOf (fun sh m => .sqrtLimb wa sh m) (8 * k)
    let s ← CM.lin st
    let ss ← CM.edge1 .mul [] [s, s]
    let d ← CM.lin [(1, wa), (-1, ss)]
    rangeCheck d (8 * k + 8)
    let e ← CM.lin [(2, s), (-1, d)]
    rangeCheck e (8 * k + 8)
    CM.reg s
  | .divf a b w k => do
    let wa ← CM.regWire a
    let wb ← CM.regWire b
    let qt ← limbsOf (fun sh m => .divLimb wa wb sh m) (8 * w)
    let q ← CM.lin qt
    let qb ← CM.edge1 .mul [] [q, wb]
    let r ← CM.lin [(1, wa), (-1, qb)]
    rangeCheck r (8 * k)
    let e ← CM.lin [(1, wb), (-1, one), (-1, r)]
    rangeCheck e (8 * k)
    CM.reg q

  | .sel f a b => do
    let wf ← CM.regWire f
    let wa ← CM.regWire a
    let wb ← CM.regWire b
    let d ← CM.lin [(1, wa), (-1, wb)]
    let fd ← CM.edge1 .mul [] [wf, d]
    let o ← CM.lin [(1, wb), (1, fd)]
    CM.reg o

/-- The circuit of a program with what a prover and a receiver need beside it. -/
structure Compiled where
  net : Net
  /-- The first `nPub` inputs are the program's public inputs; the rest are advice. -/
  nPub : Nat
  /-- The first `nOut` outputs are the program's outputs; the rest must be zero. -/
  nOut : Nat
  hints : List Hint
  /-- Per edge: `0`, or the name of its table (`CState.plIds`). -/
  plIds : List Nat
  deriving Repr

def compile (p : Prog) : Compiled :=
  let body : CM Unit := do
    let one ← CM.edge1 (.const Fp61.one) [] []
    for i in p.code do
      compileInstr p.tables one i
  let (_, st) := body.run {}
  { net :=
      { wires := st.wires.toList
        edges := st.edges.toList
        inputs := st.pub.toList ++ st.adv.toList
        outputs := (p.outs.toList.map fun r => st.regw.getD r 0) ++ st.zeros.toList }
    nPub := st.pub.size
    nOut := p.outs.size
    hints := st.hints.toList
    plIds := st.plIds.toList }

/-! ## Templates

Every instruction other than `input`, `const` and `matvec` compiles to the same edges whatever
registers it reads: only the wires of its operands differ. A `Template` is `compileInstr` of the
instruction with operands `0, 1, ..`, recorded once; `expand` compiles a program by instancing
templates, and gives the net `compile` gives (the emitter checks `expandsToCompile` on what it
writes). A model file carries the templates and one call per instruction, and the loader
instances them the same way. -/

/-- The registers an instruction reads, when it is one a template covers. -/
def Instr.operands : Instr → List Nat
  | .mul a b => [a, b]
  | .shr a _ _ => [a]
  | .clamp a _ _ _ => [a]
  | .lut _ a => [a]
  | .isqrt a _ => [a]
  | .divf a b _ _ => [a, b]
  | .sel f a b => [f, a, b]
  | _ => []

/-- The instruction with its operands replaced by `0, 1, ..`: the key of its template. -/
def Instr.shape : Instr → Instr
  | .mul _ _ => .mul 0 1
  | .shr _ s w => .shr 0 s w
  | .clamp _ lo n k => .clamp 0 lo n k
  | .lut t _ => .lut t 0
  | .isqrt _ k => .isqrt 0 k
  | .divf _ _ w k => .divf 0 1 w k
  | .sel _ _ _ => .sel 0 1 2
  | i => i

def Instr.templated : Instr → Bool
  | .input _ _ | .const _ | .matvec _ _ _ _ => false
  | _ => true

/-- `compileInstr` of a shape with `m` operands, from the state whose wires are the operands
(`0 .. m - 1`) and the constant one (`m`). Wires from `m + 1` on are the template's own. -/
structure Template where
  nArgs : Nat
  st : CState

def mkTemplate (tabs : Array (Array Int)) (shape : Instr) : Template :=
  let m := shape.operands.length
  let base : CState := { wires := Array.replicate (m + 1) .field, regw := Array.range m }
  { nArgs := m, st := ((compileInstr tabs m shape).run base).2 }

/-- A template wire in the net it is instanced into: operand `j` is `args[j]`, the template's
one is the net's, and its own wires follow the net's `base` wires in order. -/
def Template.wire (t : Template) (args : Array Nat) (one base w : Nat) : Nat :=
  if w < t.nArgs then args.getD w 0 else if w = t.nArgs then one else base + (w - (t.nArgs + 1))

def Hint.mapWires (f : Nat → Nat) : Hint → Hint
  | .limb src sh m => .limb (f src) sh m
  | .shrLimb src s bias sh m => .shrLimb (f src) s bias sh m
  | .clampLimb src lo hi sh m => .clampLimb (f src) lo hi sh m
  | .flagGt src c => .flagGt (f src) c
  | .flagLt src c => .flagLt (f src) c
  | .sqrtLimb src sh m => .sqrtLimb (f src) sh m
  | .divLimb a b sh m => .divLimb (f a) (f b) sh m

/-- Append an instance of `t` on the operand wires `args`. -/
def Template.instance (t : Template) (args : Array Nat) (one : Nat) (st : CState) : CState :=
  let f := t.wire args one st.wires.size
  let m := t.nArgs
  { st with
    wires := st.wires ++ t.st.wires.extract (m + 1) t.st.wires.size
    edges := st.edges ++ t.st.edges.map fun ed => { ed with srcs := ed.srcs.map f, tgts := ed.tgts.map f }
    plIds := st.plIds ++ t.st.plIds
    adv := st.adv ++ t.st.adv.map f
    hints := st.hints ++ t.st.hints.map (·.mapWires f)
    zeros := st.zeros ++ t.st.zeros.map f
    regw := st.regw ++ (t.st.regw.extract m t.st.regw.size).map f }

/-- One instruction of a model file: a primitive, or a call of template `tid` on registers. -/
inductive Call where
  | prim (i : Instr)
  | call (tid : Nat) (args : List Nat)

/-- A program as templates and calls. -/
structure Templated where
  templates : Array Template
  shapes : Array Instr
  calls : Array Call

def templatize (p : Prog) : Templated := Id.run do
  let mut ids : Std.HashMap Instr Nat := {}
  let mut out : Templated := { templates := #[], shapes := #[], calls := Array.mkEmpty p.code.size }
  for i in p.code do
    if i.templated then
      let shape := i.shape
      let tid ← match ids[shape]? with
        | some tid => pure tid
        | none =>
          let tid := out.templates.size
          ids := ids.insert shape tid
          out := { out with templates := out.templates.push (mkTemplate p.tables shape), shapes := out.shapes.push shape }
          pure tid
      out := { out with calls := out.calls.push (.call tid i.operands) }
    else
      out := { out with calls := out.calls.push (.prim i) }
  return out

/-- The circuit of a templated program: what a loader of a model file builds. -/
def Templated.expand (tp : Templated) (tables : Array (Array Int)) (outs : Array Nat) : Compiled :=
  let body : CM Unit := do
    let one ← CM.edge1 (.const Fp61.one) [] []
    for c in tp.calls do
      match c with
      | .prim i => compileInstr tables one i
      | .call tid args =>
        modify fun st =>
          match tp.templates[tid]? with
          | some t => t.instance (args.map fun r => st.regw.getD r 0).toArray one st
          | none => st
  let (_, st) := body.run {}
  { net :=
      { wires := st.wires.toList
        edges := st.edges.toList
        inputs := st.pub.toList ++ st.adv.toList
        outputs := (outs.toList.map fun r => st.regw.getD r 0) ++ st.zeros.toList }
    nPub := st.pub.size
    nOut := outs.size
    hints := st.hints.toList
    plIds := st.plIds.toList }

/-- Instancing templates gives the net `compile` gives, wire for wire. -/
def expandsToCompile (p : Prog) : Bool :=
  let a := compile p
  let b := (templatize p).expand p.tables p.outs
  a.net.wires == b.net.wires && a.net.edges == b.net.edges && a.net.inputs == b.net.inputs &&
    a.net.outputs == b.net.outputs && a.nPub == b.nPub && a.nOut == b.nOut && a.hints == b.hints &&
    a.plIds == b.plIds

/-- The CSR form of the net with equal payloads stored once: every table and every matrix a
program reads many times is one range of `params`. Payload offsets enter neither the relation
nor the evaluator (`Dsig.Hypergraph.edgeOk_withAt`); `Net.toHg` gives each edge its own copy.
A named table is placed by its name and any other payload by its content; `Compiled.faithful`
checks the result edge by edge. -/
def Compiled.toHg (c : Compiled) : Hg := Id.run do
  let n := c.net
  let mut params : Array Fp61 := #[]
  let mut seen : Std.HashMap (List Nat) Nat := {}
  let mut named : Std.HashMap Nat Nat := {}
  let mut ops : Array Op := Array.mkEmpty n.edges.length
  for (ed, name) in n.edges.zip c.plIds do
    if ed.pl.isEmpty then
      ops := ops.push (ed.op.withAt 0)
    else if name != 0 then
      match named[name]? with
      | some off => ops := ops.push (ed.op.withAt off)
      | none =>
        let off := params.size
        named := named.insert name off
        params := params ++ ed.pl.toArray
        ops := ops.push (ed.op.withAt off)
    else
      let key := ed.pl.map (·.val)
      match seen[key]? with
      | some off => ops := ops.push (ed.op.withAt off)
      | none =>
        let off := params.size
        seen := seen.insert key off
        params := params ++ ed.pl.toArray
        ops := ops.push (ed.op.withAt off)
  return {
    wires := n.wires
    ops := ops.toList
    sOffsets := prefixOffsets (n.edges.map (·.srcs.length)) 0
    sWires := (n.edges.map (·.srcs)).flatten
    tOffsets := prefixOffsets (n.edges.map (·.tgts.length)) 0
    tWires := (n.edges.map (·.tgts)).flatten
    inputs := n.inputs
    outputs := n.outputs
    params := params.toList }

/-- Every edge of `g = c.toHg` reads its own payload: the operation is the net's up to its offset,
and the `params` range at that offset is the edge's payload. With the source and target arrays,
which `toHg` lays out as `Net.toHg` does, this makes the edges of the emitted hypergraph the
edges of `c.net`. Checked by the emitter on each file it writes. -/
def Compiled.faithful (c : Compiled) (g : Hg) : Bool :=
  let params := g.params.toArray
  g.ops.length == c.net.edges.length &&
  (g.ops.zip c.net.edges).all fun (op, ed) =>
    op.withAt 0 == ed.op.withAt 0 && op.payloadLen == ed.pl.length &&
    (ed.pl.isEmpty ||
      (op.payloadAt + ed.pl.length ≤ params.size &&
        (ed.pl.zipIdx.all fun (x, i) => params.getD (op.payloadAt + i) Fp61.zero == x)))

/-! ## Evaluating the circuit as a prover does -/

def matVecRows (r c : Nat) (pl : Array Fp61) (xs : Array Fp61) : List Fp61 :=
  (List.range r).map fun i =>
    (List.range c).foldl (fun acc j => Fp61.add acc (Fp61.mul (pl.getD (i * c + j) Fp61.zero) (xs.getD j Fp61.zero)))
      Fp61.zero

/-- The targets of one edge of the fragment `compile` emits. -/
def edgeVals (ed : Edge) (ins : Array Fp61) : Option (List Fp61) :=
  match ed.op with
  | .const c => some [c]
  | .mul => some [Fp61.mul (ins.getD 0 Fp61.zero) (ins.getD 1 Fp61.zero)]
  | .matVec r c _ => some (matVecRows r c ed.pl.toArray ins)
  | .lookup len _ =>
    let i := (ins.getD 0 Fp61.zero).val
    if i < len then some [ed.pl.getD i Fp61.zero] else none
  | _ => none

/-- Every wire of the circuit on the public inputs `pubIns`, each advice limb computed by its
hint when the first edge that reads it is reached. `none` when a lookup is out of range. -/
def Compiled.wires (c : Compiled) (pubIns : List Fp61) : Option (Array Fp61) := Id.run do
  let n := c.net.wires.length
  let mut v : Array Fp61 := Array.replicate n Fp61.zero
  let mut known : Array Bool := Array.replicate n false
  let mut hintOf : Array (Option Hint) := Array.replicate n none
  for (w, x) in (c.net.inputs.take c.nPub).zip pubIns do
    v := v.set! w x
    known := known.set! w true
  for (w, h) in (c.net.inputs.drop c.nPub).zip c.hints do
    hintOf := hintOf.set! w (some h)
  for ed in c.net.edges do
    for s in ed.srcs do
      if !(known.getD s false) then
        match hintOf.getD s none with
        | some h =>
          v := v.set! s (Fp61.ofNat (h.eval fun w => v.getD w Fp61.zero))
          known := known.set! s true
        | none => return none
    match edgeVals ed (ed.srcs.map fun s => v.getD s Fp61.zero).toArray with
    | some outs =>
      for (t, x) in ed.tgts.zip outs do
        v := v.set! t x
        known := known.set! t true
    | none => return none
  return some v

/-- The outputs of the circuit on integer public inputs: the program outputs as signed integers
and whether every zero wire is zero. -/
def Compiled.runInt (c : Compiled) (ins : List Int) : Option (List Int × Bool) :=
  (c.wires (ins.map ofInt)).map fun v =>
    let outs := c.net.outputs.map fun w => v.getD w Fp61.zero
    ((outs.take c.nOut).map toInt, (outs.drop c.nOut).all (· == Fp61.zero))

end Dsig.Infer
