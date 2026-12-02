import Std.Data.HashMap
import Dsig.Emit.DcborEmit
import Dsig.Ir.EvalCheck
import Dsig.Ir.SecondPhase

/-!
# `Dsig.Emit.IrCache` — Lean Emitter for Compiled PIOP Descriptor Images (`.ir`)

Compiles a validated `CanonicalDescriptor` directly to the portable binary image format
`PIOPIR\x01` loaded by `dsig_piop::ir::cache::PiopDescriptor::from_pinned_cache`, and computes
its dedicated `TurboSHAKE256(..., 0x25, 32)` pin (`irCachePinDomain = 0x25`, distinct from the
`0x21` dCBOR pin domain).

`lake exe dsig-emit [--check]` (and `lake exe dsig-emit ir [--check]`) emits and byte-checks
every checked-in `.ir` image so Rust never authors or writes descriptor images outside Lean.
-/

namespace Dsig.Emit

open Dsig.Ir

set_option autoImplicit false

/-- Dedicated TurboSHAKE256 domain byte for compiled `.ir` descriptor images (`0x25`), matching
`dsig_field::keccak::DOMAIN_DESCRIPTOR_IR_CACHE` and distinct from `pinDomain = 0x21`. -/
def irCachePinDomain : UInt8 := 0x25

private def magicBytes : ByteArray :=
  ⟨#[0x50, 0x49, 0x4f, 0x50, 0x49, 0x52, 0x01]⟩ -- "PIOPIR\x01"

private def pushU8 (out : ByteArray) (b : UInt8) : ByteArray :=
  out.push b

private def pushBool (out : ByteArray) (b : Bool) : ByteArray :=
  out.push (if b then 1 else 0)

private partial def pushVarint (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then
    out.push (UInt8.ofNat n)
  else
    pushVarint (out.push (UInt8.ofNat ((n % 128) ||| 128))) (n / 128)

private def pushStr (out : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  (pushVarint out bs.size).append bs

private def pushList {α : Type} (out : ByteArray) (xs : List α) (f : ByteArray → α → ByteArray) :
    ByteArray :=
  xs.foldl f (pushVarint out xs.length)

private def pushArray {α : Type} (out : ByteArray) (xs : Array α) (f : ByteArray → α → ByteArray) :
    ByteArray :=
  xs.foldl f (pushVarint out xs.size)

private def pushOption {α : Type} (out : ByteArray) (o : Option α) (f : ByteArray → α → ByteArray) :
    ByteArray :=
  match o with
  | none => pushBool out false
  | some x => f (pushBool out true) x

private structure TableIndex where
  idx : Nat
  table : EmitTable
  cols : Std.HashMap String (Nat × EmitColumn)

private def buildTableMap (d : CanonicalDescriptor) : Std.HashMap String TableIndex :=
  Id.run do
    let mut tm : Std.HashMap String TableIndex := {}
    let mut ti : Nat := 0
    for t in d.tables do
      let mut cm : Std.HashMap String (Nat × EmitColumn) := {}
      let mut ci : Nat := 0
      for c in t.columns do
        cm := cm.insert c.name (ci, c)
        ci := ci + 1
      tm := tm.insert t.name { idx := ti, table := t, cols := cm }
      ti := ti + 1
    return tm

private def preprocessedMaxVal (t : EmitTable) (c : EmitColumn) : Except String Nat :=
  match c with
  | .preprocessedIndex _ => .ok ((1 <<< t.logRows) - 1)
  | .preprocessedValues _ vs => .ok (vs.foldl Nat.max 0)
  | _ => .error s!"column {t.name}.{c.name} is not preprocessed"

private def resolveTable (tm : Std.HashMap String TableIndex) (name : String) :
    Except String TableIndex :=
  match tm.get? name with
  | none => .error s!"unknown table {name}"
  | some info => .ok info

private def resolveCol (ti : TableIndex) (name : String) : Except String (Nat × EmitColumn) :=
  match ti.cols.get? name with
  | none => .error s!"unknown column {ti.table.name}.{name}"
  | some entry => .ok entry

private inductive IrNode where
  | col (i : Nat)
  | const (c : Nat)
  | add (xs : List IrNode)
  | mul (xs : List IrNode)
  | sub (a b : IrNode)
  | neg (a : IrNode)
  | pow (a : IrNode) (k : Nat)

private def lowerExpr (ti : TableIndex) : EmitExpr → Except String IrNode
  | .col name => do
    let (idx, _) ← resolveCol ti name
    pure (.col idx)
  | .const v => pure (.const v)
  | .add xs => do
    let ys ← xs.mapM (lowerExpr ti)
    pure (.add ys)
  | .mul xs => do
    let ys ← xs.mapM (lowerExpr ti)
    pure (.mul ys)
  | .sub a b => do
    let a' ← lowerExpr ti a
    let b' ← lowerExpr ti b
    pure (.sub a' b')
  | .neg a => do
    let a' ← lowerExpr ti a
    pure (.neg a')
  | .pow a k => do
    let a' ← lowerExpr ti a
    pure (.pow a' k)

private partial def pushNode (out : ByteArray) : IrNode → ByteArray
  | .col i => pushVarint (pushU8 out 0) i
  | .const c => pushVarint (pushU8 out 1) c
  | .add xs => pushList (pushU8 out 2) xs pushNode
  | .mul xs => pushList (pushU8 out 3) xs pushNode
  | .sub a b => pushNode (pushNode (pushU8 out 4) a) b
  | .neg a => pushNode (pushU8 out 5) a
  | .pow a k => pushVarint (pushNode (pushU8 out 6) a) k

private structure IrBusTerm where
  table : Nat
  numerator : IrNode
  tuple : List IrNode

private structure IrBus where
  name : String
  kind : UInt8 -- 0 = Logup, 1 = LinMem, 2 = Before
  terms : Array IrBusTerm

private structure IrBefore where
  name : String
  table : Nat
  rangeTable : Nat
  rangeBits : Nat
  bus : Nat

private structure IrEvalPoly where
  table : Nat
  weight : Nat
  exponent : Nat
  value : IrNode

private structure IrEvalTerm where
  coeff : Nat
  shift : Nat
  factor : Option IrEvalPoly
  poly : IrEvalPoly

private structure IrEvalCheck where
  name : String
  terms : Array IrEvalTerm
  degree : Nat

private def lowerEvalPoly (tm : Std.HashMap String TableIndex) (ep : EmitEvalPoly) :
    Except String (IrEvalPoly × Nat) := do
  let ti ← resolveTable tm ep.table
  let (wi, wc) ← resolveCol ti ep.weight
  let _ ← preprocessedMaxVal ti.table wc
  let (ei, ec) ← resolveCol ti ep.exponent
  let maxExp ← preprocessedMaxVal ti.table ec
  let val ← lowerExpr ti ep.value
  pure ({ table := ti.idx, weight := wi, exponent := ei, value := val }, maxExp)

private def pushColumn (secondSet : Std.HashMap (String × String) Unit) (tName : String)
    (out : ByteArray) (c : EmitColumn) : ByteArray :=
  let (name, kind, fillTag, vals) :=
    match c with
    | .committed n => (n, (0 : UInt8), (0 : UInt8), none)
    | .pubCol n => (n, (1 : UInt8), (0 : UInt8), none)
    | .preprocessedIndex n => (n, (2 : UInt8), (1 : UInt8), none)
    | .preprocessedValues n vs => (n, (2 : UInt8), (2 : UInt8), some vs)
  let out := pushStr out name
  let out := pushU8 out kind
  let out := pushU8 out fillTag
  let out := match vals with
    | none => out
    | some vs => pushList out vs pushVarint
  let isSecond := secondSet.contains (tName, name)
  pushBool out isSecond

private def pushTable (secondSet : Std.HashMap (String × String) Unit) (out : ByteArray)
    (t : EmitTable) : ByteArray :=
  let out := pushStr out t.name
  let out := pushVarint out t.logRows
  pushList out t.columns (pushColumn secondSet t.name)

private def pushBusTerm (out : ByteArray) (tm : IrBusTerm) : ByteArray :=
  let out := pushVarint out tm.table
  let out := pushNode out tm.numerator
  pushList out tm.tuple pushNode

private def pushBus (out : ByteArray) (b : IrBus) : ByteArray :=
  let out := pushStr out b.name
  let out := pushU8 out b.kind
  pushArray out b.terms pushBusTerm

private def pushEvalPoly (out : ByteArray) (ep : IrEvalPoly) : ByteArray :=
  let out := pushVarint out ep.table
  let out := pushVarint out ep.weight
  let out := pushVarint out ep.exponent
  pushNode out ep.value

private def pushEvalTerm (out : ByteArray) (tm : IrEvalTerm) : ByteArray :=
  let out := pushVarint out tm.coeff
  let out := pushVarint out tm.shift
  let out := pushOption out tm.factor pushEvalPoly
  pushEvalPoly out tm.poly

private def pushPair (out : ByteArray) (p : Nat × Nat) : ByteArray :=
  pushVarint (pushVarint out p.1) p.2

/-- Lower a validated `CanonicalDescriptor` and its raw 32-byte `0x21` dCBOR pin into the exact
`PIOPIR\x01` binary image format read by `dsig_piop::ir::cache::PiopDescriptor::from_pinned_cache`. -/
def encodeIrCacheBytes (d : CanonicalDescriptor) (dcborPinBytes : ByteArray) :
    Except String ByteArray := do
  if dcborPinBytes.size != 32 then
    throw s!"expected 32-byte dCBOR pin, got {dcborPinBytes.size}"
  let tm := buildTableMap d
  let secondSet : Std.HashMap (String × String) Unit :=
    match d.secondPhase with
    | none => {}
    | some sp => sp.columns.foldl (fun m p => m.insert p ()) {}

  -- Lower poly_gates
  let mut gates : Array (String × Nat × IrNode) := Array.mkEmpty d.polyGates.length
  for g in d.polyGates do
    let ti ← resolveTable tm g.table
    let e ← lowerExpr ti g.expr
    gates := gates.push (g.name, ti.idx, e)

  -- Lower buses: LogUp pulls, then LinMem buses, then Before bounds
  let mut buses : Array IrBus := #[]
  for p in d.logupPulls do
    let mut terms : Array IrBusTerm := Array.mkEmpty (p.sources.length + 1)
    for s in p.sources do
      let si ← resolveTable tm s.table
      let sel ← lowerExpr si s.selector
      let tup ← s.tuple.mapM (lowerExpr si)
      terms := terms.push { table := si.idx, numerator := sel, tuple := tup }
    let ti ← resolveTable tm p.target
    let (mi, _) ← resolveCol ti p.multiplicity
    let ttup ← p.targetTuple.mapM (lowerExpr ti)
    terms := terms.push { table := ti.idx, numerator := .neg (.col mi), tuple := ttup }
    buses := buses.push { name := p.name, kind := 0, terms }

  for b in d.linmemBuses do
    let mut terms : Array IrBusTerm := Array.mkEmpty b.terms.length
    for bt in b.terms do
      let ti ← resolveTable tm bt.table
      let m ← lowerExpr ti bt.multiplicity
      let num := if bt.op == "push" then m else .neg m
      let tup ← bt.tuple.mapM (lowerExpr ti)
      terms := terms.push { table := ti.idx, numerator := num, tuple := tup }
    buses := buses.push { name := b.name, kind := 1, terms }

  let mut before : Array IrBefore := Array.mkEmpty d.beforeBounds.length
  for b in d.beforeBounds do
    let ti ← resolveTable tm b.table
    let rti ← resolveTable tm b.rangeTable
    let (rci, _) ← resolveCol rti b.rangeColumn
    let (mi, _) ← resolveCol rti b.multiplicity
    let lo ← lowerExpr ti b.lower
    let hi ← lowerExpr ti b.upper
    let sel ← lowerExpr ti b.selector
    let gap := IrNode.sub (IrNode.sub hi lo) (IrNode.const 1)
    let busIdx := buses.size
    buses := buses.push {
      name := b.name
      kind := 2
      terms := #[
        { table := ti.idx, numerator := sel, tuple := [gap] },
        { table := rti.idx, numerator := .neg (.col mi), tuple := [.col rci] }
      ]
    }
    before := before.push {
      name := b.name, table := ti.idx, rangeTable := rti.idx, rangeBits := rti.table.logRows, bus := busIdx
    }

  -- Lower keccak_gkr_calls
  let mut keccaks : Array (String × UInt8 × (Nat × Nat) × Option (Nat × Nat) × (Nat × Nat) × Nat) :=
    Array.mkEmpty d.keccakCalls.length
  for k in d.keccakCalls do
    let vTag : UInt8 := if k.variant == "turboshake12" then 0 else 1
    let it ← resolveTable tm k.input.1
    let (ic, _) ← resolveCol it k.input.2
    let mid ← match k.midpoint with
      | none => pure none
      | some (mtName, mcName) => do
        let mt ← resolveTable tm mtName
        let (mc, _) ← resolveCol mt mcName
        pure (some (mt.idx, mc))
    let ot ← resolveTable tm k.output.1
    let (oc, _) ← resolveCol ot k.output.2
    keccaks := keccaks.push (k.name, vTag, (it.idx, ic), mid, (ot.idx, oc), it.table.logRows)

  -- Lower eval_checks
  let mut evals : Array IrEvalCheck := Array.mkEmpty d.evalChecks.length
  for ec in d.evalChecks do
    let mut terms : Array IrEvalTerm := Array.mkEmpty ec.terms.length
    let mut deg : Nat := 0
    for et in ec.terms do
      let (poly, dv) ← lowerEvalPoly tm et.poly
      let (factor, df) ← match et.factor with
        | none => pure (none, 0)
        | some f => do
          let (fp, ddf) ← lowerEvalPoly tm f
          pure (some fp, ddf)
      deg := Nat.max deg (et.shift + df + dv)
      terms := terms.push { coeff := et.coeff, shift := et.shift, factor, poly }
    evals := evals.push { name := ec.name, terms, degree := deg }

  -- Lower second_phase
  let second ← match d.secondPhase with
    | none => pure none
    | some sp => do
      let mut cols : Array (Nat × Nat) := Array.mkEmpty sp.columns.length
      for (tn, cn) in sp.columns do
        let ti ← resolveTable tm tn
        let (ci, _) ← resolveCol ti cn
        cols := cols.push (ti.idx, ci)
      pure (some (sp.challenge, cols))

  -- Serialize exact `PIOPIR\x01` layout matching `crates/dsig-piop/src/ir/cache.rs`
  let mut out := magicBytes.append dcborPinBytes
  out := pushList out d.tables (pushTable secondSet)
  out := pushArray out gates (fun o (name, ti, e) => pushNode (pushVarint (pushStr o name) ti) e)
  out := pushArray out buses pushBus
  out := pushArray out before (fun o bf =>
    pushVarint (pushVarint (pushVarint (pushVarint (pushStr o bf.name) bf.table) bf.rangeTable) bf.rangeBits) bf.bus)
  out := pushArray out keccaks (fun o (name, vTag, inp, mid, outp, logRows) =>
    pushVarint (pushPair (pushOption (pushPair (pushU8 (pushStr o name) vTag) inp) mid pushPair) outp) logRows)
  out := pushArray out evals (fun o ec =>
    pushVarint (pushArray (pushStr o ec.name) ec.terms pushEvalTerm) ec.degree)
  out := pushOption out second (fun o (chal, cols) =>
    pushArray (pushStr o chal) cols pushPair)
  pure out

/-- Compute `(irBytes, irPinHex)` from a validated descriptor and its already-computed raw dCBOR
bytes, using the dedicated `irCachePinDomain = 0x25` domain byte. -/
def descriptorIrCacheFromCborBytes (d : CanonicalDescriptor) (cborBytes : ByteArray) :
    Except String (ByteArray × String) := do
  let dcborPinList := turboShake256List cborBytes.data.toList pinDomain 32
  let dcborPinBytes : ByteArray := ⟨dcborPinList.toArray⟩
  let irBytes ← encodeIrCacheBytes d dcborPinBytes
  let irPin := byteListToHexLower (turboShake256List irBytes.data.toList irCachePinDomain 32)
  pure (irBytes, irPin)

/-- Compute `(irBytes, irPinHex)` for a validated `CanonicalDescriptor`, using the dedicated
`irCachePinDomain = 0x25` domain byte. -/
def descriptorIrCacheBytesAndPin (d : CanonicalDescriptor) : Except String (ByteArray × String) := do
  let cborBytes := encodeDescriptorBytes d
  let dcborPinList := turboShake256List cborBytes pinDomain 32
  let dcborPinBytes : ByteArray := ⟨dcborPinList.toArray⟩
  let irBytes ← encodeIrCacheBytes d dcborPinBytes
  let irPin := byteListToHexLower (turboShake256List irBytes.data.toList irCachePinDomain 32)
  pure (irBytes, irPin)

end Dsig.Emit
