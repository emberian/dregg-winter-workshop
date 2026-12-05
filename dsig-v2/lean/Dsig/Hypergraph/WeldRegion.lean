import Dsig.Hypergraph.WeldGadgets
import Dsig.Hypergraph.Splice

/-! # `Dsig.Hypergraph.WeldRegion`: the weld's regions and their lowering to one netlist

The region IR of `crates/dsig-hypergraph/src/pancake_catena_weld.rs` (section 3: `Ty`, `Port`,
`WOp`, `Node`, `Region`) and its denotational semantics `Region::eval` (Pancake's 64-bit word
operations, `F_p` inside `Box` nodes), and `lowerRegion`, which follows `Lower::region` and
`lower_impl` (section 5) generator for generator: every word wire carries a static width
`bits ≤ 59`, word operations become the gadgets of `WeldGadgets.lean`, `Gamma` arms are both
lowered under their activity wires and multiplexed, `Theta` is unrolled, a `Box` netlist is
copied in (`spliceW`, list order).

Differences from the Rust, on purpose: a `Box` holds a `Net` (the netlist of its
`OpenHypergraph`) and no label; `spliceW` copies its edges in list order and refuses a netlist
that is not `Net.ordered` (the Rust copies by parallel layers); the `Region::check` of the Rust
is not mirrored, only the checks the lowering itself needs (`Narrow` to at most 59 bits, shifts
below 64, argument counts of regions and boxes, equal output counts of `Gamma` arms, `Box`
wires in range).
-/
namespace Dsig.Hypergraph.Weld

open Dsig.Piop
open Dsig.Hypergraph

set_option autoImplicit false

/-! ## The region IR -/

inductive Ty where
  | word
  | field
  | index
  deriving DecidableEq, Repr

/-- An input of the region, or output `k` of node `n`. -/
inductive Port where
  | inp (i : Nat)
  | out (n k : Nat)
  deriving DecidableEq, Repr

inductive PBin where
  | add
  | sub
  | mul
  | and
  | or
  | xor
  deriving DecidableEq, Repr

inductive PCmp where
  | equal
  | notEqual
  | less
  | notLess
  | lower
  | notLower
  deriving DecidableEq, Repr

inductive PShift where
  | lsl
  | lsr
  | asr
  deriving DecidableEq, Repr

inductive WOp where
  | bin (op : PBin)
  | cmp (op : PCmp)
  | div
  | rem
  deriving DecidableEq, Repr

mutual
inductive Node where
  | const (c : Nat)
  | word (op : WOp) (a b : Port)
  | shift (op : PShift) (a : Port) (k : Nat)
  /-- `pred != 0` runs `t`, else `e`; both arms take `args`. -/
  | gamma (pred : Port) (args : List Port) (t e : Region)
  | theta (trip : Nat) (args : List Port) (body : Region)
  | embed (a : Port)
  | narrow (bits : Nat) (a : Port)
  | box (hg : Net) (args : List Port)

inductive Region where
  | mk (inputs : List Ty) (nodes : List Node) (outputs : List Port)
end

def Region.inputs : Region → List Ty
  | .mk i _ _ => i

/-! ## Semantics -/

/-- A run-time value: a 64-bit word or a field element. -/
inductive Val where
  | w (x : Nat)
  | f (x : Fp61)
  deriving DecidableEq, Repr

def Val.asWord : Val → Nat
  | .w x => x
  | .f a => a.val

def Val.asFp : Val → Fp61
  | .w x => Fp61.ofNat x
  | .f a => a

def w64 : Nat := 2 ^ 64

/-- The two's-complement reading of a 64-bit word. -/
def toI64 (a : Nat) : Int := if a < 2 ^ 63 then a else (a : Int) - w64

def PBin.eval : PBin → Nat → Nat → Nat
  | .add, a, b => (a + b) % w64
  | .sub, a, b => (a + (w64 - b % w64)) % w64
  | .mul, a, b => (a * b) % w64
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

def PCmp.eval (op : PCmp) (a b : Nat) : Nat :=
  (match op with
   | .equal => decide (a = b)
   | .notEqual => decide (a ≠ b)
   | .less => decide (toI64 a < toI64 b)
   | .notLess => decide (toI64 b ≤ toI64 a)
   | .lower => decide (a < b)
   | .notLower => decide (b ≤ a) : Bool).toNat

/-- Restoring division: `d = 0` gives `(2^64 - 1, a)`. -/
def udiv (a d : Nat) : Nat := if d = 0 then w64 - 1 else a / d
def urem (a d : Nat) : Nat := if d = 0 then a else a % d

def WOp.eval : WOp → Nat → Nat → Nat
  | .bin op, a, b => op.eval a b
  | .cmp op, a, b => op.eval a b
  | .div, a, d => udiv a d
  | .rem, a, d => urem a d

/-- `eval_pshift` for `k < 64`. -/
def PShift.eval : PShift → Nat → Nat → Nat
  | .lsl, a, k => (a * 2 ^ k) % w64
  | .lsr, a, k => a / 2 ^ k
  | .asr, a, k => if a < 2 ^ 63 then a / 2 ^ k else (a / 2 ^ k + (w64 - 2 ^ (64 - k))) % w64

def getV (ins : List Val) (vals : List (List Val)) : Port → Option Val
  | .inp i => ins[i]?
  | .out n k => vals[n]? >>= (·[k]?)

/-- `body` applied `n` times. -/
def iterateO {α : Type} (f : α → Option α) : Nat → α → Option α
  | 0, a => some a
  | n + 1, a => f a >>= iterateO f n

/-- The outputs of a `Box` netlist on `F_p` arguments (out-of-range `Lookup` reads totalized to
`0`, matching `Dsig.Compiler.PanCatenaWeld` and Rust `emit_box`). -/
def boxEval (hg : Net) (args : List Fp61) : Option (List Val) :=
  (hg.evalWiresTotal args).map fun u => hg.outputs.map fun w => Val.f (u w)

mutual
/-- `Region::eval`. -/
def Region.eval : Region → List Val → Option (List Val)
  | .mk tys nodes outs, ins =>
    if ins.length = tys.length then
      evalNodes nodes ins [] >>= fun vals => outs.mapM (getV ins vals)
    else none

def evalNodes : List Node → List Val → List (List Val) → Option (List (List Val))
  | [], _, vals => some vals
  | n :: ns, ins, vals => evalNode n ins vals >>= fun o => evalNodes ns ins (vals ++ [o])

def evalNode : Node → List Val → List (List Val) → Option (List Val)
  | .const c, _, _ => some [.w c]
  | .word op a b, ins, vals => do
    let x ← getV ins vals a
    let y ← getV ins vals b
    pure [.w (op.eval x.asWord y.asWord)]
  | .shift op a k, ins, vals => do
    let x ← getV ins vals a
    if k < 64 then pure [.w (op.eval x.asWord k)] else none
  | .gamma pred args t e, ins, vals => do
    let p ← getV ins vals pred
    let a ← args.mapM (getV ins vals)
    if p.asWord ≠ 0 then t.eval a else e.eval a
  | .theta trip args body, ins, vals => do
    let a ← args.mapM (getV ins vals)
    iterateO body.eval trip a
  | .embed a, ins, vals => do
    let x ← getV ins vals a
    pure [.f (Fp61.ofNat x.asWord)]
  | .narrow _ a, ins, vals => do
    let x ← getV ins vals a
    pure [.w x.asFp.val]
  | .box hg args, ins, vals => do
    let a ← args.mapM (getV ins vals)
    boxEval hg (a.map Val.asFp)
end

/-! ## The lowering -/

/-- A lowered value: its wire and its static width (`none`: an arbitrary field element). -/
structure Lv where
  wire : Nat
  bits : Option Nat
  deriving DecidableEq, Repr

abbrev LM (α : Type) := LSt → Except String (α × LSt)

/-- Number of bits of `c` (`64 - c.leading_zeros()`). -/
def bitlen (c : Nat) : Nat := if c = 0 then 0 else c.log2 + 1

def maxBits : Nat := 59

/-- `Lower::mk`. -/
def mkLv (w bits : Nat) : Except String Lv :=
  if bits > maxBits then .error "word wire wider than 59 bits" else .ok ⟨w, some bits⟩

/-- `Lower::width`. The 59-bit refusal never fires on what the lowering builds (every width it
assigns is at most 59); it is here so that soundness need not carry that as an invariant. -/
def widthOf (x : Lv) : Except String Nat :=
  match x.bits with
  | some b => if b ≤ maxBits then .ok b else .error "word wire wider than 59 bits"
  | none => .error "an unbounded field value reached a word operation"

/-! ## Witness hints

Every witness wire gets one hint (`Hint`), attached by the lowering right after the gadget that
created it: `annot hs st0 st1` gives the witnesses created between `st0` and `st1`, oldest first,
the hints `hs`, and attaches nothing when the counts differ (the emission check `hintsOk` then
refuses the circuit). The hints follow the honest values of the Rust `Lower`. -/

/-- The witnesses created between `st0` and `st1`, oldest first. -/
def newWit (st0 st1 : LSt) : List Nat := (st1.wit.take (st1.wit.length - st0.wit.length)).reverse

def annot (hs : List Hint) (st0 st1 : LSt) : LSt :=
  { st1 with hints :=
      if (newWit st0 st1).length = hs.length then ((newWit st0 st1).zip hs).reverse ++ st1.hints
      else st1.hints }

/-- Hints are invisible to the constraints: `annot` keeps edges, zero checks and constants. -/
theorem Ext.annot_right {a b : LSt} (h : Ext a b) (hs : List Hint) (st0 : LSt) : Ext a (annot hs st0 b) := h
theorem Ext.annot_left {b c : LSt} (h : Ext b c) (hs : List Hint) (st0 : LSt) : Ext (annot hs st0 b) c := h
theorem Inv.annot {b : LSt} (h : Inv b) (hs : List Hint) (st0 : LSt) : Inv (annot hs st0 b) := h
theorem sat_annot (hs : List Hint) (st0 b : LSt) (v : Assign) : Sat (annot hs st0 b) v ↔ Sat b v := Iff.rfl
theorem constOf_annot (hs : List Hint) (st0 b : LSt) (w : Nat) : constOf (annot hs st0 b) w = constOf b w := rfl
theorem annot_edges (hs : List Hint) (st0 b : LSt) : (annot hs st0 b).edges = b.edges := rfl
theorem annot_zeros (hs : List Hint) (st0 b : LSt) : (annot hs st0 b).zeros = b.zeros := rfl
theorem annot_wit (hs : List Hint) (st0 b : LSt) : (annot hs st0 b).wit = b.wit := rfl
theorem annot_sorts (hs : List Hint) (st0 b : LSt) : (annot hs st0 b).sorts = b.sorts := rfl
theorem annot_one (hs : List Hint) (st0 b : LSt) : (annot hs st0 b).one = b.one := rfl
theorem annot_nw (hs : List Hint) (st0 b : LSt) : (annot hs st0 b).nw = b.nw := rfl

/-- The limbs of `allocRanged bits` holding `v` (`Lower::alloc_ranged`): limb `i` of the fitted
value, and for a top limb of `k < 8` bits also `limb + 2^8 - 2^k`. -/
def rangeHints (v : HExpr) (bits : Nat) : List Hint :=
  if bits = 0 then []
  else (List.range ((bits + 7) / 8)).flatMap fun i =>
    let limb := HExpr.band (.shr (.fit bits v) (8 * i)) 255
    if bits - 8 * i < 8 then [.val limb, .val (.addc limb (256 - 2 ^ (bits - 8 * i)))] else [.val limb]

/-- The booleans of `bitsW x w` (`Lower::bits_of`): bit `i` of `x`, none for a constant or `w = 1`. -/
def bitsHints (st : LSt) (x w : Nat) : List Hint :=
  if w = 1 then []
  else match constOf st x with
    | some _ => []
    | none => (List.range w).map fun i => .val (.band (.shr (.wire x) i) 1)

def eqHints (x y : Nat) : List Hint := [.val (.eq (.wire x) (.wire y)), .invDiff x y]

def ltuHints (x y w : Nat) : List Hint := .val (.lt (.wire x) (.wire y)) :: rangeHints (.gap (.wire x) (.wire y)) w

/-- `Lower::split`: `x = q 2^k + r`. -/
def splitL (x : Lv) (k : Nat) (act : Option Nat) : LM (Lv × Lv) := fun st => do
  let bx ← widthOf x
  if bx ≤ k then
    let (z, st) := konstW Fp61.zero st
    pure ((⟨z, some 0⟩, x), st)
  else
    let ((q, r), st) := splitW x.wire bx k act st
    pure ((⟨q, some (bx - k)⟩, ⟨r, some k⟩), st)

/-- `Lower::divrem`: the quotient and remainder widths are tightened for a constant divisor. -/
def divremL (x d : Lv) (act : Option Nat) : LM (Lv × Lv) := fun st => do
  let bx ← widthOf x
  let bd ← widthOf d
  let (bq, br) := match constOf st d.wire with
    | some c => if 0 < c.val then (bitlen ((2 ^ bx - 1) / c.val), bitlen (c.val - 1)) else (bx, bd)
    | none => (bx, bd)
  if bq + bd > maxBits ∨ bx > maxBits then .error "division too wide"
  else
    let ((q, r), st) := divremW x.wire d.wire bq br bd act st
    let q ← mkLv q bq
    let r ← mkLv r br
    pure ((q, r), st)

/-- A wire recorded as the constant `2^k - 1`: its `k`. -/
def maskOf (st : LSt) (w : Nat) : Option Nat :=
  match constOf st w with
  | some c => if c.val + 1 = 2 ^ bitlen c.val then some (bitlen c.val) else none
  | none => none

/-- `x & (2^k - 1)` is a split: `x` itself when `k` covers its width. -/
def maskAnd (a : Lv) (k : Nat) (act : Option Nat) : LM Lv := fun st => do
  let ba ← widthOf a
  if ba ≤ k then pure (a, st)
  else
    let ((_, r), st) ← splitL a k act st
    pure (r, st)

def PBin.bitOp : PBin → Option BitOp
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | _ => none

/-- `Lower::word_op`. -/
def wordOpL (op : WOp) (x y : Lv) (act : Option Nat) : LM Lv := fun st => do
  let bx ← widthOf x
  let by_ ← widthOf y
  match op with
  | .bin .add =>
    let (w, st) := addW x.wire y.wire st
    let l ← mkLv w (max bx by_ + 1)
    pure (l, st)
  | .bin .mul =>
    if bx + by_ > maxBits then .error "product too wide"
    else
      let (w, st) := mulW x.wire y.wire st
      let l ← mkLv w (bx + by_)
      pure (l, st)
  | .bin .sub =>
    let (r, st) := allocRanged bx act st
    let (yr, st) := addW y.wire r st
    let (d, st) := subW x.wire yr st
    let st := zeroW d act st
    let l ← mkLv r bx
    pure (l, st)
  | .bin .and =>
    match maskOf st y.wire with
    | some k => maskAnd x k act st
    | none =>
      match maskOf st x.wire with
      | some k => maskAnd y k act st
      | none =>
        let (w, st) := bitwiseW .and x.wire bx y.wire by_ act st
        let l ← mkLv w (BitOp.width .and bx by_)
        pure (l, st)
  | .bin .or =>
    let (w, st) := bitwiseW .or x.wire bx y.wire by_ act st
    let l ← mkLv w (BitOp.width .or bx by_)
    pure (l, st)
  | .bin .xor =>
    let (w, st) := bitwiseW .xor x.wire bx y.wire by_ act st
    let l ← mkLv w (BitOp.width .xor bx by_)
    pure (l, st)
  | .cmp .equal =>
    let (e, st) := eqW x.wire y.wire act st
    pure (⟨e, some 1⟩, st)
  | .cmp .notEqual =>
    let (e, st) := eqW x.wire y.wire act st
    let (one, st) := oneW st
    let (n, st) := subW one e st
    pure (⟨n, some 1⟩, st)
  | .cmp .less | .cmp .lower =>
    let (c, st) := ltuW x.wire y.wire (max bx by_) act st
    pure (⟨c, some 1⟩, st)
  | .cmp .notLess | .cmp .notLower =>
    let (c, st) := ltuW x.wire y.wire (max bx by_) act st
    let (one, st) := oneW st
    let (n, st) := subW one c st
    pure (⟨n, some 1⟩, st)
  | .div => do
    let ((q, _), st) ← divremL x y act st
    pure (q, st)
  | .rem => do
    let ((_, r), st) ← divremL x y act st
    pure (r, st)

/-- `n` fresh targets of sort `s`. -/
def freshNS (s : WSort) (st : LSt) : Nat → List Nat × LSt
  | 0 => ([], st)
  | m + 1 =>
    let (w, st) := fresh s st
    let (ws, st) := freshNS s st m
    (w :: ws, st)

/-- `n` fresh `Field` targets. -/
def freshN (st : LSt) (m : Nat) : List Nat × LSt := freshNS .field st m

/-- One copied edge. -/
def edgeN (op : Op) (pl : List Fp61) (srcs : List Nat) (m : Nat) (st : LSt) : List Nat × LSt :=
  let (ts, st) := freshNS op.targetSort st m
  (ts, { st with edges := (⟨op, pl, srcs, ts⟩ : Edge) :: st.edges })

def spliceGo (act : Option Nat) : Array (Option Nat) → List Edge → LSt → Array (Option Nat) × LSt
  | map, [], st => (map, st)
  | map, ed :: es, st =>
    match ed.op, act, ed.srcs with
    | .lookup len off, some a, [s] =>
      let (eff, st1) := gateIndexW a (mget map s) st
      let r := edgeN (.lookup len off) ed.pl [eff] ed.tgts.length st1
      spliceGo act (setAll map ed.tgts r.1) es r.2
    | _, _, _ =>
      let r := edgeN ed.op ed.pl (ed.srcs.map (mget map)) ed.tgts.length st
      spliceGo act (setAll map ed.tgts r.1) es r.2

/-- Copy the ordered netlist `g` with its inputs identified with `ins`; the images of its
outputs (`splice` of the Rust weld, in list order). Inside a `Gamma` arm (`act = some a`),
every `Lookup` address is gated by `a` via `Op.gateIndex` (`eff = a * idx`), so an untaken arm
(`a = 0`) reads index `0` and never fails Shout even when `idx` is out of range. -/
def spliceW (g : Net) (ins : List Nat) (act : Option Nat) : LM (List Nat) := fun st =>
  if ins.length ≠ g.inputs.length then .error "box: argument count"
  else if g.ordered = false then .error "box: netlist not ordered"
  else if !(g.inputs.all (· < g.wires.length) && g.outputs.all (· < g.wires.length) &&
      g.edges.all fun ed => ed.tgts.all (· < g.wires.length)) then .error "box: wire out of range"
  else
    let r := spliceGo act (setAll (Array.replicate g.wires.length none) g.inputs ins) g.edges st
    .ok (g.outputs.map (mget r.1), r.2)

def getL (ins : List Lv) (vals : List (List Lv)) : Port → Except String Lv
  | .inp i => match ins[i]? with
    | some l => .ok l
    | none => .error "port: input out of range"
  | .out n k => match vals[n]? >>= (·[k]?) with
    | some l => .ok l
    | none => .error "port: node output out of range"

/-- The width of a merged `Gamma` output: the max over both arms. -/
def mergeBits : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

/-- The `Gamma` merge of the output pairs (`Lower::region`); the same wire passes through. -/
def mergeL (nz : Nat) : List Lv → List Lv → LSt → List Lv × LSt
  | t :: ts, e :: es, st =>
    if t.wire = e.wire then
      let r := mergeL nz ts es st
      (⟨t.wire, mergeBits t.bits e.bits⟩ :: r.1, r.2)
    else
      let m := muxW nz t.wire e.wire st
      let r := mergeL nz ts es m.2
      (⟨m.1, mergeBits t.bits e.bits⟩ :: r.1, r.2)
  | _, _, st => ([], st)

/-- `nz`: the predicate itself when it is one bit, else `1 - [p = 0]`. -/
def nonzeroL (p : Lv) (act : Option Nat) (st : LSt) : Nat × LSt :=
  if p.bits = some 1 then (p.wire, st)
  else
    let (z, st) := konstW Fp61.zero st
    let (e, st) := eqW p.wire z act st
    let (one, st) := oneW st
    subW one e st

/-- The activity wires of the two arms. -/
def armActs (nz : Nat) (act : Option Nat) (st : LSt) : (Nat × Nat) × LSt :=
  match act with
  | none =>
    let (one, st) := oneW st
    let (ae, st) := subW one nz st
    ((nz, ae), st)
  | some a =>
    let (an, st) := mulW a nz st
    let (ae, st) := subW a an st
    ((an, ae), st)

/-- The hints of `splitL x k` (none when `k` covers the width). -/
def splitHints (x : Lv) (k : Nat) : List Hint :=
  let bx := x.bits.getD 0
  if bx ≤ k then [] else
    rangeHints (.shr (.wire x.wire) k) (bx - k) ++ rangeHints (.band (.wire x.wire) (2 ^ k - 1)) k

/-- The hints of `divremL x d` on `st`: quotient, remainder, and the gap `d - 1 - r`. -/
def divHints (x d : Lv) (st : LSt) : List Hint :=
  let bx := x.bits.getD 0
  let bd := d.bits.getD 0
  let (bq, br) := match constOf st d.wire with
    | some c => if 0 < c.val then (bitlen ((2 ^ bx - 1) / c.val), bitlen (c.val - 1)) else (bx, bd)
    | none => (bx, bd)
  let xe := HExpr.wire x.wire
  let de := HExpr.wire d.wire
  rangeHints (.div xe de) bq ++ rangeHints (.mod xe de) br ++
    rangeHints (.satSub (.satSub de (.lit 1)) (.fit br (.mod xe de))) bd

/-- The hints of `wordOpL op x y` on `st`, case for case. -/
def wordHints (op : WOp) (x y : Lv) (st : LSt) : List Hint :=
  let bx := x.bits.getD 0
  let by_ := y.bits.getD 0
  let bits := bitsHints st x.wire bx ++ bitsHints st y.wire by_
  match op with
  | .bin .add | .bin .mul => []
  | .bin .sub => rangeHints (.satSub (.wire x.wire) (.wire y.wire)) bx
  | .bin .and =>
    match maskOf st y.wire with
    | some k => splitHints x k
    | none =>
      match maskOf st x.wire with
      | some k => splitHints y k
      | none => bits
  | .bin .or | .bin .xor => bits
  | .cmp .equal | .cmp .notEqual => eqHints x.wire y.wire
  | .cmp .less | .cmp .lower | .cmp .notLess | .cmp .notLower => ltuHints x.wire y.wire (max bx by_)
  | .div | .rem => divHints x y st

/-- `wordOpL` with the hints of its witnesses. -/
def wordOpH (op : WOp) (x y : Lv) (act : Option Nat) : LM Lv := fun st => do
  let (l, st1) ← wordOpL op x y act st
  pure (l, annot (wordHints op x y st) st st1)

/-- `splitL` with the hints of its witnesses. -/
def splitH (x : Lv) (k : Nat) (act : Option Nat) : LM (Lv × Lv) := fun st => do
  let (qr, st1) ← splitL x k act st
  pure (qr, annot (splitHints x k) st st1)

/-- `nonzeroL` with the hints of its witnesses (the zero constant it compares with is `st.nw`). -/
def nonzeroH (p : Lv) (act : Option Nat) (st : LSt) : Nat × LSt :=
  let r := nonzeroL p act st
  (r.1, annot (if p.bits = some 1 then [] else eqHints p.wire st.nw) st r.2)

def iterateL (f : List Lv → LM (List Lv)) : Nat → List Lv → LM (List Lv)
  | 0, c, st => .ok (c, st)
  | n + 1, c, st => do
    let (c, st) ← f c st
    iterateL f n c st

mutual
/-- `Lower::region`. -/
def lowerRegion : Region → List Lv → Option Nat → LM (List Lv)
  | .mk tys nodes outs, ins, act, st => do
    if ins.length ≠ tys.length then .error "region: argument count"
    let (vals, st) ← lowerNodes nodes ins act [] st
    let os ← outs.mapM (getL ins vals)
    pure (os, st)

def lowerNodes : List Node → List Lv → Option Nat → List (List Lv) → LM (List (List Lv))
  | [], _, _, vals, st => .ok (vals, st)
  | n :: ns, ins, act, vals, st => do
    let (o, st) ← lowerNode n ins act vals st
    lowerNodes ns ins act (vals ++ [o]) st

def lowerNode : Node → List Lv → Option Nat → List (List Lv) → LM (List Lv)
  | .const c, _, _, _, st =>
    if bitlen c > maxBits then .error "constant wider than 59 bits"
    else
      let (w, st) := konstW (Fp61.ofNat c) st
      pure ([⟨w, some (bitlen c)⟩], st)
  | .word op a b, ins, act, vals, st => do
    let x ← getL ins vals a
    let y ← getL ins vals b
    let (l, st) ← wordOpH op x y act st
    pure ([l], st)
  | .shift op a k, ins, act, vals, st => do
    let x ← getL ins vals a
    let bx ← widthOf x
    if 64 ≤ k then .error "shift by 64 or more"
    else match op with
      | .lsl =>
        if bx + k > maxBits then .error "shift too wide"
        else
          let (w, st) := scaleW (Fp61.ofNat (2 ^ k)) x.wire st
          pure ([⟨w, some (bx + k)⟩], st)
      | .lsr | .asr => do
        let ((q, _), st) ← splitH x k act st
        pure ([q], st)
  | .embed a, ins, _, vals, st => do
    let x ← getL ins vals a
    pure ([x], st)
  | .narrow bits a, ins, act, vals, st => do
    let x ← getL ins vals a
    if bits > maxBits then .error "narrow wider than 59 bits"
    else match x.bits with
      | some b =>
        if b ≤ bits then pure ([x], st)
        else pure ([⟨x.wire, some bits⟩], annot (rangeHints (.wire x.wire) bits) st (checkRange x.wire bits act st))
      | none => pure ([⟨x.wire, some bits⟩], annot (rangeHints (.wire x.wire) bits) st (checkRange x.wire bits act st))
  | .gamma pred args t e, ins, act, vals, st => do
    let p ← getL ins vals pred
    let (nz, st) := nonzeroH p act st
    let ((at_, ae), st) := armActs nz act st
    let argv ← args.mapM (getL ins vals)
    let (tv, st) ← lowerRegion t argv (some at_) st
    let (ev, st) ← lowerRegion e argv (some ae) st
    if tv.length ≠ ev.length then .error "gamma arms disagree on outputs"
    pure (mergeL nz tv ev st)
  | .theta trip args body, ins, act, vals, st => do
    let argv ← args.mapM (getL ins vals)
    iterateL (fun c => lowerRegion body c act) trip argv st
  | .box hg args, ins, act, vals, st => do
    let argv ← args.mapM (getL ins vals)
    let (os, st) ← spliceW hg (argv.map Lv.wire) act st
    pure (os.map fun w => ⟨w, none⟩, st)
end

/-! ## Port types and the top-level circuit -/

mutual
/-- The types of a region's outputs (`Region::output_tys`; a dangling port reads as `Word`). -/
def Region.outTys : Region → List Ty
  | .mk tys nodes outs =>
    let nt := nodeTys nodes
    outs.map fun p => (match p with
      | .inp i => tys[i]?
      | .out n k => nt[n]? >>= (·[k]?)).getD .word

def nodeTys : List Node → List (List Ty)
  | [] => []
  | n :: ns => nodeTy n :: nodeTys ns

/-- `Region::node_out_tys`. -/
def nodeTy : Node → List Ty
  | .const _ | .word .. | .shift .. | .narrow .. => [.word]
  | .embed _ => [.field]
  | .gamma _ _ t _ => t.outTys
  | .theta _ _ body => body.inputs
  | .box hg _ => hg.outputs.map fun _ => .field
end

/-- The circuit of a region (`RegionCircuit`): inputs `public ++ witness`, outputs
`region outputs ++ zero checks`. -/
structure RegionCircuit where
  net : Net
  nPublic : Nat
  nOutputs : Nat
  inputTys : List Ty
  inputBits : List Nat
  /-- The region's output types (`Region.outTys`): how a verifier reads each output value. -/
  outputTys : List Ty
  outputBits : List (Option Nat)
  rangeLookups : Nat
  /-- One hint per witness wire, in the order of the witness inputs (`hintsOk`). -/
  hints : List (Nat × Hint)
  deriving Repr

/-- The public input wires: one fresh wire per input, `Index`-sorted for `Index` inputs; word
inputs carry their declared width. -/
def inputLvs : List Ty → List Nat → LSt → Except String (List Lv × LSt)
  | [], _, st => .ok ([], st)
  | t :: ts, b :: bs, st => do
    let (w, st) := fresh (if t = .index then .index else .field) st
    let bits ← match t with
      | .word => if b > maxBits then Except.error "input wider than 59 bits" else .ok (some b)
      | _ => .ok none
    let (rest, st) ← inputLvs ts bs st
    pure (⟨w, bits⟩ :: rest, st)
  | _ :: _, [], _ => .error "proof spec has the wrong number of input widths"

/-- `lower_impl` without witness values: the verifier's circuit. -/
def lowerTop (r : Region) (inputBits : List Nat) : Except String RegionCircuit := do
  if inputBits.length ≠ r.inputs.length then .error "proof spec has the wrong number of input widths"
  let (ins, st) ← inputLvs r.inputs inputBits (emptySt 0)
  let (outs, st) ← lowerRegion r ins none st
  let tys := r.outTys
  let outputBits := (tys.zip outs).map fun (t, l) => if t = .word then l.bits else none
  if (tys.zip outputBits).any fun (t, b) => t = .word && b.isNone then
    .error "a word output has no static width"
  pure {
    net := { wires := st.sorts.reverse, edges := st.edges.reverse,
             inputs := ins.map Lv.wire ++ st.wit.reverse,
             outputs := outs.map Lv.wire ++ st.zeros.reverse }
    nPublic := r.inputs.length
    nOutputs := outs.length
    inputTys := r.inputs
    inputBits := inputBits
    outputTys := tys
    outputBits := outputBits
    rangeLookups := (st.wit.filter fun w => st.sorts.reverse[w]? = some .index).length
    hints := st.hints.reverse }

/-- Every witness input has exactly one hint, in input order. -/
def RegionCircuit.hintsOk (c : RegionCircuit) : Bool :=
  c.hints.map (·.1) == c.net.inputs.drop c.nPublic

/-- `dedup_lookup_params`: payloads laid out in edge order, one shared copy of every identical
`Lookup` table; edges without a payload keep their op. -/
def dedupGo : List Edge → List Fp61 → List (List Fp61 × Nat) → List Op → List Fp61 × List Op
  | [], params, _, ops => (params, ops.reverse)
  | ed :: es, params, seen, ops =>
    if ed.op.payloadLen = 0 then dedupGo es params seen (ed.op :: ops)
    else match ed.op with
      | .lookup .. =>
        match seen.find? (·.1 == ed.pl) with
        | some (_, at_) => dedupGo es params seen (ed.op.withAt at_ :: ops)
        | none => dedupGo es (params ++ ed.pl) ((ed.pl, params.length) :: seen) (ed.op.withAt params.length :: ops)
      | _ => dedupGo es (params ++ ed.pl) seen (ed.op.withAt params.length :: ops)

/-- The CSR form of the circuit with shared lookup tables, as the Rust weld writes it. -/
def RegionCircuit.hg (c : RegionCircuit) : Hg :=
  let g := c.net.toHg
  let (params, ops) := dedupGo c.net.edges [] [] []
  { g with ops := ops, params := params }

end Dsig.Hypergraph.Weld
