import Dsig.Hypergraph.WeldCheck
import Dsig.Hypergraph.WeldRegions
import Dsig.Hypergraph.WeldHandRegions
import Dsig.Hypergraph.Fixtures

/-! # `Dsig.Hypergraph.WeldEmit`: the weld's circuits, emitted

The circuits of the weld's regions, as `lowerChecked` (`WeldCheck.lean`) lowers them, written as
the pinned bundle `crates/dsig-hypergraph/descriptors/weld_circuits.dsig.cbor`. Each entry is

  `[name, key, input_bits, hg, n_public, n_outputs, output_bits, input_tys, output_tys, range_lookups, hints]`

where `key` is `Region.term r`, the region rendered as the Lean term it was written as (the Rust
`region_lean_term` renders the same text from a Rust region, and looks the circuit up by it), `hg`
is `encodeHg c.hg`, an `output_bits` entry is `[]` for none and `[b]` for `some b`, and an input
or output type is `0` (word), `1` (field) or `2` (index); the output types are `Region.outTys r`
(`lowerChecked_outputTys`), how the verifier reads each claimed output. `hints` has one entry per witness input, in
input order: `[wire, hint]` with `hint` = `[0, expr]` (a value) or `[1, x, y]` (`(x - y)⁻¹`, `0` when
equal), `expr` = `[0, w]` wire, `[1, n]` literal, `[2, a, b]` saturating `a - b`, `[3, a, d]` `a / d`,
`[4, a, d]` `a % d` (both `0` when `d = 0`), `[5, a, k]` `a >> k`, `[6, a, m]` `a & m`, `[7, a, c]`
`a + c`, `[8, a, b]` `[a < b]`, `[9, a, b]` `[a = b]`, `[10, a, b]` the gap of `Lower::ltu`,
`[11, bits, a]` `a` or `0` when `a ≥ 2^bits` (`HExpr`). The hints only feed the honest prover: the
circuit's constraints decide what is accepted.

The regions are the Pancake-derived `weldPanRegions` (generated, `WeldRegions.lean`) and the
hand-written `weldHandRegions` (`WeldHandRegions.lean`). The emission refuses a
region `lowerChecked` refuses, so every emitted circuit is one `lowerChecked_sound` speaks about.
-/
namespace Dsig.Hypergraph.Weld

open Dsig.Piop
open Dsig.Hypergraph
open Dsig.Emit

set_option autoImplicit false

/-! ## Regions as Lean terms -/

def listTerm (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def natsTerm (xs : List Nat) : String := listTerm (xs.map toString)

def fpTerm (c : Fp61) : String := s!"(Fp61.ofNat {c.val})"

def tyTerm : Ty → String
  | .word => ".word"
  | .field => ".field"
  | .index => ".index"

def portTerm : Port → String
  | .inp i => s!"(.inp {i})"
  | .out n k => s!"(.out {n} {k})"

def opTerm : Op → String
  | .const c => s!"(.const {fpTerm c})"
  | .add => ".add"
  | .scale c => s!"(.scale {fpTerm c})"
  | .mul => ".mul"
  | .matVec r c a => s!"(.matVec {r} {c} {a})"
  | .varMatVec r c t => s!"(.varMatVec {r} {c} {t})"
  | .outer r c => s!"(.outer {r} {c})"
  | .rankOneUpdate d a => s!"(.rankOneUpdate {d} {fpTerm a})"
  | .lookup l a => s!"(.lookup {l} {a})"

def wopTerm : WOp → String
  | .bin b => "(.bin " ++ (match b with
      | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .and => ".and" | .or => ".or"
      | .xor => ".xor") ++ ")"
  | .cmp c => "(.cmp " ++ (match c with
      | .equal => ".equal" | .notEqual => ".notEqual" | .less => ".less" | .notLess => ".notLess"
      | .lower => ".lower" | .notLower => ".notLower") ++ ")"
  | .div => ".div"
  | .rem => ".rem"

def shiftTerm : PShift → String
  | .lsl => ".lsl"
  | .lsr => ".lsr"
  | .asr => ".asr"

def netTerm (g : Net) : String :=
  let sort : WSort → String := fun s => if s = .index then ".index" else ".field"
  let edge : Edge → String := fun ed =>
    s!"⟨{opTerm ed.op}, {listTerm (ed.pl.map fpTerm)}, {natsTerm ed.srcs}, {natsTerm ed.tgts}⟩"
  "({ wires := " ++ listTerm (g.wires.map sort) ++ ", edges := " ++ listTerm (g.edges.map edge) ++
    ", inputs := " ++ natsTerm g.inputs ++ ", outputs := " ++ natsTerm g.outputs ++ " } : Net)"

mutual
/-- The region as the Lean term it is written as (Rust `region_lean_term`). -/
def Region.term : Region → String
  | .mk tys nodes outs =>
    "(Region.mk " ++ listTerm (tys.map tyTerm) ++ " " ++ listTerm (nodesTerm nodes) ++ " " ++
      listTerm (outs.map portTerm) ++ ")"

def nodesTerm : List Node → List String
  | [] => []
  | n :: ns => nodeTerm n :: nodesTerm ns

def nodeTerm : Node → String
  | .const c => s!"(.const {c})"
  | .word o a b => s!"(.word {wopTerm o} {portTerm a} {portTerm b})"
  | .shift s a k => s!"(.shift {shiftTerm s} {portTerm a} {k})"
  | .gamma p args t e =>
    "(.gamma " ++ portTerm p ++ " " ++ listTerm (args.map portTerm) ++ " " ++ t.term ++ " " ++ e.term ++ ")"
  | .theta trip args body => s!"(.theta {trip} " ++ listTerm (args.map portTerm) ++ " " ++ body.term ++ ")"
  | .embed a => s!"(.embed {portTerm a})"
  | .narrow bits a => s!"(.narrow {bits} {portTerm a})"
  | .box hg args => "(.box " ++ netTerm hg ++ " " ++ listTerm (args.map portTerm) ++ ")"
end

/-! ## The bundle -/

def encodeHExpr : HExpr → Dcbor.Cbor
  | .wire w => .array [.uint 0, .uint w]
  | .lit n => .array [.uint 1, .uint n]
  | .satSub a b => .array [.uint 2, encodeHExpr a, encodeHExpr b]
  | .div a d => .array [.uint 3, encodeHExpr a, encodeHExpr d]
  | .mod a d => .array [.uint 4, encodeHExpr a, encodeHExpr d]
  | .shr a k => .array [.uint 5, encodeHExpr a, .uint k]
  | .band a m => .array [.uint 6, encodeHExpr a, .uint m]
  | .addc a c => .array [.uint 7, encodeHExpr a, .uint c]
  | .lt a b => .array [.uint 8, encodeHExpr a, encodeHExpr b]
  | .eq a b => .array [.uint 9, encodeHExpr a, encodeHExpr b]
  | .gap a b => .array [.uint 10, encodeHExpr a, encodeHExpr b]
  | .fit bits a => .array [.uint 11, .uint bits, encodeHExpr a]

def encodeHint : Nat × Hint → Dcbor.Cbor
  | (w, .val e) => .array [.uint w, .array [.uint 0, encodeHExpr e]]
  | (w, .invDiff x y) => .array [.uint w, .array [.uint 1, .uint x, .uint y]]

def tyCode : Ty → Nat
  | .word => 0
  | .field => 1
  | .index => 2

def text (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

def weldTestRegions (_u : Unit := ()) : List (String × Region × List Nat) :=
  weldPanRegions () ++ weldHandRegions ()

/-- The lowered circuits of the weld's regions, or the first region `lowerChecked` refuses. -/
def weldCircuits (_u : Unit := ()) : Except String (List (String × String × List Nat × RegionCircuit)) :=
  (weldTestRegions ()).mapM fun (n, r, bits) =>
    match lowerChecked r bits with
    | .ok c => .ok (n, r.term, bits, c)
    | .error e => .error s!"weld region {n}: {e}"

/-- What one entry decodes to. -/
abbrev WeldEntry := List UInt8 × List UInt8 × List Nat × Hg × Nat × Nat × List (Option Nat) × List Nat × List Nat ×
  Nat × List UInt8

def weldEntryOf (e : String × String × List Nat × RegionCircuit) : WeldEntry :=
  let (n, k, bits, c) := e
  (n.toByteArray.data.toList, k.toByteArray.data.toList, bits, c.hg, c.nPublic, c.nOutputs,
    c.outputBits, c.inputTys.map tyCode, c.outputTys.map tyCode, c.rangeLookups, Dcbor.enc (.array (c.hints.map encodeHint)))

def encodeWeldEntry (e : String × String × List Nat × RegionCircuit) : Dcbor.Cbor :=
  let (n, k, bits, c) := e
  .array [text n, text k, .array (bits.map .uint), encodeHg c.hg, .uint c.nPublic, .uint c.nOutputs,
    .array (c.outputBits.map fun b => .array (b.toList.map .uint)), .array (c.inputTys.map (.uint ∘ tyCode)),
    .array (c.outputTys.map (.uint ∘ tyCode)), .uint c.rangeLookups, .array (c.hints.map encodeHint)]

def decodeUints : List Dcbor.Cbor → Option (List Nat)
  | [] => some []
  | .uint n :: xs => (decodeUints xs).map (n :: ·)
  | _ => none

def decodeOptBits : List Dcbor.Cbor → Option (List (Option Nat))
  | [] => some []
  | .array [] :: xs => (decodeOptBits xs).map (none :: ·)
  | .array [.uint b] :: xs => (decodeOptBits xs).map (some b :: ·)
  | _ => none

def decodeWeldEntry : Dcbor.Cbor → Option WeldEntry
  | .array [.text n, .text k, .array bits, g, .uint nP, .uint nO, .array ob, .array tys, .array otys, .uint rl,
      .array hs] => do
    let bits ← decodeUints bits
    let g ← decodeHg g
    let ob ← decodeOptBits ob
    let tys ← decodeUints tys
    let otys ← decodeUints otys
    pure (n, k, bits, g, nP, nO, ob, tys, otys, rl, Dcbor.enc (.array hs))
  | _ => none

def decodeWeldBundle : Dcbor.Cbor → Option (List WeldEntry)
  | .array xs => Dsig.Ir.mapListOpt decodeWeldEntry xs
  | _ => none

def weldEntries (_u : Unit := ()) : List (String × String × List Nat × RegionCircuit) :=
  match weldCircuits () with
  | .ok es => es
  | .error _ => []

/-- Every region lowers (`lowerChecked`, so `Region.check`, payload lengths and `Hg.wf c.hg`
hold), its netlist is ordered, every witness has one hint, and the names are distinct. -/
def weldChecks (_u : Unit := ()) : List (String × Bool) :=
  match weldCircuits () with
  | .error e => [(e, false)]
  | .ok es =>
    ("weld region names distinct", decide (es.map (·.1)).Nodup) ::
    es.map fun (n, _, _, c) => (n, c.net.ordered && c.hg.wf && c.hintsOk)

def encodeWeldBundle (es : List (String × String × List Nat × RegionCircuit)) : Dcbor.Cbor :=
  .array (es.map encodeWeldEntry)

def weldRoundtrips (b : List UInt8) : Bool :=
  (Dcbor.decode b).bind decodeWeldBundle == some ((weldEntries ()).map weldEntryOf)

/-! ## Refusals the weld's tests rely on -/

/-- The pinned Pancake region named `n`. -/
def panRegion (n : String) : Option Region :=
  ((weldPanRegions ()).lookup n).map (·.1)

/-- 60-bit words are refused (at that width `x - y - d` can equal `-p`, so a forged `<` or an
underflowing subtraction would verify); the `<` and `-` regions pinned at 59 bits are refused at
60. A constant divisor whose quotient times divisor can pass `p` is refused: `a / 65535`, pinned
at 50 bits, is refused at 59. -/
#tooth tooth_weld_width_refusals :
    (panRegion "lt59").map (fun r => isOk (lowerChecked r [60, 60])) = some false ∧
    (panRegion "sub59").map (fun r => isOk (lowerChecked r [60, 60])) = some false ∧
    isOk (lowerChecked weldConstDiv [59]) = false := by
  decide +kernel

end Dsig.Hypergraph.Weld
