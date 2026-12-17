import Dsig.Verifier.WiringCRecord
import Dsig.Sheetpan.TraceRows

/-! # The compiled wiring weight as rows of a cycle program

`weightRows w n inp maxT n0` is `Dsig.Sheetpan.TraceRows.rowsOf` of the program
`WiringCRecord.recordWeight w n` records: `Gates` rows over the slots of `main`,
with coordinate `i` of the point in slot `inp (.coord i)` and fresh slots from
`n0`. `weightRows_spec`: on any table on which those rows hold and whose
coordinate slots hold the point `x`, the result register's form is
`(decode w).weightAt r ρ`, `r` and `ρ` read from `x` as `WiringCEval` reads
them. So "the cycle program computes `W~`" follows from the wiring module's own
theorem (`WiringCEval.evalAt_weight_eq`) through `record_eval` and
`TraceRows.rows_spec`.

Cost (`#guard` below), `WiringSpec.exampleKey` at its 12 table coordinates
(`μ = 9`, 21 coordinates): one row and one fresh slot per product, 387, plus
one per sum written out: 387 rows with forms of any length, 394 with forms of
at most 8 slots, 420 with at most 2.
-/

namespace Dsig.Verifier.WiringCRows

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringSpec Dsig.Verifier.WiringCWords
open Dsig.Verifier.WiringCRecord
open Dsig.Compiler.Trace
open Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Lean.Grind

set_option autoImplicit false

/-- The rows of `W~` for the words `w` at `n` table coordinates. -/
def weightRows (w : UInt64 → UInt64) (n : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordWeight w n).1

/-- **The rows compute `W~`.** On a table on which every row of `weightRows w n inp maxT n0`
    holds and slot `inp (.coord i)` holds coordinate `i` of the point `x` (zero past it), the form
    of the result register is `(decode w).weightAt r ρ` in `F`'s operations. Hypotheses:
    `Decode.Lawful` and `d.ext 1 0 0 0 0 = 1` (the `BinExt320` reading), `hx` (the caller lays the
    point out), `WordsOk w` and `(decode w).ok` (the receiver checks them on the words), and
    `6 ≤ n ≤ 64`. -/
theorem weightRows_spec {F : Type} [CommRing F] {d : Decode F} {seg : Seg} (ps : List Nat)
    (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat) (x : List F)
    (hx : ∀ i : UInt64, X d seg (inp (.coord i)) = x.getD i.toNat 0)
    (w : UInt64 → UInt64) (hw : WordsOk w) (hok : (decode w).ok) (n : UInt64) (hn6 : 6 ≤ n.toNat)
    (hn : n.toNat ≤ 64)
    (h : AllHold (d := d) (w := seg) (ps := ps) (weightRows w n inp maxT n0).rows.toList) :
    fval d seg ((weightRows w n inp maxT n0).forms.getD (recordWeight w n).2 Form.zero) =
      @Wiring.weightAt F (lawful F) (decode w) (@vec F (lawful F) x 0 (muOf (TreeOf w)))
        (@vec F (lawful F) x (muOf (TreeOf w)) n) := by
  let I : Interp F := ⟨fun i => X d seg (inp (.coord i)), fun tag e i => X d seg (inp (.recv tag e i)),
    fun e => X d seg (inp (.draw e)), fun k a b => X d seg (inp (.cst k a b))⟩
  have hI : @AtPoint F (lawful F) I x := hx
  have hin : ∀ l, isInput l = true → X d seg (inp l) = @Leaf.eval F (lawful F) I l := by
    intro l hl; cases l <;> first | rfl | cases hl
  rw [weightRows, rows_spec ps hd hone inp maxT I hin n0 _ h]
  exact @record_eval F (lawful F) I x hI w hw hok n hn6 hn

#assert_std_axioms weightRows_spec

/-! ## Cost of `WiringSpec.exampleKey` -/

/-- Coordinate `i` in slot `i`. -/
def coordSlots : Leaf → Nat
  | .coord i => i.toNat
  | _ => 0

/-- Rows and fresh slots. -/
def cost (st : RSt) (n0 : Nat) : Nat × Nat := (st.rows.size, st.next - n0)

#guard cost (weightRows exampleW 12 coordSlots 64 128) 128 == (387, 387)
#guard cost (weightRows exampleW 12 coordSlots 8 128) 128 == (394, 394)
#guard cost (weightRows exampleW 12 coordSlots 2 128) 128 == (420, 420)

end Dsig.Verifier.WiringCRows
