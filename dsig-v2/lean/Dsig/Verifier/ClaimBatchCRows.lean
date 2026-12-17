import Dsig.Verifier.ClaimBatchCRecord
import Dsig.Sheetpan.TraceRows

/-! # The compiled claim-batch weight as rows of a cycle program

`batchRows w K inp maxT n0` is `Dsig.Sheetpan.TraceRows.rowsOf` of the program
`ClaimBatchCRecord.recordBatch w K` records: `Gates` rows over the slots of `main`, coordinate `i`
of the point in slot `inp (.coord i)`, fresh slots from `n0`. `batchRows_spec`: on any table on
which those rows hold and whose coordinate slots hold the point `x`, the result register's form is
`ClaimBatch.weightAt γ` of the claims' linear claims on `decode w` at `ρ`. It composes the claim
batch's own theorem (`ClaimBatchCSound.batchWeight_eq_weightAt'`), `recordBatch_eval` and
`TraceRows.rows_spec`.

Cost (`#guard` below), on `ClaimBatchSpec.checkShape` (9 logical variables, 8 committed, one
segment of three pieces: two blocks and a copy), coordinate `i` in slot `i`:

| claims | steps | products | sums | rows (forms of any length) | rows (at most 8 slots) | rows (at most 2) |
|---|---|---|---|---|---|---|
| 1 | 53 | 14 | 21 | 14 | 14 | 15 |
| 2 | 96 | 27 | 41 | 27 | 27 | 29 |

Products by a structural one or zero fold at recording (`Trace.mkMul`), and every `eq` factor the
claims share with `ρ` is emitted once (`Trace.linearize`).
-/

namespace Dsig.Verifier.ClaimBatchCRows

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit
open Dsig.Verifier.ClaimBatchCSound hiding cx
open Dsig.Verifier.ClaimBatchCRecord
open Dsig.Verifier.WiringCRecord (TreeOf AtPoint envAt)
open Dsig.Compiler.Trace
open Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Lean.Grind

set_option autoImplicit false

/-- The rows of `Σ_{i < K} γ^i t_i` for the layout's words `w`. -/
def batchRows (w : UInt64 → UInt64) (K : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordBatch w K).1

/-- **The rows compute the claim batch's weight.** On a table on which every row of
    `batchRows w K inp maxT n0` holds and slot `inp (.coord i)` holds coordinate `i` of the point
    `x` (zero past it), the form of the result register is `ClaimBatch.weightAt γ` of the `K`
    claims' linear claims on `decode w` at `ρ`, in `F`'s operations (the claims' points from `0`,
    `γ` coordinate `K n`, `ρ` the `nc` coordinates from `K n + 1`; `vs` any claimed values, one per
    claim). Hypotheses: `Decode.Lawful` and `d.ext 1 0 0 0 0 = 1` (the `BinExt320` reading; the
    first also gives characteristic two), `hx` (the caller lays the point out), `hok` (the
    receiver's check on the words, `cb_words_ok`), `hK` (the receiver's `countOk`), `hvs`. -/
theorem batchRows_spec {F : Type} [CommRing F] {d : Decode F} {seg : Seg} (ps : List Nat)
    (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat) (x : List F)
    (hx : ∀ i : UInt64, X d seg (inp (.coord i)) = x.getD i.toNat 0)
    (w : UInt64 → UInt64) (hok : wordsOk (TreeOf w) = true) (K : UInt64) (hK : K.toNat < 2 ^ 24) (vs : List F)
    (hvs : vs.length = K.toNat)
    (h : AllHold (d := d) (w := seg) (ps := ps) (batchRows w K inp maxT n0).rows.toList) :
    fval d seg ((batchRows w K inp maxT n0).forms.getD (recordBatch w K).2 Form.zero) =
      @Dsig.Spine.ClaimBatch.weightAt F (lawful F).toCommRingOps (x.getD (K * w 1).toNat 0)
        (((@claimPoints F (lawful F) (@envAt F (lawful F) x w) K.toNat).zip vs).map
          (@ClaimBatchSpec.Shape.linClaim F (lawful F).toCommRingOps (decode w)))
        (@vecN F (lawful F) x (@rhoAt F (lawful F) (@envAt F (lawful F) x w) K) (w 2).toNat) := by
  let I : Interp F := ⟨fun i => X d seg (inp (.coord i)), fun tag e i => X d seg (inp (.recv tag e i)),
    fun e => X d seg (inp (.draw e)), fun k a b => X d seg (inp (.cst k a b))⟩
  have hI : @AtPoint F (lawful F) I x := hx
  have hin : ∀ l, isInput l = true → X d seg (inp l) = @Leaf.eval F (lawful F) I l := by
    intro l hl; cases l <;> first | rfl | cases hl
  have h2 : @Dsig.Piop.Twist.Char2 F (lawful F) := hd.char2 1
  rw [batchRows, rows_spec ps hd hone inp maxT I hin n0 _ h]
  exact @recordBatch_eval F (lawful F) h2 I x hI w hok K hK vs hvs

#assert_std_axioms batchRows_spec

/-! ## Cost on `ClaimBatchSpec.checkShape` -/

/-- `checkShape`'s words: tiled, `n = 9`, `nc = 8`, one segment (offset 256, 8 variables, pieces
    `0 .. 3`), three pieces (selectors `0, 2, 3`, one axis each), three axes (blocks `1, 0` and
    `0, 2`, a copy of 3 live lanes). -/
def checkWords : List UInt64 :=
  [1, 9, 8, 1, 3, 3, 256, 8, 0, 3, 0, 0, 1, 2, 1, 1, 3, 2, 1, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 3, 0]

def checkW (i : UInt64) : UInt64 := checkWords.getD i.toNat 0

#guard wordsOk (TreeOf checkW)

/-- The words decode to `checkShape`. -/
example : decode checkW = ClaimBatchSpec.checkShape := by rfl

/-- Steps, products and sums of a program. -/
def counts (p : Array Step) : Nat × Nat × Nat :=
  (p.size, (p.filter fun s => match s with | .op .mul .. => true | _ => false).size,
    (p.filter fun s => match s with | .op .add .. => true | _ => false).size)

/-- Rows and fresh slots. -/
def cost (st : RSt) (n0 : Nat) : Nat × Nat := (st.rows.size, st.next - n0)

/-- Coordinate `i` in slot `i`. -/
def coordSlots : Leaf → Nat
  | .coord i => i.toNat
  | _ => 0

#guard counts (recordBatch checkW 1).1 == (53, 14, 21)
#guard counts (recordBatch checkW 2).1 == (96, 27, 41)
#guard [64, 8, 2].map (fun m => cost (batchRows checkW 1 coordSlots m 64) 64) == [(14, 14), (14, 14), (15, 15)]
#guard [64, 8, 2].map (fun m => cost (batchRows checkW 2 coordSlots m 64) 64) == [(27, 27), (27, 27), (29, 29)]

end Dsig.Verifier.ClaimBatchCRows
