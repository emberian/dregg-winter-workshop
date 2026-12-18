import Dsig.Verifier.WordRowsCRecord
import Dsig.Sheetpan.TraceRows

/-! # The compiled word-row weights as rows of a cycle program

`weightRows`, `constRows`, `rowDotRows` are `Dsig.Sheetpan.TraceRows.rowsOf` of the programs
`WordRowsCRecord` records: `Gates` rows over the slots of `main`, coordinate `i` of the point in
slot `inp (.coord i)`, fresh slots from `n0`. `weightRows_spec` (and the two beside it): on any
table on which the rows hold and whose coordinate slots hold the point `x`, the result register's
form is the value the compiled `WordRowsC` definition pushes at the model instance at `x`
(`WordRowsCRecord.weightVal`, `constVal`, `rowDotVal`), so the word rows' own theorems about that
definition carry to the rows unchanged.

Cost (`#guard` below) on the word system of `WordRowsSpec`'s example `tiny` (a flat row and a
block of three instances of two template rows with an `.affine 4 2` and an `.index` code; 4 row
and 4 word variables), coordinate `i` in slot `i`:

| value | steps | products | sums | rows (forms of any length) | rows (at most 8 slots) | rows (at most 2) |
|---|---|---|---|---|---|---|
| step weight | 576 | 403 | 150 | 403 | 417 | 465 |
| constant offset | 65 | 33 | 19 | 33 | 33 | 34 |
| row weight | 39 | 18 | 12 | 18 | 18 | 18 |

The block's affine code's `strideSum` records as the wiring's carry automaton (`WiringC.strideSum`
at `WiringCRecord.instTree`).
-/

namespace Dsig.Verifier.WordRowsCRows

open Dsig.Verifier.WordRowsC
open Dsig.Verifier.WordRowsCRecord
open Dsig.Verifier.WiringCRecord (TreeOf AtPoint)
open Dsig.Compiler.Trace
open Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Lean.Grind

set_option autoImplicit false

/-- The rows of the step weight for the words `w` at `rv` row and `wv` word variables. -/
def weightRows (w : UInt64 → UInt64) (rv wv : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordWeight w rv wv).1

/-- The rows of the constant offset. -/
def constRows (w : UInt64 → UInt64) (rv : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordConst w rv).1

/-- The rows of the row weight. -/
def rowDotRows (w : UInt64 → UInt64) (rv : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordRowDot w rv).1

section spec

variable {F : Type} [CommRing F] {d : Decode F} {seg : Seg} (ps : List Nat)
  (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat) (x : List F)
  (hx : ∀ i : UInt64, X d seg (inp (.coord i)) = x.getD i.toNat 0)

include hx in
theorem slotInterp_at : @AtPoint F (lawful F) (slotInterp d seg inp) x := hx

include hd hone hx

/-- **The rows compute the step weight.** On a table on which every row of
    `weightRows w rv wv inp maxT n0` holds and slot `inp (.coord i)` holds coordinate `i` of `x`
    (zero past it), the result register's form is the step weight the compiled `WordRowsC.weightAt`
    pushes at the model instance at `x`. Hypotheses: `Decode.Lawful` and `d.ext 1 0 0 0 0 = 1` (the
    `BinExt320` reading), `hx` (the caller lays the point out as `WordRowsC`'s module doc says). -/
theorem weightRows_spec (w : UInt64 → UInt64) (rv wv : UInt64)
    (h : AllHold (d := d) (w := seg) (ps := ps) (weightRows w rv wv inp maxT n0).rows.toList) :
    fval d seg ((weightRows w rv wv inp maxT n0).forms.getD (recordWeight w rv wv).2 Form.zero) =
      @weightVal F (lawful F) x w rv wv := by
  rw [weightRows, rows_slots ps hd hone inp maxT n0 _ h]
  exact @recordWeight_eval F (lawful F) _ x (slotInterp_at inp x hx) w rv wv

/-- **The rows compute the constant offset.** As `weightRows_spec`. -/
theorem constRows_spec (w : UInt64 → UInt64) (rv : UInt64)
    (h : AllHold (d := d) (w := seg) (ps := ps) (constRows w rv inp maxT n0).rows.toList) :
    fval d seg ((constRows w rv inp maxT n0).forms.getD (recordConst w rv).2 Form.zero) =
      @constVal F (lawful F) x w rv := by
  rw [constRows, rows_slots ps hd hone inp maxT n0 _ h]
  exact @recordConst_eval F (lawful F) _ x (slotInterp_at inp x hx) w rv

/-- **The rows compute the row weight.** As `weightRows_spec`. -/
theorem rowDotRows_spec (w : UInt64 → UInt64) (rv : UInt64)
    (h : AllHold (d := d) (w := seg) (ps := ps) (rowDotRows w rv inp maxT n0).rows.toList) :
    fval d seg ((rowDotRows w rv inp maxT n0).forms.getD (recordRowDot w rv).2 Form.zero) =
      @rowDotVal F (lawful F) x w rv := by
  rw [rowDotRows, rows_slots ps hd hone inp maxT n0 _ h]
  exact @recordRowDot_eval F (lawful F) _ x (slotInterp_at inp x hx) w rv

/-- **The rows compute `WordSys.rowDot`.** On a table on which the rows of the row weight,
    recorded at the statement's own row variables, hold and the coordinate slots hold
    `τ_i ++ r_i`, the result register's form is `(decode w).rowDot τ_i r_i`. Hypotheses as
    `WordRowsCRecord.recordRowDot_spec`, with the `BinExt320` reading. -/
theorem rowDotRows_eq (w : UInt64 → UInt64) (hw : WordRowsCWords.WordsOk w)
    (hrv : (rowVarsOf (TreeOf w)).toNat < 64) (τI rI : List F)
    (hp : x = τI ++ rI ∧ τI.length = (WordRowsCWords.decode w).rowVars ∧
      rI.length = (WordRowsCWords.decode w).rowVars)
    (h : AllHold (d := d) (w := seg) (ps := ps) (rowDotRows w (rowVarsOf (TreeOf w)) inp maxT n0).rows.toList) :
    fval d seg ((rowDotRows w (rowVarsOf (TreeOf w)) inp maxT n0).forms.getD
        (recordRowDot w (rowVarsOf (TreeOf w))).2 Form.zero) =
      @WordRowsSpec.WordSys.rowDot F (lawful F) (WordRowsCWords.decode w) τI rI := by
  rw [rowDotRows, rows_slots ps hd hone inp maxT n0 _ h]
  exact @recordRowDot_spec F (lawful F) _ x (slotInterp_at inp x hx) w hw hrv τI rI hp

end spec

#assert_std_axioms weightRows_spec constRows_spec rowDotRows_spec rowDotRows_eq

/-! ## Cost on `WordRowsSpec`'s `tiny` -/

/-- `tiny`'s words in `WordRowsC`'s layout (as `dsig-slab`'s `word_rows_lean::words` writes them):
    header `[10, 4, 1, 1, 7, 11, 26]`, the shifts `0, 2, 5, 257`, the flat rows' table at 11, the
    block record at 26, its refs at 31 (`index`, then `affine 4 2`: `tiny`'s codes `1` and `0`,
    numbered `.index` first) and its template at 37 (code `0`'s one entry, then code `1`'s two). -/
def tinyWords : List UInt64 :=
  [10, 4, 1, 1, 7, 11, 26, 0, 2, 5, 257, 1, 15, 18, 22, 5, 0, 0, 0, 1, 1, 2, 1, 0, 2, 3,
    3, 7, 2, 31, 37, 1, 0, 0, 0, 4, 2, 2, 41, 47, 50, 0, 1, 0, 0, 0, 0, 0, 1, 3,
    0, 1, 2, 0, 0, 0, 1, 2, 1]

def tinyW (i : UInt64) : UInt64 := tinyWords.getD i.toNat 0

#guard rowVarsOf (TreeOf tinyW) == 4
#guard wordsOk (TreeOf tinyW)
#guard (WordRowsCWords.decode tinyW).rowVars == 4 && (WordRowsCWords.decode tinyW).wordVars == 4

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

#guard counts (recordWeight tinyW 4 4).1 == (576, 403, 150)
#guard counts (recordConst tinyW 4).1 == (65, 33, 19)
#guard counts (recordRowDot tinyW 4).1 == (39, 18, 12)
#guard [64, 8, 2].map (fun m => cost (weightRows tinyW 4 4 coordSlots m 64) 64) == [(403, 403), (417, 417), (465, 465)]
#guard [64, 8, 2].map (fun m => cost (constRows tinyW 4 coordSlots m 64) 64) == [(33, 33), (33, 33), (34, 34)]
#guard [64, 8, 2].map (fun m => cost (rowDotRows tinyW 4 coordSlots m 64) 64) == [(18, 18), (18, 18), (18, 18)]

/-! ## A block's affine reference sum: the automaton at every count

`blockRefs` takes a block's affine reference sum `Σ_{k < count} eq(z, k) · eq(w, base + k · stride)`
by the carry automaton (`Ops.strideSum`, recorded as `WiringC.strideSum`) at every count. The direct
sum `sumEq count zb K (k ↦ eq(w, base + k · stride))` would be cheaper in the native run (`2 count + 1`
arena operations against the automaton's 22 to 481 at 1 to 16 instances,
`word_rows_lean::tests::affine_ref_sum_operations`), but it never records fewer products: below, for
20 references at fixed random bases taken together (a linearized program shares equal subtrees, as
the step weight's does), at 12, 18 and 22 word variables, strides 1, 3, 6 and 64 and 1 to 16
instances, the automaton's products are at most the direct sum's, equal at one instance and an odd
stride. So no count is cheaper in both measures, and the step weight keeps one way. -/

/-- The words the two sums read: none. -/
def noWords : UInt64 → UInt64 := fun _ => 0

/-- The products of the programs of the affine sums of `refs` taken together (`z` the coordinates
from `0`, `w` the `wv` from `16`): by the automaton (`direct = false`) or term by term. -/
def affineProducts (direct : Bool) (wv count stride : UInt64) (bases : List UInt64) : Nat :=
  let K := clog count
  let tree (b : UInt64) : Tree :=
    if direct then sumEq (H := TreeOf noWords) count 0 K fun k => (Ops.eq 16 wv (b + k * stride) : TreeOf noWords)
    else top (H := TreeOf noWords) (Ops.strideSum (H := TreeOf noWords) (#[] : Array Tree) 0 K 16 wv b stride count)
  (counts (linearizeAll (bases.map tree)).1).2.1

/-- `n` bases below `2 ^ wv - (count - 1) stride` from a linear congruential sequence. -/
def someBases (wv count stride : UInt64) (n : Nat) : List UInt64 :=
  let room := (1 <<< wv) - (count - 1) * stride
  ((List.range n).foldl (fun (acc : List UInt64 × UInt64) _ =>
    let s := acc.2 * 6364136223846793005 + 1442695040888963407
    ((s >>> 20) % room :: acc.1, s)) ([], 7)).1

#guard [12, 18, 22].all fun wv => [1, 3, 6, 64].all fun stride => (List.range 16).all fun c =>
  let count := UInt64.ofNat (c + 1)
  let bs := someBases wv count stride 20
  affineProducts false wv count stride bs ≤ affineProducts true wv count stride bs
#guard [12, 18, 22].all fun wv => [1, 3].all fun stride =>
  affineProducts false wv 1 stride (someBases wv 1 stride 20) == affineProducts true wv 1 stride (someBases wv 1 stride 20)

end Dsig.Verifier.WordRowsCRows
