import Dsig.Verifier.ClaimBatchCRecv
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
  have hI : @AtPoint F (lawful F) (slotInterp d seg inp) x := hx
  have h2 : @Dsig.Piop.Twist.Char2 F (lawful F) := hd.char2 1
  rw [batchRows, rows_slots ps hd hone inp maxT n0 _ h]
  exact @recordBatch_eval F (lawful F) h2 _ x hI w hok K hK vs hvs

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

/-! ## The whole receiver

`receiveRows w K defer init inp maxT n0` are the rows of `ClaimBatchCRecv.recordReceive` (the
claim batch's whole verifier, `ClaimBatchC.receive`, from the scratch list `init`) and
`receiveChecks` its check rows. `receiveRows_ok`: on any table on which both hold, the model run
at the environment the slots hold accepts, so (`ClaimBatchCRun.receive_model`) the rounds end at
`e · weightAt γ claims ρ`.

Cost (`#guard` below) on `checkShape`, the claims' values as inputs: one claim, 121 steps (31
products, 46 sums), one asserted register and two outputs, 31 rows with forms of at most 8 terms
and one check row; two claims, 168 steps (45 products, 67 sums), 45 rows and one check row. -/

/-- The rows of the claim batch's receiver. -/
def receiveRows (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) (inp : Leaf → Nat)
    (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (ClaimBatchCRecv.recordReceive w K defer init).1

/-- Its check rows. -/
def receiveChecks (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) (inp : Leaf → Nat)
    (maxT n0 : Nat) : Array Dsig.Sheetpan.Gen.TRow :=
  checkRows (receiveRows w K defer init inp maxT n0)
    ((ClaimBatchCRecv.recordReceive w K defer init).2.take (ClaimBatchCRecv.recordedRoots w K defer init).1.length)

/-- **The rows make the claim batch's receiver accept.** On a table on which every row and check
    row of the recorded `ClaimBatchC.receive` holds, the model run from the starting values
    `init` reads accepts. Hypotheses: `Decode.Lawful`, `d.ext 1 0 0 0 0 = 1`, and `hI` (the slots
    hold `env`'s point, messages and challenges, and `env`'s zero test is `false`: the layout's
    obligation). -/
theorem receiveRows_ok {F : Type} [CommRing F] {d : Decode F} {seg : Seg} (ps : List Nat)
    (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat)
    (env : @ClaimBatchCDyn.Env F (lawful F)) (hI : @ClaimBatchCRecv.AtEnv F (lawful F) (slotInterp d seg inp) env)
    (K : UInt64) (defer : Bool) (init : Array Tree)
    (h : AllHold (d := d) (w := seg) (ps := ps) (receiveRows (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init inp maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps) (receiveChecks (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init inp maxT n0).toList) :
    (@ClaimBatchCRecv.modelRun F (lawful F) env K defer
      (init.toList.map (@Tree.eval F (lawful F) (slotInterp d seg inp)))).ok = true := by
  have z := asserts_slots ps hd hone inp maxT n0 (ClaimBatchCRecv.recordReceive (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init).1 _ h hc
  have hlen : (ClaimBatchCRecv.recordReceive (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init).2.length =
      ((ClaimBatchCRecv.recordedRoots (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init).1 ++
        (ClaimBatchCRecv.recordedRoots (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init).2).length := by
    rw [ClaimBatchCRecv.recordReceive_def, linearizeAll_length]
  rw [List.length_append] at hlen
  refine (@ClaimBatchCRecv.recordReceive_ok F (lawful F) _ env hI K defer init).2 fun k hk => ?_
  refine z _ ?_
  have ht : ((ClaimBatchCRecv.recordReceive (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init).2.take
      (ClaimBatchCRecv.recordedRoots (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init).1.length).getD k 0 =
        (ClaimBatchCRecv.recordReceive (@ClaimBatchCDyn.Env.w F (lawful F) env) K defer init).2.getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true]
  rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take]; omega)]
  exact List.getElem_mem _

#assert_std_axioms receiveRows_ok

/-- The claims' values as inputs: entry `i` of the starting list is the leaf `cst 2 i 0`. -/
def claimInit (K : Nat) : Array Tree := ((List.range K).map fun i => Tree.leaf (.cst 2 (UInt64.ofNat i) 0)).toArray

/-- Coordinates, received values, challenges and claim values in distinct slots. -/
def recvSlots : Leaf → Nat
  | .coord i => i.toNat
  | .recv tag d i => 10000 + 1000 * tag + 10 * d + i
  | .draw d => 5000 + d
  | .cst _ a _ => 6000 + a.toNat
  | _ => 0

/-- Asserted and output trees, program counts, rows at forms of at most 8 terms and check rows. -/
def recvCost (K : Nat) : (Nat × Nat) × (Nat × Nat × Nat) × Nat × Nat :=
  let roots := ClaimBatchCRecv.recordedRoots checkW (UInt64.ofNat K) false (claimInit K)
  let p := linearizeAll (roots.1 ++ roots.2)
  let st := rowsOf recvSlots 8 20000 p.1
  ((roots.1.length, roots.2.length), counts p.1, st.rows.size, (checkRows st (p.2.take roots.1.length)).size)

#guard recvCost 1 == ((1, 2), (121, 31, 46), 31, 1)
#guard recvCost 2 == ((1, 2), (168, 45, 67), 45, 1)

end Dsig.Verifier.ClaimBatchCRows
