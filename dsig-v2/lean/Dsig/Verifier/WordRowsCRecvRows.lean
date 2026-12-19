import Dsig.Verifier.WordRowsCRecvRecord
import Dsig.Verifier.WordRowsCRows

/-! # The compiled word-row receiver as rows of a cycle program

`receiveRows w inp maxT n0` are the rows (`Dsig.Sheetpan.TraceRows.rowsOf`) of
`WordRowsCRecvRecord.recordReceive`, the word coprocessors' whole verifier `WordRowsC.receive`
recorded, and `receiveChecks` its check rows. `receiveRows_ok`: on any table on which both hold,
the model run at the environment the slots hold accepts, so (`WordRowsCRun`) the outer rounds end
at `(A B + C) · eq(τ, r)` and the inner rounds at the step weights' claim. The model is over a field: `F` a
`Lean.Grind.Field`, read as `lawfulField F` (whose ring is `TraceRows.lawful F`, the rows' own).

Cost (`#guard` below) on `WordRowsSpec`'s `tiny` (4 row variables, 4 word variables), its words
with the lane variables in word 7 (`tinyLanes`), rows with forms of at most 8 terms:

| lanes | steps | products | sums | asserted | rows | check rows | events (recv / draw) |
|---|---|---|---|---|---|---|---|
| `0` | 970 | 577 | 284 | 2 | 591 | 2 | 54 / 31 |
| `1` | 998 | 590 | 293 | 2 | 604 | 2 | 57 / 33 |

`tiny` has no linear rows, so these are the product rows' step weight (403 products) and constant
offset (33; `WordRowsCRows`), the rounds and the two checks.
-/

namespace Dsig.Verifier.WordRowsCRecvRows

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit
open Dsig.Verifier.WiringCRecord (TreeOf)
open Dsig.Verifier.WordRowsCRows (counts)
open Dsig.Verifier.WordRowsCRecvRecord
open Dsig.Compiler.Trace
open Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Lean.Grind

set_option autoImplicit false

/-- A field's operations as the `LawfulField` the word-row model runs in; its ring is
    `TraceRows.lawful F`, the one the rows are replayed in. -/
@[reducible] def lawfulField (F : Type) [Field F] : Dsig.Piop.LawfulField F where
  toLawfulCommRing := lawful F
  zero_ne_one := Field.zero_ne_one
  mul_eq_zero a b h := by
    change a * b = 0 at h
    by_cases ha : a = 0
    · exact .inl ha
    · refine .inr ?_
      have e : a⁻¹ * (a * b) = b := by rw [← Semiring.mul_assoc, Field.inv_mul_cancel ha, Semiring.one_mul]
      rw [← e, h, Semiring.mul_zero]
      rfl
  inv a := a⁻¹
  inv_zero := Field.inv_zero
  mul_inv_cancel _ h := Field.mul_inv_cancel h

/-- The rows of the word-row receiver. -/
def receiveRows (w : UInt64 → UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordReceive w).1

/-- Its check rows: one per asserted register. -/
def receiveChecks (w : UInt64 → UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : Array Dsig.Sheetpan.Gen.TRow :=
  checkRows (receiveRows w inp maxT n0) ((recordReceive w).2.take (recordedRoots w).1.length)

/-- **The rows make the word-row receiver accept.** On a table on which every row and check row
    of the recorded `WordRowsC.receive` holds, the model run at `env` accepts. Hypotheses:
    `Decode.Lawful`, `d.ext 1 0 0 0 0 = 1` (the `BinExt320` reading), and `hI` (the slots hold
    `env`'s challenges, messages and two constants, and `env`'s zero test is `false`: the layout's
    obligation, discharged by `LeafSound` for the layout of the recording's own events). -/
theorem receiveRows_ok {F : Type} [Field F] {d : Decode F} {seg : Seg} (ps : List Nat)
    (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat)
    (env : @WordRowsCDyn.Env F (lawfulField F))
    (hI : @AtEnv F (lawfulField F) (slotInterp d seg inp) env)
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (receiveRows (@WordRowsCDyn.Env.w F (lawfulField F) env) inp maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (receiveChecks (@WordRowsCDyn.Env.w F (lawfulField F) env) inp maxT n0).toList) :
    (@modelRun F (lawfulField F) env).ok = true := by
  have z := asserts_slots ps hd hone inp maxT n0 (recordReceive (@WordRowsCDyn.Env.w F (lawfulField F) env)).1 _ h hc
  have hlen : (recordReceive (@WordRowsCDyn.Env.w F (lawfulField F) env)).2.length =
      ((recordedRoots (@WordRowsCDyn.Env.w F (lawfulField F) env)).1 ++
        (recordedRoots (@WordRowsCDyn.Env.w F (lawfulField F) env)).2).length := by
    rw [recordReceive_def, linearizeAll_length]
  rw [List.length_append] at hlen
  refine (@recordReceive_ok F (lawfulField F) _ env hI).2 fun k hk => ?_
  refine z _ ?_
  have ht : ((recordReceive (@WordRowsCDyn.Env.w F (lawfulField F) env)).2.take
      (recordedRoots (@WordRowsCDyn.Env.w F (lawfulField F) env)).1.length).getD k 0 =
        (recordReceive (@WordRowsCDyn.Env.w F (lawfulField F) env)).2.getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true]
  rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take]; omega)]
  exact List.getElem_mem _

#assert_std_axioms receiveRows_ok

/-! ## Cost on `tiny` -/

/-- `tiny`'s words (`WordRowsCRows.tinyWords`) with the lane variables `L` in word 7 and no linear
    rows (word 8 is `0`), every offset after them moved by two. -/
def tinyLanes (L : UInt64) : List UInt64 :=
  [10, 4, 1, 1, 9, 13, 28, L, 0, 0, 2, 5, 257, 1, 17, 20, 24, 5, 0, 0, 0, 1, 1, 2, 1, 0, 2, 3,
    3, 7, 2, 33, 39, 1, 0, 0, 0, 4, 2, 2, 43, 49, 52, 0, 1, 0, 0, 0, 0, 0, 1, 3,
    0, 1, 2, 0, 0, 0, 1, 2, 1]

def tinyLW (L : UInt64) (i : UInt64) : UInt64 := (tinyLanes L).getD i.toNat 0

#guard wordsOk (TreeOf (tinyLW 0)) && wordsOk (TreeOf (tinyLW 1))
#guard rowVarsOf (TreeOf (tinyLW 1)) == 4 && wordVarsOf (TreeOf (tinyLW 1)) == 4 && lanesOf (TreeOf (tinyLW 1)) == 1
#guard recvOk (TreeOf (tinyLW 0)) && recvOk (TreeOf (tinyLW 1)) && linOf (TreeOf (tinyLW 1)) == 0
/- The relocated words carry the same system: the step weight records as `tiny`'s. -/
#guard counts (WordRowsCRecord.recordWeight (tinyLW 1) 4 4).1 == (576, 403, 150)

/-- Coordinates, received values, challenges and constants in distinct slots. -/
def recvSlots : Leaf → Nat
  | .coord i => i.toNat
  | .recv tag d i => 10000 + 1000 * tag + 10 * d + i
  | .draw d => 5000 + d
  | .cst k a _ => 6000 + 100 * k.toNat + a.toNat
  | _ => 0

/-- Asserted and output trees, program counts, rows at forms of at most 8 terms, check rows, and
    the receive and draw events. -/
def recvCost (L : UInt64) : (Nat × Nat) × (Nat × Nat × Nat) × Nat × Nat × (Nat × Nat) :=
  let w := tinyLW L
  let roots := recordedRoots w
  let p := linearizeAll (roots.1 ++ roots.2)
  let st := rowsOf recvSlots 8 20000 p.1
  let ev := recordedEvents w
  ((roots.1.length, roots.2.length), counts p.1, st.rows.size, (checkRows st (p.2.take roots.1.length)).size,
    (ev.countP fun e => match e with | .recv .. => true | _ => false,
     ev.countP fun e => match e with | .draw _ => true | _ => false))

#guard recvCost 0 == ((2, 1), (970, 577, 284), 591, 2, (54, 31))
#guard recvCost 1 == ((2, 1), (998, 590, 293), 604, 2, (57, 33))

end Dsig.Verifier.WordRowsCRecvRows
