import Dsig.Verifier.IntMulCRecord
import Dsig.Sheetpan.TraceRows

/-! # The compiled multiplier receiver as rows of a cycle program

`receiveRows w inp maxT n0` is `Dsig.Sheetpan.TraceRows.rowsOf` of the program
`IntMulCRecord.recordReceive w` records, and `receiveChecks` its check rows: one row
`0 · 0 + f = 0` per asserted register. With the transcript values and the statement's constants in
the slots `inp` names:

* `receiveRows_ok`: on any table on which the rows and the check rows hold, the compiled
  `IntMulC.receive`, run at the model whose prover messages, challenges and constants are the
  slots' values, accepts (every `assertZero` holds). It composes `TraceRows.asserts_zero` with
  `IntMulCRecord.recordReceive_ok`.
* `receiveRows_out`: the output registers' forms are the model run's outputs (the segment's and
  the mask's values and points).

Which slots hold which transcript value, and how a challenge's slot is tied to the duplex over
the received slots, is the open layout decision (`lv-record`'s proposal); these theorems hold for
every layout, with `AtEnv` of the slots as the hypothesis the layout discharges.

Cost (`#guard` below) on a statement of one group of four listed rows, one 64 × 64 product and a
128-bit linear run (`n = 2`, `m = 4`): 68,510 steps (24,960 products, 22,552 sums and
differences, 64 Frobenius powers, which cost no row), 16 asserted registers and 27 outputs;
24,967 rows with forms of any length, 27,292 with at most 8 terms, plus 16 check rows.
-/

namespace Dsig.Verifier.IntMulCRows

open Dsig.Verifier.IntMulC Dsig.Verifier.IntMulCRecord
open Dsig.Verifier.IntMulCSound (Env)
open Dsig.Compiler.Trace
open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Lean.Grind

set_option autoImplicit false

/-- The rows of the receiver for the statement's words `w`. -/
def receiveRows (w : UInt64 → UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordReceive w).1

/-- The check rows of its asserted registers. -/
def receiveChecks (w : UInt64 → UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : Array TRow :=
  checkRows (receiveRows w inp maxT n0) ((recordReceive w).2.take (recordedRoots w).1.length)

section spec

variable {F : Type} [CommRing F] {d : Decode F} {seg : Seg} (ps : List Nat)

/-- The leaves read from their slots. -/
def slotInterp (inp : Leaf → Nat) : Interp F :=
  ⟨fun i => X d seg (inp (.coord i)), fun tag e i => X d seg (inp (.recv tag e i)),
    fun e => X d seg (inp (.draw e)), fun k a b => X d seg (inp (.cst k a b))⟩

theorem slotInterp_in (inp : Leaf → Nat) : ∀ l, isInput l = true →
    X d seg (inp l) = @Leaf.eval F (lawful F) (slotInterp (d := d) (seg := seg) inp) l := by
  intro l hl; cases l <;> first | rfl | cases hl

theorem take_regs (w : UInt64 → UInt64) (k : Nat) (hk : k < (recordedRoots w).1.length) :
    ((recordReceive w).2.take (recordedRoots w).1.length).getD k 0 = (recordReceive w).2.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true]

/-- **The rows make the compiled receiver accept.** On a table on which every row of
    `receiveRows w inp maxT n0` and every check row holds, the model run of `IntMulC.receive` at
    the environment `env` the slots hold accepts: every `assertZero` holds. Hypotheses:
    `Decode.Lawful` and `d.ext 1 0 0 0 0 = 1` (the `BinExt320` reading), `hI` (the slots hold
    `env`'s prover messages, challenges and constants: the layout's obligation), `w = env.w`. -/
theorem receiveRows_ok (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat)
    (env : @Env F) (hI : @AtEnv F (lawful F) (slotInterp (d := d) (seg := seg) inp) env)
    (h : AllHold (d := d) (w := seg) (ps := ps) (receiveRows env.w inp maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps) (receiveChecks env.w inp maxT n0).toList) :
    (@modelRun F (lawful F) env).ok = true := by
  have z := asserts_zero ps hd hone inp maxT _ (slotInterp_in inp) n0 (recordReceive env.w).1
    ((recordReceive env.w).2.take (recordedRoots env.w).1.length) h hc
  have hlen : (recordReceive env.w).2.length = ((recordedRoots env.w).1 ++ (recordedRoots env.w).2).length := by
    rw [recordReceive_def, linearizeAll_length]
  rw [List.length_append] at hlen
  refine (@recordReceive_ok F (lawful F) _ env hI).2 fun k hk => ?_
  have hmem : (recordReceive env.w).2.getD k 0 ∈ (recordReceive env.w).2.take (recordedRoots env.w).1.length := by
    rw [← take_regs _ k hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_take]; omega)]
    exact List.getElem_mem _
  exact z _ hmem

/-- **The rows compute the compiled receiver's outputs.** Under the hypotheses of
    `receiveRows_ok` without the check rows, output `k` of the recorded receiver (register
    `regs[asserts + k]`) has the form of the model run's output `k`. -/
theorem receiveRows_out (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat)
    (env : @Env F) (hI : @AtEnv F (lawful F) (slotInterp (d := d) (seg := seg) inp) env)
    (h : AllHold (d := d) (w := seg) (ps := ps) (receiveRows env.w inp maxT n0).rows.toList)
    (k : Nat) (hk : k < (recordedRoots env.w).2.length) :
    fval d seg ((receiveRows env.w inp maxT n0).forms.getD
        ((recordReceive env.w).2.getD ((recordedRoots env.w).1.length + k) 0) Form.zero) =
      ((@modelRun F (lawful F) env).s.drop ((@modelRun F (lawful F) env).s.length - outCount env.w)).getD k 0 := by
  rw [receiveRows, rows_spec ps hd hone inp maxT _ (slotInterp_in inp) n0 _ h]
  exact @recordReceive_out F (lawful F) _ env hI k hk

#assert_std_axioms receiveRows_ok receiveRows_out

end spec

/-! ## Cost on a small statement -/

/-- One group of four listed rows (`n = 2`, `m = 4`), one 64 × 64 product with weight `1` and a
    128-bit linear run with weight `1`; row `x` names words `4 x .. 4 x + 3`. -/
def exWords : List UInt64 :=
  [2, 4, 1, 4, 4, 1, 1, 0, 26, 0, 0, 0, 0, 1, 0, 0, 0, 0, 64, 64, 1, 0, 0, 0, 0, 128] ++
    (List.range 16).map UInt64.ofNat

def exW (i : UInt64) : UInt64 := exWords.getD i.toNat 0

/-- Steps, products, sums and differences, Frobenius powers. -/
def counts (p : Array Step) : Nat × Nat × Nat × Nat :=
  (p.size, (p.filter fun s => match s with | .op .mul .. => true | _ => false).size,
    (p.filter fun s => match s with | .op .add .. | .op .sub .. => true | _ => false).size,
    (p.filter fun s => match s with | .frob .. => true | _ => false).size)

/-- Transcript values and constants in distinct slots. -/
def exSlots : Leaf → Nat
  | .recv tag d i => 100000 + 1000 * tag + 10 * d + i
  | .draw d => 50000 + d
  | .cst k a b => 60000 + 100 * k.toNat + 10 * a.toNat + b.toNat
  | _ => 0

/-- The asserted and output trees, the program's counts, and the rows at forms of any length and
    of at most 8 terms with their check rows, from one recording. -/
def exCost : (Nat × Nat) × (Nat × Nat × Nat × Nat) × Nat × Nat × Nat :=
  let roots := recordedRoots exW
  let p := linearizeAll (roots.1 ++ roots.2)
  let st8 := rowsOf exSlots 8 200000 p.1
  ((roots.1.length, roots.2.length), counts p.1, (rowsOf exSlots 64 200000 p.1).rows.size, st8.rows.size,
    (checkRows st8 (p.2.take roots.1.length)).size)

#guard planOk (Dsig.Verifier.WiringCRecord.TreeOf exW)
#guard exCost == ((16, 27), (68510, 24960, 22552, 64), 24967, 27292, 16)

end Dsig.Verifier.IntMulCRows
