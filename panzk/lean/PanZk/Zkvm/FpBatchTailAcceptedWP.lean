import PanZk.Zkvm.FpBatchTailFieldWP
import Dsig.Tactics.StdAxioms

/-! A field-aware WP for the arithmetic, comparison trap, and recursive call
of one `fp_batch_tail` row. The word read and comparison preceding this slice
are represented by `actual`; its equality with the pinned heap value is the
heap boundary to discharge when connecting the complete emitted source. -/

namespace PanZk.Zkvm.FpBatchTailAcceptedWP

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.FpBatchTailFieldWP
open Dsig.BinField

set_option autoImplicit false

/-- Word and field operations at the end of a reverse ClaimBatch row. Indices
0–5 are the already computed mismatch, loop guard, region, next pointer,
remaining length, and previous rho-cell pointer. The three field values
emitted by `batchPadCoefficients` begin after scale and rho. -/
def rowOps : List SOp := quadraticOps ++
  [.extToWords 0, .extToWords 4, .trap 0, .extToWords 2,
   .call 1 2 3 4 [5, 16, 17, 18, 19, 20] true]

def expectedWords (scale rho : BinExt320) : List (BitVec 64) :=
  limbs scale ++ limbs (scale * rho + (scale * rho) * rho)

/-- Ten consecutive word-addressed heap words. This is the read layout of
`arenaWordsDyn one ptr 10`: cell address `ptr >> 1`, then choose the low or
high word according to the parity of the word offset. -/
def heapWords (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (ptr : BitVec 64) : List (BitVec 64) :=
  (List.range 10).map fun i =>
    let j := i + (if ptr.getLsbD 0 then 1 else 0)
    let cell := mem ((ptr >>> 1) + BitVec.ofNat 64 (j / 2))
    if j % 2 = 0 then cell.1 else cell.2

def rowStart (actual : List (BitVec 64)) (scale rho : BinExt320)
    (more : Bool) (rid ptr left rhoCellPrev fuel : BitVec 64)
    (reply : Reply) : ESt :=
  { vals := [if actual = expectedWords scale rho then 0#64 else 1#64,
      if more then 1#64 else 0#64, rid, ptr, left, rhoCellPrev],
    status := 0#64, fuel := fuel, rs := [reply], log := [] }

def rowResult (actual : List (BitVec 64)) (scale rho : BinExt320)
    (more : Bool) (rid ptr left rhoCellPrev fuel : BitVec 64)
    (reply : Reply) : ESt × List BinExt320 :=
  rowOps.foldl estepX (rowStart actual scale rho more rid ptr left rhoCellPrev fuel reply,
    [scale, rho])

/-- An accepted row certifies the two coefficients against the pinned read.
For a recursive row, the call consumes the previous weight as five canonical
limbs; the callee's status is included in acceptance. No child-validity
assertion is assumed here. -/
theorem accepted_row (actual : List (BitVec 64)) (scale rho : BinExt320)
    (more : Bool) (rid ptr left rhoCellPrev fuel : BitVec 64)
    (reply : Reply)
    (haccept : (rowResult actual scale rho more rid ptr left rhoCellPrev fuel reply).1.status = 0#64) :
    actual = expectedWords scale rho ∧
    (rowResult actual scale rho more rid ptr left rhoCellPrev fuel reply).2 =
      [scale, rho, scale * rho, (scale * rho) * rho,
        scale * rho + (scale * rho) * rho] ∧
    (more = true →
      (rowResult actual scale rho more rid ptr left rhoCellPrev fuel reply).1.log =
        [(.call rid ptr left fuel
          (rhoCellPrev :: limbs (scale * rho)), reply)]) := by
  have hq := quadraticOps_refines
    (rowStart actual scale rho more rid ptr left rhoCellPrev fuel reply) scale rho
  simp only at hq
  have hqeq : quadraticOps.foldl estepX
      (rowStart actual scale rho more rid ptr left rhoCellPrev fuel reply, [scale, rho]) =
      (rowStart actual scale rho more rid ptr left rhoCellPrev fuel reply,
        [scale, rho, scale * rho, (scale * rho) * rho,
          scale * rho + (scale * rho) * rho]) := by
    exact Prod.ext hq.1 hq.2
  simp only [rowResult, rowOps, List.foldl_append] at haccept ⊢
  rw [hqeq] at haccept ⊢
  by_cases heq : actual = expectedWords scale rho
  · refine ⟨heq, ?_, ?_⟩
    · simp [estepX]
    · intro hm
      subst hm
      simp [rowStart, heq, estepX, estep, trapOp, callOp, ESt.runs,
        ESt.v, ESt.push, ESt.pushAll, ESt.ask, ESt.reply, limbs, xv]
      rfl
  · exfalso
    simp [rowStart, heq, estepX, estep, trapOp, callOp, ESt.runs,
      ESt.v, ESt.push, ESt.pushAll] at haccept

#assert_std_axioms accepted_row

/-- The accepted read pins the actual arena words to c0 and c2, and an
enabled recursive call passes the previous weight. `hpin` is precisely the
read-log-to-heap obligation for the preceding `arenaWordsDyn`. -/
theorem accepted_row_heap
    (mem : BitVec 64 → BitVec 64 × BitVec 64)
    (actual : List (BitVec 64)) (scale rho : BinExt320)
    (more : Bool) (rid ptr left rhoCellPrev fuel : BitVec 64)
    (reply : Reply)
    (hpin : actual = heapWords mem ptr)
    (haccept : (rowResult actual scale rho more rid ptr left rhoCellPrev fuel reply).1.status = 0#64) :
    heapWords mem ptr = expectedWords scale rho ∧
    (more = true →
      (rowResult actual scale rho more rid ptr left rhoCellPrev fuel reply).1.log =
        [(.call rid ptr left fuel
          (rhoCellPrev :: limbs (scale * rho)), reply)]) := by
  obtain ⟨hwords, _, hcall⟩ := accepted_row actual scale rho more rid ptr left rhoCellPrev fuel reply haccept
  exact ⟨hpin ▸ hwords, hcall⟩

#assert_std_axioms accepted_row_heap

end PanZk.Zkvm.FpBatchTailAcceptedWP
