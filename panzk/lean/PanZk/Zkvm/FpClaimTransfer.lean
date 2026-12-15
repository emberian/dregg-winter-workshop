import PanZk.Zkvm.SemVmQueryPhase

/-!
Compile registered segment placements to SemVM field operations.
The producer supplies field references for the segment coordinates and
public part of the hidden value. The registered piece list is independent
of the proof, even at Boolean coordinates and zero cancellations.
-/
namespace PanZk.Zkvm.FpClaimTransfer

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase
open Dsig.BinField
set_option autoImplicit false

structure Axis where
  width : Nat
  free : Option Nat
  offset : Nat

structure Piece where
  offset : Nat
  axes : List Axis

structure Plan where
  segment : Nat
  vars : Nat
  committed : Nat
  pieces : List Piece

private def parseAxes : List Nat → Option (List Axis)
  | [] => some []
  | width :: tag :: off :: rest => do
    guard (0 < width && width ≤ 34 && off < 2^width && tag ≤ width + 1)
    if tag > 0 then guard (off % 2^(tag - 1) == 0)
    return ⟨width, if tag == 0 then none else some (tag-1), off⟩ :: (← parseAxes rest)
  | _ => none

/-- Registration input from Rust ReservedLayout.segment_transfer.
These checks catch malformed encodings. Placement and completeness are
determined by the registered layout, never by proof advice. -/
def parse : List (List Nat) → Option Plan
  | [seg,n,m] :: rows => do
    guard (6 ≤ n && n ≤ 40 && 7 ≤ m && m ≤ 40 && !rows.isEmpty)
    let pieces ← rows.mapM fun row => do
      let off :: encoded := row | none
      let axes ← parseAxes encoded
      let used := 6 + (axes.map fun a => a.free.getD 0).sum
      guard (6 + (axes.map Axis.width).sum == n && used ≤ m &&
        off % 2^used == 0 && off < 2^m)
      return Piece.mk off axes
    return ⟨seg,n,m,pieces⟩
  | _ => none

/-- Indices in the emitted field environment, not arena offsets. -/
structure Claim where
  segment : Nat
  point : List Nat
  value : Nat

/-- The segment high bits in Layout.lift_sub are little endian.
The registered producer chooses the subcube, independently of its value. -/
def liftSub (plan : Plan) (point : List Nat) (sub value : Nat) : SP Claim := do
  let extra := plan.vars - point.length
  if point.length > plan.vars || sub ≥ 2^extra then
    SP.trapIf (← SP.const 1#64)
  let tail ← (List.range extra).mapM fun i =>
    SP.extConst (if sub.testBit i then 1 else 0)
  return ⟨plan.segment,point ++ tail,value⟩

private def atBit (x offset k : Nat) : SP Nat :=
  if offset.testBit k then pure x else SP.extLin 1 [(x,0)]

/-- 1 + prefix_weight(z, live). Traverse high to low. Whenever live
has a set bit, include the lower branch at the current equal prefix. -/
private def suffix (z : List Nat) (live : Nat) : SP Nat := do
  let mut eq ← SP.extConst 1
  let mut out := eq
  for (x,k) in z.zipIdx.reverse do
    if live.testBit k then
      let next ← SP.extMul eq x
      out ← SP.extLin 0 [(out,0),(eq,0),(next,0)]
      eq := next
    else
      eq ← SP.extMul eq (← atBit x 0 0)
  return out

/-- A piece contributes a product of equality factors and repeat
selectors. Free coordinates consume consecutive committed variables.
Offset bits above the last consumed variable fix the physical piece. -/
private def pieceWeight (piece : Piece) (z rho : List Nat) : SP Nat := do
  let mut term ← SP.extConst 1
  let mut i := 6
  let mut j := 6
  for axis in piece.axes do
    let xs := (z.drop i).take axis.width
    match axis.free with
    | none => term ← SP.extMul term (← suffix xs axis.offset)
    | some free =>
      for (x,k) in xs.zipIdx do
        if k < free then
          term ← SP.extMul term (← SP.extLin 1 [(x,0),(rho.getD j 0,0)])
          j := j + 1
        else
          term ← SP.extMul term (← atBit x axis.offset k)
    i := i + axis.width
  for (r,k) in rho.zipIdx.drop j do
    term ← SP.extMul term (← atBit r piece.offset k)
  return term

/-- Compute K_segment at the batch sumcheck point in logical order.
The six lane factors are identical in every piece. -/
def weight (plan : Plan) (c : Claim) (rho : List Nat) : SP Nat := do
  if c.segment != plan.segment || c.point.length != plan.vars || rho.length != plan.committed then
    SP.trapIf (← SP.const 1#64)
    return ← SP.extConst 0
  let mut sum ← SP.extConst 0
  for p in plan.pieces do
    sum ← SP.extAdd sum (← pieceWeight p c.point rho)
  for (x,r) in (c.point.zip rho).take 6 do
    sum ← SP.extMul sum (← SP.extLin 1 [(x,0),(r,0)])
  return sum

structure Batch where
  initial : Nat
  terminal : Nat
  power : Nat

def beginBatch : SP Batch := do
  let z ← SP.extConst 0
  return ⟨z,z,← SP.extConst 1⟩

/-- Consume exactly one producer, checking the reabsorbed value. The
same γ power multiplies its value and every physical placement term.
The hidden part of the value still belongs to the mask-bank check. -/
def push (plan : Plan) (c : Claim) (rho : List Nat) (gamma valuePtr : Nat)
    (b : Batch) : SP Batch := do
  let absorbed ← arenaWordsDyn (← SP.const 1#64) valuePtr 5
  SP.trapIf (← neqWords absorbed (← SP.extToWords c.value))
  return ⟨← SP.extAdd b.initial (← SP.extMul b.power c.value),
    ← SP.extAdd b.terminal (← SP.extMul b.power (← weight plan c rho)),
    ← SP.extMul b.power gamma⟩

/-- Whole-batch interface for a fixed registration. Producers run in
coprocessor order. The enclosing verifier supplies the word address of
the absorbed count and authenticates the γ and ρ records and their
locators as in fpChildPlanRowWith. No point or weight tape is read. -/
def derive (producers : List (Plan × Claim)) (countPtr gammaPtr bitVars : Nat) :
    SP Batch := do
  let one ← SP.const 1#64
  let (first,_) :: _ := producers | do
    SP.trapIf one
    beginBatch
  let n ← SP.const (BitVec.ofNat 64 producers.length)
  let m ← SP.const (BitVec.ofNat 64 first.committed)
  SP.trapIf (← neqWords ((← arenaWordsDyn one countPtr 1) ++ [bitVars]) [n,m])
  let gamma ← SP.extFromWords (← arenaWordsDyn one gammaPtr 5)
  let rho ← (List.range first.committed).mapM fun i => do
    let ptr ← SP.addK gammaPtr (BitVec.ofNat 64 (6*(i+1)))
    SP.extFromWords (← arenaWordsDyn one ptr 5)
  let mut b ← beginBatch
  for ((plan,c),i) in producers.zipIdx do
    b ← push plan c rho gamma (← SP.addK countPtr (BitVec.ofNat 64 (1 + 5*i))) b
  return b

/-- Plain SemVM entry WordAndCo. The enclosing verifier binds run,
segment number, shape and sealIdx and authenticates six-word squeeze
records. The challenge preceding the 11 inner rounds closes the three
final sends. Each inner draw follows 10 more absorbed words and the
seal follows the segment value, product and cross. -/
def entryClaim (en runPtr pSqueezed sealIdx childDraws : Nat) : SP Claim := do
  let z ← SP.const 0#64
  let twelve ← SP.const 12#64
  SP.trapIf (← SP.and en (← SP.or (← SP.ltu sealIdx twelve)
    (← SP.isZero (← SP.ltu sealIdx childDraws))))
  let base ← idx3 pSqueezed (← SP.sub sealIdx twelve)
  let mut last := z
  let mut point := []
  for i in List.range 13 do
    let row ← readCells en (← SP.addK base (BitVec.ofNat 64 (3*i))) 3
    let loc := row.getD 5 z
    let call ← SP.shr loc 32
    let endPtr ← SP.addK runPtr (BitVec.ofNat 64 (if i == 12 then 292 else 167 + 10*i))
    let bad ← neqWords [← SP.and loc (← SP.const 0xffffffff#64)] [endPtr]
    let gap ← if i == 0 then pure z else neqWords [call] [← SP.addK last 1#64]
    SP.trapIf (← SP.and en (← orAll [bad,gap,← SP.neZero (← SP.shr call 31)]))
    last := call
    if 0 < i && i < 12 then point := point ++ [← SP.extFromWords (row.take 5)]
  let value ← SP.extFromWords (← arenaWordsDyn en (← SP.addK runPtr 277#64) 5)
  return ⟨0,point,value⟩

end PanZk.Zkvm.FpClaimTransfer
