import PanZk.Zkvm.FpBank

/-! Common reverse sumcheck and hidden product arithmetic. -/
namespace PanZk.Zkvm.FpBank

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase
set_option autoImplicit false

/-- Return the weighted public residual followed by coefficient deltas for
A, B, product, α and cross. Neither the private masks nor their clear
factors are supplied. The caller must authenticate the send and draw views. -/
def productContribution (a b product cross opened e opensWeight tiesWeight : Nat) :
    SP (List Nat) := do
  let ca ← SP.extMul opensWeight e
  let cb ← SP.extMul tiesWeight opened
  let cp ← SP.extMul tiesWeight e
  let opens ← SP.extAdd (← SP.extMul e a) opened
  let ties ← SP.extAdd (← SP.extMul opened b) (← SP.extAdd (← SP.extMul e product) cross)
  let residual ← SP.extAdd (← SP.extMul opensWeight opens) (← SP.extMul tiesWeight ties)
  return [residual, ca, cb, cp, opensWeight, tiesWeight]

/-- Reverse one padded quadratic round. The λ-weighted scale at the
round output becomes the coefficient of m0. This works even at r=0,1. -/
def batchPadCoefficients (scale rho : Nat) : SP (Nat × Nat × Nat) := do
  let prev ← SP.extMul scale rho
  let c2 ← SP.extAdd prev (← SP.extMul prev rho)
  return (scale, c2, prev)

/-- The outer check interpolates at 0,1,2,3 in characteristic two.
All Lagrange denominators are 2·3. The message omits p(1), which is
claim + p(0). Thus the first weight is L₀+L₁ and carry uses L₁. -/
def cubicPadCoefficients (scale rho : Nat) : SP (List Nat × Nat) := do
  let shifted2 ← SP.extLin (Dsig.BinField.BinExt320.ofWords 2 0 0 0 0) [(rho, 0)]
  let shifted3 ← SP.extLin 1 [(shifted2, 0)]
  let x ← SP.extScale scK2 scale
  let c0 ← SP.extMul x (← SP.extMul shifted2 shifted3)
  let carry ← SP.extMul c0 rho
  let v ← SP.extMul x (← SP.extMul rho (← SP.extLin 1 [(rho, 0)]))
  let c2 ← SP.extMul v shifted3
  let c3 ← SP.extMul v shifted2
  return ([c0, c2, c3], carry)

/-- The final ClaimBatch check follows all earlier sparse zero checks.
Count is a fixture input, in [4,65536). -/
def batchPower (l count : Nat) : SP Nat := do
  let z ← SP.const 0#64
  let one ← SP.const 1#64
  SP.trapIf (← SP.or (← SP.ltu count (← SP.const 4#64)) (← SP.neZero (← SP.shr count 16)))
  let mut scale ← SP.extConst 1
  let mut power := l
  for i in List.range 16 do
    let bit ← SP.shr count i.toUInt8
    let limbs ← SP.extToWords power
    let factor ← (List.range 5).mapM fun j =>
      SP.mux bit (limbs.getD j z) (if j = 0 then one else z)
    scale ← SP.extMul scale (← SP.extFromWords factor)
    power ← SP.extMul power power
  return scale

def atExt (ptr : Nat) : SP Nat := do
  SP.extFromWords (← arenaWordsDyn (← SP.const 1#64) ptr 5)

def plus5 (base i : Nat) : SP Nat := do
  SP.add base (← SP.add i (← SP.shl i 2))

def plus15 (base i : Nat) : SP Nat := do
  SP.add base (← SP.sub (← SP.shl i 4) i)

/-- Reverse a sumcheck on three independent, contiguous transcript views.
Each step consumes exactly one draw and two or three messages and slot
coefficients. The result carries the input weight and public contribution. -/
def reverseRow (id : Nat) (cubic : Bool) : SemSrc :=
    SP.regionC id (if cubic then "bank_cubic" else "bank_quadratic") 1 12 do
  let one ← SP.const 1#64
  let draw ← SP.arg0
  let left ← SP.arg1
  let msg ← SP.carryIn 0
  let coeff ← SP.carryIn 1
  let scale ← SP.extFromWords (← (List.range 5).mapM fun i => SP.carryIn (2+i))
  let acc ← SP.extFromWords (← (List.range 5).mapM fun i => SP.carryIn (7+i))
  let degree := if cubic then 3 else 2
  let rho ← atExt draw
  let (cs, prev) ← if cubic then cubicPadCoefficients scale rho else do
    let (c0,c2,p) ← batchPadCoefficients scale rho
    pure ([c0,c2], p)
  let sends ← arenaWordsDyn one msg (5 * degree)
  let expected ← arenaWordsDyn one coeff (5 * degree)
  SP.trapIf (← neqWords (← cs.flatMapM SP.extToWords) expected)
  let mut sum := acc
  for (c,i) in cs.zipIdx do
    let value ← SP.extFromWords ((sends.drop (5*i)).take 5)
    sum ← SP.extAdd sum (← SP.extMul c value)
  let more ← SP.ltu one left
  let fin ← SP.isZero more
  let prevW ← SP.extToWords prev
  let sumW ← SP.extToWords sum
  let stride ← SP.const (BitVec.ofNat 64 (5 * degree))
  let next ← SP.callNext more (← SP.const (BitVec.ofNat 64 id))
    (← SP.subK draw 5#64) (← SP.sub left one)
    ([← SP.sub msg stride, ← SP.sub coeff stride] ++ prevW ++ sumW)
  let pair ← SP.consAlloc fin (← packExt5 fin prevW) (← packExt5 fin sumW)
  SP.mux more next pair

def reverseCheck (id : Nat) (cubic : Bool) (draw msg coeff n scale init : Nat) :
    SP (Nat × Nat) := do
  let one ← SP.const 1#64
  SP.trapIf (← SP.or (← SP.isZero n) (← SP.ltu (← SP.const 40#64) n))
  let last ← SP.sub n one
  let offset ← if cubic then plus15 (← SP.const 0#64) last else
    plus5 (← SP.const 0#64) (← SP.shl last 1)
  let ptr ← SP.callC one (← SP.const (BitVec.ofNat 64 id)) (← plus5 draw last) n
    ([← SP.add msg offset, ← SP.add coeff offset] ++ (← SP.extToWords scale) ++ (← SP.extToWords init))
  let (p,s) ← SP.consRead one ptr
  return (← SP.extFromWords (← unpackExt5 one p), ← SP.extFromWords (← unpackExt5 one s))

end PanZk.Zkvm.FpBank
