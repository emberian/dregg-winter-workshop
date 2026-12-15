import PanZk.Zkvm.SemVmQueryPhase

/-!
A child ClaimBatch terminal weight from a reserved-layout expansion.

The logical points and placement that determine the expansion must be
authenticated by the enclosing verifier. This component checks its arithmetic
independently of the claimed value, including when the opened value is zero.
The standalone entry is a differential harness for the native interpreter.
-/
namespace PanZk.Zkvm.FpWeight

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmQueryPhase
open Dsig.BinField

set_option autoImplicit false

/-- Six-bit codes 0 and 1 project Boolean coordinates. Other codes select
a coordinate of the logical claim. Four words, each with ten codes, cover
the forty-variable limit. Shift the codes as a single 240-bit queue. -/
def coordRow (region : Nat) : SemSrc :=
    SP.regionC region "fp_weight_coord" 1 12 do
  let z ← SP.const 0#64; let one ← SP.const 1#64; let two ← SP.const 2#64
  let j ← SP.arg0; let n ← SP.arg1
  let prod ← SP.extFromWords (← (List.range 5).mapM SP.carryIn)
  let logical ← SP.carryIn 5; let logicalVars ← SP.carryIn 6; let rhoPtr ← SP.carryIn 7
  let codes ← (List.range 4).mapM fun i => SP.carryIn (8 + i)
  let mask ← SP.const 63#64
  let code ← SP.and (codes.getD 0 z) mask
  SP.trapIf (← SP.isZero (← SP.ltu code (← SP.add logicalVars two)))
  let boolean ← SP.ltu code two
  let index ← SP.sub code two
  let view ← arenaWordsDyn (← SP.isZero boolean) (← SP.add logical (← mul5SP index)) 5
  let coord ← SP.extFromWords (← (List.range 5).mapM fun i =>
    SP.mux boolean (if i == 0 then code else z) (view.getD i z))
  let rho ← SP.extFromWords (← arenaWordsDyn one rhoPtr 5)
  let eq1 ← SP.extLin 1 [(coord, 0), (rho, 0)]
  let next ← SP.extToWords (← SP.extMul prod eq1)
  let shifted ← (List.range 4).mapM fun i => do
    let high ← SP.and (codes.getD (i + 1) z) mask
    SP.or (← SP.shr (codes.getD i z) 6) (← SP.shl high 54)
  let j1 ← SP.addK j 1#64
  let more ← SP.ltu j1 n; let fin ← SP.isZero more
  SP.trapIf (← SP.and fin (← SP.neZero (← orAll shifted)))
  let r ← SP.callNext more (← SP.const (BitVec.ofNat 64 region)) j1 n
    (next ++ [logical, logicalVars, ← SP.addK rhoPtr 6#64] ++ shifted)
  SP.mux more r (← packExt5 fin next)

/-- Terms are grouped by claim in descending claim order. The first term of
each claim multiplies the running sum by γ. Additional terms in the same
claim add directly. An empty expansion has a single zero-coefficient term.
The equality region starts with the term coefficient. -/
def weightRow (region eqRegion : Nat) : SemSrc :=
    SP.regionC region "fp_weight" 1 12 do
  let z ← SP.const 0#64; let one ← SP.const 1#64
  let i ← SP.arg0; let n ← SP.arg1
  let sum ← SP.extFromWords (← (List.range 5).mapM SP.carryIn)
  let ptr ← SP.carryIn 5; let left ← SP.carryIn 6
  let vars ← SP.carryIn 7; let gammaPtr ← SP.carryIn 8; let rhoPtr ← SP.carryIn 9
  let logicalVars ← SP.carryIn 10; let previous ← SP.carryIn 11
  let hdr ← arenaWordsDyn one ptr 10
  let first := hdr.getD 0 z
  let rest ← SP.sub left first
  let dataPtr ← SP.addK ptr 10#64
  let logical ← SP.mux first dataPtr previous
  let codes := hdr.drop 6
  let badCodes ← orAll (← codes.mapM fun c => SP.shr c 60)
  SP.trapIf (← orAll [
    ← SP.neZero badCodes, ← SP.isZero (← SP.ltu first (← SP.const 2#64)),
    ← SP.and (← SP.isZero i) (← SP.isZero first), ← SP.ltu left first])
  let termPtr ← SP.callC one (← SP.const (BitVec.ofNat 64 eqRegion)) z vars
    (((hdr.drop 1).take 5) ++ [logical, logicalVars, rhoPtr] ++ codes)
  let term ← SP.extFromWords (← unpackExt5 one termPtr)
  let gamma ← arenaWordsDyn one gammaPtr 5
  let factor ← SP.extFromWords (← (List.range 5).mapM fun j =>
    SP.mux first (gamma.getD j z) (if j == 0 then one else z))
  let next ← SP.extToWords (← SP.extAdd term (← SP.extMul factor sum))
  let i1 ← SP.addK i 1#64
  let more ← SP.ltu i1 n; let fin ← SP.isZero more
  SP.trapIf (← SP.and fin (← SP.neZero rest))
  let endPtr ← SP.add dataPtr (← SP.mux first (← mul5SP logicalVars) z)
  let r ← SP.callNext more (← SP.const (BitVec.ofNat 64 region)) i1 n
    (next ++ [endPtr, rest, vars, gammaPtr, rhoPtr, logicalVars, logical])
  SP.mux more r (← packExt5 fin next)

/-- The caller supplies word offsets for the tape, γ and first ρ. -/
def deriveWeight (region tape nClaims vars gammaPtr rhoPtr : Nat) : SP (List Nat) := do
  let z ← SP.const 0#64; let one ← SP.const 1#64
  let hdr ← arenaWordsDyn one tape 2
  let n := hdr.getD 0 z; let logicalVars := hdr.getD 1 z
  let min ← SP.const 7#64; let max ← SP.const 40#64
  SP.trapIf (← orAll [← SP.isZero nClaims, ← SP.ltu n nClaims,
    ← SP.neZero (← SP.shr n 32), ← SP.neZero (← SP.shr tape 32),
    ← SP.ltu vars min, ← SP.ltu max vars, ← SP.ltu logicalVars min, ← SP.ltu max logicalVars])
  let r ← SP.callC one (← SP.const (BitVec.ofNat 64 region)) z n
    (List.replicate 5 z ++ [← SP.addK tape 2#64, nClaims, vars, gammaPtr, rhoPtr, logicalVars, z])
  unpackExt5 one r

/-- Header = claim count and dimension. Expected five limbs at 2, then
γ at 7, followed by six-word ρ records at 12 and the tape. -/
def testEntry : SemSrc := SP.region 0 "fp_weight_test" 1 do
  let z ← SP.const 0#64; let one ← SP.const 1#64
  let (nClaims, vars) ← SP.consRead one z
  let rhoPtr ← SP.const 12#64
  let tape ← SP.add rhoPtr (← mul6SP vars)
  let result ← deriveWeight 1 tape nClaims vars (← SP.const 7#64) rhoPtr
  SP.trapIf (← neqWords result (← arenaWordsAt one 2 5))
  return z

def testBook : SemBook :=
  { name := "fp_weight_test", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [testEntry, weightRow 1 2, coordRow 2] }

end PanZk.Zkvm.FpWeight

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an output sembook path")
  IO.FS.writeBinFile path (PanZk.Zkvm.SemVmRegionsEmit.encodeSemBook PanZk.Zkvm.FpWeight.testBook)
