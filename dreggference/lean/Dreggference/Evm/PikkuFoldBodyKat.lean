-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldReplay
import Dreggference.Evm.Zku1SemVmVerifier

/-!
## PKFK reference and compiled-code differential checks

Call `PikkuFoldBodyKat.run` with the directory containing the Rust
emit_pikkufold_keccak_kats fixtures. The fixtures are external to the Lean
build. A revert or exceptional halt fails these tests. The universal
negative theorems in PikkuFoldBodySound permit both.
-/

namespace Dreggference.Evm.PikkuFoldBodyKat
open Jaune EvmDsl PikkuFoldSeam

private def replaceRange (bs : Bytes) (p : Nat) (xs : Bytes) : Bytes :=
  bs.take p ++ xs ++ bs.drop (p+xs.length)

private def receipt (sel : Nat) (metadata proof : Bytes) : Bytes :=
  natToBytesBE 4 sel ++ metadata ++ word 96 ++ word proof.length ++ Zku1.pad32 proof

private def finish (code : ByteArray) (label : String) (cd : Bytes) (want : Nat) :
    IO (Nat → UInt8) := do
  let ctx := { Zku1.katCtx cd with code := code }
  match Frame.run ⟨0,ctx,Zku1.katState⟩ with
  | .ok (.finished o s) =>
    unless o == word want do throw (IO.userError s!"{label} returned {Bytes.toNat o}, wanted {want}")
    return mb s.machine.memory
  | _ => throw (IO.userError s!"{label} did not finish")

private def compareRound (label : String) (F : Nat → UInt8) (r : RoundValues) : IO Unit := do
  let v := fun i => val F (32*i)
  unless r.claim == (v 17,v 18) && r.expected == (v 19,v 20) && r.seed == v 21 do
    throw (IO.userError s!"{label} terminal mismatch")

private def replayTest (code : ByteArray) (label : String) (cd : Bytes) (k : Nat)
    (want : Nat) : IO Unit := do
  let some r := Reference.compute cd k | throw (IO.userError s!"{label} rejection period exhausted")
  let F ← finish code label cd want
  compareRound label F r
  unless (List.range 512).all (fun i => r.cosine i == val F (memCosSin+32*i)) do
    throw (IO.userError s!"{label} cosine table mismatch")
  -- Evaluate all sums from the surviving tables even after short circuit.
  unless (List.range 32).all (fun i => r.quad i == packedSum F i 5) do
    throw (IO.userError s!"{label} spectral mismatch")
  let norm := r.norm 32
  unless r.claim == r.expected && decide (norm ≤ pkfOp18MaxSq) == (want == 1) do
    throw (IO.userError s!"{label} wrong comparison result")
  IO.println s!"{label} returned {want}, JL {jlNormSq cd k}, Q16 maximum {norm}"

/-- Rank 4, four rings. Hit the last possible record and last possible lane. -/
private def mutations (code : ByteArray) (metadata proof : Bytes) : IO Unit := do
  let p := 32+127*49
  let old := bswap256 (cdw proof (p+24))
  let changed := old % 2^151 + pkfQ49 * 2^151 + (old / 2^200) * 2^200
  let bad := replaceRange proof (p+24) ((word (bswap256 changed)).take 25)
  let dig := keccak256Bytes (asciiBytes "dsig/cm-fresh/v1" ++ (bad.drop 32).take (4*1568))
  let cm := receipt selReceipt metadata (replaceRange bad (6304+20) dig)
  let base := cmStart cm + 49*127
  let F ← finish code "last limb" cm 0
  unless limb49 (window cm base 1) 1 3 == pkfQ49 &&
      val F (32*22) == base && val F (32*45) == 0 do
    throw (IO.userError "did not reject at the last limb")

  let jl := receipt selPikkuFold metadata (replaceRange proof (7054+543*4) [0,0,0,128])
  let G ← finish code "last i32" jl 0
  let sumSq := jlNormSq jl 4
  unless decide (sumSq > 544 * bFreshOf jl 4 * bFreshOf jl 4) &&
      val G (32*23) == 544 && val G (32*22) == sumSq do
    throw (IO.userError "did not reject the exact signed norm")

  let sc := receipt selReceipt metadata (replaceRange proof 6662 [proof.getD 6662 0 ^^^ 1])
  let some r := Reference.compute sc 4 | throw (IO.userError "sumcheck replay failed")
  let H ← finish code "first round" sc 0
  compareRound "first round" H r
  unless r.claim != r.expected do throw (IO.userError "expected unequal terminal values")
  IO.println "last limb, last i32 and first round each failed at the expected comparison"

  -- The original fixture uses the first successful nonce 4. Nonce 0
  -- changes the spectral challenge without changing the transcript.
  replayTest code "nonce zero" (receipt selPikkuFold metadata (replaceRange proof 6311 [0])) 4 0

def run (dir : System.FilePath) : IO Unit := do
  let .ok code := pikkuFoldVerifierProg.compile | throw (IO.userError "PKFK compile failed")
  IO.println s!"PKFK runtime {code.size} bytes"
  for (name,k) in [("s128_lrp_v4",4),("s128_ttrp_v4",4),("s128_bridge_tip_dom1",4),("s128_lrp_n28",6)] do
    let proof := (← IO.FS.readBinFile (dir / (name ++ ".bin"))).data.toList
    let metadata := (← IO.FS.readBinFile (dir / (name ++ ".meta.bin"))).data.toList
    replayTest code name (receipt selReceipt metadata proof) k 1
    if name == "s128_lrp_v4" then mutations code metadata proof

end Dreggference.Evm.PikkuFoldBodyKat

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.pkf_bad_limb_never_true
  Dreggference.Evm.PikkuFoldSeam.pkf_excess_jl_never_true
  Dreggference.Evm.PikkuFoldSeam.Reference.accepts_of_refinements
