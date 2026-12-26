import Dsig.Crypto.EcfftSchedules
import Dsig.Cost.Opening

/-!
# The native-field prover's batch schedule: what a rate costs

The sidecar's batch schedules (`Dsig.Crypto.EcfftSchedules`) open at rate `1/16` on chain and `1/4`
off chain (`batchLogInvRate`). At `1/16` the BLS12-381 batch encoding was 6.7 s of a 10.5 s proof;
the code length, and so the encoding, scales with the inverse rate, while a higher rate needs
more queries. This module prices the trade:

* `atRate s r m` (`Dsig.Crypto.EcfftSchedules`): the schedule `s` at rate `2^-r` (`r ∈ {2, 3, 4}`,
  with exact or bracketed `sqrt(rho)`) and Johnson list parameter `m`;
* `leastQueries s`: the least query count at which `CircleBaseFoldSchedule.check` holds (the
  schedule's own accounting: the `[CDHZ25]` QROM bound and the classical ROM bound);
* `expectedBytes s`: the opening's bytes (`CircleBaseFoldProof`, `crates/dsig-sidecar/src/basefold.rs`)
  at expected distinct fibers and Octopus siblings per tree, with `elemBytes` per base-field element;
* `proveSeconds`: the lead's split, the encoding scaled by the code length, the rest fixed.
-/

namespace Dsig.Cost.Ecfft

open Dsig.Crypto.EcfftSchedules Dsig.Crypto.CircleP256

/-- The least query count in `1..1024` the schedule's check admits. -/
def leastQueries (s : CircleBaseFoldSchedule) : Option Nat :=
  ((List.range 1024).find? fun q => ({ s with queries := q + 1 } : CircleBaseFoldSchedule).check).map (· + 1)

/-- Expected opening bytes: the first tree's fibers (`2^fold0` base elements and a salt a query; the
verifier derives the mask symbol) and siblings, then each later round's fibers of `2^foldStep`
scalars and siblings (after the first of them without the symbols that the previous folds are), the
sum-checks and the final coefficients. `elemBytes` is a base-field element's width. -/
def expectedBytes (s : CircleBaseFoldSchedule) (elemBytes : Nat) : Float :=
  let q := s.queries.toFloat
  let scalar := (elemBytes * s.extDeg).toFloat
  let digest := (s.digestBits / 8).toFloat
  let h0 := s.logDeg + s.logInvRate - s.fold0
  let first := Dsig.Cost.expectedDistinct (2 ^ h0) q *
      ((2 ^ s.fold0 * elemBytes).toFloat + (s.saltBits / 8).toFloat)
    + Dsig.Cost.expectedSiblings h0 q * digest
  let later := (List.range s.laterRounds).foldl (fun acc j =>
    let h := h0 - s.foldStep * (j + 1)
    let folds := if j = 0 then 0 else Dsig.Cost.expectedDistinct (2 ^ (h0 - s.foldStep * j)) q
    acc + digest + (Dsig.Cost.expectedDistinct (2 ^ h) q * (2 ^ s.foldStep).toFloat - folds) * scalar
      + Dsig.Cost.expectedSiblings h q * digest) 0
  let sumchecks := (2 * (s.logDeg - s.finalLog)).toFloat * scalar
  first + later + sumchecks + (2 ^ s.finalLog).toFloat * scalar + 8

/-- Proving seconds at rate `2^-r` from a measurement at rate `2^-r0`: encoding `enc` scales with
the code length, the rest `other` stays. -/
def proveSeconds (enc other : Float) (r0 r : Nat) : Float :=
  other + enc * (2 ^ r).toFloat / (2 ^ r0).toFloat

-- The pinned batch schedules' query counts are the least their check admits.
#guard leastQueries (bls381Batch80 .chain) = some 101
#guard leastQueries (bls381Batch128 .chain) = some 130
#guard leastQueries (bls381Batch80 .offchain) = some 203
#guard leastQueries (bls381Batch128 .offchain) = some 266
-- So are the other rates' (`batchAt80`, `batchAt128`).
#guard [2, 3].all fun r => leastQueries (batchAt80 pBls381 22 r) == some (batchAt80 pBls381 22 r).queries &&
  leastQueries (batchAt128 pBls381 22 r) == some (batchAt128 pBls381 22 r).queries

end Dsig.Cost.Ecfft
