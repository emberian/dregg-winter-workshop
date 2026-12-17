import Dsig.Crypto.EcfftSchedules
import Dsig.Cost.Opening

/-!
# The native-field prover's batch schedule: what a rate costs

The sidecar's batch schedules (`Dsig.Crypto.EcfftSchedules`) open at rate `1/16`. Its lead measures
the BLS12-381 batch encoding at 6.7 s of a 10.5 s proof at that rate; the code length, and so the
encoding, scales with the inverse rate, while a higher rate needs more queries. This module prices
the trade:

* `atRate s r m`: the schedule `s` at rate `2^-r` (`r ∈ {2, 3, 4}`, with exact or bracketed
  `sqrt(rho)`) and Johnson list parameter `m`;
* `leastQueries s`: the least query count at which `CircleBaseFoldSchedule.check` holds (the
  schedule's own accounting: the `[CDHZ25]` QROM bound and the classical ROM bound);
* `expectedBytes s`: the opening's bytes (`CircleBaseFoldProof`, `crates/dsig-sidecar/src/basefold.rs`)
  at expected distinct fibers and Octopus siblings per tree, with `elemBytes` per base-field element;
* `proveSeconds`: the lead's split, the encoding scaled by the code length, the rest fixed.
-/

namespace Dsig.Cost.Ecfft

open Dsig.Crypto.EcfftSchedules Dsig.Crypto.CircleP256

/-- The schedule at rate `2^-r` and list parameter `m`, with its `sqrt(rho)` brackets. -/
def atRate (s : CircleBaseFoldSchedule) (r m : Nat) : CircleBaseFoldSchedule :=
  match r with
  | 2 => { s with logInvRate := 2, listM := m, sLoNum := 1, sLoDen := 2, sHiNum := 1, sHiDen := 2 }
  | 3 => { s with logInvRate := 3, listM := m, sLoNum := 353553, sLoDen := 1000000,
                  sHiNum := 353554, sHiDen := 1000000 }
  | _ => { s with listM := m }

/-- The least query count in `1..1024` the schedule's check admits. -/
def leastQueries (s : CircleBaseFoldSchedule) : Option Nat :=
  ((List.range 1024).find? fun q => ({ s with queries := q + 1 } : CircleBaseFoldSchedule).check).map (· + 1)

/-- Expected opening bytes: the first tree's fibers (`2^fold0` base elements, the mask symbol and a
salt a query) and siblings, then each later round's fibers of `2^foldStep` scalars and siblings,
the sum-checks and the final coefficients. `elemBytes` is a base-field element's width. -/
def expectedBytes (s : CircleBaseFoldSchedule) (elemBytes : Nat) : Float :=
  let q := s.queries.toFloat
  let scalar := (elemBytes * s.extDeg).toFloat
  let digest := (s.digestBits / 8).toFloat
  let h0 := s.logDeg + s.logInvRate - s.fold0
  let first := Dsig.Cost.expectedDistinct (2 ^ h0) q *
      ((2 ^ s.fold0 * elemBytes).toFloat + scalar + (s.saltBits / 8).toFloat)
    + Dsig.Cost.expectedSiblings h0 q * digest
  let later := (List.range s.laterRounds).foldl (fun acc j =>
    let h := h0 - s.foldStep * (j + 1)
    acc + digest + Dsig.Cost.expectedDistinct (2 ^ h) q * (2 ^ s.foldStep).toFloat * scalar
      + Dsig.Cost.expectedSiblings h q * digest) 0
  let sumchecks := (2 * (s.logDeg - s.finalLog)).toFloat * scalar
  first + later + sumchecks + (2 ^ s.finalLog).toFloat * scalar + 8

/-- Proving seconds at rate `2^-r` from a measurement at rate `2^-r0`: encoding `enc` scales with
the code length, the rest `other` stays. -/
def proveSeconds (enc other : Float) (r0 r : Nat) : Float :=
  other + enc * (2 ^ r).toFloat / (2 ^ r0).toFloat

-- The pinned batch schedules' query counts are the least their check admits.
#guard leastQueries bls381Batch80 = some 101
#guard leastQueries bls381Batch128 = some 130

end Dsig.Cost.Ecfft
