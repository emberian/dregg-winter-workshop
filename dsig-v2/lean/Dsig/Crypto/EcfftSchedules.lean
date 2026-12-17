import Dsig.Crypto.CircleP256

/-!
# BaseFold schedules over elliptic-curve FFT domains

The sidecar prover (`crates/dsig-circle-p256`, modules `ecfft` and `fields`) commits over primes
with no large power of two in `p ± 1` (`2^255 - 19`, secp256k1's prime, BLS12-381's base field)
by folding over an elliptic-curve FFT tree (Ben-Sasson, Carmon, Kopparty, Levit, ECFFT part II,
Appendix B). Each layer's code is a (generalized) Reed–Solomon code on the layer's `x`-coordinates,
and the fold is ECFFT part II's hash `H_z`, whose soundness analysis is the [BCIKS20] analysis of
FRI with only `|F|` changed. The circle instance's schedule algebra (`CircleBaseFoldSchedule`,
its `check`, and `circleBaseFold_qrom_sound` / `circleBaseFold_classical_sound`) therefore applies
with `fieldP` set to the prime; the named hypotheses those theorems take
(`CircleJohnsonHypothesis`: proximity gaps of the Reed–Solomon code at the Johnson radius;
`CircleRbrHypothesis`, `CircleQromHypothesis`, `CircleRomHypothesis`) are the same statements, read
for Reed–Solomon codes on the ECFFT evaluation sets. They are discharged by the cited papers, not in
Lean.

Large batches change the picture through `mcaTerm`, which grows as `N_0^2 / |E|`: an `Everyday80`
opening over a base field of 255 bits misses the classical `2^-128` ROM bound at
`log_deg + log_inv_rate >= 21` with `m = 8`. The batch schedules below take `m = 2` (a smaller
proximity-gap list size buys back the `(2m+1)^7` factor) and a rate of `1/16`.
-/

namespace Dsig.Crypto.EcfftSchedules

open Dsig.ConcreteSecurity Dsig.Crypto.CircleP256

set_option autoImplicit false

def p25519 : Nat := 2 ^ 255 - 19
def pSecp256k1 : Nat := 2 ^ 256 - 2 ^ 32 - 977
def pBls381 : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- A single signature (`log_deg` up to 15): the circle instance's `Everyday80` parameters. -/
def everyday80 (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { everyday80Standalone with name := name, fieldP := p, logDeg := logDeg, kRounds := 60 }

/-- A single signature at `Standard128`: the circle instance's standalone parameters. -/
def standard128 (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { standard128Standalone with name := name, fieldP := p, logDeg := logDeg, kRounds := 60 }

/-- Batches (`log_deg` up to 22): rate `1/16`, `m = 2`, 16-point fibers, 101 queries. -/
def everyday80Batch (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { everyday80Standalone with name := name, fieldP := p, logDeg := logDeg, logInvRate := 4, fold0 := 4, queries := 101, listM := 2, kRounds := 80, sLoNum := 1, sLoDen := 4, sHiNum := 1, sHiDen := 4 }

/-- Batches at `Standard128`: rate `1/16`, `m = 16`, 130 queries. -/
def standard128Batch (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { standard128Standalone with name := name, fieldP := p, logDeg := logDeg, logInvRate := 4, fold0 := 4, queries := 130, listM := 16, kRounds := 80, sLoNum := 1, sLoDen := 4, sHiNum := 1, sHiDen := 4 }

def ed25519Single80 : CircleBaseFoldSchedule := everyday80 p25519 14 "ecfft25519-everyday80"
def ed25519Single128 : CircleBaseFoldSchedule := standard128 p25519 14 "ecfft25519-standard128"
def ed25519Batch80 : CircleBaseFoldSchedule := everyday80Batch p25519 22 "ecfft25519-batch-everyday80"
def ed25519Batch128 : CircleBaseFoldSchedule := standard128Batch p25519 22 "ecfft25519-batch-standard128"
def secp256k1Single80 : CircleBaseFoldSchedule := everyday80 pSecp256k1 14 "ecfft-secp256k1-everyday80"
def secp256k1Single128 : CircleBaseFoldSchedule := standard128 pSecp256k1 14 "ecfft-secp256k1-standard128"
def bls381Batch80 : CircleBaseFoldSchedule := everyday80Batch pBls381 22 "ecfft-bls381-batch-everyday80"
def bls381Batch128 : CircleBaseFoldSchedule := standard128Batch pBls381 22 "ecfft-bls381-batch-standard128"

set_option exponentiation.threshold 4096 in
theorem schedules_checked :
    ed25519Single80.check = true ∧ ed25519Single128.check = true ∧
    ed25519Batch80.check = true ∧ ed25519Batch128.check = true ∧
    secp256k1Single80.check = true ∧ secp256k1Single128.check = true ∧
    bls381Batch80.check = true ∧ bls381Batch128.check = true := by
  decide +kernel

set_option exponentiation.threshold 4096 in
/-- The query counts are the least the targets admit. -/
theorem batch_queries_tight :
    ({ ed25519Batch80 with queries := 100 } : CircleBaseFoldSchedule).check = false ∧
    ({ ed25519Batch128 with queries := 129 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

set_option exponentiation.threshold 4096 in
/-- Why the batch schedule changes `m`: the single-signature `Everyday80` parameters at
`log_deg = 22` miss the classical bound. -/
theorem single_parameters_fail_at_batch_size :
    (everyday80 p25519 22 "x").check = false := by
  decide +kernel

/-- `Everyday80` Ed25519 batches: QROM error at most `2^-80` at `t = 2^40`, under the named
hypotheses of `circleBaseFold_qrom_sound` (discharged by [BCIKS20] Thm 1.5 for Reed–Solomon codes
on any evaluation set, ECFFT part II Appendix B for the fold, [CDHZ25] for the compilation). -/
theorem ed25519Batch80_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom ed25519Batch80 40 ≤ Frac.twoNeg 80 :=
  circleBaseFold_qrom_sound U hJ hR hQ ed25519Batch80 schedules_checked.2.2.1

/-- `Standard128` Ed25519 batches: QROM error at most `2^-128` at `t = 2^64`. -/
theorem ed25519Batch128_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom ed25519Batch128 64 ≤ Frac.twoNeg 128 :=
  circleBaseFold_qrom_sound U hJ hR hQ ed25519Batch128 schedules_checked.2.2.2.1

/-- `Standard128` BLS12-381 batches: QROM error at most `2^-128` at `t = 2^64`. -/
theorem bls381Batch128_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom bls381Batch128 64 ≤ Frac.twoNeg 128 :=
  circleBaseFold_qrom_sound U hJ hR hQ bls381Batch128 schedules_checked.2.2.2.2.2.2.2

end Dsig.Crypto.EcfftSchedules
