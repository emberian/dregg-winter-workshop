import Dsig.Crypto.CircleP256

/-!
# BaseFold schedules over elliptic-curve FFT domains

The sidecar prover (`crates/dsig-sidecar`, modules `ecfft` and `fields`) commits over primes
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

Batches also open in multi-round mode (`foldStep = 3`, `finalLog = 3`; Rust
`CircleBaseFoldParams::batch`): after the first phase the masked folded polynomial `g` is
committed and folded three variables a round, each round in its own Merkle tree, until eight
coefficients remain. Sending `g` in the clear would cost `2^(log_deg - 4)` scalars (eight
megabytes at `log_deg = 22`) and as many multiplications in the verifier.

The sidecar lays out every Lean-emitted circuit with these batch schedules, P-256's included: its
one signature over the circle domain of `p256P` (`Dsig.Sidecar.P256`, Rust `p256.rs`) commits
1,687 slots (a block of `2^11`), so at `Everyday80` its pads (`101 · 16 + 32`) and GKR masks fit
below it at `log_deg = 12` (`p256Batch80`), and at `Standard128` (`130 · 16 + 32` pads, masks over
the quadratic extension) at `log_deg = 13` (`p256Batch128`).
`batch_schedules_checked_every_size` covers `p256P` at every size as it does the three
elliptic-curve FFT primes.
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

/-- Batches (`log_deg` up to 22): rate `1/16`, `m = 2`, 16-point fibers, 101 queries,
multi-round with three variables a round down to eight coefficients. -/
def everyday80Batch (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { everyday80Standalone with name := name, fieldP := p, logDeg := logDeg, logInvRate := 4, fold0 := 4, queries := 101, listM := 2, kRounds := 480, zeroChecks := 2 ^ 26, sLoNum := 1, sLoDen := 4, sHiNum := 1, sHiDen := 4, foldStep := 3, finalLog := 3 }

/-- Batches at `Standard128`: rate `1/16`, `m = 16`, 130 queries, multi-round as above. -/
def standard128Batch (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { standard128Standalone with name := name, fieldP := p, logDeg := logDeg, logInvRate := 4, fold0 := 4, queries := 130, listM := 16, kRounds := 480, zeroChecks := 2 ^ 26, sLoNum := 1, sLoDen := 4, sHiNum := 1, sHiDen := 4, foldStep := 3, finalLog := 3 }

/-- P-256's single signature in the sidecar (`Dsig.Sidecar.P256.circuit`, `lgStride 0 = 11`):
the circle domain over `p256P` at `log_deg = 12` (`Everyday80`) and `13` (`Standard128`). -/
def p256Batch80 : CircleBaseFoldSchedule := everyday80Batch Dsig.Emit.P256.p256P 12 "circle-p256-batch-everyday80"
def p256Batch128 : CircleBaseFoldSchedule := standard128Batch Dsig.Emit.P256.p256P 13 "circle-p256-batch-standard128"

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
/-- The batch schedules hold at every size the sidecar lays out, over each of the four primes:
`log_deg` 11 through 22 at `Everyday80` and 12 through 22 at `Standard128`, the ranges Rust's
`CircleBaseFoldParams::validate` admits for them. -/
theorem batch_schedules_checked_every_size :
    (List.range 12).all (fun i =>
      (everyday80Batch p25519 (11 + i) "").check && (everyday80Batch pSecp256k1 (11 + i) "").check &&
      (everyday80Batch pBls381 (11 + i) "").check && (everyday80Batch Dsig.Emit.P256.p256P (11 + i) "").check) = true ∧
    (List.range 11).all (fun i =>
      (standard128Batch p25519 (12 + i) "").check && (standard128Batch pSecp256k1 (12 + i) "").check &&
      (standard128Batch pBls381 (12 + i) "").check && (standard128Batch Dsig.Emit.P256.p256P (12 + i) "").check) = true := by
  decide +kernel

/-- At `log_deg = 11` the `Standard128` batch has no room for its pads (`130 * 16 + 32 > 2^11`);
Rust's `validate` rejects it too, and the sidecar layout starts at 12. -/
example : (standard128Batch p25519 11 "").check = false := by decide +kernel

/-- At the largest batch the opening takes 21 challenge rounds (18 sumcheck rounds, `beta`, the
queries) and five later trees. `kRounds = 480` leaves the rest to the circuit's GKR: two sumcheck
phases of `log` width rounds per layer (about 340 rounds for a depth-8 circuit over `2^22` input
slots) plus the challenges for `z1, z2` and the final batching. `zeroChecks = 2^26` bounds the
batched checks of any batch that fits `2^22` slots. -/
example : ed25519Batch80.basefoldRounds = 21 ∧ ed25519Batch80.laterRounds = 5 := by decide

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

set_option exponentiation.threshold 4096 in
theorem p256_batch_checked : p256Batch80.check = true ∧ p256Batch128.check = true := by
  decide +kernel

/-- `Everyday80` P-256 sidecar proofs (the passkey's): QROM error at most `2^-80` at
`t = 2^40`, under the named hypotheses of `circleBaseFold_qrom_sound`. -/
theorem p256Batch80_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom p256Batch80 40 ≤ Frac.twoNeg 80 :=
  circleBaseFold_qrom_sound U hJ hR hQ p256Batch80 p256_batch_checked.1

/-- `Standard128` P-256 sidecar proofs: QROM error at most `2^-128` at `t = 2^64`. -/
theorem p256Batch128_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom p256Batch128 64 ≤ Frac.twoNeg 128 :=
  circleBaseFold_qrom_sound U hJ hR hQ p256Batch128 p256_batch_checked.2

def batchSchedules : List CircleBaseFoldSchedule :=
  [ed25519Batch80, ed25519Batch128, bls381Batch80, bls381Batch128, p256Batch80, p256Batch128]

/-! ### Pinned descriptors (checked byte-for-byte by Rust `tests/lean_concrete_security.rs`) -/

/--
info: circle-p256 name=ecfft25519-batch-everyday80 profile=0 log_deg=22 log_inv_rate=4 fold0=4 queries=101 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=2 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft25519-batch-standard128 profile=1 log_deg=22 log_inv_rate=4 fold0=4 queries=130 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-everyday80 profile=0 log_deg=22 log_inv_rate=4 fold0=4 queries=101 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=2 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-standard128 profile=1 log_deg=22 log_inv_rate=4 fold0=4 queries=130 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=circle-p256-batch-everyday80 profile=0 log_deg=12 log_inv_rate=4 fold0=4 queries=101 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=2 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=2
circle-p256 name=circle-p256-batch-standard128 profile=1 log_deg=13 log_inv_rate=4 fold0=4 queries=130 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=2
-/
#guard_msgs in
#eval IO.println (String.intercalate "\n" (batchSchedules.map CircleBaseFoldSchedule.descriptor))

end Dsig.Crypto.EcfftSchedules
