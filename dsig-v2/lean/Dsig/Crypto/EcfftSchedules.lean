import Dsig.Crypto.CircleP256
import Dsig.ConcreteSecurity.Destination
import Dsig.Tactics.StdAxioms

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
`log_deg + log_inv_rate >= 21` with `m = 8`. The batch schedules below take a small proximity-gap
list size (`m = 2` at rate `1/16`) to buy back the `(2m+1)^7` factor.

**Rate by destination** (`Dsig.ConcreteSecurity.BinPcsPlan.Destination`, the binary-field side's
vocabulary). A batch opening's rate follows from where its proof goes (`batchLogInvRate`):

* `chain`: posted to or verified on a chain. Its verifier pays for every byte, so the opening takes
  rate `1/16`, the fewest bytes.
* `offchain`: checked natively by a receiver, or folded. Prover time is what matters, so the
  opening takes rate `1/4`: the code is four times shorter, and so the encoding and the domain. On
  one 4.0 GHz core the BLS12-381 epoch proof over 644 keys (`log_deg = 21`,
  `Everyday80`) proves in 12.7 s warm instead of 40.9 s, at 869 KB instead of 540 KB and a peak of
  1.9 GB instead of 6.5 GB (ember chose this rule on 2026-12-18).

Batches also open in multi-round mode (`foldStep = 3`, `finalLog = 3`; Rust
`CircleBaseFoldParams::batch`): after the first phase the masked folded polynomial `g` is
committed and folded three variables a round, each round in its own Merkle tree, until eight
coefficients remain. Sending `g` in the clear would cost `2^(log_deg - 4)` scalars (eight
megabytes at `log_deg = 22`) and as many multiplications in the verifier.

The sidecar lays out every Lean-emitted circuit with these batch schedules, P-256's included: its
one signature over the circle domain of `p256P` (`Dsig.Sidecar.P256`, Rust `p256.rs`) commits
1,687 slots (a block of `2^11`). On chain its pads (`101 · 16 + 32`) and GKR masks fit below it at
`log_deg = 12` at `Everyday80` and (`130 · 16 + 32` pads, masks over the quadratic extension) at
`log_deg = 13` at `Standard128`; off chain (`203 · 16 + 32` and `266 · 16 + 32` pads) at 13 and 14
(`p256BatchLogDeg`, checked against the Rust layout by `tests/lean_concrete_security.rs`).
`destination_batch_checked_every_size` covers `p256P` at every size as it does the three
elliptic-curve FFT primes.
-/

namespace Dsig.Crypto.EcfftSchedules

open Dsig.ConcreteSecurity Dsig.Crypto.CircleP256
open Dsig.ConcreteSecurity.BinPcsPlan (Destination)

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

/-- Batches (`log_deg` up to 22) at rate `1/16`: `m = 2`, 16-point fibers, 101 queries,
multi-round with three variables a round down to eight coefficients. -/
def everyday80Batch (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { everyday80Standalone with name := name, fieldP := p, logDeg := logDeg, logInvRate := 4, fold0 := 4, queries := 101, listM := 2, kRounds := 480, zeroChecks := 2 ^ 26, sLoNum := 1, sLoDen := 4, sHiNum := 1, sHiDen := 4, foldStep := 3, finalLog := 3 }

/-- Batches at `Standard128` and rate `1/16`: `m = 16`, 130 queries, multi-round as above. -/
def standard128Batch (p logDeg : Nat) (name : String) : CircleBaseFoldSchedule :=
  { standard128Standalone with name := name, fieldP := p, logDeg := logDeg, logInvRate := 4, fold0 := 4, queries := 130, listM := 16, kRounds := 480, zeroChecks := 2 ^ 26, sLoNum := 1, sLoDen := 4, sHiNum := 1, sHiDen := 4, foldStep := 3, finalLog := 3 }

/-! ### Rates

`batchAt80 p logDeg r` and `batchAt128 p logDeg r` are the batch schedules at rate `2^-r` for
`r ∈ {2, 3, 4}` (Rust `CircleBaseFoldParams::batch_at`); at `r = 4` they are `everyday80Batch` and
`standard128Batch`. Each query count is the least the check admits (`batch_queries_tight`,
`rate_queries_tight`), and `m` is the largest that holds over all four primes at every size: at
`Everyday80`, `m = 3` with 132 queries at `1/8` and `m = 4` with 203 at `1/4` (over the 255- and
256-bit primes a larger `m` misses the classical bound at large `log_deg`, as at `1/16`; over
BLS12-381's 381-bit field `m = 16` would hold with 116 and 176); at `Standard128`, `m = 16` with
175 and 266. The count does not depend on `log_deg`; the smallest admitted `log_deg` does, through
the pads (`queries · 16 + 32 < 2^log_deg`). -/

/-- The schedule `s` at rate `2^-r` (`r ∈ {2, 3}`; any other `r` leaves the rate) with list
parameter `m`: `log_inv_rate := r` and the `sqrt(rho)` bracket, exact at `1/4` (`1/2`) and
`[0.353553, 0.353554]` at `1/8` (`sqrt(1/8) = 0.35355339…`). -/
def atRate (s : CircleBaseFoldSchedule) (r m : Nat) : CircleBaseFoldSchedule :=
  match r with
  | 2 => { s with logInvRate := 2, listM := m, sLoNum := 1, sLoDen := 2, sHiNum := 1, sHiDen := 2 }
  | 3 => { s with logInvRate := 3, listM := m, sLoNum := 353553, sLoDen := 1000000,
                  sHiNum := 353554, sHiDen := 1000000 }
  | _ => { s with listM := m }

/-- The `Everyday80` batch schedule at rate `2^-r`: `everyday80Batch` at `r = 4`, `m = 3` with 132
queries at `r = 3`, `m = 4` with 203 at `r = 2`. -/
def batchAt80 (p logDeg r : Nat) : CircleBaseFoldSchedule :=
  match r with
  | 3 => { atRate (everyday80Batch p logDeg "") 3 3 with queries := 132 }
  | 2 => { atRate (everyday80Batch p logDeg "") 2 4 with queries := 203 }
  | _ => everyday80Batch p logDeg ""

/-- The `Standard128` batch schedule at rate `2^-r`: `standard128Batch` at `r = 4`, `m = 16` with 175
queries at `r = 3` and 266 at `r = 2`. -/
def batchAt128 (p logDeg r : Nat) : CircleBaseFoldSchedule :=
  match r with
  | 3 => { atRate (standard128Batch p logDeg "") 3 16 with queries := 175 }
  | 2 => { atRate (standard128Batch p logDeg "") 2 16 with queries := 266 }
  | _ => standard128Batch p logDeg ""

/-! ### Destinations -/

/-- The batch rate a proof takes for its destination, as `log2` of the inverse rate (Rust
`BatchRate::for_destination`): `1/16` on chain, `1/4` off chain. -/
def batchLogInvRate : Destination → Nat
  | .chain => 4
  | .offchain => 2

/-- The `Everyday80` batch schedule of a proof going to `d` (Rust `CircleBaseFoldParams::batch`). -/
def batch80 (d : Destination) (p logDeg : Nat) : CircleBaseFoldSchedule :=
  batchAt80 p logDeg (batchLogInvRate d)

/-- The `Standard128` batch schedule of a proof going to `d`. -/
def batch128 (d : Destination) (p logDeg : Nat) : CircleBaseFoldSchedule :=
  batchAt128 p logDeg (batchLogInvRate d)

/-- The smallest `log_deg` whose pads fit, by profile and destination: `Everyday80` 11 on chain
and 12 off chain, `Standard128` 12 and 13 (Rust `CircleBaseFoldParams::validate`). -/
def batchMinLogDeg80 : Destination → Nat
  | .chain => 11
  | .offchain => 12

def batchMinLogDeg128 : Destination → Nat
  | .chain => 12
  | .offchain => 13

/-- The `log_deg` P-256's one-signature sidecar lays out at (Rust `p256::batch`): the first size
whose pads, GKR masks and `2^11`-slot block fit. -/
def p256BatchLogDeg80 : Destination → Nat
  | .chain => 12
  | .offchain => 13

def p256BatchLogDeg128 : Destination → Nat
  | .chain => 13
  | .offchain => 13

def p256Batch80 (d : Destination) : CircleBaseFoldSchedule :=
  { batch80 d Dsig.Emit.P256.p256P (p256BatchLogDeg80 d) with name := s!"circle-p256-batch-everyday80-{d.code}" }
def p256Batch128 (d : Destination) : CircleBaseFoldSchedule :=
  { batch128 d Dsig.Emit.P256.p256P (p256BatchLogDeg128 d) with name := s!"circle-p256-batch-standard128-{d.code}" }

def ed25519Single80 : CircleBaseFoldSchedule := everyday80 p25519 14 "ecfft25519-everyday80"
def ed25519Single128 : CircleBaseFoldSchedule := standard128 p25519 14 "ecfft25519-standard128"
def ed25519Batch80 (d : Destination) : CircleBaseFoldSchedule :=
  { batch80 d p25519 22 with name := s!"ecfft25519-batch-everyday80-{d.code}" }
def ed25519Batch128 (d : Destination) : CircleBaseFoldSchedule :=
  { batch128 d p25519 22 with name := s!"ecfft25519-batch-standard128-{d.code}" }
def secp256k1Single80 : CircleBaseFoldSchedule := everyday80 pSecp256k1 14 "ecfft-secp256k1-everyday80"
def secp256k1Single128 : CircleBaseFoldSchedule := standard128 pSecp256k1 14 "ecfft-secp256k1-standard128"
def bls381Batch80 (d : Destination) : CircleBaseFoldSchedule :=
  { batch80 d pBls381 22 with name := s!"ecfft-bls381-batch-everyday80-{d.code}" }
def bls381Batch128 (d : Destination) : CircleBaseFoldSchedule :=
  { batch128 d pBls381 22 with name := s!"ecfft-bls381-batch-standard128-{d.code}" }

set_option exponentiation.threshold 4096 in
theorem schedules_checked :
    ed25519Single80.check = true ∧ ed25519Single128.check = true ∧
    secp256k1Single80.check = true ∧ secp256k1Single128.check = true := by
  decide +kernel

set_option exponentiation.threshold 4096 in
/-- The named batch schedules hold at both destinations. -/
theorem batch_schedules_checked (d : Destination) :
    (ed25519Batch80 d).check = true ∧ (ed25519Batch128 d).check = true ∧
    (bls381Batch80 d).check = true ∧ (bls381Batch128 d).check = true ∧
    (p256Batch80 d).check = true ∧ (p256Batch128 d).check = true := by
  cases d <;> decide +kernel

set_option exponentiation.threshold 4096 in
/-- Every destination's batch schedule holds at every size the sidecar lays out, over each of the
four primes: `log_deg` from `batchMinLogDeg80 d` (`batchMinLogDeg128 d`) through 22, the range
Rust's `CircleBaseFoldParams::validate` admits. -/
theorem destination_batch_checked_every_size (d : Destination) :
    (List.range (23 - batchMinLogDeg80 d)).all (fun i =>
      [p25519, pSecp256k1, pBls381, Dsig.Emit.P256.p256P].all fun p =>
        (batch80 d p (batchMinLogDeg80 d + i)).check) = true ∧
    (List.range (23 - batchMinLogDeg128 d)).all (fun i =>
      [p25519, pSecp256k1, pBls381, Dsig.Emit.P256.p256P].all fun p =>
        (batch128 d p (batchMinLogDeg128 d + i)).check) = true := by
  cases d <;> decide +kernel

set_option exponentiation.threshold 4096 in
/-- Below those sizes the pads do not fit. -/
theorem destination_batch_smallest_size (d : Destination) :
    [p25519, pSecp256k1, pBls381, Dsig.Emit.P256.p256P].all (fun p =>
      !(batch80 d p (batchMinLogDeg80 d - 1)).check && !(batch128 d p (batchMinLogDeg128 d - 1)).check) = true := by
  cases d <;> decide +kernel

/-- At the largest batch the opening takes 21 challenge rounds (18 sumcheck rounds, `beta`, the
queries) and five later trees. `kRounds = 480` leaves the rest to the circuit's GKR: two sumcheck
phases of `log` width rounds per layer (about 340 rounds for a depth-8 circuit over `2^22` input
slots) plus the challenges for `z1, z2` and the final batching. `zeroChecks = 2^26` bounds the
batched checks of any batch that fits `2^22` slots. -/
example : (ed25519Batch80 .chain).basefoldRounds = 21 ∧ (ed25519Batch80 .chain).laterRounds = 5 := by decide

set_option exponentiation.threshold 4096 in
/-- The rate-`1/16` query counts are the least the targets admit. -/
theorem batch_queries_tight :
    ({ ed25519Batch80 .chain with queries := 100 } : CircleBaseFoldSchedule).check = false ∧
    ({ ed25519Batch128 .chain with queries := 129 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

set_option exponentiation.threshold 4096 in
/-- Why the batch schedule changes `m`: the single-signature `Everyday80` parameters at
`log_deg = 22` miss the classical bound. -/
theorem single_parameters_fail_at_batch_size :
    (everyday80 p25519 22 "x").check = false := by
  decide +kernel

/-- `Everyday80` Ed25519 batches at either destination: QROM error at most `2^-80` at `t = 2^40`,
under the named hypotheses of `circleBaseFold_qrom_sound` (discharged by [BCIKS20] Thm 1.5 for
Reed–Solomon codes on any evaluation set, ECFFT part II Appendix B for the fold, [CDHZ25] for the
compilation). -/
theorem ed25519Batch80_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U)
    (d : Destination) :
    U.qrom (ed25519Batch80 d) 40 ≤ Frac.twoNeg 80 :=
  by cases d <;> exact circleBaseFold_qrom_sound U hJ hR hQ _ (batch_schedules_checked _).1

/-- `Standard128` Ed25519 batches at either destination: QROM error at most `2^-128` at `t = 2^64`. -/
theorem ed25519Batch128_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U)
    (d : Destination) :
    U.qrom (ed25519Batch128 d) 64 ≤ Frac.twoNeg 128 :=
  by cases d <;> exact circleBaseFold_qrom_sound U hJ hR hQ _ (batch_schedules_checked _).2.1

/-- `Everyday80` BLS12-381 batches at either destination: QROM error at most `2^-80` at `t = 2^40`. -/
theorem bls381Batch80_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U)
    (d : Destination) :
    U.qrom (bls381Batch80 d) 40 ≤ Frac.twoNeg 80 :=
  by cases d <;> exact circleBaseFold_qrom_sound U hJ hR hQ _ (batch_schedules_checked _).2.2.1

/-- `Standard128` BLS12-381 batches at either destination: QROM error at most `2^-128` at
`t = 2^64`. -/
theorem bls381Batch128_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U)
    (d : Destination) :
    U.qrom (bls381Batch128 d) 64 ≤ Frac.twoNeg 128 :=
  by cases d <;> exact circleBaseFold_qrom_sound U hJ hR hQ _ (batch_schedules_checked _).2.2.2.1

/-- `Everyday80` P-256 sidecar proofs at either destination: QROM error at most `2^-80` at
`t = 2^40`, under the named hypotheses of `circleBaseFold_qrom_sound`. -/
theorem p256Batch80_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U)
    (d : Destination) :
    U.qrom (p256Batch80 d) 40 ≤ Frac.twoNeg 80 :=
  by cases d <;> exact circleBaseFold_qrom_sound U hJ hR hQ _ (batch_schedules_checked _).2.2.2.2.1

/-- `Standard128` P-256 sidecar proofs at either destination: QROM error at most `2^-128` at
`t = 2^64`. -/
theorem p256Batch128_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U)
    (d : Destination) :
    U.qrom (p256Batch128 d) 64 ≤ Frac.twoNeg 128 :=
  by cases d <;> exact circleBaseFold_qrom_sound U hJ hR hQ _ (batch_schedules_checked _).2.2.2.2.2

def batchSchedules : List CircleBaseFoldSchedule :=
  [Destination.chain, Destination.offchain].flatMap fun d =>
    [ed25519Batch80 d, ed25519Batch128 d, bls381Batch80 d, bls381Batch128 d, p256Batch80 d, p256Batch128 d]

set_option exponentiation.threshold 4096 in
/-- The rate-`1/8` and rate-`1/4` batch schedules hold over each of the four primes at every size
from the first whose pads fit to 22: `log_deg` 12 at `Everyday80` (both rates) and at
`Standard128` `1/8`, 13 at `Standard128` `1/4`. Rate `1/8` serves measurement (Rust `BatchRate`). -/
theorem rate_schedules_checked_every_size :
    (List.range 11).all (fun i => [p25519, pSecp256k1, pBls381, Dsig.Emit.P256.p256P].all fun p =>
      (batchAt80 p (12 + i) 3).check && (batchAt128 p (12 + i) 3).check) = true := by
  decide +kernel

set_option exponentiation.threshold 4096 in
/-- Below those sizes the pads do not fit. -/
theorem rate_schedules_smallest_size :
    (batchAt80 pBls381 11 3).check = false ∧ (batchAt128 pBls381 11 3).check = false := by
  decide +kernel

set_option exponentiation.threshold 4096 in
/-- The rate query counts are the least the targets admit: one query fewer fails. -/
theorem rate_queries_tight :
    ({ batchAt80 pBls381 22 3 with queries := 131 } : CircleBaseFoldSchedule).check = false ∧
    ({ batchAt80 pBls381 22 2 with queries := 202 } : CircleBaseFoldSchedule).check = false ∧
    ({ batchAt128 pBls381 22 3 with queries := 174 } : CircleBaseFoldSchedule).check = false ∧
    ({ batchAt128 pBls381 22 2 with queries := 265 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

/-- BLS12-381 batches at `log_deg = 22` and every rate, pinned with the others below. -/
def rateSchedules : List CircleBaseFoldSchedule :=
  [2, 3, 4].flatMap fun r =>
    [{ batchAt80 pBls381 22 r with name := s!"ecfft-bls381-batch-everyday80-rate{r}" },
     { batchAt128 pBls381 22 r with name := s!"ecfft-bls381-batch-standard128-rate{r}" }]

/-! ### Pinned descriptors (checked byte-for-byte by Rust `tests/lean_concrete_security.rs`) -/

/--
info: circle-p256 name=ecfft25519-batch-everyday80-chain profile=0 log_deg=22 log_inv_rate=4 fold0=4 queries=101 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=2 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft25519-batch-standard128-chain profile=1 log_deg=22 log_inv_rate=4 fold0=4 queries=130 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-everyday80-chain profile=0 log_deg=22 log_inv_rate=4 fold0=4 queries=101 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=2 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-standard128-chain profile=1 log_deg=22 log_inv_rate=4 fold0=4 queries=130 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=circle-p256-batch-everyday80-chain profile=0 log_deg=12 log_inv_rate=4 fold0=4 queries=101 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=2 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=2
circle-p256 name=circle-p256-batch-standard128-chain profile=1 log_deg=13 log_inv_rate=4 fold0=4 queries=130 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=2
circle-p256 name=ecfft25519-batch-everyday80-offchain profile=0 log_deg=22 log_inv_rate=2 fold0=4 queries=203 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=4 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft25519-batch-standard128-offchain profile=1 log_deg=22 log_inv_rate=2 fold0=4 queries=266 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-everyday80-offchain profile=0 log_deg=22 log_inv_rate=2 fold0=4 queries=203 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=4 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-standard128-offchain profile=1 log_deg=22 log_inv_rate=2 fold0=4 queries=266 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=circle-p256-batch-everyday80-offchain profile=0 log_deg=13 log_inv_rate=2 fold0=4 queries=203 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=4 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=2
circle-p256 name=circle-p256-batch-standard128-offchain profile=1 log_deg=13 log_inv_rate=2 fold0=4 queries=266 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=2

-/
#guard_msgs in
#eval IO.println (String.intercalate "\n" (batchSchedules.map CircleBaseFoldSchedule.descriptor))

/--
info: circle-p256 name=ecfft-bls381-batch-everyday80-rate2 profile=0 log_deg=22 log_inv_rate=2 fold0=4 queries=203 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=4 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-standard128-rate2 profile=1 log_deg=22 log_inv_rate=2 fold0=4 queries=266 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-everyday80-rate3 profile=0 log_deg=22 log_inv_rate=3 fold0=4 queries=132 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=3 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-standard128-rate3 profile=1 log_deg=22 log_inv_rate=3 fold0=4 queries=175 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-everyday80-rate4 profile=0 log_deg=22 log_inv_rate=4 fold0=4 queries=101 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=2 qrom_log_t=40 target_bits=80 fold_step=3 final_log=3 later_rounds=5
circle-p256 name=ecfft-bls381-batch-standard128-rate4 profile=1 log_deg=22 log_inv_rate=4 fold0=4 queries=130 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=16 qrom_log_t=64 target_bits=128 fold_step=3 final_log=3 later_rounds=5
-/
#guard_msgs in
#eval IO.println (String.intercalate "\n" (rateSchedules.map CircleBaseFoldSchedule.descriptor))

#assert_std_axioms schedules_checked batch_schedules_checked destination_batch_checked_every_size
  destination_batch_smallest_size batch_queries_tight single_parameters_fail_at_batch_size
  ed25519Batch80_qrom_sound ed25519Batch128_qrom_sound bls381Batch80_qrom_sound bls381Batch128_qrom_sound
  p256Batch80_qrom_sound p256Batch128_qrom_sound rate_schedules_checked_every_size
  rate_schedules_smallest_size rate_queries_tight

end Dsig.Crypto.EcfftSchedules
