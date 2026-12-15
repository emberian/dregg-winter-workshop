# Two private bit tables on the WHIR EVM verifier

The bivariate parity proposal would spend **392,540 proof bytes and 18,429,528
execution gas** on two independent WHIR openings in this configuration.
The late table has under 5% as many live bits as the primary table, yet adds
72% to its proof size. Both schedules pay for hundreds of authenticated
queries. Reducing the number of late bits alone has limited leverage.

The [benchmark](../../dsig-v2/crates/dsig-whir/examples/whir_capacity.rs)
uses one prime-field scalar per bit, one random Ext5 MLE claim per table,
and the WHIR ZK mode. It fills all 2²⁰ primary cells and zero-pads 49,152
late bits to 2¹⁶ cells. Fixed seeds make the fixtures reproducible and are
unsafe for secrets. Each proof binds its own statement. The two openings
do not enforce bitness, padding, parity, wiring, commitment order or a
shared transcript. A private protocol also needs to account for the
evaluation values disclosed by these openings.

## Measurements

One run on Apple M2 Max, optimized Cargo test profile. Peak resident memory
for the prover process was 509 MB with the tables processed sequentially.
Proving includes commitment, evaluation and opening. Verification times are
for the Rust verifier on in-memory proofs. The 20-bit grinding work can
vary with the instance.

| Table | Commit ms | Eval + open ms | Prove ms | Verify ms | Proof B | ABI B |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 504.58 | 1,225.04 | 1,729.62 | 2.616 | 228,288 | 228,420 |
| Late | 45.30 | 270.58 | 315.88 | 2.268 | 164,252 | 164,388 |
| Sum | 549.88 | 1,495.62 | 2,045.50 | 4.885 | 392,540 | 392,808 |

Foundry ran the [Lean verifier](../../dreggference/lean/Dreggference/Evm/WhirKeccakVerifier.lean)
compiled with both custom schedules in one 22,015-byte runtime. Both
`verifyReceipt` calls accepted and both reverted when the statements root
changed. Execution gas measures the external call. The last column models
a standalone transaction per opening as 21,000 + max(execution + calldata,
calldata floor), excluding deployment and any application wrapper.

| Table | Execution | Calldata | Floor | Standalone gas |
|---|---:|---:|---:|---:|
| Primary | 10,533,856 | 3,639,528 | 9,098,820 | 14,194,384 |
| Late | 7,895,672 | 2,617,932 | 6,544,830 | 10,534,604 |
| Sum | 18,429,528 | 6,257,460 | 15,643,650 | 24,728,988 |

## Security limits

The pinned EVM schedules lack a 2²⁰ ZK profile. These custom Johnson
schedules use the EVM `Qrom128` target, 20 grinding bits, initial log
domain n + 4, shrinking by one each round, and folds of four then threes.
The primary queries are [127, 72, 56, 46, 39] and the late queries are
[126, 72, 56, 46]. These choices bound memory and fit the verifier.

**Standard128 remains unestablished.** The [calculator](../../dsig-v2/crates/dsig-whir/src/schedule.rs)
reports 264.429 and 264.438 RBR bits, giving 128.084 and 128.093 QROM bits
at 2⁶⁴ queries **assuming 400-bit Merkle digests**. The [EVM mode](../../dsig-v2/crates/dsig-whir/src/merkle.rs)
uses Keccak-256. Substituting 256 into that calculator's Merkle term gives
256 − 12.640 − 3 × 64 − 0.023 = 51.337 bits of bound after rounding slack.
This illustrates the gap in the bound and gives no attack estimate.
Even under the 400-bit assumption, a union bound on two openings spends
about one additional bit before accounting for the surrounding argument.

## Reproduce

From the repository root with the Lean verifier built and Foundry installed,
run `scripts/whir-capacity.sh`. The [script](../../scripts/whir-capacity.sh)
checks the Rust proofs, Lean schedule bounds and descriptor digests, then
runs the EVM tests in a fresh temporary directory. The script removes its
own directory on exit. Pass `--keep-output` to retain it for inspection,
including after a failed run. A second run reproduced the byte counts and gas.

The honest fixture must return true. The changed statements root must
produce a false Boolean result or a recognized WHIR transcript error.
Empty or malformed output and unrelated reverts fail the control.

## What survives implementation tuning?

The original two Keccak proofs contain 212,192 bytes of Merkle siblings,
174,440 bytes of sampled field elements and salts, and 5,908 bytes for
everything else, including the statement. Making the arithmetic free
leaves all those bytes. Making the paths free still leaves 180,348 bytes.

We tried changing the folds, holding the initial domain sizes, test seeds,
JohnsonLinear calculator target and 20-bit grinding fixed. For q independent
draws the expected occupied prefix count at depth d is
L(d) = 2^d (1 − (1 − 2^−d)^q). Charge 32 bytes per missing child,
2 L(d−1) − L(d), and one full opening record per distinct leaf. Add the
statement and exact fixed fields. Search up to eight rounds with initial
fold 4 or 5, subsequent folds 2 or 3 and log domain decreasing by one
each round. The Lean profile check and actual verification follow selection.
This minimizes modeled bytes within the tested family. Gas and time can
move in different directions.

| EVM capacity test | Actual combined bytes | Combined execution gas before query search change |
|---|---:|---:|
| Original 20 + 16 | 392,540 | 18,429,528 |
| Tune folds at four extra domain bits | 378,388 | 18,168,019 |
| Tune folds at five extra domain bits | 367,048 | 16,620,479 |
| Bridge-sized 20 + 15, four extra bits | 360,200 | 17,505,805 |

The last row changes inputs too. It zero-pads 584,320 and 31,684 random
bits separately, using folds [5,3,3,2,3] and [5,3,3]. The PCS adds its own
blind cells. These are still synthetic MLEs. With the new Lean query
search the last row costs 16,837,765 execution gas for the same bytes.
All execution totals here sum two calls, excluding transaction charges.

Giving only the smaller table a fifth extra domain bit retained its
[5,3,3] folds and reduced queries from [130,64,51] to [102,56,46].
With the revised Lean search, the two proofs took 223,008 + 122,752 =
**345,760 bytes** and 10,044,975 + 5,664,986 = **15,709,961 execution gas**.
Two modeled standalone transactions cost 21,263,757 gas. The two prover
times were 1.437 s and 182 ms on one run. This profile still uses 32-byte
digests and has the assurance qualification above.

## Native 400-bit comparison

[bridge_pair.rs](../../dsig-v2/crates/dsig-whir/examples/bridge_pair.rs)
runs the same two private table sizes and one evaluation per table under
native TurboSHAKE400, with separate and staggered verification. It uses
the same inputs and claims for both strategies. The staggered planner
chooses its own folds. It folds the primary down to meet the secondary
and shares the subsequent rounds. Both paths pass, and changing the late
claim fails. We include both commitments and exclude the common claims.

| Strategy | Bytes | Prove | Verify |
|---|---:|---:|---:|
| Separate | 453,108 | 2.639 s | 3.21 ms |
| Staggered | 345,457 | 2.466 s | 4.67 ms |

These are single-run timings excluding setup and point construction.
Grinding and machine load affect timing. The **107,651-byte** saving
includes both schedule selection and shared rounds. The paired opening
still contains 226,600 bytes of siblings, 121,750 in the two initial
trees alone. The calculator reports 128.128 QROM bits for the pair.
Separate schedules report 128.087 and 128.038 individually, before
composition. These are opening estimates only. No native-to-EVM gas
inference follows.

```sh
WHIR_TUNE=4 scripts/whir-capacity.sh
WHIR_TUNE=5 scripts/whir-capacity.sh
WHIR_BRIDGE=1 WHIR_TUNE=4 scripts/whir-capacity.sh
WHIR_BRIDGE=1 WHIR_TUNE=4 WHIR_TUNE_LATE=5 scripts/whir-capacity.sh
DSIG_THREADS=2 cargo run --locked --offline --profile test -j2 -p dsig-whir --example bridge_pair
```

## Which profile to compare with SEAL?

[SEAL's P100T budget](seal-budgets.md) has 105.67 bits in the weakest
classical term and 104.72 after adding errors. Johnson106 with 22 grinding
bits is a useful comparator for individual classical terms. Matching
one term does not match the composed protocol. The native Everyday80
setting instead budgets quantum oracle queries.

Vary the target with the same synthetic 584,320 and 31,684 active bits,
same domain sizes (24 and 20 log points), Keccak-256, byte-oriented fold
search and revised Lean query sampler. No PIOP, bridge constraints, vault
work or proof of full security is included.

| Schedule | Combined bytes | Execution gas | Modeled gas for two transactions |
|---|---:|---:|---:|
| Johnson106 | 132,384 | 6,033,772 | 8,187,052 |
| Johnson128 | 164,104 | 7,410,733 | 10,069,565 |
| Qrom128 requested | 345,760 | 15,709,961 | 21,263,757 |

For Johnson106 we measured 84,800 + 47,584 bytes. The two scheduled
round bounds are 106.952 and 106.845 bits. For Johnson128 these are
129.844 and 128.307. The digest caveat for Qrom128 remains. The proof
format and hash width are identical across rows. The profile-dependent
fold choices, query counts and grinding budget change.

On the native 400-bit route, Everyday80 gave 284,406 bytes separately
and 217,073 paired, including 143,800 sibling bytes in the pair.
The pair calculator reports 169.754 round bits and 81.409 residual
bits at 2^40 quantum queries. At 2^64 queries it reports 33.409.
The Standard128 pair above uses the larger query budget.

```sh
for tier in Johnson106 Johnson128 Qrom128; do
  WHIR_TIER=$tier WHIR_BRIDGE=1 WHIR_TUNE=4 WHIR_TUNE_LATE=5 scripts/whir-capacity.sh
done
DSIG_THREADS=2 cargo run --locked --offline --profile test -j2 -p dsig-whir --example bridge_pair -- Everyday80
```
