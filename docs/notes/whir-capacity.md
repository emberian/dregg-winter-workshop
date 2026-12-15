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
runs the EVM tests in a fresh temporary directory. It prints the directory
for inspection. A second run reproduced the byte counts and gas.
