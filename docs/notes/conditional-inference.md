# What did the last projection buy?

16 December 2026 · personal · private persvati · encrypted R1 Everyday80 · local Anvil

**Keep the fourth tick conditional on the existing buyer-side result
check.** A worker can substantiate its computation even when a returning
buyer cannot recover a saved answer. Treat independently checked ciphertext
delivery as a separate offer. No change to the payment agreement was made.

## Two executions with the same worker counters

[check-activity-cut](../../scripts/check-activity-cut) runs the native
confidential buyer twice. A local transport observes complete DPW1 frames.
Each worker answered 96 projections. Reply 96 had 18,113 payload bytes.
Both control connections ended with three received vouchers. Both local
contracts closed at tick three.

| Buyer killed with SIGKILL | Last authorized tick on buyer disk | Saved step 1 | New native verifier |
| --- | ---: | --- | --- |
| Reply 96 stopped at transport | 3 | absent | exited 1, missing file, no output |
| Reply 96 delivered, voucher 4 stopped at transport | 4 | present | exited 0, tokens 11751 and 13, “ Paris.” |

These were separate orders. The equality concerns the progress and
payment observations used for collection. A withholding buyer and a
disconnected one need not be distinguishable from those observations.
The first buyer could still recompute locally with the open model.
The second buyer's authorized voucher survives, but once a smaller
claim closes the lease the fourth tick cannot be collected later.

The [buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
checks each projection, runs an independent local forward pass, compares
transcripts, saves the result and then issues voucher four. The
[encrypted session](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs)
uses ephemeral state. A public replay of its arithmetic cannot decrypt an
orphaned response. A local output record also needs independent order,
lease and predecessor pins before a third party can treat it as evidence.

In the [positive control](../../scripts/check-activity-buyer), a worker
accepted all four vouchers and died after durably selecting a transaction
but before broadcast. After removal of the original private fixture, a
contract accepted an earlier three-tick voucher derived from voucher
four in a read-only `checkVoucher` call. The relay refused that valid
alternative and separately refused a wrong hash. The pinned relay broadcast once,
paid 4 × 10¹² local test wei, and a fresh retry sent nothing. The buyer
verified the result before fixture removal. This tests [delegated
collection](../../activities/README.md) after authorization.

## Reproduce

Use the [operator dependencies](eth-operator.md), cached Foundry tools,
a pinned Bonsai PTQ1 2B model, a native confidential buyer and a Vulkan
worker with its sibling `libggml-base.so.0`. Set `BUYER`, `WORKER` and
`GGUF` to the paths. Use a new mode-0700 private sketch directory or a
compatible private cache. Run on a reserved workshop GPU with loopback only.

```sh
export PRIVATE_SKETCH_DIR="$PWD/sketch"
export VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/radeon_icd.json
export DPW_STREAM_CPU_SCAN=1 DPW_FHAT_CACHE_MB=3072 DPW_WINDOW_BLOCKS=8
swarm-build taskset -c 4,5 scripts/check-activities
swarm-build taskset -c 4,5 python3 -I scripts/check-activity-buyer "$BUYER" "$WORKER" "$GGUF"
swarm-build taskset -c 4,5 python3 -I scripts/check-activity-cut "$BUYER" "$WORKER" "$GGUF"
```

The buyer control prepares the sketch. On the final run the warm control
took 13.83 s and the paired cuts took 21.70 s. SHA-256 prefixes of the actual
warm binaries were `849b0aca012d` (buyer), `c5a96b3dc77e` (worker) and
`7e97e2636aec` (GGML). The checkout's buyer and launcher were undergoing
concurrent changes. These timings cover the pinned binaries.

Independent reviews prompted checks of replay ambiguity, ticket
persistence and tick decoding. R1 permits only offset zero. Both runs
exercised the contract's 64-bit swap and shift. The channel cap is 16,
so the one-byte ACK cannot wrap in this lease. It still cannot serve
as durable independent evidence of payment.

## What FAEST would add

The [adaptor implementation](https://github.com/zama-ai/adaptor-faest)
uses standard FAEST-128f v2. The [round-three submission](https://faest.info/resources.html)
uses v3. [NIST's decision](https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8610.pdf#page=19)
advanced the base scheme for further evaluation.

* For a random block x the public key contains x and AES-128 under a
  secret k applied to x. The [v2 reduction](https://faest.info/faest-spec-v2.0.pdf#page=63)
  uses pseudorandomness of that mapping. [Key generation](https://faest.info/faest-spec-v2.0.pdf#page=56)
  excludes keys whose two low bits are both set. Thus for fixed x,
  at most three quarters of outputs have a legal witness. Replacing the
  real output by a uniform one creates false statements with appreciable
  probability. This is the basis of a soundness argument for unforgeability.
* The proof uses AES-based expansion, vector commitments, a QuickSilver
  consistency check and Fiat–Shamir. [Corollary 9.43](https://faest.info/faest-spec-v2.0.pdf#page=104)
  models the relevant hashes as quantum-accessible random oracles and
  H3 as a pseudorandom function. The concrete 128-bit variant uses
  domain-separated SHAKE128. The EM variant has separate assumptions.
* [Abe et al., Definitions 3–5 and Theorem 9](https://opencryptology.org/2026/2155.pdf#page=10)
  add extraction with presigning randomness. The vector commitment must
  hide and support straight-line extraction of committed values. The
  authors discuss transfer of quantum security on p. 21. Their explicit
  extraction bound is stated for a probabilistic polynomial-time adversary.
  Do not infer a concrete quantum bound for the entire exchange from the
  base signature. The [inner proof](https://github.com/zama-ai/adaptor-faest/blob/master/src/onizk.rs#L102-L158)
  fixes the IV input with fresh randomness. Check the scope of the base
  scheme's multi-signature estimates before reusing them here.

For **recovery**, the [Rust extractor](https://github.com/zama-ai/adaptor-faest/blob/master/src/standard.rs#L119-L240)
needs only the private 16-byte seed in the standard presignature and the
online proof from the completion. The seed must survive privately. Retain
the independently authenticated order, instance, offline commitment,
verification key, ciphertext and completion as well. Check the pair before
extraction. The extractor returns an extended witness. Pin one presignature
per uniquely encoded order and reject substitution by another valid pair.

The [published timings](https://opencryptology.org/2026/2155.pdf#page=24)
cover an AES-128 relation, with a 5,940-byte presignature and 11,912-byte
completion. We did not run FAEST. A witness for one AES pair alone leaves
open whether the extracted key decrypts a correct, available answer.
The [existing escrow](../../dreggference/evm/script/InferenceLease.sol)
accepts worker-submitted PayWords. It cannot verify an adaptor completion.

## Experiment to distinguish the two service promises

Start at projection 24 with a separately negotiated ciphertext service.
The buyer signs a mandate for the exact request, accepted prefix, worker,
matrix, geometry, session, model, price, expiry and funded lease. Today's
fresh QAUTH key and zero per-query fee carry no such payment authority.
Before forwarding the request, require an independently trusted deputy
to acknowledge custody of the exact next voucher. Persist an unresolved
decision before the worker can close at a lower tick on disconnect.

Require the deputy to authenticate the packet, [recompute the R1 answer
at offset zero](../../dreggference/crates/dreggference-node/src/stream_dispute/packed_replay.rs)
and durably publish the retrievable bytes before releasing that voucher.
Try a valid different request, a worker-signed incorrect answer, and a
crash on each side of publication. Require a deadline and a unique final
decision before claim selection. This still leaves exposure on the first
23 answers and requires trust in custody, release and availability.

For the original fourth tick, require either a surviving buyer verifier
or durable evidence of its completed check. A changed agreement could
allow prior private staging of a locally computed result plus a receipt
for encrypted service. Test both agreements against the two cuts above.
