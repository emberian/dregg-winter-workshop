# What did the last projection buy?

16 December 2026 · personal · private persvati · encrypted R1 Everyday80 · local Anvil

**Keep the fourth tick conditional on the existing buyer-side result
check.** A worker can substantiate its computation even when a returning
buyer cannot recover a saved answer. Treat independently checked ciphertext
delivery as a separate offer. No change to the payment agreement was made.

## Two executions with the same worker counters

[The workspace test](../../dreggference/crates/dreggference-lease/tests/native_r1.rs) runs the native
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

In the [positive control](../../dreggference/crates/dreggference-lease/src/driver.rs), a worker
accepted all four vouchers and died after durably selecting a transaction
but before broadcast. After removal of the original private fixture, a
contract accepted an earlier three-tick voucher derived from voucher
four in a read-only `checkVoucher` call. The relay refused that valid
alternative and separately refused a wrong hash. The pinned relay broadcast once,
paid 4 × 10¹² local test wei, and a fresh retry sent nothing. The buyer
verified the result before fixture removal. This tests [delegated
collection](../../activities/README.md) after authorization.

## Reproduce

Use the [native buyer departure test](conditional-projection.md#reproduce).
The two interrupt cases count the actual signed answers, authorized tick
and recoverable result independently. The control hands off the selected
claim to a fresh relay. All three cases use a private Anvil instance.

## What the adaptor establishes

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
completion. The [native experiment](faest-applications.md) recovered a selected claim. A witness for one AES pair alone leaves
open whether the extracted key decrypts a correct, available answer.
The [existing escrow](../../dreggference/evm/script/InferenceLease.sol)
accepts worker-submitted PayWords. It cannot verify an adaptor completion.


## Two service promises

The [conditional projection](conditional-projection.md) now exercises
the ciphertext agreement at the second tick, including a lost ACK,
a valid different request, a worker-signed arithmetic fault and a change
in funding. It leaves the first 23 answers of each group exposed until
that boundary. For the original fourth tick the buyer still needs to
perform its private result check. Public replay cannot reconstruct the
session secrets or replace that check.
