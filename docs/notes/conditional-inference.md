# What did the last projection buy?

16 December 2026 · personal · private persvati · encrypted R1 Everyday80 · local Anvil

**Keep the fourth tick conditional on the existing buyer-side result
check.** A worker can substantiate its computation even when a returning
buyer cannot recover a saved answer. Treat independently checked ciphertext
delivery as a separate offer. No change to the payment agreement was made.

## Return after the original tab disappears

The [private reader](../../dreggference/crates/dreggference-node/examples/conditional/private_resume.rs)
now opens the signed 96th reply for an interrupted single-token order.
The buyer persists a 532-byte private record before transmitting the
query. It contains the original query authorization, worker and channel
pins, request digest, deadline, private trace commitment and a 32-byte
session seed. That seed can expose the whole token session. It must stay
with the owner. The operator can retain the 19,031-byte signed ciphertext
reply without receiving the seed, original prompt or payment authority.

The first 95 projections are adaptive. Recomputing their activations
produces the right input only if the earlier decoder history agrees.
The buyer commits to the prompt token IDs, then to each actual input and
opened output in order, ending at the input of projection 96. Each
frame includes its step, direction, length and the exact floating-point
bits. A digest of the encrypted integers would lose the clear scale.
The cold decoder checks the whole trace before it opens the answer.
It rebuilds the exact query and key-switch upload, checks worker and
query signatures, runs fresh verification probes, decrypts, and checks
the result bit for bit against the pinned model. The decrypted projection
enters the decoder. The program has no operation to submit another query,
open a lease or issue a voucher.

[PrivateTrace.accepted96](../../activities/PrivateTrace.lean) derives
agreement with the live prefix and the resulting token, or identifies a
collision in the actual trace frames, owner record or selected reply.
[PrivateContinuation](../../activities/PrivateContinuation.lean) distinguishes
a verified answer from evidence identifying one exact response. A reply
the owner never saw can still verify against the original pending query.
A previously observed packet requires the owner's prior reply digest.
The [audit](../../activities/PrivateContinuationAudit.lean) relates
this read to either three or four ticks on the confirmed channel.
Correct cryptography, authenticated storage, the public bank observation,
and implementation of the modeled decoder are host obligations.

### What to carry

In **Compute → Local orders**, unlock the buyer passkey and select the
interrupted order. Load the same model and enter the original prompt.
Choose **Recover answer**. If the original tab vanished before saving the
answer, attach the worker's signed file. The browser deletes the pending
query and arrival in the same transaction that stores the recovered
result and retains the encrypted signed reply for **Save signed reply**.
It does not advance the payment counters.

The [portable file](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/buyer/portable.ts) is
encrypted under a separate key derived from the buyer passkey. The
following sizes are observations from one order on persvati.

| Recovery material | Bytes | What else has to survive |
| --- | ---: | --- |
| Encrypted export before saving the answer | 1,117 | Another source of a valid signed reply |
| Encrypted export with the answer | 20,223 | No answer service |
| Signed answer supplied separately | 19,031 | The owner's private checkpoint |

Either encrypted export requires the same passkey PRF, the original
prompt and the pinned software, service and model. The file contains
neither wallet authority nor payment vouchers. Reopening it on a second
device is read-only. The [Chrome test](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/scripts/buyer-portable-check.mjs)
used two independent storage origins on the same relying-party hostname
with one test authenticator. Physical passkey synchronization was not
tested. **Forget private query** leaves payment history intact. It cannot
revoke an already exported copy. The [portable-answer laws](../../activities/PortableAnswer.lean)
give the exact availability condition for omitting the reply and show
why an archive promising the original evidence must distinguish all
acceptable signed packets.

## Two executions with the same worker counters

[The workspace test](../../dreggference/crates/dreggference-lease/tests/native_r1.rs) runs the native
confidential buyer twice. A local transport observes complete DPW1 frames.
Each worker answered 96 projections. The transport saw the original signed response in both cases.
Both control connections ended with three received vouchers. Both local
contracts closed at tick three.

| Buyer killed with SIGKILL | Last authorized tick on buyer disk | Saved step 1 | Ordinary saved-result check |
| --- | ---: | --- | --- |
| Query 96 held at the bridge before forwarding | 3 | absent | exited 1, missing file, no output |
| Reply 96 delivered, voucher 4 stopped at transport | 4 | present | exited 0, tokens 11751 and 13, “ Paris.” |

These were separate orders. The equality concerns the progress and
payment observations used for collection. A withholding buyer and a
disconnected one need not be distinguishable from those observations.
After the interruption, independent cold readers reopened the original encrypted answer twice in each order. The check also compared the full transcript tip with the live buyer whenever it had saved one.
The second buyer's authorized voucher survives, but once a smaller
claim closes the lease the fourth tick cannot be collected later.

The [buyer](../../dreggference/crates/dreggference-node/examples/confidential_buyer.rs)
checks each projection, runs an independent local forward pass, compares
transcripts, saves the result and then issues voucher four. The
[encrypted session](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs)
uses ephemeral state unless the buyer opts into this private checkpoint. A public replay of its arithmetic cannot decrypt an orphaned response. A local output record also needs independent order,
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

For native interoperability, set `DWW_TEST_OWNER_EXPORT` to the absolute
path of a new directory when running the test. This writes synthetic
**unsealed** owner records under mode 0700, with mode 0600 files. Keep
them off Git and private to the test host. The browser stores its records
under passkey encryption. In a built `dreggference/web` checkout, run

```sh
node scripts/buyer-continuation-check.mjs "$DWW_TEST_OWNER_EXPORT" "$DREGG_BONSAI_2B_GGUF"
node scripts/buyer-portable-check.mjs "$DWW_TEST_OWNER_EXPORT" "$DREGG_BONSAI_2B_GGUF"
```

See the [WASM build and live Chrome cases](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/buyer-wasm/README.md#reopen-the-last-encrypted-projection).
For a private loopback operator, `supervisor serve --keep-final-reply`
enables a bounded drain of the outstanding final answer if the browser
drops both sockets. With `ROOT` the operator directory and lower-case
hex references supplied by the owner, an operator can retrieve the file
after restart using

```sh
supervisor answer --root "$ROOT" --channel "$CHANNEL" --request "$REQUEST_SHA256" --output "$NEW_FILE"
```

The destination must be a new file in a private directory. This facility
is disabled by default. There is no public retrieval endpoint. Availability
depends on the pending request having actually reached a surviving worker
or bridge and at least one copy of the signed reply remaining available.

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
