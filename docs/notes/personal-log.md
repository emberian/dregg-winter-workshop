# What remains when the owner disconnects

## Replacing a private terminal

16 December 2026 · persvati · Chromium and native Rust · R1 Everyday80

The [last encrypted answer](conditional-inference.md) can now survive
the browser. The [reader](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/buyer-wasm/README.md#reopen-the-last-encrypted-projection)
has a private checkpoint, an independently selected worker and model,
the original prompt and a signed reply. It has no payment or submission
interface. The local supervisor can keep just the signed ciphertext for
a later handoff if the buyer disappears with both sockets open.

* `504831248`, `4aab233ad` and `d19d25478` establish the trace, private
  opening and portability laws. The Rust client checks the actual private
  prefix before opening the last answer. A review pointed out that
  quantized inputs lose the clear scale. The rolling commitment now covers
  every ordered raw activation, including projection 96, and each of
  the first 95 decoded outputs. The aggregate activities Lake build passed
  74 jobs. Cryptographic soundness and the Rust implementation of the
  specified operations remain assumptions.
* `e6a3bd3cc` exercised both sockets closing before the supervisor received
  the reply. A 10-second bounded drain completed in the private fixture,
  followed by a cold export and owner read. The full native purchase suite
  passed in 92.85 seconds. Two readers recovered the same original answer
  both at three paid ticks and at four, with one signer nonce per order.
* `184e46633` and `fafa48d3b` connect the browser to the same Rust reader.
  The first live Chrome purchase stopped before decryption with the reply
  durable. It passed in 475.14 seconds on the initial prompt-pinned build.
  The second used the strengthened trace and kept only the private query in
  the browser. It passed in 494.38 seconds including 464.28 seconds of CPU
  sketch preparation. The operator supplied the exact reply on return.
  One funding call, three paid ticks, one refundable tick, one worker
  transaction. The trace guest also read the native fixture in 13.80
  seconds including the model check. The final joined TypeScript check
  and Vite production build passed.
* With the trace guest the same virtual authenticator unlocked two clean
  browser storage origins. The pending encrypted files were 1,117 bytes
  before receipt and 20,223 bytes with the signed answer. A verified read
  retires the local session secret and keeps the signed reply exportable.
  Local deletion cannot revoke earlier exports. The whole token's session
  seed is sensitive even though this reader only opens projection 96.

These tests used disposable identities and a loopback Anvil deployment.
No public operator was upgraded. The browser still needs a surviving
checkpoint, the prompt, the same passkey PRF and a reply source. Recovery
does not resolve a worker's exposure on the last unpaid group.

## A purchase after the owner leaves

16 December 2026 · persvati · local Anvil · R1 Everyday80

The [live purchase](conditional-projection.md) now starts with a real
pending query. Before the buyer can send it, the payer places a voucher
in custody and a personal Bushel suspends the corresponding charge.
The owner process exits. The checker can park the answer. After that a
holder can exercise the exact charge without either signing key.
The [joint law](../../activities/ChargedProjection.lean) relates this
change to the worker’s external payment and the returning holder's read.

* `768d11a8d`, `00589ff27` and `3aef1ad22` replaced the interpreted lease
  programs with direct Rust and a compiled Lean decision. The kernel
  checked the recovered calls across 335 completed paths, 331 interrupted
  effects and 64 capacity cases. `ce018eccb`, `b0ccce8fa` and `02c6c22f9`
  replaced the remaining web operators. The units have not been deployed.
* `a1cb7d41e` and `bdcd7e66f` connected the authenticated form, signed
  encrypted answer, result cell, two-unit debit and actual claim. In the
  75.13 s acceptance run two fresh collectors returned the same transaction
  with one signer nonce. The payer received the unused two ticks.
  A holder recovered the same debit and payment with 102,813 bytes of
  Bushel evidence including its 303-byte independent head. Public deployment
  pins, transaction selection and access to the canonical bank are additional.
  The original custody, operator and buyer directories were gone.
  After Market changed the parked-reply representation in `2048d0edf`,
  both node charge tests and the full query-48 path passed again using
  a buyer, checker and Bushel companion rebuilt together at `1f4e35b46`.
  The second archive plus head occupied 102,822 bytes. These are observed
  sizes for individual orders, not a fixed wire size.
* The [commands](conditional-projection.md#reproduce) run on a reserved
  workshop GPU. All 53 lease tests passed across the ordinary, local chain,
  private capture and GPU invocations. The [FAEST handoff](faest-applications.md)
  in `906d39771` covered an already selected claim. The earlier
  [Res repair](../../activities/res-bushel/README.md) now runs as a Cargo
  integration with a local Live Image ML build in `1e272aec9`.

The reviews prompted two changes that affect the architecture. Recovery
checks the original evidence digest and current policy after commitment
without reloading the model. A slow model check now runs before the
per-channel lock. The registered model hash was already enforced on the
bytes loaded by `PaidModel`. The durable bank fact is the independently
checked receipt, which `eth::settled` reads even without a local settlement
marker. A retained receipt fixes a payment but cannot tell the reader
whether the refund subsequently moved or rolled back.

The experiment assumes one ordered operator journal and a separately
trusted current Bushel head. Its local class and fixed-era bootstrap,
the selected arithmetic checker, the observer clock and the bank remain
trusted. A charge can outlive an unpaid lease. The next design question
is how an owner with a shared grant spanning multiple concurrent orders
recovers a particular order’s debit and payment when the writer changes.
The single-order proof identifies the missing quantity precisely.
It needs the prior meter or an authenticated difference.

## Earlier folded call

15 December 2026 · personal · persvati · private loopback · Everyday80 Uniform

The owner hands off an authenticated Bushel checkpoint with an open tab.
A delegate can then submit a previously prepared action while the issuer,
intermediate holder, owner and approval service are offline. The node sees
the payer, payee, effective interval and operation mask. It verifies the
folded credential and two-hop delegation without enrolling the intermediate.

## Recovery contract

* Keep the [deployment](../../panzk/crates/panzk-zkvm/src/spined/delegation.rs)
  independently of the request. It includes the chain and principal keys,
  issuer, credential root and minimum epoch, registry root, root grant and
  object, signed PQTLSN declaration and the initial checkpoint digest.
  The node checks the registration and installs the requirement before
  restoring the checkpoint. The signature authenticates the terms. The
  requirement makes the evidence mandatory.
* Keep the initial checkpoint and tagged journal private. Save
  `delegation::request_id(&call)` before sending. This 50-byte locator
  binds the exact packet. It grants no access by itself. Reproving the
  same operation can produce a different packet.
* Use `Deployment::create` once. Retain its genesis head separately.
  `Deployment::open` requires the exact current head and an external
  compare-and-advance callback. The single writer syncs the request and
  advances that pin before releasing the response. If publication fails,
  it stops acknowledging mutations and leaves the frame for reconciliation.
  The test uses a separate synced file under the same temporary directory.
  It models the ordering only. Copying the whole directory can fork it.
* `Deployment::audit` opens a private copy read-only. It replays from the
  authenticated handoff, checks a known prefix, and returns the first
  matching acceptance with its original index, commitments, deltas and
  log head. The recovered statement describes authority **at execution**.
  Check the resulting journal head against independent storage before
  treating the tab, spent set and vault as current. A lost response does
  not require another submission.

## Executable evidence

From the workspace root on a workshop build host, use a private target.

```sh
DSIG_THREADS=2 RAYON_NUM_THREADS=2 CARGO_PROFILE_TEST_DEBUG=0 \
  swarm-build cargo test --offline --locked -j2 -p panzk-zkvm --lib -- \
  everyday80_folded_delegation spined::tests:: --nocapture --test-threads=1
```

The [process harness](../../panzk/crates/panzk-zkvm/src/bushel_cap_fold/tests/cold.rs)
uses test keys and local notary seats. The embedded fixture uses a test floor
for initial registration. The node accepts that starting image by digest.
The ordinary daemon retains its existing ML-DSA signature domain. The
delegated deployment uses the embedded Bushel domain throughout. Select
the deployment in Rust. The ordinary command-line loader rejects its genesis.

### Four fresh processes

All ten tests passed on persvati. The run used a 1,451-byte handoff, 7,952 bytes of public deployment inputs
plus compiled quote terms, and a 593,744-byte first signed call. The private
journal after two retries occupied 1,779,981 bytes. Proof sizes vary.

| Process | Observation |
|---|---|
| Delegate | Submitted the prepared call through TCP. Tab (7, 1) settled 350 of 1,000 at sequence 2. The credential and grant proof occupied 130,864 bytes. |
| Restarted delegate | Identical packet refused for sequence (0, 4). A fresh proof for tick 351 and sequence 2, signed for the new action but reusing approval (10, 73), failed for spent approval (0, 13). The tab remained at 350. Changed expected answer, changed grant root, old journal and stale head all stopped writer open. |
| Auditor | Received the locator in place of the call. Recovered acceptance 5 after both refusals and verified an unchanged journal. Three earlier refusals were already in the initial checkpoint. The verified leaf permitted settlement only, interval [0, 500), expiry 900. Asset 7 moved by −350 in the receipt. The payee vault balance was zero. |
| Owner | The delegate key failed to authorize the owner operation. The payer signature rolled expiry from 100 to 200 at sequence 3 with no additional settlement. |

`Audit::tab_position` reads the current tab, sequence, both vault balances
and the consumed approval IDs for the recovered action at one replayed
head. The 650 left in the tab and the 150 between tick and grant ceiling
are different bounds. Neither is a new authorization or collected money.

On a separate genesis copy, the first acceptance synced and the pin
callback failed. Submission, retry and state query returned errors.
Read-only recovery found the exact same receipt as uninterrupted execution,
including its log head, and the spent marker. The stale pin could not
reopen a writer. The copy is a fault injection, not a second settlement.

## What this leaves open

This mode fixes the clock at spine genesis era 1 and admits Bushel turns
only. It fully replays the journal on each open. It ignores companion
snapshots and does not migrate policy. A long-lived installation needs
an authenticated clock and ordered rotation. A copied history needs an
external winner for a paid consequence. [Lair publication](successor-publication.md)
and a consumer that recognizes the decision remain separate.

A CapTP introduction can remove the introducer from a path. It does not
supply the issuer snapshot, approval or newest head. This experiment
starts with the prepared packet. It does not transfer signing keys, prove
the [origin of private words](request-origin.md), or issue a new API request.
The recovered answer is a Bushel settlement receipt. For a parked tool
reply, [delivery](answer-authority.md) still needs the current handler,
owner, grant and unconsumed pending form. For [collection](authmesh-journeys.md#a-named-watcher)
the recipient still needs the applicable payment witness and unspent state.
