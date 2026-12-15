# What remains when the owner disconnects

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
