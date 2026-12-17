# One customer command on running encrypted services

Private Linux pilot · 16 December 2026 · hbox and persvati · pinned
Ternary Bonsai 2B PTQ1 · R1 Everyday80 · local D12 test assets

**Run the roles first, then submit one order.** The buyer discovers
two enrolled operators. The operators admit the encrypted work, retain
their own vouchers, submit their own claims and reconcile the funding
host's decisions. The customer no longer needs to invoke a payout,
supply a terminal pin or choose a replacement. The old
[compact experiment](compute-host-compact.md) remains useful for
cutting the protocol at specific transitions.

## Run an existing installation

```sh
umask 077
scripts/compute-service buy "$BUYER" trial-1 --prompt input.txt
scripts/compute-service buy "$BUYER" trial-1
```

The second command reopens the same order. Use a different name to buy
again. An order belongs to a buyer state directory, not to whoever
knows a name. Use `--ids ids.json` for exact input tokens. Omitting
input on a new order selects the five-token sample. The contract buys
one continuation after local prefill. The result includes token IDs,
worker earnings and the path of the private answer. For custom prompts
keep the independent digest and [offline verification inputs](compute-prompts.md).
Never publish the order directory or diagnostic logs.

## Private bootstrap

Use the [native setup](compute-automatic.md#configure-once) with a
current journal-capable worker and rebuilt market-node and private_purchase.
Use Python 3.11+, OpenSSL 3 and the Python cryptography library.
Both operator machines need their own copy of the pinned GGUF, a worker
at DPW_LIVE_WORKER_BIN, PRIVATE_PURCHASE and MARKET_NODE. The buyer
needs the model, PRIVATE_BUYER, PRIVATE_PURCHASE, PRIVATE_SKETCH_DIR
and MARKET_NODE. The host needs MARKET_NODE. Supply absolute paths.
The buyer and ordered funding host use separate processes on the same
machine. The host can read the buyer's orders directory. Each operator
can be on a different machine.

The following commands run on the corresponding machine. Use fresh paths
and private IPv4 addresses. The buyer address in its card is metadata.
It connects outbound. The sample uses 43 on hbox and 45 on persvati.

```sh
scripts/compute-service init "$HOST" host --host "$HOST_IP" --port 33671 >host.json
scripts/compute-service init "$BUYER" buyer --host "$HOST_IP" --port 33672 >buyer.json

# On each operator separately, using its own trusted input descriptor.
mkdir -m700 "$HEAD"
scripts/compute-service init "$OP" "$ID" --host "$OP_IP" --port 33673 --head "$HEAD" <"$UNLOCK"
```

Use 32 independently random bytes for each operator's unlock input.
The pilot stores them only in private test tmpfs for its own lifetime.
Keep the rollback head separate from the encrypted store. Neither
the unlock secret nor this head belongs in the public enrollment.
Exchange only the public cards via an independently trusted bootstrap
channel. Pin the identity of each role out of band. The operator command
also writes its public card to `$OP/public.json`. Call those cards
43.json and 45.json at the issuer.

```sh
scripts/compute-service enroll "$HOST" buyer.json 43.json 45.json --epoch 1 --ttl 1200
scripts/compute-service enroll "$BUYER" host.json
scripts/compute-service enroll "$OP" buyer.json host.json

# Start the host, then each long-running operator.
scripts/compute-service host "$HOST" --orders "$BUYER/orders"
scripts/compute-service operator "$OP" --head "$HEAD" <"$UNLOCK"

# On the host, deliberately extend admission with a greater epoch.
scripts/compute-service renew "$HOST" --epoch 2 --ttl 1200
```

Order expiry and directory expiry are separate. The latter is a genuine
wall-clock gate on new admissions. The operator refreshes its signed
roster before reservation, opening and activation. Expiry never erases
a voucher or the buyer's historical replay authority. The blockchain
slot, pricing, auction and payout destination are still workshop fixtures.

## Decisions on the live path

* [Discovery](compute-discovery.md) binds endpoints, TLS certificates,
  signing identities, wallets, model and profile. The
  [transport](compute-service-link.md) uses pinned mutual TLS over the
  private LAN. The signer and DPW streams are separate, with no SSH
  forwarding. The [activation protocol](compute-link.md) additionally
  checks a fresh challenge against the actual held channel.
* The operator issues its own [funding challenge](compute-service-observer.md)
  before launching a worker. A second challenge binds the exact locally
  retained voucher to the final decision before collection. A third checks
  the first spend against the wallet terminal. Missing evidence means wait.
  The witness verifies the ordered snapshot and retained history. The
  native payout verifier checks the signatures and proofs. The witness
  is a separately keyed process role within the host's trust domain.
* The operator maintains one serialized signing and payout seat.
  Operator TLS identity, signing credentials, wallet, grants, earned
  vouchers and withdrawal attempts are sealed in an
  [authenticated vault](compute-service-vault.md). The signer checkpoint
  must complete before a state-changing reply leaves the service.
  The public-leaf admission journal remains durable outside tmpfs.
* The wallet's prepare phase writes the exact signed intent without
  submitting. The supervisor seals that generation first. Submit can
  only use an already verified matching intent. A changed predecessor
  requires a new preparation. On restart an already committed effect
  returns its original receipt from the prepare call. There is no second
  submit. Failure to seal prevents new acknowledgements and automatic
  rollback.
* The supervisor watches progress through the operator lock. After
  90 seconds without progress it sends TERM, then escalates after five
  seconds. Recovery is bounded to four child launches. The parent owns
  temporary-directory cleanup, the unlock input and process-group
  teardown. This protects against child death. Failure of the supervisor,
  machine or independent head needs separate recovery.
* Both operators are long-lived services. Compute processes are fresh
  per activation. A single worker can serve multiple orders sequentially.
  This does not test concurrent GPU tenants or a shared warm device cache.

## What distinguishes this from a scripted purchase

The [network rehearsal](../../scripts/check-service-network) uses SSH
only for test provisioning, process lifecycle and customer commands.
There are no SSH forwards. The supervisor neither chooses a successor
nor issues any wallet command. The discovery, observation and operator
streams run over the private LAN. Native compact payout uses iroh.
The host starts the appropriate ledger endpoint on demand. The trusted
issuer and witness share the funding host. The separately keyed witness checks funded history. The host still
controls the history and both trust roots.

Use two private hosts with the setup above. The config files are trusted
shell files on their respective machines, exporting the variables in
[the previous host guide](compute-host-compact.md) and WORKSHOP_ROOT.
The test creates disposable per-host credentials and a separate tmpfs
unlock file for each operator. This test bootstrap does not provide
hardware isolation. Use short owner-only paths. The test leaves the
order records private for inspection. The test-only unlock files will
not survive reboot.

```sh
scripts/check-service-network "$HBOX_CONFIG" "$PERSVATI_CONFIG" "$HBOX_IP" "$PERSVATI_IP"
```

### Review the result by changing one fact at a time

| Observation | Forbidden shortcut | What the test requires |
|---|---|---|
| The operator dies after the wallet commits but before its parent learns the reply | Assume no spend and create a fresh candidate | Restore the sealed intent and recover exactly the same terminal digest. Only two history entries, including funding. |
| A compute process dies after one voucher | Pay every answered projection or start over | Retain the first group's two units, activate the remaining three groups for six, independently replay the result. |
| A customer submits a competing command for the same order | Fund twice or open two sessions | Refuse while the first owns it. A subsequent exact replay must leave the head unchanged. |
| The discovery roster expires | Treat the old route as still eligible or discard accepted orders | Decline a new purchase before creating a ledger. Replay a completed order with every service offline. |
| A vault write fails | Return a signer ACK or submit from an unsealed tree | Stop, withhold the effect and require durable recovery. |
| A monitor hangs instead of exiting | Count process existence as health | A stalled child ignoring TERM is killed. Periodic monitor progress keeps a healthy child alive. |

The fault wrapper intercepts a real withdrawal response and signals the
operator child through a PID descriptor. The encrypted worker interruption
is timed from the test worker log. The harness checks the identity of the
live process and its private journal before signaling it. It is the number
of verified receipts on the buyer that determines actual progress.

The following checks need no external services. Enable the optional native
custody and observed-ledger tests by exporting PRIVATE_PURCHASE and
DREGG_OBSERVER_FIXTURE, pointing to a finished private compact order.

```sh
PYTHONPATH=scripts python3 -m unittest discover -s scripts/compute_service -t scripts
scripts/compute-service-link-test
scripts/compute-link-test
```

## Evidence from the second rehearsal

[Aggregate record](compute-service-runs.json) · pinned Bonsai 2B PTQ1 ·
R1 Everyday80 · local D12 · hbox and persvati · two CPU threads per
heavy role. The operator child restored its vault after SIGKILL and
recovered the terminal digest saved by the test wallet. Its supervisor
then served three more purchases. A separate SIGKILL of the hbox compute
process ended at 30 verified answers, one paid group. Persvati obtained
a fresh observation of its funding, restarted at projection 25, and
finished 72 projections. Six answers were repeated. Both wallets
collected automatically, two and six, and the buyer confirmed 132
remaining. The independently replayed selection was 11751 → 13.
The remote worker reported 146 frames, 1,759,304 bytes in and 3,335,369
out, before TLS and adapter overhead.

Two additional orders under the same customer identity used exact token
IDs and UTF-8 respectively. They took 16.38 s and 17.45 s, with offline
order reconstruction taking 1.95 s and 2.47 s on repeat submission.
The independent reader checked distinct channels, nullifiers, balance
deltas and settled receipts. The concurrent duplicate and two changed
inputs failed. After issuing an epoch with a one-second lifetime, the
test waited for expiry and confirmed no ledger was created for the
refused purchase. It stopped all daemons and replayed the prior failover
result. These are individual observations, not throughput percentiles.

Two fresh four-order rehearsals passed. In addition 39 service tests,
10 TLS controls and 13 activation tests passed on Linux. The watchdog
hang and storage failure tests use controlled processes and injected
failures. The receipt-loss and compute-death tests use actual orders.
The buyer and operator controllers used scoped Rust builds with compatible
warm dependencies. This was not a clean-install rehearsal.

Independent reviews motivated the monitor-progress deadline, rejection
of any unsealed signer state, explicit submission barrier and the
post-commit operator crash. One proposed missing-pin defect was checked
against the format. The last word of market-head is its checksum. The
lookup correctly skips it, and the observer verifies it under lock.

## Boundaries

Keep this profile on a private network. The issuer and witness, the first
operator and customer are administered on hbox. TLS uses classical keys.
Public identity provenance, operator revocation under partition, finality,
live fees and remote wallet destinations are untested. The host locates
orders by walking its local directory and limits active payout peers to
16. An idle peer can be reclaimed on a later request. The encrypted vault
is bounded and rewrites its snapshot. Proof cache retention still needs
a production quota and reclamation policy. Operator credentials are
plaintext in active memory. Root, swap and simultaneous rollback of the
store and its independent head remain trusted. A pre-voucher failure can
leave an issued lease pending. The initial packaging failure demonstrated
this. Keep that order for reconciliation, never automatically debit again.
