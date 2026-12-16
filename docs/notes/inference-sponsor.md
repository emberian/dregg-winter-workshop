# Funding and collecting a confidential Bonsai tab

The [native buyer](buy-confidential.md) makes **one public four-lamport deposit**
on Solana Devnet. Transaction fees and any initial vault rent are extra. The
[worker](confidential-operator.md) holds its own Pool5 spending credential.
A separate sponsor pays the network costs of consuming the verified voucher.
The buyer and worker each need their own wallet files to use the resulting
private notes. Neither needs the other's spending key.

The [wallet](../../dreggference/crates/dreggference-node/src/bin/inference-tab.rs)
pins native SOL, depth 12, Everyday80, the Devnet genesis, the pool
`BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc` and the frozen PayWord
key `2RZFKaLtZShjLWHon9o3vGgkQhk4tp2HV8rSKjq1AdE9`.
Check the [current offer](../../dreggference/web/src/flows/service-pins.json)
against an independently trusted release.

## What each side can see

Opcode 97 publishes the buyer's deposit address, amount, channel note
preimage and salt. The channel secret, PayWord seed and private owner
credentials stay out of the transaction. The buyer sends a grant containing
the terms, refund contact, channel secret, salt and public inclusion path to
the operator. The TLS gateway can see that grant. The grant contains no
payer seed or private wallet key. The sponsor receives a proof with encrypted
deliveries and an explicit public binding to the advertised payee. This
binding makes the operator linkable across claims.

Each verified group of 24 encrypted projections authorizes one cumulative
tick. The [mailbox](../../dreggference/crates/dreggference-node/src/bin/inference-tab.rs)
checks the live funding at admission, retains the latest verified 108-byte
voucher before acknowledging it, and rechecks the bank before preparing
a claim. Losing RPC access during a session does not interrupt voucher
verification. The supervisor limits service to 600 seconds and admission
requires 8,000 of the initial 12,000 slots remaining. Slot speed and network
availability can change. A timeout and an earned claim still race after expiry.

## Sponsor installation

Run the [sponsor](../../scripts/sponsor-inference) under a private service
account outside the HTTP server. Provision a dedicated Devnet fee payer
and preserve one durable journal per payer. The SSH alias `persvati` must
reach the worker from that account with a pinned host key and batch mode.
Use `--worker-root` for a different directory relative to its remote home.
The default is `.local/lib/dreggfi-bonsai/operator`. No private wallet or
signer is copied across SSH.

The example below reserves at most three lifetime claims in this sponsor
directory with up to 2,400,000 lamports of modeled signature charges. It is
a **signature fee ceiling**. It excludes rent for the temporary verifier
stage and permanent nullifier, and assumes a 5,000-lamport single-signature
schedule. Confirm the payer has sufficient Devnet SOL separately. The
[packet measurements](solana-payword-rpc.md#signed-d12-results) describe
local trials. Collection is much more expensive than the test purchase.

Set `PAYER_PUBLIC` and `DEVNET_PAYER` to the local sponsor's public address
and private keypair path respectively. Obtain `WORKER_OWNER` from the trusted
release. Run the initialization once with a new directory. Reuse the same
directory and journal across restarts.

```sh
umask 077
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
export SPONSOR="$HOME/.local/share/dreggfi-sponsor"
cargo build --locked -j2 -p dreggference-node --bin payword-settlement
mkdir -m 700 -p "$SPONSOR"
target/debug/payword-settlement init "$SPONSOR/book.json" "$PAYER_PUBLIC" 2400000
scripts/sponsor-inference --state "$SPONSOR" --driver target/debug/payword-settlement \
  --worker-owner "$WORKER_OWNER" --max-tabs 3 --fee-limit 2400000 --check
```

`--check` reads the worker queue and local book without enabling purchases.
The following foreground process enables automatic sponsorship. Append
`--helius` for a host with a private `~/.helius-key`. The Rust process
constructs that endpoint in memory. Keep the URL and credential out of
arguments, logs and web configuration.

```sh
scripts/sponsor-inference --state "$SPONSOR" --driver target/debug/payword-settlement \
  --worker-owner "$WORKER_OWNER" --max-tabs 3 --fee-limit 2400000 \
  --devnet-payer "$DEVNET_PAYER"
```

The sponsor advertises readiness while idle with room for another claim
and at least 800,000 uncharged signature lamports. A single job can use
more than that threshold, subject to the shared budget. It saves each
package under the commitment and resumes the same package after interruption.
It accepts only native workshop worker claims. The Rust driver verifies
the proof and memo binding, checks the actual pool and key, reconciles
previous tickets and stages, then submits a verifier crank sequence and
opcode 102. It checks the confirmed consumer signature and spend marker
before the worker receives `settled.signature`. When a cached blockhash
would reproduce an earlier signed crank, the driver waits for a new hash.
If a repeat broadcast returns `AlreadyProcessed`, the original packet
stays pending until the status check resolves. A retry never issues a
second fee ticket for that packet. Only a later heartbeat
permits another sale. A confirmed bank can roll back.

## Recovery

* The buyer records `deposit.signature` before broadcast. Its presence
  alone does not establish that the transaction landed. Check the retained
  signature and run `scripts/buy-confidential status DIR` before deciding
  whether another order is appropriate. The wallet refuses to authorize a
  replacement deposit with a new blockhash on an ambiguous retry.
* Preserve the full local state, including the buyer's `owner.prf` and
  `grant.json`, and the operator's per-lease `earned`, `payout.salt`
  and `settlement.json`. Retain the fee payer's local book and every
  sponsored package. Never restore an old book to reset the fee ceiling.
* For a stale funding opening run `inference-tab refresh DIR` on that
  wallet before retrying `grant`, `collect` or `refund`. The wallet
  checks candidate paths against Devnet and will not move a worker's
  admitted index. A competing append during deposit can shift the
  buyer's expected index. Refresh the original deposit instead of
  paying again.
* Once a claim or timeout lands, run `inference-tab proceeds DIR` with
  the relevant wallet. This checks the input marker and looks for an
  unspent private output. The worker reconstructs its earned note.
  The buyer can recover a positive remainder using the original salt
  without the worker's assistance. A fully used lease has no buyer output.
  The wallet stores the note preimage and authenticated opening in
  `proceeds.json`. This is a private Pool5 note, with no direct payment
  to a public SOL address.
* The [recovery reader](../../dreggference/crates/dreggference-node/src/bin/inference-tab/recovery.rs)
  requests up to 16 pages of 16 public paths from `/v1/sync`. The mirror
  sees page ranges. Supply a later `START_INDEX` to `proceeds` when
  more than 256 leaves separate a deposit and its close. Mirror delay,
  stale roots and missing data can prevent discovery. The RPC checks
  here are separate observations. Recheck before spending.
* If a signed upload stalls, stop the polling process and inspect the
  [sponsor journal](solana-payword-rpc.md#driver). Resume the same
  package after transient errors. For an evicted proof root the original
  core may lack support for a prefix suffix. In that case, reconcile the
  current attempt and close the stage before refreshing and reproving.
  Preserve all earlier packages and the same journal. Stage closure
  alone returns no buyer funds.

The [offline sponsor controls](../../scripts/test-sponsor-inference.py)
check deployment, recipient and mode substitutions, one-job limits and
lost acknowledgments. The Rust tests include a loopback confirmed bank
with competing D12 claim and timeout proofs. They do not submit transactions.

```sh
python3 -B scripts/test-sponsor-inference.py
DSIG_THREADS=2 RAYON_NUM_THREADS=2 cargo test --locked -j2 -p dreggference-node \
  --bin inference-tab -- --include-ignored --test-threads=1
```
