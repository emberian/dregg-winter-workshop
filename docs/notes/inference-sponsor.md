# Funding and collecting a confidential Bonsai tab

**Retired, 2026-12-22.** The Solana Devnet pool that this pays from is closed ([record](devnet-reclaim-2026-12-22.md)) and no worker serves it.

The [native buyer](buy-confidential.md) makes **one public deposit per lease**
on Solana Devnet. A lease reserves one to four paid tokens at four lamports
each. Transaction fees and any initial vault rent are extra. The
[worker](confidential-operator.md) holds its own Pool5 spending credential.
A separate sponsor pays the network costs of consuming the verified voucher.
The buyer and worker each need their own wallet files to use the resulting
private notes. Neither needs the other's spending key.

The [wallet](../../dreggference/crates/dreggference-node/src/bin/inference-tab.rs)
pins native SOL, depth 12, Everyday80, the Devnet genesis, the pool
`BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc` and the frozen PayWord
key `2RZFKaLtZShjLWHon9o3vGgkQhk4tp2HV8rSKjq1AdE9`.
Check the [current offer](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/flows/service-pins.json)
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

A token has 96 encrypted projections. Each verified group of 24 earns one
cumulative tick worth one lamport. A new operator's `deployment.json` permits
up to 16 ticks. The wallet commits the actual length of **this** lease in the
hash chain and funded note, even when the operator could serve more.
`inference-tab fund DIR --devnet-payer KEYPAIR --max-lamports 12 --tokens 3`
reserves 12 ticks. Omitting `--tokens` retains the previous one-token
behavior. Older four-tick lease files remain readable.

| Reserved tokens | Funded lamports | Last accepted tick | Worker earns | Buyer recovers |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 4 | 4 | 0 |
| 2 | 8 | 0 | 0 | 8 at timeout |
| 3 | 12 | 8 | 8 | 4 |
| 4 | 16 | 5 | 5 | 11 |

A connection can end partway through a token. The last durable voucher
covers every accepted group so far, including work on an unfinished token.
A single close proof pays the worker and returns any unused balance.
The [mailbox](../../dreggference/crates/dreggference-node/src/bin/inference-tab.rs)
checks the live funding at admission, retains the latest verified 108-byte
voucher before acknowledging it, and rechecks the bank before preparing
a claim. Losing RPC access during a session does not interrupt voucher
verification. The supervisor limits service to 600 seconds and admission
requires 8,000 of the initial 12,000 slots remaining. Slot speed and network
availability can change. A timeout and an earned claim still race after expiry.

## Sponsor installation

The sponsor is `payword-settlement sponsor` in
[dreggference-node](../../dreggference/crates/dreggference-node/src/bin/payword-settlement/sponsor.rs).
Run it under a private service account outside any web server, beside a
dedicated Devnet fee payer, with one durable book per payer. It reaches the
worker's supervisor over HTTP on the private network and signs every
request with the fee payer's key. No wallet, signer or journal leaves
either host, and the sponsor writes nothing on the worker host.

The example below reserves at most three lifetime claims in this sponsor
directory with up to 2,400,000 lamports of modeled signature charges. It is
a **signature fee ceiling**. It excludes rent for the temporary verifier
stage and permanent nullifier, and assumes a 5,000-lamport single-signature
schedule. Confirm the payer has sufficient Devnet SOL separately. The
[packet measurements](solana-payword-rpc.md#signed-d12-results) describe
local trials. Collection is much more expensive than the test purchase.

Set `PAYER_PUBLIC` and `DEVNET_PAYER` to the local sponsor's public address
and private keypair path respectively, `WORKER` to the supervisor's private
URL and `WORKER_OWNER` to the public owner from the trusted release. Run the
initialization once with a new directory. Reuse the same directory and book
across restarts.

```sh
umask 077
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
export SPONSOR="$HOME/.local/share/dreggfi-sponsor"
cargo build --locked -j2 -p dreggference-node --bin payword-settlement
mkdir -m 700 -p "$SPONSOR"
target/debug/payword-settlement init "$SPONSOR/book.json" "$PAYER_PUBLIC" 2400000
target/debug/payword-settlement sponsor --worker "$WORKER" --state "$SPONSOR" \
  --worker-owner "$WORKER_OWNER" --max-tabs 3 --fee-limit 2400000 \
  --devnet-payer "$DEVNET_PAYER" --check
```

The first line printed is `Fee payer key HEX`. The operator pins that value
as `sponsor_key` in the worker's `operator/deployment.json`. `$WORKER` is
the worker's sponsor port as the sponsor reaches it,
`http://127.0.0.1:47926` on one host (for two hosts see "Reaching a worker"
in [fi-operations](fi-operations.md), a record of the retired demo's bridge, and the module documentation of
[the supervisor's Solana adapter](../../dreggference/crates/dreggference-lease/src/bin/supervisor/solana.rs)).
Until then the supervisor refuses the sponsor. `--check` then lists the
worker's prepared claims and the local book without stating capacity or
signing a transaction. Without `--check` the same command runs the sponsor.
Use `--helius` for a host with a private `~/.helius-key`, or `--rpc-url`.
The Rust process constructs the Helius endpoint in memory. Keep the URL and
credential out of arguments, logs and web configuration.

Every request carries an Ed25519 signature by the fee payer over the route
and the exact body, which names a nonce the supervisor issued in the last
minute and accepts once. An idle poll states whether the sponsor can take
another claim: it can while it holds fewer than `--max-tabs` lifetime claims
and at least 800,000 uncharged signature lamports remain. The supervisor
sells only within a minute of such a statement, and only after the last
claim it recorded as settled. A single job can use more than that
threshold, subject to the shared budget. One lease consumes one claim
regardless of how many tokens it covered.

The sponsor names each claim by the SHA-256 of its package, checks the
bytes against that name, and accepts only a worker collection in the
workshop deployment that pays the pinned owner, never a timeout refund.
It saves the package before signing and resumes the same package after an
interruption, even while the worker host is unreachable. The settlement
path verifies the proof and memo binding, checks the actual pool and key,
reconciles previous tickets and stages, then submits a verifier crank
sequence and opcode 102. When a cached blockhash would reproduce an earlier
signed crank, the driver waits for a new hash. If a repeat broadcast returns
`AlreadyProcessed`, the original packet stays pending until the status check
resolves. A retry never issues a second fee ticket for that packet.

The sponsor then reports the consuming signature. The supervisor does not
take the report as payment. It runs `inference-tab inspect` on the lease,
which reads the lease's spend marker and its transaction history from the
worker's own RPC at `confirmed` commitment, and records
`settled.signature` only when that history holds an executed worker
collection under the reported signature. Until then the sponsor repeats
the report on each poll. A confirmed bank can roll back.

## Recovery

* The buyer records `deposit.signature` before broadcast. Its presence
  alone does not establish that the transaction landed. Check the retained
  signature and run `buy-confidential status DIR` before deciding
  whether another order is appropriate. The wallet refuses to authorize a
  replacement deposit with a new blockhash on an ambiguous retry.
* Run `inference-tab inspect DIR` for one lease. A `live` or `expired`
  result comes from a confirmed, unspent, backed opening. A matching
  program-owned marker and successful opcode 102 in that slot establish
  `paid`, `partial` or `refunded`. The wallet reconstructs the buyer's
  exact refund commitment to count ticks. A marker without usable transaction
  history returns `spent_unknown`. The RPC can prune history, and inspection
  considers at most 16 signatures for that marker. On longer orders inspect
  each lease independently. These amounts describe settlement, not whether
  the recipient has since spent the resulting note.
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
  unspent private output. If the worker has no `payout.salt`, the same
  command verifies the original `settlement.json` and opens the encrypted
  worker delivery under local custody. It checks the recovered note against
  the proved output commitment and the retained earned tick before saving
  the missing salt. This works for a full settlement or a partial claim.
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

The sponsor's tests in `payword-settlement` check deployment, recipient
and mode substitutions, full and partial deliveries, one unresolved claim,
an unreachable worker, lost reports, the reserve limit and both halves over
loopback HTTP with the supervisor's desk. The supervisor's tests check
signed polls, the address rule and that only its own chain reading settles
a lease. The Rust wallet tests cover every lease length and use a loopback
confirmed bank for full, partial and timeout D12 proofs on four- and
sixteen-tick grants. None of them submit transactions.

```sh
cargo test --locked -j2 -p dreggference-node --bin payword-settlement -- sponsor
cargo test --locked -j2 -p dreggference-lease --bin supervisor --test sponsor_desk
DSIG_THREADS=2 RAYON_NUM_THREADS=2 cargo test --locked -j2 -p dreggference-node \
  --bin inference-tab -- --include-ignored --test-threads=1
```
