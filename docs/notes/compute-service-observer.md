# Can an encrypted operator distinguish a held offer from a funded job?

16 December 2026 · local D12 Pool5 · pinned R1 Everyday80 auction · private witness

A reservation can survive a failed debit. Its existence and even the exact
proposed channel opening cannot establish funding. Before activation, the
operator issues a fresh challenge for its particular funding pin, leaf,
index and signed reservation. The witness checks the ordered ledger.
Before payout, the operator also needs the buyer's final decision for the
exact cumulative voucher. The operator checks that decision locally.

## What is observed

The [observer](../../scripts/compute_service/observer.py) runs with read
access to the private order ledger, a signing key and a separate durable
state directory per order. Provision its public Ed25519 key independently.
The observer takes the same directory lock in shared mode as the Rust
writer uses in exclusive mode. A busy writer can delay the decision.
Retry with a new challenge.

* Recompute the market-head checksum, each referenced D12 snapshot pin and
  the historical prefix commitment saved at the last observation.
  Refuse a shorter or competing history. Check ordered leaves and memo
  prefixes, preservation of spent markers, auction locks, existing asset
  identities and old refund entries. The fixed workshop funding appends
  three leaves with the channel first. Verify the exact position, signed
  reservation bytes, acceptance, identity, tier, refund owner, channel
  nullifier and inclusion in an ordered snapshot. A sidecar published
  before the host committed the debit does not suffice.
* For activation require fresh zero local credit, no final decision and an
  unspent channel. The [operator's seat and admission journal](compute-seats.md)
  separately determine whether work may begin. Two valid observations of
  one unspent channel confer no second admission.
* For payout require an existing decision seal. The operator recomputes
  its expected digest from the observed grant hash and its local voucher.
  A valid earlier voucher with the same nullifier cannot substitute for the
  chosen payment. The observer receives only the voucher's digest and tick.
* For recovery after a spend, bind the first spending checkpoint to the
  expected quote debit, consumed marker count, change shape, memo count
  and leaf growth. A later unrelated append cannot become the terminal.
  The operator must compare this terminal with its compact wallet result.

The request is 181 bytes. The signed response is 244 bytes. The challenge
commits to a fresh 32-byte nonce and a timestamp. Use a request only for
one decision. Verification accepts at most 30 seconds of age and three
seconds of forward clock skew. The observation is a snapshot. A competing
action may change the ledger immediately after the witness releases the
lock. The signed response cannot replace commit-time checks.

## Reproduce

Use Python 3.11+ and OpenSSL 3 or newer. The structural controls use small
local tables, fixture credentials generated for each test and no network.
The optional final test requires a private, quiescent result from the
[compact wallet exercise](compute-custody.md). It copies the relevant
records into a fresh temporary directory and modifies only those copies.

```sh
export PYTHONPATH=scripts PYTHONDONTWRITEBYTECODE=1
python3 -m unittest -v compute_service.test_observer
export DREGG_OBSERVER_FIXTURE="$PWD/custody-finish" SWARM_MEM_MAX=2G
swarm-build taskset -c 6,7 python3 -m unittest -v compute_service.test_observer
```

Seven checks passed on hbox with OpenSSL 3.3.1. A fresh process observed
both historical activations, refused payout before the seal, then verified
the open and spent states through both real terminal transitions. Rolling
the head back after settlement failed. A separate post-commit measurement
took 4.64 ms and 4.35 ms to sign and verify the two observations, excluding
network and process startup for the Python runner. These are single samples.
Other controls reject stale challenges, substituted keys, altered grant
records, conflicting spend amounts, missing observer anchors and forked
history.

## Trust boundary

This is an independent reader of the private writer's history. A host
running both roles remains one administrative authority. Initial history,
correct key enrollment, stable mapping from order to witness directory
and protection of that directory against rollback remain trusted. The
reader does not replay the ML-DSA, payment or Merkle proofs, nor check the
private channel opening cryptographically. The Rust signer, grant and
compact-wallet paths retain those checks. The service uses classical
Ed25519 for the witness. There is no public consensus, reserve guarantee
or externally finalized clock. Snapshot replay is capped at 128 MiB of
aggregate input for this pilot. No raw ledger, voucher, private key,
prompt or opening is in the observation packets. Pins, positions,
activity timing and payment progress remain private metadata.
