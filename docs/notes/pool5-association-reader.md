# D12 association proofs at a fresh native receiver

16 December 2026 · local CPU relay check · synthetic post-claim state

A separate Rust process verified **the same direct D12 JoinSplit and
both depth-six Qrom128 association proofs** from the browser's JSON
and DRGJSB01 binary requests. The first run on the [paired supplier
fixture](pool5-association-wire.md) used 3,924,944 and 2,944,306 bytes.
One warm-artifact sample took 332 ms and 287 ms inside the daemon
verification function. Those timings exclude request decoding, account
lookup, settlement and the independent memo checks. The binary case ran
second, so the difference does not establish a speedup.

The cargo test
[`browser_joinsplit_request_verifies_on_the_native_receiver`](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/devnet/association_fixture.rs)
runs the daemon's own binary decoder, `parse_joinsplit_request` and
`verify_joinsplit_request` on a checked-in fixture from the browser Wasm
(`dreggference-node/tests/fixtures/pool5-association`). It
links the actual D12 wire verifier and PanZK association verifier and independently validates both
ordered v3 envelopes and the memo hash using the wire library. It checks
equality of the raw proof payloads across both encodings. No browser keys,
link salts or witness paths enter this process. Swapping the association
proofs, reusing the first for the second slot, selecting a different
profile or changing either policy root caused verification to refuse.

## Which verifier runs

1. The [web send flow](https://github.com/emberian/dregg-winter-workshop/blob/1a1b2a157/dreggference/web/src/main.ts) selects a
   tree, proves the payment and uses fresh bus salts to bind each input
   to a separate policy proof. On direct L1, the public recipient is the
   relayer when the withdrawal is zero. The private destination remains
   inside the note. A standalone proof with a zero public recipient
   cannot be substituted for this request.
2. The [relay](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/dreggfi-devnetd.rs)
   derives terms from the selected scope, relayer, fees, recipient and
   memo. It checks the Flat segmented-key D12 proof with
   `verify_pool5_joinsplit_sbf`. For each input it matches the ordered
   link, scope, bus schema, association depth, roots and Both mode.
   It calls `verify_poi_micro_voleith` for each Qrom128 proof.
   The convenient PanZK `Pool5JoinSplitWithPoiBundle` uses a different
   depth-two JoinSplit and cannot stand in for this check.
3. The running daemon additionally obtains live policy and capacity
   from `joinsplit_context`, releases the lock during verification,
   then checks policy freshness and unspent status under the lock in
   `recheck_joinsplit`. The [program](../../dreggference/crates/dreggference-program/src/coreceipt_flash.rs)
   consumes a JoinSplit receipt, checks the pool and applies live
   effects. The relay's association proofs are host admission evidence.
   The on-chain instruction carries their link commitments.

This test uses a synthetic scope derived from the fixture's program,
genesis and pool. It fixes the relayer independently and reads the
pool and policy roots from the separate 96-byte fixture-pins file.
Both encodings must match those roots. This cannot attest that an
authority endorsed those roots or that a note remains unspent. It does
not run the HTTP server, actual ledger, SBF or a transaction.

## Reproduce

The checked-in fixture runs with

```sh
cargo test --locked -p dreggference-node --bin dreggfi-devnetd association_fixture
```

A fresh fixture from the current browser Wasm replaces it with

```sh
work=$(mktemp -d)
DSIG_THREADS=2 scripts/check-pool5-association-wire --fixture "$work"
POOL5_ASSOCIATION_FIXTURE="$work" cargo test --locked -p dreggference-node \
  --bin dreggfi-devnetd association_fixture
```

## Optional paired association experiment

The [experimental receiver](https://github.com/emberian/dregg-winter-workshop/blob/236aa1b64/dreggference/crates/dreggference-node/src/bin/devnet/association_fixture.rs)
(`pair_sidecar_verifies_under_the_pinned_policy`, feature `pool5-pair-lab`) reads
only the original Flat JoinSplit, metadata, two discovery frames, the
experimental Slab pair and three public fixture pins. Neither old
association proof nor any previous verdict enters that directory.
The supplier tree computes the pool, clean and gap roots separately
from the serialized proof statements. The Chrome test obtains those
roots from the fixture ledger before the payment. They are synthetic anchors. A real
receiver must obtain its own authorized roots and deployment context.

The receiver checks the same ordered envelope hashes and D12 JoinSplit.
It derives the pair query from the JoinSplit's two public link commitments,
the fixed deployment scope and the fixture policy. It checks five redundant
echoes in the sidecar but never uses them to choose the query. The circuit
is the registered depth-six descriptor with schema V1, mode Both, Uniform
hiding, the Qrom148 profile and the fixed domain
`DWW/Pool5/PoI/SLB1/D6/both/qrom148/v1`. The proof must have two members.
Changes to scope, either root, either link, input order or verification
profile were refused independently of the echo checks.

For the paired supplier run, the spend used 264,538 bytes, delivery
used 4,272 and the SLB1 association proof used 195,192. Total **464,002
raw bytes**. The fixture adds 1,517 bytes of stripped JSON metadata
and 184 bytes of echoes and lengths. These are local files, not an
accepted HTTP protocol. The same two-input request had 2,672,928 bytes
of MVH1 association proofs. One native run took 137.5 ms for the D12
verification and 11.1 ms for the SLB1 pair. A repeat took 168.1 and
12.6 ms. This is a different proof construction with its own assumptions.
The profile name alone cannot establish end-to-end equivalence.

Use a local lab Wasm module with the experimental pair export for this
additional check. The ordinary daemon still requires both Qrom128 proofs.

```sh
work=$(mktemp -d)
DSIG_THREADS=2 scripts/check-pool5-association-wire --fixture "$work" --pair-lab
POOL5_ASSOCIATION_FIXTURE="$work" POOL5_ASSOCIATION_PAIR="$work" cargo test --locked \
  -p dreggference-node --features pool5-pair-lab --bin dreggfi-devnetd association_fixture -- \
  --include-ignored browser_joinsplit_request pair_sidecar
```

For the [local Chrome wallet rehearsal](pool5-browser-wire.md) set `POOL5_ASSOCIATION_CHROME=1`
to select the fixture's deployment scope. This route checks the declared
fee against the proved fee. The one-real-input plus dummy case passed
the ordinary daemon verification functions in both encodings. The
independent experimental path verified the 263,706-byte JoinSplit and
195,056-byte pair with 4,272 memo bytes, totaling 463,034 raw bytes.
Native timings were 135.5 ms and 10.9 ms respectively. The browser
interacted with the fixture relay, not a live daemon.
