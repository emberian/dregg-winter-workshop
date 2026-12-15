# Ask for a fact under an accepted checkpoint

15 December 2026 · [Rust](../../consensus/src/query.rs) · [Lean query law](HistoryQuery.lean) · [Finality and exclusivity](FinalityCut.lean)

The caller knows the two orders, chooses a previously accepted execution
tip and sets a budget. An indexer can suggest where to look. It cannot
supply the authority to accept what it returns. The example below uses
the publication height for delivery and a later storage snapshot for
a different order.

```rust
let paid = Request::delivered(&order_a, 10);
let gap = Request::unfilled_after_expiry(&order_b, 26);
let plan = Plan::new(&accepted_state, [paid, gap, paid], 64)?;
let quote = (plan.header_count(), plan.fact_count()); // (64, 2)
let facts = plan.verify(load_header, load_evidence)?;
```

This is a read-only query. An authenticated tip can come from a receiver's
existing store. Its admission, freshness policy and rollback protection
belong to the receiver. The example takes the tip from a local Anvil
instance. The [relay](consensus.md) is another, explicitly trusted source.
The application must separately consume its funded reservation exactly
once. Two uses of the same fact do not create two powers to spend.

## One history, two different orders

An ephemeral local Osaka chain delivered 100 wei at leaf 5 in block 9,
published the root at 10, and showed an empty fill slot for order B after
expiry at 26. We retained block 74 directly from the node, stopped Anvil,
then ran the [reader](../../consensus/examples/history.rs) on hbox and in
Chrome. The two orders share a vault, policy and chain. Only A was filled.
Neither order here represents a live bridge payment.

| Request from height 74 | Links | Header bytes | Evidence bytes | Total bytes | Header Keccak-f permutations |
|---|---:|---:|---:|---:|---:|
| A delivery | 64 | 38,991 | 4,356 | 43,347 | 320 |
| B unfilled | 48 | 29,231 | 2,790 | 32,021 | 240 |
| A and B separately | 112 | 68,222 | 7,146 | 75,368 | 560 |
| A, B and a second read of A together | 64 | 38,991 | 7,146 | 46,137 | 320 |

These are selected input bytes at one reader. They exclude the retained tip,
orders, framing, and any transport to another recipient. The bundles still
carry their own target headers. Every additional 608–610 byte history
header needs five Keccak-f permutations at a 136-byte rate including
padding. The column omits the receipt and storage tries, note hashing,
consensus update, any recursive wrapper and host execution. It predicts
one part of circuit work. It measures neither proof size nor proving time.

The planner walks down once, keeping a single [149-byte cursor](../../dreggference/crates/dreggference-wire/src/solana_fill/evidence/history.rs).
The current wire profile admits at most 64 links, even with a larger
caller budget. At each historical height the cursor checks the final edge
into the evidence. The wire verifier checks the target hash again while
opening the statement. For a fill it also checks the matching order, approved
code, receipts, note and published root. A gap requires a strictly late
storage proof. Missing evidence, a changed header, a different order's valid
gap and a 63-link budget all failed. Changing header 17 leaves a B-only
request intact, since that walk ends at 26.

The [Lean model](HistoryQuery.lean) proves that the least sufficient link
budget with one tip and only parent links is the greatest requested distance.
Every query on a successful shared walk agrees with walking independently,
including a refusal by its fact checker. The specification uses a ghost
list of states. It assumes one fixed partial predecessor function and policy.
[FinalityCut](FinalityCut.lean) separately states the consensus, opening,
ancestry and immutable fill-key assumptions needed for two tips to give
compatible answers. These statements do not prove the Rust parser or the
underlying chains.

## The cost decision for PanZK

1. Advance authority where the chain requires it. A missing committee
   handoff cannot be supplied by execution ancestry. One certificate may
   cover many statements if callers agree on the trust domain and policy.
2. At a common receiver, use cheap native checks when available. For a
   private or remote consumer, batch the requested reads and certify the
   shared relation only at the boundary that requires it. Bind the exact
   tip, question and answer together. Price witness delivery separately.
3. Keep evidence for future queries while it is available. A known hot
   height may justify retaining an authenticated hash. A new hash index
   needs its own authenticated link to the accepted history. An offline
   prover must seal or transfer any irreplaceable witness before leaving.

The next useful measurement is the same two orders through a registered
guest with the archive headers as witness. Compare one combined proof,
two separate proofs and a reusable history commitment. Include the
commitment's construction, updates, proof generation and retained bytes.
The [cost probe](finality-cost.md) prices separate public cryptographic
fragments. The [evidence planner](evidence-plans.md) already handles
choosing among overlapping receipt sets for theorem consumers.

## Reproduce

From the root with the [local Osaka prerequisites](solana-fill-evidence.md),
Rust and the wasm32-unknown-unknown target, use a fresh output directory.
The capture requires Anvil, cast, and the Lean-emitted vault artifacts.
The packaged page has no network dependencies.

```sh
out=$(mktemp -d)
python3 -B consensus/examples/capture_history.py "$out/run"
cargo run -j2 --locked --manifest-path consensus/Cargo.toml --example history -- "$out/run/reader" "$out/run/archive"
cargo build -j2 --release --locked --manifest-path consensus/Cargo.toml --target wasm32-unknown-unknown --example history_web
python3 -B consensus/examples/pack_history.py "$out/run" \
  "${CARGO_TARGET_DIR:-consensus/target}/wasm32-unknown-unknown/release/examples/history_web.wasm" "$out/history.html"
(cd panzk/lean && lean -j2 ../../docs/notes/HistoryQuery.lean && lean -j2 ../../docs/notes/FinalityCut.lean)
```
