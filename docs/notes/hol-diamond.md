# One HOL bundle, two projections, one join

The [diamond](../../panzk/crates/panzk-zkvm/examples/hol_diamond.rs)
starts with a published [eight-claim bundle](math-sharing.md). Write P(n)
for the existence of a prime at least n. The verifier requests two
distinct indices. This run used 0 and 7.

| Rank | Ordered imports by rank | Conclusion | HOL steps | Receipt bytes |
|---:|---|---|---:|---:|
| 0 | None | P(2026) through P(2033) | Already sealed | 542,128 |
| 1 | 0 | P(2026) | 158 | 503,864 |
| 2 | 0 | P(2033) | 158 | 498,824 |
| 3 | 1, 2 | Ordered pair P(2026), P(2033) | 9 | 440,992 |

Each projection applies a different selector to the same bundle. Both
use exactly one local axiom. The join uses two local axioms. The three
conditional proofs use the existing [HOL rules](../../panzk/crates/panzk-zkvm/src/zkhol/bundle.rs).
A consumer needs the four receipts and the requested indices. It runs
neither the selector derivations nor the original prime article.

## What the verifier discharges

The [plan](../../panzk/crates/panzk-zkvm/examples/hol_diamond/plan.rs)
constructs each local theory and ordered premise list together from
the public HOL interface. All rows share the prime library's symbol
tables. Each premise must equal the earlier row's full sequent digest,
including hypotheses. Ranks strictly decrease on every dependency.
Each exported theorem has one row and every row must contribute to the
requested final sequent.

The verifier starts with closed proofs under the pinned prime root.
After checking each subsequent conditional receipt under its own local
theory, all of its premises already hold under the prime root. This
establishes its conclusion in that same library. Each rank gets one
full receipt check under a single permitted Everyday80 capacity.
A [repository](proof-repository.md) theorem ID names the conclusion
in the original library. Holding the ID alone proves nothing. In
particular the join receipt alone still depends on the local axioms.

For a recursive consumer, `--plan` prints the verifier's ordered
schedule including the 48-byte local root and goal, profile ID,
hex-encoded lane widths, log₂ Arena and hash capacities, fuel, ordered
source ranks and [identity keys](../../panzk/crates/panzk-zkvm/examples/repository/identity.rs).
The plan ID is SHA-256 over the ASCII prefix `PanZK/HOL-discharge/v1`,
row count and rows in rank order. A row encodes the 32-byte local
permit, 32-byte exported theorem ID, source count and source ranks.
All counts and ranks are big-endian u64. The permit commits to the
local theory, book, goal and proof policy. No receipt digest enters
the schedule.

This is a host check. A [recursive guest](fp-pcs.md) would need to
pin the schedule independently or check its construction, bind each
local statement to an actual accepted verifier execution, and enforce
completion of every required rank. A plan hash cannot substitute for
any of those checks. Reuse here applies only to mathematical facts.

## Reproduce

Use the two realizations from the [repository experiment](proof-repository.md).
The producer creates a new directory for the three conditional receipts.

```sh
export DSIG_THREADS=2
cargo test --offline --locked -j2 -p panzk-zkvm --no-default-features --example hol_diamond
cargo build --offline --locked -j2 --profile test -p panzk-zkvm --no-default-features --example hol_diamond
tool=target/debug/examples/hol_diamond
out=$(mktemp -d)/proofs
"$tool" 0 7 --plan
"$tool" 0 7 --prove "$P/shared-eight.zolean" "$out"
"$tool" 0 7 --verify "$P/shared-eight.zolean" "$out"
"$tool" 0 7 --verify "$P/bundle-search.zolean" "$out"
```

On arm64 macOS with two workers, the three proofs and four checks took
5.22 s. A fresh process checked 1,985,808 bytes in 67.68 ms. Substituting
the 543,704-byte realization without changing any other receipt took
66.30 ms for 1,987,384 bytes. Both returned plan
`2bec578374ee2ced70e901effbf8587d70346fee080125a007911c3015dc0974`.
These times exclude public plan construction. Receipt sizes can vary.

Unit tests execute all eight selectors and 56 ordered joins in SemVM
and check their public goals and capacities. They also reject cycles,
a wrong base library or target, duplicate exports and missing or reordered
premises. Separate process checks rejected a single proof in the bundle
slot, the right proof in the left slot, a request for index 6 instead of
7, a changed join theory root and a corrupted join opening.
