# The cost of editing a SolanaSquared module

Measurements taken on the workshop pool on 27 December 2026. The wall times
start at the Cargo invocation after the edit, including linking and the
filtered tests. They exclude allocation of a remote slot. These are single
observations on shared machines. The CPU column sums subprocess user and
system time. A filter that matches no tests does not count as a verdict.

| Edited module | Before, wall / CPU in s | After, wall / CPU in s | Tests passed |
| --- | --- | --- | --- |
| flow_keeper | 356.82 / 620.95 | 32.70 / 72.83 | 4 |
| step/orders | 519.87 / 655.03 | 3.28 / 2.71 | 1 |
| till | 275.82 / 672.67 | 9.06 / 18.01 | 15 |

For the first two rows the source was `1f406d016` before and after replay.
The original package ran on burst-3, and the split packages on burst-2.
Another run of the isolated sequencing edit took 30.41 s wall and 71.44 s
CPU on burst-2. The toolchain was rustc 1.99.1, Cargo with eight jobs, test
debug info off, and incremental compilation off. The builds used the
repository profiles. The split inherits the optimization settings for
each package. A first build can still take minutes. Building the orders
test executable and dependencies for the first time on burst-2 took
460.71 s.

Both node runs used burst-5 at `32c6dc04e` and the same vault program.
Its SHA-256 was
`ab75c0d276667b4e718a68fff1e5a86eabfd5a4f4b72f48f05b2ea2d2380ca02`.
The after measurement isolates the payment worker and its tests above
the runtime. It predates the additional wire and rehearsal packages.
The tests themselves took 9.39 s before and 4.98 s after. The cold
baseline list took 500.13 s. The before and after inventories matched on all 668
names and all five ignored names. The runtime owned 653 and the payment
worker owned 15. The sorted full list's SHA-256 was
`4d0b9ae658f714f24f13584690f29d197a70ec4670f1eabf664e93638785999f`.
The ignored list gave
`b7a2fffc7d1b891f603a7b167dac8b0d1eb633f34ab5b85d6da27a0ce2c4af81`.

## Where edits go

The first cut, `99ca23d109`, moved the keeper and sequencing code.
The node moved in `f330b3957b` and the VM and ledger in `0e6d3fc503`.
The compatibility library in `panzk-zkvm` reexports `panzk-programs`,
which carries the ledger and VM paths. A Rust caller can keep its
imports. A test command must name the package that owns the test.

For a replay in an isolated source archive use the migration helper
from `14e9835b6f`. The passes in landing order were `sequencing`, `node`,
`vm-orders` and `ledger`. The last two ran in the same change. Start at
the first pass missing from that revision. Each pass expects its input
tree to have the source layout of that stage. It checks its anchors and
stops when they no longer match. The `patch` command works in a checkout
and reads the fetched main to disambiguate destinations.

## Reproduce an edit on the pool

Use a fresh lane on a pool base with the generated inputs of that revision.
Use the vault program from the same source for both node measurements.
Warm each package with `cargo test -p PACKAGE --lib -- --list`. Save the
source, append one unused anonymous constant on its own line
(`const _: () = ();`), then time the following Cargo command for that row.
Restore the saved file in the private pool copy after the measurement.

```sh
cargo test -p panzk-sequencing --lib -- solana_squared::flow_keeper::tests::
cargo test -p panzk-orders --lib -- solana_squared::step::orders::tests::
cargo test -p solana-squared-node --lib -- till::tests::
```

For the unsplit tree use `panzk-zkvm` for the first two commands. Preserve
the filters exactly. The harness captured Cargo's JSON messages to find
the test executable and ran it with `--list` and `--list --ignored`.
Sorting the lines ending in `: test` keeps duplicates. On `1f406d016`
the 1,298 names and 51 ignored names matched across these partitions.

| Test executable | All | Ignored |
| --- | ---: | ---: |
| Sequencing | 167 | 2 |
| VM | 556 | 32 |
| Orders | 1 | 0 |
| Remaining ledger | 574 | 17 |

The SHA-256 of the sorted full list was
`e19f8b4a98fc8d178ded9b62fd2ea38e5e6b4b6ca38ded4daf6fc7f4aeda91c9`.
The ignored list gave
`1fbfbd76ca2b594ce890aad9de50bcb70db916408e9d66cea910efdca150714e`.
Each line includes its trailing newline. Later main revisions added tests.
The migration checks the multiset of names anew, and checks that each
integrator filter still selects the same names across its new packages.

## How the boundaries were chosen

The two-day git sample ending at `d162981f3b` contained 760 changed Rust
source paths across 265 commits to the old VM package, counting a path
once per commit. The node had 1,600 in 428 commits. The first and last
commits touching those paths in the sample were `8197ff85bc` and
`627f5213c6`. Count unordered path pairs within each commit from
`git log --since="2 days ago" --name-only` at the time of the sample.

* The envelope and slot encryption changed together ten times, the curve
  and handover seven times. The keeper changed with flow settlement in
  four of its six edits. Sealing, opening and dealer checks stay together.
* Claims and evidence changed together ten times. Orders changed with
  fold and closing twice each in four edits. The account and claim
  encodings sit beside orders so that they have no dependency on the
  batch executor. The batch and room adapters remain above them.
* The node book and core changed together 35 times, as did the book and
  wire. The core and sequencer changed together 38 times. Six of ten
  edits to the till accompanied changes to prover_market.

On burst-7, a rustc wrapper collected local references from the libraries'
`-Zunpretty=hir-tree` output at `1f406d016`. There were 104,965 distinct
pairs of paths in the VM and 55,409 in the node. Grouping by module and
taking mutual reachability found one large component around ledger
evidence, step execution and venues, and one around the node book, core
and network. These are approximations. Test-only code and explicit
`#[path]` modules require separate compiler and test inventory checks.

## Compatibility and limits

The migration changes source lookups while keeping the emitted files in
their original locations. The same encoders and decoders implement the
wire formats. The registry check verifies the artifact declarations. On burst-2 at
`1f406d016` I also compared the bytes from the isolated orders
`shape_files()` against the unsplit emitted inputs. All five matched.

| File | Bytes |
| --- | ---: |
| header.txt | 6,304 |
| cursors.txt | 612 |
| calls.txt | 3,655 |
| shape.txt | 30,754 |
| runs.txt | 28,069 |

I did not regenerate and compare every proof. A registry check alone
cannot establish byte identity.

A review called out patches spanning both halves of a split file.
The translator checks old context against candidate destinations on
`origin/main` and refuses ambiguous hunks. For an outstanding git patch
run these commands from the repository after fetching the new main.

```sh
git show origin/main:scripts/split_crates.py > "$HOME/claude-tmp/$SWARM_LANE/move.py"
python3 -B "$HOME/claude-tmp/$SWARM_LANE/move.py" patch <old.diff >moved.diff
git apply --check moved.diff
```

The payment review checked selection after the cursor, wrapping through
the cursor, filtering before taking the limit and dropping the lock
before signing. The selected payments use the amount owed while the
pending journal records cumulative earnings. Signing arbitrary transfers
remains internal to the runtime. The test helper for an interrupted
payment only exists for the in-memory test backend.

## What recompiles

The VM replay at `6d7412b63a` and the node replay at `e446de047b`
gave the following source sizes. Count lines of Rust under each `src`, excluding `src/bin`. Assign
a historical edit to the crate with the same relative path, taking the
larger crate for an ambiguous match. This overstates the weight of the
runtime for work on wire and front-end code split within one file. It
also omits 22 node paths that no longer have an exact match.

| Package | Lines | Historical file edits |
| --- | ---: | ---: |
| panzk-vm | 176,167 | 70 |
| panzk-ledger | 76,929 | 468 |
| panzk-sequencing | 39,868 | 126 |
| panzk-notes | 7,759 | 43 |
| panzk-programs | 7,475 | 19 |
| panzk-contracts | 4,467 | 9 |
| panzk-tibe | 4,004 | 11 |
| panzk-samasika | 2,578 | 0 |
| panzk-orders | 1,861 | 10 |
| panzk-zkvm | 3 | 4 |
| solana-squared-runtime | 129,556 | 1,498 |
| solana-squared-rehearsal | 2,988 | 56 |
| solana-squared-web | 1,011 | 0 |
| solana-squared-wire | 999 | 0 |
| solana-squared-prover-market | 1,915 | 10 |
| solana-squared-book | 331 | 3 |
| solana-squared-node | 821 | 11 |

For the burst-2 run at `6d7412b63a`, read the first rule of each rustc `.d` file under
`target/debug/deps`, keep the distinct paths ending in `.rs` under the
package's `src` and count their lines. This counts included files and
inline test modules even when an individual item is disabled. The ledger
library had 62,503 lines of inputs over 128 paths. Its test target had
77,915 over 167 paths. The contracts library took 3,394 and its tests
4,467. The ledger library alone fits the 63,009-line budget. The ledger
unit test binary still exceeds it. Rebuilding a downstream executable can
also rebuild intervening packages. A narrow test invocation matters.

Before separating proof scheduling, the runtime library had 105,423 lines of inputs, with 134,376 for its
tests. The payment worker test binary read 867. The node's executable
entry points, payment loop, rehearsals, proxy server and primitive wire
codecs have separate compilation units. In the next cut, the
fee meter, opened orders, note history and order indexes moved into
`solana-squared-book`. Work allocation, proof scheduling in `core/roots`
and 31 tests moved into `solana-squared-prover-market`. The runtime keeps
the installed-room test because it calls the runtime's own loader. The
batch executor, node roles, application messages and RPC handlers still
share a runtime. The original node
budget of one fifth is still open there. The Rust compiler graph shows
both directions between the book and the core. Room lookup and venue
descriptors are among the functions the book calls. The sequencer and
committee use the book to replay batches.

In a separate burst-2 check I tried compiling the core as a consumer of
the runtime. rustc reported 38 E0603 errors over 20 distinct private names,
including `handover::forget_generation`, `check_opened_part` and
`SealVotes`. This experiment also needed the generated programs module
and an explicit wire dependency. A further split needs an interface for
the operations a role can ask of storage, and a decision on which side
owns the key lifecycle. The current migration keeps those operations
internal.

The ledger's circuit checks live in `panzk-contracts`. The test of an
agent's own circuit stays with the ledger and shares the same test
helper. Its decode counts are instrumented only in tests or via the
ledger's development dependency. A separate burst-2 probe of the order
encoding checked absent limits, a present zero and a price with distinct
upper and lower 64-bit words. The root lengths, order flags and both
price words matched the fixed vectors. The migration moves the functions
both order paths call and keeps the same wire types.

`scripts/node-test` resolves a filter across the source inventories, as
one filter can match more than one binary. For a new test use the package
that owns it in `scripts/integrator-gates.tsv`. Keep the original module
prefix in the filter. The facade keeps library imports working but Cargo
does not discover unit tests through a reexport.

## Checks during the move

On burst-2 at `6d7412b63a`, with all ledger packages separated, I
repeated the one-line edits in a four-thread slot. Three orders tests
passed in 4.03 s wall and 6.20 s CPU. Four keeper tests passed in 57.10 s
wall and 89.67 s CPU. The prices added since the paired measurements
need the corresponding closing book. A stale 41,409-byte input caused
the three orders tests to reject the fixture. Running the matching
`panzk/solana-squared-closing` emitter supplied the 42,622-byte input.
This comparison crosses source revisions and does not establish a
change to the emitter's output from moving files.

On burst-7 the settlement Rust generated by `EmittedRust` matched the
moved file byte for byte. The external clearing fixture compiled. On
burst-2 the combined migration at `93e80925db` passed the locked Cargo
checks for all seven node packages with test targets. These compile
checks do not execute every test. The full test executable inventories
above are from the paired replays. The checks on the later moves use
the source inventory and the registered filters.

The last combined check ran on burst-2 at the tree pushed as
`0e6d3fc503`. All 17 packages passed `cargo check --locked --tests`
with warnings. The node had landed separately as `f330b3957b`, followed
by two new queue tests on the ledger side in `13463da46b`. Their gate
now selects the same filter in `panzk-ledger`.

I compared references in the Rust source directories against the parent
of the node migration, `2f06472bdf`, and the parent of the ledger
migration, `13463da46b`. Resolving literal paths, normalizing
`CARGO_MANIFEST_DIR` and retaining template parameters in `concat!`
gives the same multiset of inputs to `include_bytes!` and `include_str!`.
There were 20 occurrences in the node and 336 in the VM and ledger.
One file moved with the VM. Both copies of `zolean_corpus.export` have
Git blob `7729fc1cfab2e1fff15f4d50012aa867aae73469`. A match on a path
checks where a program reads a file. It says nothing about the output
of a new run of that program.

## Final compiler inventory

On burst-2 I captured the expanded library test descriptors before and
after the last two moves. The ledger parent already includes the
sequencing cut. I used the parent node and workspace manifests from
`2f06472bdf`, the VM sources at `13463da46b` including the new queue
tests, and the combined split at `0e6d3fc503`. For each side I ran
`cargo check --locked --tests` for the relevant packages. A rustc
wrapper also ran each library's `--test` invocation with
`RUSTC_BOOTSTRAP=1` and `-Zunpretty=expanded`. I collected
`StaticTestName` with its adjacent `ignore` field and checked that
every descriptor contributed an entry. The comparison used a multiset
of pairs, preserving duplicate names and comparing the ignore flag
per name. Neither side lost or gained any pairs.

| Library group | Before | After | Ignored on each side |
| --- | ---: | ---: | ---: |
| VM and ledger including sequencing | 1,371 | 1,371 | 55 |
| Node | 739 | 739 | 9 |

For each group, sort the names and append `: test` and a newline to
each one before hashing. These are the SHA-256 values on both sides.

| Library group | Selection | SHA-256 |
| --- | --- | --- |
| VM and ledger | All | `f7e9e3e46be2e68f7de31be8127b975dc4bfdd09fd06a4f4a6a44d4d3ab0675f` |
| VM and ledger | Ignored | `c8476a8984af6ff27b258f20ec033317e4474be6392260c1f23acd6af9c7bd39` |
| Node | All | `b7263c5da1aeb34b564fa9045c50cc8c0febd4bba4d36ae25c0a75a3d79a5792` |
| Node | Ignored | `586c81dd27790013ca28ae59497c90888ff2a56a96ccfcffb7c11c9c6192df31` |

This covers compiled library test names and ignored flags under the
features selected by these invocations. It does not compare assertion
bodies or execute the full suites.

I separately compared the text of parenthesized Rust assertion macros
in the affected `src` trees. All 10,577 occurrences matched across the
first sequencing cut. All 5,990 matched across the node cut. Of 10,738
in the VM and ledger cut, two differed after stripping whitespace.
They read `root_book_digests.txt` and the withheld rows fixtures. Both
differences were relative paths into the original artifacts directory.
After resolving those paths all occurrences matched. This source scan
counts duplicate assertions and includes production code. It cannot
prove that changes to the functions called by a test preserve behavior.
