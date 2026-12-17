# Browser row proofs can move native SOL locally

The same compiled SBF verifier accepts the three browser proof exports
used by [settlement](joined-row.md). A separate exercise starts with
lamports in LiteSVM and ends with two independent withdrawals. Use the
second exercise to measure a payment. An EVM proof with an EVM scope and
root cannot debit this Solana vault.

## Run it

From the repository root with Chrome, Playwright resolvable from
`dreggference/web`, the web dependencies and Solana build tools installed,
run one of the following.

```sh
scripts/check-solana-rows
scripts/check-solana-rows --standard128
scripts/check-solana-rows --invoice
scripts/check-solana-rows --invoice-paid
```

The script runs the locked, dependency-aware vault build for both browser
WASM targets on every invocation, then copies the outputs into `public/`.
Unchanged inputs can reuse warm Cargo artifacts. Set `DSIG_SOLANA_SBF_SO` to an absolute path to
reuse an existing `row-verifier` build. The feature is opt-in. The
ordinary slab program has no native row custody instructions.

The [invoice routes](solana-invoice.md) recover openings from the wallet
PRF and published capsules after a concurrent append. The paid variant deducts a
quoted fee at withdrawal. The original
[browser fixture](../../dreggference/web/scripts/solana-rows.mjs)
uses test PRFs, fixed amounts, funded note salts and leaf positions.
Both use fresh dummy inputs. The invoice routes use recognizable
zero notes to avoid appending empty outputs. No live RPC,
wallet, deployment or remote finality service participates. Each proof
starts in a fresh Chrome process. The [SDK test](../../dreggference/crates/dreggference-sdk/tests/row_stage.rs)
reads commitments from published program accounts and reconstructs paths
with the browser WASM. Private note delivery is assumed by the fixture.
Public records support path reconstruction. Only opt-in capsule records
also support recovery of the amount and salt with the wallet key.

## Where the money goes

Two system transfers deposit 75 and 25 million lamports. The program
computes the deposit leaves from the actual amounts and maintains a
depth-16 quaternary Keccak frontier. A private transfer appends three
commitments for the recipient, change and a zero fee slot. The proof
stage closes. The recipient withdraws 70 million after restart. Change
withdraws 30 million against the same five-leaf prefix after the first
withdrawal advanced the frontier. Only rent remains in the pool.

Each published root is an immutable program record indexed by pool and
first leaf. The [SDK](../../dreggference/crates/dreggference-sdk/src/pool_tab/row.rs)
checks record ownership, positions, every root and the final frontier
against an authenticated account read. For concurrent appends the
publisher can rebuild just the last transaction with a fresh index.
The [native vault](../../dsig-v2/crates/dsig-solana-sbf/src/vault.rs)
requires an accepted row account, matching profile, pool scope and known
root, distinct nullifiers and two fresh permanent markers. It binds the
program, genesis and pool address into the scope. The pool address also
binds the profile. Public asset zero denotes native SOL here. The amount
must fit u64. For withdrawals the proof's memo word carries the entire
32-byte Solana address and the legacy address field agrees on its low
20 bytes. This consumes the memo field. No recipient signature is needed.

The last signed packet verifies the last scalar step, applies the spend
and reclaims the stage rent atomically. A second test branch removes
the writer before the last step and lets a different payer finish and
spend. On ordinary stages the writer alone can reclaim rent. The
[leased branch](solana-rent-lease.md) instead closes to a dedicated
reserve and tests recovery without the sponsor or writer. Wrong roots, a changed
high payout byte, unfinished proofs and a replay against a free append
slot all fail. Application replay protection comes from the nullifier
accounts, independently of stage lifetime.

## Signed v1 costs

One run per profile, including upload, all cranks, payouts and closure.
Each row is one operation. Every packet is signed with an inline 1.4M
compute limit. Randomized proof lengths and PDA costs vary.

| Profile and operation | Proof B | Signed B | Packets | CU | Peak CU |
| --- | ---: | ---: | ---: | ---: | ---: |
| Everyday80 transfer | 77,216 | 88,956 | 50 | 34,468,526 | 1,315,521 |
| Recipient exit | 77,600 | 89,372 | 50 | 34,479,451 | 1,315,521 |
| Change exit | 77,264 | 89,036 | 50 | 34,471,897 | 1,315,521 |
| Standard128 transfer | 87,488 | 100,431 | 55 | 37,754,061 | 1,315,524 |
| Recipient exit | 87,248 | 100,179 | 55 | 37,759,181 | 1,315,524 |
| Change exit | 87,488 | 100,463 | 55 | 37,766,092 | 1,315,524 |

The two deposits used two packets totaling 760 bytes. Counting those
deposits gives 152 packets and 103,454,728 CU at Everyday80, or 167
and 113,315,688 at Standard128. Peak packet sizes were 4,028 and
4,096 bytes. These totals exclude rejected probes, the independent
replay branch, program deployment and browser proving. The local pool
kept 8,778,240 lamports of rent plus separate permanent records and
nullifier markers. The temporary stage is expensive despite reclamation.
The 77,072-byte settlement fixture occupied 221,565 account bytes and
temporarily required 1,126,200,440 lamports in this LiteSVM.

## What SBF derives

Only a 509-byte statement and the compressed proof are uploaded. The
77,072-byte transfer fixture used 21 packets through the first step,
then 29 more. Its verification total fell from 53,021,374 CU to
34,435,798 CU on the same bytes. That is a 35.1% reduction. The signed
packets occupy 88,599 bytes through verification. The first step shares
the last upload packet. Settlement fixtures exclude vault effects.

| Phase | Packets | CU |
| --- | ---: | ---: |
| Upload, replay, lane check, first public factors | 21 | 931,703 |
| Remaining hidden checks, bank and expansion | 14 | 16,939,522 |
| Derive scalar, prepare shared map and equality factors | 1 | 957,691 |
| Projection evaluation, recovered columns and Merkle paths | 9 | 10,184,821 |
| Direct scalar contraction | 5 | 5,422,061 |

### What did the interpreter cost?

An intermediate control kept the original schedule and the previous 13-product
field formula. Generating straight-line Rust in blocks of sixteen operations
for all 2,178 WordAnd products reduced transfer verification from 50,563,192
to 50,096,581 CU. The ELF grew from 2,211,696 to 3,312,320 bytes. That
experiment saved less than 1% overall. We kept compact operations, lowered
register numbers to byte offsets and assigned page ends at compile time.

The [operation census](../../dsig-v2/crates/dsig-solana-wire/tests/row_cost.rs)
on the same proof explains the difference. The original verifier executed
6,581 ordinary and 5,273 fixed-operand extension products. Including
other base-field work, 94,058 ordinary and 91,532 prelogged GF64
products ran. The original SBF instruction bodies took 219 and 166
instructions respectively including nested calls. That accounts for
roughly 35.8M instructions before outer operations, dispatch or memory
traffic in the callers. The optimized census is 5,656 + 4,400 extension
products and 52,204 + 51,430 base products. The base kernels now use
179 and 143 instructions. This model counts straight-line function bodies
and excludes lookup-table substitutions. The table above is measured.

To reproduce the census set `ROW_TRANSFER` as below and run

```sh
cargo test -j2 -p dsig-solana-wire --features row-verifier,opcount --test row_cost -- --ignored --nocapture
```

The [field implementation](../../dsig-v2/crates/dsig-solana-wire/src/field.rs)
uses two GF(4) cosets and infinity for nine base products at GF320.
GF192 takes five. The [compiler notes](solana-row-compiler.md) derive
the identities and separate accepted proofs from the uniform layout
experiment. The tests check all binary basis pairs for both fields.
Scaling both 16-bit halves before log-table indexing
and sharing table bases cuts the repeated GF64 work. A complete equality
table also has a free last high child at each level, since the high
children sum to the coordinate itself.

The [bank](../../dsig-v2/crates/dsig-solana-wire/src/row_bank.rs)
pulls 27 checks back to 578 slot coefficients and a public residual.
The WordAnd contractions use an 18,302-byte fixed schedule compiled
from the Lean book, with 991 allocated registers and 1,746 products. Sparse
binary elimination factors each incidence matrix into outer products.
The EVM consumer retains its original 23,078-byte schedule.
The [Lean generator](../../panzk/lean/PanZk/Pool/Jsp2Plan.lean)
(`lake exe jsp2-plan-emit --check DIR` in panzk/lean) checks both committed schedules. Keccak, pointer and padded
batch factors derive from the replayed challenges. Reuse of the
142,312-byte hash preimage space keeps total work storage at 143,896 bytes.
After replay and reduction, the first 23,160 proof bytes hold the bank.
Archive the original upload separately if it is needed later.
The bank expands to 2,890 indexed terms before the row challenges.
Lane consistency now rejects changed hidden messages on crank one instead
of crank 28. The bank preserves tower coefficients for the terminal check.
The initial scalar and terminal contraction share a 64-power map.
The checker precomputes the affine address map of the sampled coset
and authenticates Y by direct evaluation in the novel basis
and recovers five omitted words per sampled column. It contracts the
terminal scalar without an uploaded h, quotient hint or oracle of
expanded leaves. Every continuation resides in the program-owned stage.

The three original browser fixtures passed. Sixteen separate mutations
cover schedule, hidden messages, product, root, batch, lane, sumcheck,
projection, column, sibling, PoW, canopy and a changed public memo with
a recomputed spend digest. Each failed with invalid instruction data and
unchanged stage bytes, within budget. For these additional checks set
`ROW_TRANSFER`, `ROW_WITHDRAW`, `ROW_STANDARD` to directories containing
`row-statement.bin` and `row-proof.bin` from the browser replay and set
`DSIG_SOLANA_SBF_SO`. Run `cargo test -j2 -p dreggference-sdk --test row_stage -- --ignored --test-threads=1 --nocapture browser_rows`.

## Ordinary Pool5

The [earlier comparison](solana-origin.md) remains a different relation.
Across repeated Keccak rounds, the slab verifier now retains high equality
prefixes and contracts contiguous outputs in 32-row tiles. The low five
bits have only 63 signed displacements. Boundary rows fall back to
individual products. The same scratch is reused by later phases.
The table below used fixed 260-row weight cranks for profiled keys;
cranks are now counted (`slab::Crank::Counted`): each carries a compute
budget and the verifier works while the compute it counts for its own
work, at the prices in `meter::METER`, stays within it.

| Depth-two proof | Upload through first + remaining | Weights CU | Equality CU | Total stage CU |
| --- | ---: | ---: | ---: | ---: |
| PayWord settle | 70 + 70 | 40,275,682 | 16,292,654 | 68,033,536 |
| Spend | 60 + 46 | 21,829,340 | 8,926,589 | 40,542,144 |
| JoinSplit | 58 + 50 | 25,993,551 | 10,634,608 | 46,503,380 |

These stage prices exclude reusable key uploads and business instructions.
The native JSP2 experiment and depth-two Pool5 have different trees,
hiding assumptions, assets and custody. Neither result establishes remote
finality, cryptographic soundness of the experimental protocol, or safety
for production funds.
