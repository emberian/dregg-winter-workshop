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
```

The script reuses the browser WASM when available. Rebuild it with
`(cd dreggference/web && CARGO_BUILD_JOBS=2 npm run build:wasm)` if it
predates row proving. Set `DSIG_SOLANA_SBF_SO` to an absolute path to
reuse an existing `row-verifier` build. The feature is opt-in. The
ordinary slab program has no native row custody instructions.

The [browser fixture](../../dreggference/web/scripts/solana-rows.mjs)
uses test PRFs, fixed amounts, salts and leaf positions. No live RPC,
wallet, deployment or remote finality service participates. Each proof
starts in a fresh Chrome process. The [SDK test](../../dreggference/crates/dreggference-sdk/tests/row_stage.rs)
reads commitments from published program accounts and reconstructs paths
with the browser WASM. Private note delivery is assumed by the fixture.
The public records support path reconstruction and do not recover missing
keys, amounts or salts.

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
spend. Only the writer can reclaim stage rent. Wrong roots, a changed
high payout byte, unfinished proofs and a replay against a free append
slot all fail. Application replay protection comes from the nullifier
accounts, independently of stage lifetime.

## Signed v1 costs

One run per profile, including upload, all cranks, payouts and closure.
Each row is one operation. Every packet is signed with an inline 1.4M
compute limit. Randomized proof lengths and PDA costs vary.

| Profile and operation | Proof B | Signed B | Packets | CU | Peak CU |
| --- | ---: | ---: | ---: | ---: | ---: |
| Everyday80 transfer | 77,264 | 92,737 | 67 | 53,069,068 | 1,294,865 |
| Recipient exit | 77,696 | 93,201 | 67 | 53,070,719 | 1,290,417 |
| Change exit | 77,264 | 92,769 | 67 | 53,066,369 | 1,293,433 |
| Standard128 transfer | 87,344 | 104,193 | 73 | 56,903,451 | 1,287,408 |
| Recipient exit | 87,488 | 104,391 | 73 | 56,908,744 | 1,288,959 |
| Change exit | 87,488 | 104,391 | 73 | 56,918,488 | 1,293,476 |

The two deposits used two packets totaling 760 bytes. Counting those
deposits gives 203 packets and 159,244,008 CU at Everyday80, or 221
and 170,761,035 at Standard128. Peak packet sizes were 4,065 and
4,096 bytes. These totals exclude rejected probes, the independent
replay branch, program deployment and browser proving. The local pool
kept 8,778,240 lamports of rent plus separate permanent records and
nullifier markers. The temporary stage is expensive despite reclamation.
The 77,072-byte settlement fixture occupied 260,829 account bytes and
temporarily required 1,325,661,560 lamports in this LiteSVM.

## What SBF derives

Only a 509-byte statement and the compressed proof are uploaded. The
77,072-byte transfer fixture used 21 packets through the first step,
then 46 more. Its verification total was 53,021,374 CU. The following
breakdown includes the write and freeze cost in the upload row.

| Phase | Packets | CU |
| --- | ---: | ---: |
| Upload, replay 264 paired hashes, first public factors | 21 | 1,186,475 |
| Remaining hidden checks, bank and expansion | 26 | 29,425,478 |
| Lane check and initial scalar | 1 | 1,096,496 |
| Projection evaluation, recovered columns and Merkle paths | 11 | 12,094,080 |
| Direct scalar contraction | 8 | 9,218,845 |

The [bank](../../dsig-v2/crates/dsig-solana-wire/src/row_bank.rs)
pulls 27 checks back to 578 slot coefficients and a public residual.
The WordAnd contractions use a 23,078-byte fixed schedule compiled
from the Lean book, with 784 live registers and 2,178 products.
The [generator](../../dsig-v2/crates/dsig-solana-wire/src/row_bank/word/compile.py)
checks the committed schedule by default. Keccak, pointer and padded
batch factors derive from the replayed challenges. Reuse of the
142,312-byte hash preimage space keeps total work storage at 183,160 bytes.
The bank expands to 2,890 indexed terms before the row challenges.
The checker authenticates Y by direct evaluation in the novel basis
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
`DSIG_SOLANA_SBF_SO`. Run `cargo test -j2 -p dreggference-sdk --test row_stage -- --ignored --test-threads=1 --nocapture`.

## Ordinary Pool5

The [earlier comparison](solana-origin.md) remains a different relation.
Across repeated Keccak rounds, the slab verifier now retains high equality
prefixes and contracts contiguous outputs in 32-row tiles. The low five
bits have only 63 signed displacements. Boundary rows fall back to
individual products. The same scratch is reused by later phases.
225 rows per weight crank applies only to the three profiled Everyday80
keys, including the new recoverable PayWord key.

| Depth-two proof | Upload through first + remaining | Weights CU | Equality CU | Total stage CU |
| --- | ---: | ---: | ---: | ---: |
| PayWord settle | 70 + 85 | 48,772,721 | 21,247,775 | 84,029,574 |
| Spend | 59 + 55 | 26,307,244 | 11,634,990 | 49,829,658 |
| JoinSplit | 57 + 61 | 31,424,059 | 13,866,668 | 57,365,746 |

These stage prices exclude reusable key uploads and business instructions.
The native JSP2 experiment and depth-two Pool5 have different trees,
hiding assumptions, assets and custody. Neither result establishes remote
finality, cryptographic soundness of the experimental protocol, or safety
for production funds.
