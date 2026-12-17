# A recursive journal of SemVM statements

15 December 2026 · [Proof work log](proof-log.md) · [Application inputs](guest-portfolio.md) · [Signed checkpoint consumer](endpoint-journal.md)

The receiver chooses a program, its effective sponge, a proof budget and
the ordered statements it wants checked. An experimental Lean-emitted
guest can append a successful invocation at any registered entry with
nonzero arguments. It checks one opening at genesis and two on append.
A fresh receiver needs the registered books and mode, its independently
retained **36-byte head** and the latest receipt. The receipt has variable
size. The journal confers no right to change application state.

## A useful negative example

Both Keccak fixtures start with a balance of 100. Region 0 spends 17
plus a fee and leaves 82. Region 1 starts again from 100 and spends 17
and 23 plus two fees, leaving 58. Their ordered journal is valid. A
ledger that consumed them as consecutive transitions would be wrong.
The second invocation would have to start at the state with balance 82.
The [payment fixture](../../panzk/crates/panzk-zkvm/examples/guest_portfolio.rs) commits to a pair of account
digests. Interpreting it requires checking that pair against the chosen
hash mode, then enforcing continuity and the Lair's authority rules.

## What ran

One 50-region registration covered both Keccak entries and a q29/188
predecessor. Here q denotes the log width and the second number denotes
the PCS query count. The same compiled book served both machines.

| Latest entry | Child openings in guest | Native child opening checks during append | Next width / queries | Masks | Matrix groups | Mac receipt B | hbox receipt B |
|---|---:|---:|---:|---:|---:|---:|---:|
| region 0 (17, 0) | 1 | 0 | 29 / 188 | 16,049 | 2 | 1,164,440 | 1,169,768 |
| region 1 (17, 23) after region 0 | 2 | 0 | 31 / 186 | 27,539 | 4 | 1,739,840 | 1,743,856 |

These are complete encoded receipts. The two inputs in the
[leaf census](guest-portfolio.md) total 323,000 bytes. Even the second
parent is larger than both leaves together. Proof randomness affects
length. The Mac issued receipts before the fixed-head reader landed.
The hbox reader checked both Mac receipts with independently recomputed
heads, then issued and checked its own. Reversing the order of the two
statements failed against the Mac parent. Reopening also tests a changed
count, a changed digest and canonical encoding.

The Mac append still spent 6.37 ms on preflight, 112.88 ms on child
verification and recording, and 0.30 ms on matrix sources and folds.
It prepared 649,848 bytes of child openings, 87,227 absorbed words,
6,185 draws and an Arena of 538,262 words. Proving the parent took
46.13 seconds in this build. Registration separately verifies a reference
execution for each requested shape. Zero native opening checks pertains
only to the append's child PCS suffixes.

A second registration compiled all eight leaf grammars into **one
63-region checker** of 10,046,247 bytes. Each row below started an
independent journal and passed a fresh receiver. Different leaf programs
and modes have distinct verifier inputs. The checker shares generated
code across them. It has no predecessor route in this experiment.

| Input | Leaf width / queries | Successor width / queries | Receipt B |
|---|---|---|---:|
| ChaCha20, 1 KiB | 21 / 188 | 28 / 187 | 1,108,448 |
| Merkle lookup, depth 32 | 22 / 190 | 28 / 187 | 1,147,216 |
| Merkle carried, depth 32 | 23 / 188 | 29 / 188 | 1,212,408 |
| Defeasible fill admission | 21 / 188 | 29 / 188 | 1,171,752 |
| Single payment, Keccak | 21 / 188 | 29 / 188 | 1,168,520 |
| Two payments, Keccak | 21 / 188 | 29 / 188 | 1,165,640 |
| Single payment, TurboSHAKE | 21 / 188 | 29 / 188 | 1,170,184 |
| Two payments, TurboSHAKE | 21 / 188 | 29 / 188 | 1,172,968 |

## Registration and verification

1. [Registration](../../panzk/crates/panzk-zkvm/src/fp_journal.rs)
   uses the receiver's verified reference to measure framing. The
   [successor plan](successor.md) determines runs, slots, claims, query
   ordinals and the opening descriptor. The grammar adds the measured
   header lengths. The publisher cannot supply new grammar rows at append.
2. [FpPcs](../../panzk/lean/PanZk/Zkvm/FpPcs.lean) shares one leaf
   opening program per width. It refuses inconsistent query counts and
   ambiguous combinations of width, mask count and claim count. The
   guest selects exactly one route and checks the selected leaf's
   [run schedule and bank powers](guest-bank-power.md). Predecessor
   coverage is limited to the registered routes. A q28/187 predecessor
   route could not consume the first payment parent. The runner checks
   the next width and query count before attempting another append.
   The [full placement check](successor.md) has further conditions.
3. [StatementHead](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs)
   encodes a nonzero little-endian u32 count and a 32-byte digest.
   The first digest is the domain-separated SemVM statement commitment
   over the book, effective sponge, statement, public trace shape and
   declared channels. Subsequent digests hash the previous digest and
   new commitment in order with TurboSHAKE12. An expected head supplied
   solely by the issuer cannot identify the receiver's request.
4. The append process decodes a previous receipt and checks public pins.
   It still runs the hidden prefix natively, prepares advice, extracts
   matrix sources and folds claims. The guest checks the PCS openings.
   A separate [cold verifier](../../panzk/crates/panzk-zkvm/src/fixed_point_wire.rs)
   verifies the parent. Its input directory contains no child proofs or
   opening plans.

[JournalInduction](../../panzk/lean/PanZk/Zkvm/JournalInduction.lean)
proves for arbitrary finite nonempty histories that acceptance gives
validity of all requested statements or a reachable failure of the local
rule or a collision of distinct leaf or link inputs. With continuity and
a proof that each valid statement realizes a legal step, `application_sound`
gives an exact-length run or the same failure alternatives. Both theorems
pass `#assert_std_axioms`. The executable count also obeys the configured
causal-cone budget. The proof is parametric in acceptance and validity.

Connecting receipt acceptance to the local rule requires complete hidden
equations, authenticated matrix and bank derivations, and an extraction
argument. [Claim transfer](guest-claim-transfer.md) and
[guest refinement](guest-refinement.md) cover parts in isolation. Repeated
placement also needs [capacity closure](guest-capacity.md). Joint hiding
must cover correlated child and parent transcripts, public shape, shared
openings and repeated use of a child. Individual hiding proofs alone leave
this open.

## Replay

Use a warm full debug library for the fixture generator and the zkVM
library test executable and Lean emitter from the
[combined experiment](fp-pcs.md#reproduce-the-combined-experiment).
Here `D` is the emitter directory and `TEST_BINARY` points at that
executable. The stronger Qrom148 node profile follows from the registered
`ZERO_LOSS_128_1M` recursive budget. Everyday80 remains the ordinary
demo baseline.

```sh
export DSIG_THREADS=2 LEAN_NUM_THREADS=2
W=$(mktemp -d)
mkdir "$W/leaves"
cargo run --locked -p panzk-zkvm --example guest_portfolio -- "$W/leaves" > "$W/census.tsv"
t() { "$TEST_BINARY" --ignored --exact "fixed_point_recursion::journal::$1" --nocapture --test-threads=1; }
# Register each item in order; the second sees the first item's head.
DWW_OUT="$W/s1" DWW_ITEM="$W/leaves/pay1-Keccak256" t register
DWW_OUT="$W/s2" DWW_ITEM="$W/leaves/pay2-Keccak256" DWW_PRIOR_HEAD="$W/s1/head" t register
panzk/lean/.lake/build/bin/panzk-fp-pcs-emit --positional --journal "$W/registry" "$W/s1/grammar,$W/s2/grammar" 29/188
mkdir "$W/cold"; cp "$W/registry/fp_with_leaf.sembook" "$W/cold/"
for i in 1 2; do
  item="$W/leaves/pay$i-Keccak256"
  DWW_OUT="$W/step$i" DWW_ITEM="$item" DWW_FP_PCS_INLINE="$W/registry" \
    DWW_HEAD="$W/s$i/head" DWW_PREVIOUS="$W/step$((i-1))/receipt" t append
  cp "$item.sembook" "$item.kind" "$W/cold/"
  DWW_OUT="$W/step$i" DWW_ITEM="$W/cold/${item##*/}" DWW_FP_PCS_INLINE="$W/cold" \
    DWW_HEAD="$W/s$i/head" DWW_PREVIOUS="$W/step$i/receipt" t reopen
done
(cd panzk/lean && lake build PanZk.Zkvm.JournalInduction)
```

Each step's append log prints `host_openings=0 guest_openings=N`, and the
reopen log names the parent route the next step needs (`successor B/Q`),
which must be registered with the emitter before step one is issued. For
independent single-entry journals, register each item without
`DWW_PRIOR_HEAD`. Only the experimental library tests load this book. The measurements used scoped rustc test
builds with warm dependencies. The hbox scratch build excluded the
unrelated Word IVC module because its cached Sheetpan predated that API.
No full workspace build was run.
