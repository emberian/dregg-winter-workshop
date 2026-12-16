# Exit2 · a dedicated one-note proof

A fresh Chrome wallet received a synthetic ETH deposit and produced complete
withdrawal calldata in Wasm. A separate local fee payer submitted those
bytes after Chrome closed and the root changed. The Lean-generated
vault verified the proof and transferred 739 wei in **7,807,428 gas**
on Osaka Anvil. The other run with the same code cost 7,815,676 gas.
[Receipts](p3-exit.json) include two runs per layout, the ordinary
graph pins and separate setup costs. These are standalone one-note
withdrawals. Neither cost divides by users or notes.

## What the verifier checks

The request consists of 32-byte scope, root, nullifier and asset fields,
a little-endian 128-bit payout and a 20-byte destination followed by four
zero padding bytes. The transcript absorbs the profile, Keccak constants
and all 168 bytes before deriving the gate challenges. Amount, destination
and nullifier must be nonzero. The secret and salt are 32 bytes each.

* Owner hashes the eight ASCII bytes `EXIT/OWN` followed by the secret.
* The commitment hashes `EXIT/CMT`, asset, amount, owner and salt.
* The nullifier hashes `EXIT/NUL`, scope, secret, commitment and index.
  The 32-bit index is zero-extended to eight little-endian bytes.
* Each internal node hashes four ordered 32-byte children. At each of
  16 levels, the circuit uses two constrained all-zero or all-one masks
  to select the child equal to the preceding digest. The same masks
  reconstruct the index used by the nullifier. The last digest must
  equal the receiver's root.

The four preimage lengths are 40, 120, 112 and 128 bytes. Each fits
one Keccak256 rate block with padding. The 19 permutations require
456 rounds. The circuit omits dummy inputs, change commitments and
balance addition. The public payout is the exact amount inside the
committed note. No separate assertion of balance equality is needed.

The [Rust prover and verifier](../../dreggference/scripts/p3_exit.rs)
use separate 20-bit gate and witness tables. A masked gate sumcheck with 20 rounds reduces to three
readings. A second sumcheck contracts their affine wiring and the mask
terms against two XOR shares of the witness. It uses one share selector
and 20 bit coordinates. The verifier generates every affine form and
evaluates the wiring at the derived point. It then checks the same value
and point against a salted Plonky3 binary WHIR opening. The 21-variable
profile uses log inverse rate 8, folds 4/3/3, first reduction 2, five
terminal variables, one OOD sample per commitment and zero grinding.

## Round-major layout

The earlier Exit1 layout put each permutation into 25 consecutive states.
The public verifier counted residues modulo 25 to recover round numbers.
Exit2 groups the same round across 16 membership hashes and groups the
three other hashes separately. For round r and local port p, the source
states are 16r+p and 384+4r+p. After the last round the targets are
480+p and 508+p. Each state spans 32 words, of which 25 carry Keccak
lanes. The ordinary witness uses the fourth port of the three-port block
for level-local temporaries. Its 16 child words per level are the input
lanes themselves. Removing 256 copy checks and grouping each level into
32 gate positions gives 595 ordinary slots starting at 15,360. The
mask slots still start at 15,872 in the separate witness table.

The [regular evaluator](../../dreggference/lean/Dreggference/Evm/P3ExitRegular.lean)
sums over matching ports once and handles the last transition as a
correction to the ordinary successor. The [ordinary compiler](../../dreggference/scripts/p3_exit_ordinary.py)
factors the four common high bits out of every gate address. Its
program went from 1,069 products to 619 after the layout change and
562 after prefix extraction. Two alternative groupings used 655 and
1,238 products and were discarded.

| Inclusive gas | Exit1 | Exit2 |
|---|---:|---:|
| Keccak wiring | 1,186,993 | 927,926 |
| Ordinary wiring | 1,764,601 | 1,025,445 |
| Entire outer check including both rows | 3,567,710 | 2,569,487 |

The outer check saved exactly 998,223 gas in both runs. The proof
transcript now uses the Exit2 profile. The old ordinary graph failed
the deployment pin check. The note preimages, WHIR dimensions, ring
advice domain, folding and Merkle kernels are shared with Exit1.
Each test deploys a new isolated pool. No migration was attempted.

## Funded experiment

The [pool](../../dreggference/lean/Dreggference/Evm/ExitVault.lean)
derives each leaf from the transaction value, owner and salt, and
updates a depth-16 quaternary tree. The proof scope binds the chain
and deployed vault address. Changing the deployment nonce on each run
changes that address. The deployment pins an independently generated
ordinary wiring graph and the addresses of all verifier modules before
funding.

The [browser](../../dreggference/web/scripts/p3-exit-funded.mjs)
generates a fresh synthetic secret in Chrome and gives the depositor
its owner hash. The host funds seven leaves, with the 739-wei note
at a randomly selected position. The browser rebuilds the path from the deposit logs,
checks the resulting root and proves the full withdrawal to a fresh
destination. The owner key stays in the browser. A native replay
checks the public packet and matches its reconstruction against
the exact browser calldata. A Python implementation independently
matched all 3,624 advice bytes in the original Exit1 test.

The [local driver](../../dreggference/scripts/p3_exit_evm.py) adds
an eighth deposit after proving. The older root stays eligible. The
vault checks the proof, consumes the nullifier, debits liability and
pays the fixed address. Seven one-wei test deposits remain backed.
The other deposits use synthetic random owner hashes and serve as
tree inputs. This run exercises one withdrawal.

| Second run | Gas |
|---|---:|
| Ordinary transaction intrinsic charge | 863,136 |
| Gate and wiring checks, including both evaluators | 2,569,487 |
| Polynomial opening including ring advice, folds, Merkle and terminal | 4,325,007 |
| Remaining vault and call costs | 87,309 |
| **Total** | **7,844,939** |

The calldata floor was 2,126,340 gas for 53,040 bytes. Ordinary gas
dominated. The table uses inclusive costs only at the top level.
The ring runs both directly and inside transcript replay. Adding all
nested entries in the archive would double count work.

Chrome spent 1.924 s creating, self-checking and encoding the proof,
with 27.31 MiB of Wasm linear memory. The native proof was 52,973
bytes before conversion to the EVM format. The independent native
check took 9.98 ms. These timings exclude setup and transaction
inclusion. The first run cost 7,863,129 gas.

The funded runner refused 19 changed inputs and lengths. A separate
snapshot gave the selected destination a reverting fallback. The failed
payout consumed 7,818,158 gas and left the vault balance, liability,
root, recipient balance and nullifier unchanged. After restoring the
destination the original proof paid successfully. Replaying it cost
the data floor and produced no second payout. Native checks also
refused changed secret, path, position, all 21 request words, six
packet locations and two frame lengths. A fresh S03 rate-5 encrypted
delivery and both exits passed after the shared kernel edits. For Exit2 a dense field oracle matched two random and 40 boundary
evaluations, and the factored ordinary graph matched a direct independent
evaluation. Kimi's review prompted the graph version check and explicit
top-level gas residual. GLM returned no report.

## Two-tree control and the 5M budget

The native and browser `--two-trees` experiment uses the same Exit2 gates and
request, with a distinct transcript tag. It folds five variables first,
reduces the domain by one bit, folds four more and terminates with six.
The pinned constructor accepted the same 104-bit PCS target with zero
grinding. Native proof generation, separate verification and all 29
receiver controls passed.

| Synthetic native proof | Funded layout 4/3/3/5 | Candidate 5/4/6 |
|---|---:|---:|
| Proof bytes before EVM conversion | 53,492 | 46,194 |
| Queries | 67 | 45 |
| Base symbols | 432 | 864 |
| Extension symbols | 320 | 288 |
| Terminal coefficients | 32 | 64 |
| Native proving, one run | 1.19 s | 1.00 s |
| Native verification, one run | 9.19 ms | 8.62 ms |

The earlier native data control measured the Postcard packet plus request.
The updated meter sends exactly the browser decision, including advice.
The two-tree Chrome run generated and self-checked a 46,047-byte proof
and emitted 45,848 decision bytes in 1.826 s, with 27.31 MiB of Wasm
linear memory. Native replay reproduced those bytes. An empty Osaka
account charged 1,838,780 gas. The ordinary intrinsic component was
748,112 gas. No EVM verifier accepts this schedule yet. The 104-bit
constructor input alone does not establish end-to-end security.

I also screened 1,280 raw WHIR geometries across packed and unpacked
tables, log inverse rates 2–9, first folds 2–6, domain reductions 1
through the first fold width, and later folds 2–5. Putting one bit per
base field element would let the verifier ask a direct field question
but expands the initial table by 64 at equal rate. For rate 8 and
the current 4/3 fold settings the raw configuration changes from
27/22/18 queries to 27/22/18/16/14. This still needs a bitness
check. One potential check is to authenticate both W(r) and W(r²)
for a fresh random point r and require W(r)² = W(r²), squaring
coordinates individually. In characteristic two this tests whether
all the coefficients of the multilinear polynomial are binary. The
protocol must commit before sampling r and account for both claims
and their disclosure. This is a proposal only.

## Difference folding

Let w be the multilinear interpolation weights of a row x. For any
column j the fold equals x[j] + Σ over i ≠ j of w[i]·(x[i] + x[j]).
The weights sum to one by construction. In characteristic two the
difference is XOR and commutes with linear basis conversion. No new
challenge, commitment or proof byte is required.

The [Lean emitter](../../dreggference/lean/Dreggference/Evm/P3NativeFold.lean)
uses the last symbol as the reference, with the distance to it on the
stack. This saves one multiplication per row in all three trees. Rate
5 and 8 random and boundary payment folds matched the independent
arithmetic evaluator. The funded Exit2 fold fell from 1,057,170 to
1,015,161 gas. The larger fold module cost 121,158 extra deployment
gas in the sample. That cost is recovered after three uses at this
saving. The two later receipts are in `differenceFold`. Their full
totals also vary with the authenticated paths and calldata contents.

| Funded run | Intrinsic | Outer | Entire opening | Other vault and calls | Total |
|---|---:|---:|---:|---:|---:|
| A | 871,364 | 2,569,487 | 4,287,316 | 87,509 | 7,815,676 |
| B | 866,304 | 2,569,487 | 4,284,253 | 87,384 | 7,807,428 |

## Signed Solana comparison

The [SBF meter](../../dsig-v2/crates/dsig-solana-sbf/bench/p3/src/exit.rs)
consumes the same public decision bytes. The first two rows use the
exact funded calldata above. The candidate uses a synthetic fixed
request with fresh proof randomness. These are separate samples.
A paired native control on the same request gave the same ranking
(982,143 vs 1,291,441 CU). All figures use local signed LiteSVM v1
transactions, stage creation, contiguous writes and rent return.
The largest signed packet was 4,075 bytes.

| Layout | Decision B | Packets | Total CU | Peak CU | Fees in lamports | Returned rent in lamports |
|---|---:|---:|---:|---:|---:|---:|
| Three trees A | 53,552 | 15 | 981,585 | 364,633 | 80,000 | 272,877,280 |
| Three trees B | 53,232 | 15 | 979,221 | 363,884 | 80,000 | 271,251,680 |
| Two trees | 45,848 | 13 | 1,290,213 | 685,679 | 70,000 | 233,740,960 |

The [test](../../dreggference/crates/dreggference-sdk/tests/p3_meter.rs)
checks salted Keccak memberships, row folding, selector coordinates
and direct evaluation of every final query. A separate preinstalled
account supplies coins, positions and expected answers. Its creation
is excluded. Changed roots, rows, salts, terminal coefficients and
siblings fail. A changed oracle coin fails. Rejecting the last sibling
rolls back that upload. Changing the request alone still passes all
isolated tree checks. Full transcript replay, outer constraints, ring switching,
the remaining WHIR equations, authenticated progress and vault effects
are outside this meter. These fees cannot be quoted as a SOL exit.

Before sharing base weights, a valid two-tree sample exhausted the
1.4M CU packet budget when checking everything on the final write.
The meter now checks each tree as soon as its sibling tape is complete.
The preceding prefix fails. This needs no extra transaction on these
samples. A paying program would need to persist completed checks,
bind them to the same session and derive its own challenges. The
current stage is disposable and cannot authorize payment.

The SBF kernel shares the weights of all 27 base rows and takes their
first word as the reference. This saved 51,133 CU on a 16-word first
tree and 111,575 on a 32-word one in the intermediate comparison. The
two-tree schedule still doubles base symbols and increases the final
direct folds from 18 × 31 to 18 × 63. Prefer three trees for now.
A real Solana statement also needs a full 32-byte destination, a
lamport range check and program, genesis and pool scope. Keep those
bindings explicit in the transcript. The ETH request cannot authorize
a Solana payment.

## Remaining work

Run B needs another 2,807,428 gas of savings. Removing the entire
outer computation would still leave 5,237,941. At the same execution
cost, the smaller decision saves only 118,192 intrinsic gas. The
empty-account floor does not bind in the paid run. The ring's
1,805,010 inclusive gas covers two distinct calls. The short entry
expands low coordinates for transcript replay. The full entry checks
the tensor, folded advice and final identity. Deleting either drops
a required check. GLM suggested inspecting this overlap and pricing
the ordinary intrinsic delta. Kimi returned no substantive second
review in this round.

A joint target for both machines is to reduce the cost of checking
the public wiring and converting between bits and packed field words.
One experiment is to use the same word-addressed Keccak layout for
both the outer gate evaluation and the commitment, then charge all
extra constraints needed to establish individual bit operations. At
the current prices even a free ring leaves 6,002,418 gas, so that
experiment must save over 1M elsewhere as well. Compare the complete
decision, browser memory, signed packet sizes and CU before changing
the proof profile. Keep a standalone exit independent of aggregation.

This experimental pool supports public deposits and full withdrawals.
It uses its own note, owner and nullifier rules. It has no private
transfer circuit, passkey recovery or Lair authorization integration.
The synthetic depositor and test driver know the funded note and
its payout. The new layout has no rank screen or general hiding proof.
The Lean compiler refinements link generated programs to their DSL
execution under the stated premises. They do not establish end-to-end
cryptographic soundness or economic safety.

## Reproduce

Use warm native release libraries, the single-threaded coset dependency
target from [the wallet build](p3-salted-delivery.md), warm workshop
Wasm libraries and Lean artifacts. NODE_PATH must resolve Playwright.
Run from the workshop root.

```sh
DSIG_THREADS=2 LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1 python3 -B dreggference/scripts/p3_exit.py --deps "$P3_NATIVE_DEPS" --browser-target "$P3_WASM_TARGET" --settle
```

To run the two-tree browser and data-only control, then its Solana meter.

```sh
work=$(mktemp -d)
export DSIG_THREADS=2 RAYON_NUM_THREADS=1
python3 -B dreggference/scripts/p3_exit.py --deps "$P3_NATIVE_DEPS" --browser-target "$P3_WASM_TARGET" --two-trees --meter --out "$work/two"
export P3_INPUT="$work/meter"
python3 -B dreggference/scripts/solana_exit_shapes.py "$work/two/browser" "$P3_INPUT"
(cd dsig-v2/crates/dsig-solana-sbf/bench/p3 && cargo-build-sbf --features rate8 --arch v3 -j2 --sbf-out-dir "$work")
export P3_METER_SO="$work/p3_meter.so"
cargo test -j2 --locked -p dreggference-sdk --test p3_meter -- price_exit_sections --ignored --nocapture
```

For a funded comparison, point the exporter at the `funded` subdirectory
of a fresh `--settle --out` run and use a new P3_INPUT directory.
The optional `--out` takes a new directory for local test artifacts.
Without `--settle` the command exercises a deterministic test request.
The separate `--meter` mode measures calldata alone at an empty address.
