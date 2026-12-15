# Browser payment and independent withdrawal on Osaka Anvil

The [direct Plonky3 route](direct-p3-payment.md) now settles in one local Osaka transaction per spend, with experimental blinding.

See [the four-call verifier](incremental-sharing.md) for the newer local run,
including an exact arithmetic control, interactive error bounds and
an independent withdrawal. The figures below describe the original verifier.

The [direct Plonky3 design](../foundations/direct-plonky3-settlement.md) and [funded hybrid](p3-settlement.md) describe different proof boundaries.

The local Lean vault accepted a fresh browser JoinSplit and paid 150 wei
to the recipient on a second proof. The sender used a 100 wei deposit
and a 100 wei target fill. Its outputs were 150 wei for the invoice,
45 wei change and 5 wei in the fee slot. The receipt check, nullifier
writes, leaf insertions and ETH exit ran on Osaka Anvil with the normal
transaction limit. The Solana terms in this rehearsal are synthetic.

The recipient issued an invoice before proving, retained its amount and
random salt, and closed its browser context. After the sender closed and
the relayer submitted the transfer and published the root, a fresh context
reopened the recipient's test identity. It found the commitment locally
among the published leaves, rebuilt the authentication path, and proved
withdrawal with a zero dummy second input. The harness checked both the
recipient's +150 and the vault's −150 wei balance deltas.

| Profile | Transfer | Root publication | Withdrawal | Total gas | Peak tx |
|---|---:|---:|---:|---:|---:|
| Everyday80 | 101,589,007 | 76,021 | 101,649,933 | 203,314,961 | 13,942,063 |
| Standard128 | 102,613,245 | 76,021 | 102,715,388 | 205,404,654 | 13,942,159 |

Each spend uses nine transactions including the vault spend.
The two spends and publication total 19 transactions. Everyday80 proofs
were 77,792 and 77,744 bytes. Including continuation transport, programs
and opening hints, the two spends used 385,284 and 385,252 calldata
bytes. The combined opening and vault calls cost 9,024,075 and 9,081,821 gas. Standard128
proofs were 86,432 and 87,680 bytes. Totals include calldata, logs, the
stage registry and vault effects. Deployment, funding, earlier publications
and unrelated deposits used to exercise root changes are separate.
Fresh entropy changes the proof, tree size and gas.

## Cost of carrying the arithmetic

Replaying the same 77,072-byte Everyday80 browser proof on Osaka isolates
the cost of a change in register lifetime. This comparison ends at proof
verification, before the vault call.

| Schedule | Verification tx | Calldata bytes | Gas |
|---|---:|---:|---:|
| Carry all padded sends from the first page | 28 | 1,528,720 | 267,018,099 |
| Read the sends once at the final dot | 27 | 1,017,932 | 227,247,220 |
| Also pack more operations per page | 21 | 845,588 | 216,479,411 |
| Reuse scratch, specialize public maps and improve field arithmetic | 12 | 472,976 | 103,225,333 |
| Fuse adjacent checks and shorten the initial transcript input | 9 | 384,164 | 101,471,079 |

The first change moved the dot out of the pages. The latest kernel
accumulates reduced Karatsuba products directly. The second raises the page arithmetic budget from 6M to 8.3M,
leaving room for input conversion, memory, calldata and event logs.
The maximum receipt in that replay was 14,197,225 gas.

The nine-call replay takes the first 23,392 proof bytes at preparation.
It binds them to the later bank input by hash. Preparation also runs the
first arithmetic page. Four more calls complete the public maps. The
sixth call derives the residual, runs the lane and scalar checks, and
contracts the bank against the projection before discarding the coefficients.
The seventh computes seeds and immediately expands the basis. The eighth
checks the terminal equation. The final call verifies the opening and, on
the funded deployment, executes the vault spend.

On that same replay the first five calls cost 58,160,824 gas. The other
four cost 43,310,255 gas. Even removing either group entirely would leave
substantial work. Sharing one checkpoint across payments would have to
compress both groups and charge for data availability, nullifiers, output
publication and individual exits.

The Forge test `testPageCost` holds the input and output counts, dispatch
loop and register addresses fixed. It measures 337,298 gas for 512 XORs and
5,201,811 for 512 products. The difference is about 9,501 gas per product,
or 100.7M when extrapolated to the 10,598 products on the 14 pages.
This is an incremental estimate for the earlier kernel. The current
interpreter gives 5,449 gas for the same MUL-versus-XOR comparison.
The 7,960 remaining page products alone add an estimated 43.37M gas at
that rate. The opening still takes 8.93M on the same transfer, including
transaction framing and calldata. Compiling dispatch
away cannot recover the product bill.

The 2.59M WHIR benchmark in COMPARISON.md covers a different opening and
public inputs. On Osaka, sending just the 77,424-byte Everyday80 statement
and proof as opaque calldata gives an EIP-7623 floor of 3,100,470 gas in
one transaction before adding ABI framing. The Standard128 envelope is
88,032 bytes with a 3,522,180 gas floor. These floors constrain the format
as well as the arithmetic. To compare with a few-million-gas payment,
budget a compact proof that binds the complete spend digest and discharge
of the public maps, opening, and hidden constraints. Include its calldata,
verifier, and vault effects in the receipt. Use the current staged
verifier as a differential oracle for that experiment.

## Reproduce

Use the local Rust, Lean, Foundry, Chrome, Playwright and web dependencies
described in the [wallet instructions](../../dreggference/web/README.md).
Emit the following contracts from the repository root if needed.

```sh
(cd dreggference/lean && export LEAN_NUM_THREADS=2 &&
  lake build Dreggference.Evm.EmitMain &&
  for name in DreggFiVault RowStatementEveryday RowStatement RowPrefixEveryday RowPrefix RowPage RowBind RowScalar RowFunctional RowTree RowFold RowSlots RowWord; do
    lake env lean --run Dreggference/Evm/EmitMain.lean --only "$name" || exit 1
  done)
(cd dreggference/web && DSIG_THREADS=2 CARGO_BUILD_JOBS=2 npm run build:wasm)
(cd dreggference/web && DSIG_THREADS=2 node scripts/evm-check.mjs --settle)
```

Add `--standard128` for the stronger control. The local relayer reuses
the scoped Rust test exporter to reconstruct leaves and prepare quotient
hints. Set `ROW_TEST_BINARY` to a warm dreggference-wire row-lab test
executable to skip the cargo invocation. The relayer receives only public
statement and proof bytes. Its acceptance decision has no EVM authority.

## What the vault accepts

The [stage contract](../../dreggference/scripts/RowStages.sol.in) is deployed
before the browser proves. Its public program is compiled from the fixed
JSP2 circuit, address tables and field equations. The vault fixes the
verifier address and the program digest. The verifier builds the 509-byte
statement from the spend inputs and binds the proof root in the transcript.
RowPrefix replays 264 Keccak pairs. The 5,748 fixed address words compress
to 972 bytes of runs in the runtime.

The [arithmetic compiler](../../dreggference/scripts/row_program.py) emits
20,918 operations including 7,960 extension products. It uses the same
WordAnd plan as Solana. It evaluates public wiring, Keccak linear maps
and round constants, pointer links, final claim batch, product openings
and padded messages. Each of five pages commits to its successor. The
[Lean page runtime](../../dreggference/lean/Dreggference/Evm/RowPage.lean)
takes the authenticated registers still needed from earlier pages.
The first page takes only the statement, proof, derived transcript and
fixed constants. The last returns the constant term and 578 coefficients. RowPage folds
the 571 padded sends directly from the hash-bound proof prefix into the
residual. Seven product alpha slots have no corresponding public send.
All three browser fixtures matched the Rust verifier element for element.

RowBind derives the 2,890 addressed weights, checks the lane equation
and derives the initial scalar. RowFunctional directly contracts the
bank and projection without materializing h. The last opening checks the
same root, frame, Y, grind, positions, expanded columns and quotient.
The verifier checks the opening and calls the configured vault atomically.
It exposes the digest to that vault through transient storage during the
call. A failed spend reverts consumption of the pending opening, so a relay
can retry it. The replay-only harness deploys with a zero vault, runs the
opening, and returns without issuing a receipt. The Lean vault calls
verifyReceipt with its own digest and enforces known roots, nullifier
freshness, liability and payment. The local test rejects a premature
spend, a changed program page, changed leaf, changed quotient hint,
changed memo and replay. The vault persists the spent nullifiers.

The orchestration, opening transcript and quotient are experimental
Solidity. The field kernels, prefix, arithmetic interpreter, tree, fold and
vault are Lean-emitted Jaune bytecode. Compiler refinement covers translation.
Cryptographic soundness, hiding, formal coverage of the generated arithmetic
schedule and production resource limits remain research questions. The
browser uses simulated passkey identities and a prearranged invoice. A
local relay submits the transactions. This run exercises direct vault
settlement separately from Lair policy routing and remote finality.

## Earlier measurements

The older partial measurements used a supplied bank or supplied terminals. The current
`--osaka` replay executes the full staged verification on the exported
proof. Use `--settle` for the two browser spends and vault balance checks.

To reproduce the browser-to-EVM path, use fresh output paths and the warm
browser artifacts. From `dreggference/web`, run

```sh
DSIG_THREADS=2 ROW_BROWSER_ENVELOPE=/tmp/browser-row.bin node scripts/evm-check.mjs --fill-only --row
```

Add `--withdraw-fill` for independent public-fill recovery or `--standard128`
for the stronger control. From the repository root, run

```sh
ROW_BROWSER_ENVELOPE=/tmp/browser-row.bin ROW_FIXTURES=/tmp/browser-row DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --features row-lab --lib -- evm_joinsplit::tests::browser_row_replay --ignored --nocapture
DSIG_THREADS=2 python3 -B dreggference/scripts/row_quotient.py --fixtures /tmp/browser-row --osaka /tmp/browser-row.bin
```

Set `DREGG_ROW_TIER=Standard128` for both commands when using that control.
Emit RowBind, RowPrefix, RowPrefixEveryday, RowStatement,
RowStatementEveryday, RowScalar, RowPage, RowFunctional, RowSlots and RowWord with EmitMain
before running Forge. The earlier sections below retain the prior isolated
measurements and their assumptions.

## Everyday80 demo

The default row generator now uses Everyday80. Set `DREGG_ROW_TIER=Standard128` for the control below, keeping the same setting across Rust and Python. Use a separate `ROW_FIXTURES` directory for each profile.

Seed 25 took 8,975,130 gas for the opening and 4,211,791 for the scalar consumer. With 1,567,544 intrinsic and a 167,749 settlement proxy the estimated subtotal is 14,922,214. Upstream state, initial scalar and weights still come from Rust. The [whole-system report](../foundations/workshop-report-dec15.md) compares the remaining budgets.

## Standard128 control

The depth-16, two-input, three-output Rust JoinSplit now produces a proof whose actual tree, transcript suffix, folded columns and projection pass one joined Forge instrument. It costs **9,825,412 execution gas** on seed 25. This is a partial verifier. It cannot authorize a payment.

| Same execution, in order | Gas |
| --- | ---: |
| Replay five row challenges, derive 32 weights, check grind and 56 positions | 396,546 |
| Check the native addressed tree including call overhead | 424,309 |
| Pack authenticated columns and call the Lean subset fold | 2,037,172 |
| Convert wire results and check the full GF320 quotient and interpolation weights | 6,967,385 |
| Total between gas counters | 9,825,412 |

This includes no fixture file reads, comparison to Rust reference outputs, transaction intrinsic costs, earlier circuit checks or vault writes. The 131.74M Quarter replay uses a different opening and different pins. Comparing these numbers as a speedup on the same operation would overstate the result.

The preceding seed-25 implementation used 11,159,032 gas. The updated transcript replaces a separate multiplier call and sorted insertion. The quotient streams eight-coefficient groups with a 60-element scratch buffer. The 16,448-byte relayer hint now interleaves the first four tower limbs per quotient coefficient and uses separate RowPacked challenge labels. Regenerate hints when reproducing the run. The underlying native proof is unchanged.

## What the verifier knows

Rust verifies the full statement, then exports the reconstructed columns. The EVM instrument starts with **72 supplied bytes** of transcript state after the lane and bank claims, plus the supplied root. It absorbs five pairs of field elements, the degree-455 projection and the nonce. It derives the weights and checks the sorted distinct positions against the tree. Each leaf goes directly from authentication to the fold. The quotient challenge binds tree, projection, contractions and hint. The instrument compares the computed weights and contractions against Rust only after stopping the gas counter.

The fixture inputs total 81,616 bytes, comprising 46,448 tree bytes, 18,240 projection bytes, 480 transcript bytes and 16,448 hint bytes. They overlap the native proof. Do not add the entire fixture to the native proof. Expanding the omitted five words in each of 56 leaves costs 2,240 bytes. The hint adds another 16,448. With the 87,008-byte proof that makes 105,696 bytes before any framing changes, assuming indices are reconstructed. This is a size calculation, not a submitted transaction.

The [tree](../../dreggference/lean/Dreggference/Evm/Jsp2Keccak400.lean) and [fold](../../dreggference/lean/Dreggference/Evm/RowFold.lean) are Lean-emitted runtimes. Their compiler theorems relate DSL execution to Jaune bytecode execution. Field correctness still relies on differential tests. The [transcript replay](../../dreggference/scripts/RowTranscript.sol.in) uses inline carryless arithmetic and reuses the projection buffer for a query bitmap. It and the [quotient](../../dreggference/scripts/row_quotient.py) are test instruments. To close the verifier, derive the frame and root from the statement and proof, verify hidden circuit and claim reductions, and enforce the sumcheck scalar recurrence and final dot product against the folded functional. Then connect the result to vault state and price an actual transaction.

## What transfers

* **Reusable arithmetic and representation.** The 32-row projection reuses weights across the queried columns. This enables subset lookup on the EVM and parallelism elsewhere. Another consumer needs compatible layout, field, degree and hiding analysis. The generic BinPcs and SemVM paths do not automatically inherit these numbers.
* **CPU versus EVM.** The row tree uses two KECCAK256 calls per digest, retaining 32 + 16 bytes. A 10-byte address (level, big-endian u64 index, branch) gives 266-byte leaves and 106-byte parents. Discarding 22 zero bytes saves 524,288 full permutations over the entire tree. The focused CPU test went from 159.40 to 137.54 ms. The earlier 12-round tree took 90.95 ms. Full-round SIMD is reusable across Keccak consumers.
* **Local payment costs.** In a two-thread native rerun without fixture I/O over seeds 23–25, median standard Quarter was 94,376 bytes, 200.08 ms prove and 5.32 ms verify. The EVM row variant was 87,008 bytes, 230.00 ms prove and 5.67 ms verify. These are Rust timings. The smaller proof comes with greater CPU work.
* **Settlement-specific work.** Spaced arithmetic and the quotient hint trade relay bandwidth for execution gas. Keep them out of the native wire. The hint accounts for more bytes than the entire reduction from Quarter to the row proof.

The experiment keeps the Standard128 schedule parameters, 48-byte digests and full-width algebra. Its new hash pair and transcript require their own soundness and joint hiding analyses. The 50-byte control is a separate experiment. Passing these tests does not certify a security tier.

## Reproduce

From the repository root with the local Rust, Lean and Forge toolchains, run

```sh
(cd dreggference/lean && lake build Dreggference.Evm.EmitMain &&
  for name in RowTree RowFold RowScalar; do
    lake env lean --run Dreggference/Evm/EmitMain.lean --only "$name" || exit 1
  done)
ROW_FIXTURES="$PWD/dreggference/evm/test/fixtures" DSIG_THREADS=2 cargo test --offline --locked -j2 -p dreggference-wire --features row-lab --lib -- evm_joinsplit::tests::quarter_row_lab --nocapture
python3 -B dreggference/scripts/row_quotient.py
```

The last accepted seed supplies the fixture. Omit ROW_FIXTURES to time native verification without writing files. The temporary Foundry project uses the repository's Cancun configuration and solc 0.8.30. The three tests check the joined path and changed round messages, nonce, position, leaf, fold weight, projection, quotient and interpolation weights.

## Scalar consumer on the same Rust spend

Regenerate the row fixtures above, then run `python3 -B docs/notes/row_scalar.py` (or point `ROW_FIXTURES` at the same temporary directory for both commands). The exporter adds diagnostic values in row-scalar.bin. It does not change the proof. The initial scalar, five row challenges and full column weights come from the Rust verifier. Python and a temporary Forge harness evolve the scalar using the ten transmitted coefficients and check the dot with the actual Y, skipping positions 72 through 127 in h. The regenerated Y was byte-identical to the joined fixture.

| Isolated pre-spread arithmetic | Execution gas |
| --- | ---: |
| Five updates | 56,207 |
| 456 immediate products and additions | 2,255,879 |
| Accumulate before combining tower limbs | 2,151,169 |
| Separate diagonal and mixed passes | 1,571,658 |
| Same passes in 19 blocks of 24 | 1,624,562 |

The split loop keeps five products on the stack, accumulating with XOR. Byte parity commutes with XOR. This argument does not permit deferring reduction through dependent Horner products. The blocked schedule can work on 23,040 bytes of expanded input pairs at once. The harness preloads both vectors and excludes this preparation from the counters.

These measurements are outside the joined total. They omit upstream derivation, input conversion, memory expansion and integration. In particular, binding the 2,890 bank terms absorbs 138,720 derived index and weight bytes before eta. Those bytes cost work even when absent from calldata. A direct verifier must derive its own initial scalar, challenges and weights. Never supply row-scalar.bin as evidence of these facts.

## Operand census and settlement budget

With `DSIG_ROW_H_CHECK=1`, seeds 23, 24 and 25 each gave four trivial products
and 1,825 full extension products in the 1,829-product factored h schedule.
No nontrivial operand pair qualified for the mixed base-field multiplier.
This counts the same schedule as the dense comparison, excluding construction
of the powers and phi table. It gives no measured gas or SBF compute saving.

Combining the unblocked split consumer and updates with the joined opening,
fixture calldata and vault proxy leaves 3,443,014 gas of modeled headroom
(16,777,216 − 9,825,412 − 1,713,176 − 167,749 − 1,571,658 − 56,207).
The arithmetic benchmark already starts with spread vectors. Sharing Y with
the quotient consumer avoids adding conversion twice. There is no second
conversion charge to deduct from this subtotal. The PIOP, h derivation,
remaining preparation and actual settlement still need a joined receipt.

## What transfers to Solana

Run `cargo test -p dreggference-sdk --test row_packets -- --nocapture`.
The SDK signs v1 packets with synthetic payloads of the exact seed 25 lengths.
Move the short final chunk to the front by changing chunk lengths while preserving
byte order. This fits init and five growth instructions beside the first write,
and freeze beside the last. The 3,800-byte writes already grow the account.
The size experiment assumes one signer, a frozen VK and no extra scratch tail.

| Payload | Bytes | Signed packets | First | Largest |
|---|---:|---:|---:|---:|
| Quarter | 94,376 | 25 | 3,596 | 4,061 |
| Row | 87,008 | 23 | 3,828 | 4,061 |
| Row plus full leaves and quotient | 105,696 | 28 | 3,516 | 4,061 |

These are serialized packet sizes only. The test does not run the instructions,
measure compute, or show that the staged verifier accepts JSP2. A different proof
length can require separate setup. The earlier 33 uploads and eight cranks were
an Everyday80 slab benchmark. The staged verifier already passes SolKeccak256
to its crank. The Spine vault consumes a verified stage. Neither that crank nor
its Standard128 weight/query measurement benchmarks this row protocol.

With DSIG_ROW_H_CHECK the compressed row verifier also compares a Four Russians
decoder against the direct dot product. After elimination, the inputs are the
27 transmitted symbols and five limbs of the evaluated projection. Precompute
eight groups of 16 subset sums of the inverse-transformed coefficients once
in 5,120 bytes of heap scratch. All three fixtures agreed. The fixed table helps
reconstruct the missing words before authentication. It does not eliminate
evaluation of the projection at the sampled points. Measure that work against
the five additional packets before choosing a quotient transport.

## Joined scalar consumer

The [Lean scalar runtime](../../dreggference/lean/Dreggference/Evm/RowScalar.lean)
replays five challenges and checks the final equation on the same Y. It takes
the upstream state, initial scalar and h from Rust. Its compiler refinement
theorem concerns compilation. The same reproduction loop now emits RowScalar.
All four joined Forge tests passed on seed 25.

| Step in the same run | Execution gas |
|---|---:|
| Row transcript | 403,078 |
| Native tree | 430,849 |
| Pack and call Lean fold | 2,037,195 |
| Quotient including conversion | 6,980,952 |
| Pack and call Lean scalar | 4,211,791 |
| **Total** | **14,063,865** |

The opening subtotal changed to 9,852,074 because of memory layout. Wire loads
and delayed XOR combination brought scalar packing and checking down from
5,806,521. This path has separate consumers. It does not reuse spaced inputs
as in the isolated benchmark. With the earlier intrinsic and vault assumptions
only 832,426 gas remains for the missing checks. The verifier must reconstruct
the upstream claims. The fixture inputs are not extra witness bytes to accept.
