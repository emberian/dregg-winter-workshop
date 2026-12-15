# Where the open replay bytes go

**Historical DRGRPLY1 breakdown.** The [current funded path](funded-inference.md) uses DRGRPLY2, including packed outputs. Its byte shares must be measured separately. Run `python3 -B scripts/check-evidence-costs.py` for the arithmetic of this table.

The [two-step fixture](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L16854)
uses synthetic [Tiny-Test](../../hfhss/crates/bonsai-model/src/config.rs#L233)
weights despite its model label. Three GDN blocks and one GQA block each
prove four projections. Their input × output widths are 256 × 1024
(256 × 768 for GQA), 256 × 256, 256 × 1024 and 512 × 256.
Fusion shares an input across mixer branches and across FFN gate/up.
The 256 × 64 head sees only the final row. Each projection has one
sumcheck and one weight opening covering all its token rows.

The [bundle writer](../../dreggference/crates/dreggference-node/src/verifiable_math.rs#L2223)
gives the following counts in bytes. The totals come from the test log.

| Field | Two-row prefill | One-row decode |
|---|---:|---:|
| Header through projection count | 186 | 186 |
| Projection names, dimensions, three commitments and x/y lengths | 3,056 | 3,056 |
| Output values y | 160,256 | 80,384 |
| Matmul claims, round counts, polynomials and final evaluations | 18,908 | 18,908 |
| Scale openings including empty table lengths | 29,553 | 29,553 |
| Weight opening framing and tile evaluations | 1,428 | 1,428 |
| Akita tile roots and proof blobs, by subtraction | 886,897 | 887,202 |
| Adjacent projection links including count | 1,044 | 1,044 |
| Sampling proof and absent rounding certificate flag | 470 | 470 |
| **DRGRPLY1** | **1,101,798** | **1,022,231** |
| Input values x omitted by replay | 83,968 | 43,008 |
| **DRGSTPL1** | **1,185,766** | **1,065,239** |

For T rows, x costs 8 × (5,120T + 256) and y costs 8 × (9,984T + 64).
The independent one-GQA fixture saves 8 × (1,280 × 2 + 256) = 22,528
bytes, matching 324,788 − 302,260. The four-layer names total 540 bytes.
There are 140 quadratic rounds (120 bytes each plus 124 fixed bytes per
projection) and 171 cubic scale rounds (160 each plus 129 per projection).
Each matrix fits one Akita tile, with 44 bytes of framing and a 40-byte
evaluation. The [inner encoding](../../dsig-v2/crates/dsig-lattice-pcs/src/outer_lab.rs#L606)
has variable lengths. The log gives no individual blob sizes. The split
assumes all 16 links carry both hashes across transformed activations.
Each equal-hash direct link would move 64 bytes from links to the residual.

## What a model holder can remove

Replay derives x from the prompt, state and preceding outputs. Each y
still travels once and drives replay. A verifier can recompute both
activation hashes and the links from these values before absorbing them.
Static tile roots can also be cached at model commitment time. The
scale tables already stay local, saving 177,152 bytes per step in both
formats. The [Akita proof](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck.rs#L1655)
depends on this step's challenges. Sharing weights across steps does
not make those proofs reusable.

The whole weight opening costs about **83% of prefill and 90% of decode**.
Subtracting it leaves 183,920 and 104,048 bytes before protocol changes.
An [open-weight verifier](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck/whir.rs#L710)
already demonstrates checking the final scaled weight evaluation locally.
Use a separate transcript domain for this mode because `akita_done`
feeds subsequent challenges. Pin the ordered weights and execution profile,
derive dequantization from the local weight format, and keep the matmul,
transition, scale, step-chain and sampling checks. Dropping fields from
an existing proof cannot perform this conversion.

The 2,834,432 projection weights occupy 620,032 raw PTQ1_0 bytes at
28 bytes per 128 weights, excluding the rest of the model.
[Replay setup](../../dreggference/crates/dreggference-node/src/bonsai_engine.rs#L6025)
currently discards each packed matrix. Retaining it lets the
[local evaluation](../../hfhss/crates/bonsai-model/src/four_russians_sumcheck.rs#L1127)
scan 708,608 packed trit bytes and 177,152 field-scale bytes per step.
The packed structure also stores 177,152 integer-scale bytes. These
are array sizes, excluding caches, scratch and extension-field arithmetic.
The [projection comparison](compute-reuse.md) times this scan and exact
recomputation on the same synthetic weights. At 6,144 × 2,048 with one
row it measured 5.759 ms for local weight evaluation and 3.198 ms for
the local product on warm operands. Whole-model timings on registered
weights, including cold setup, transport and audit replay, remain open.
