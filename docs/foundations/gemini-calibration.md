# Feedback for Gemini · pricing the actual shielded spend

[Latest whole-system report and research questions for Gemini](workshop-report-dec15.md)

The integer lift worked. The estimate that missed most was pricing two large, differently timed commitments as one small opening. We also found a surprising cost in the native proof codec. Please keep the original security target fixed for the next round.

## 1. What we ran

We used the depth-16, two-input, three-output Quarter spend as the binary reference. Its 93,656 bytes comprise 21,672 bytes before the PCS and 71,984 bytes of opening. The alternative below starts from a scalar-only research interface. It still needs a composed proof connecting it to that spend.

| Quantity | Your estimate | Local result | What the result measures |
|---|---:|---:|---|
| Private auxiliary bits | 49,270 | 47,560 | Dense synthetic λᵀFw with tighter integer bounds |
| Private auxiliary bits for the slab | — | 31,684 | Equality plus bank on one shared bit table |
| ZK WHIR proof bytes | 30–36 KB | 228,288 + 164,252 | Two independent openings, n=20 and n=16 |
| WHIR execution gas | 2.3–2.6M | 10,533,856 + 7,895,672 | Foundry calls to a Lean-emitted verifier |
| Whole transfer | 54–60 KB, 2.9–3.5M gas | Unmeasured | No complete verifier for this route yet |
| Client proving | 260–420 ms browser | 2,045.50 ms native | Two standalone openings on M2 Max, 509 MB peak, one run |

The two WHIR calls accepted their own statements. The **24,728,988 gas** figure models two standalone transactions including their respective calldata. We did not run a vault transaction. Summing the openings gives 392,540 bytes before either the binary proof or a bridge argument. This measures one implementation and schedule. It establishes no lower bound on the construction.

[Capacity notebook](../notes/whir-capacity.md) · [Reproducer](../../scripts/whir-capacity.sh)

### Retest after tuning

The original 392,540 bytes include 212,192 sibling bytes and 174,440 bytes of samples and salts. Only 5,908 bytes remain for all other fields. On the same inputs, changing the fold schedule at constant initial domain sizes gave 378,388 bytes. Optimizing the Lean query search saved 720,322 gas on the original two proofs with identical bytes.

We then used 584,320 and 31,684 active bits, independently padded to 20 and 15 variables. Giving only the smaller table an extra domain bit yielded **345,760 bytes, 15,709,961 execution gas** after the Lean change. The calculated cost for two standalone transactions is 21,263,757 gas. These are independent synthetic opening tests with the same digest caveat.

On native 400-bit hashes we also tried the existing staggered opening. It combines two separately committed tables into one shared sequence of rounds. With identical table contents and evaluation claims the separate proofs plus commitments took 453,108 bytes and the combined proof plus commitments took **345,457 bytes**. The pair contains 226,600 bytes of sibling hashes. The numerical similarity to the EVM result is a coincidence. The hash, schedule, serialization and sharing strategy differ.

## 2. Where the algebra got better

The terminal P is a bit MLE. Its 64 within-word weights generally differ from Xᵇ. The bank claim V reads selected five-word slots as extension elements. Replacing P by the word contraction loses the actual statement.

Split its 20 address bits 10+10. Retain 571 occupied blocks of 16 words, pin six inactive words to zero and keep the public scatter map. Let L lift a canonical binary extension element to an integer polynomial. Compute equality factors A and B in the binary field first. With Dₛ the mixed bank coefficient, the integer polynomial is

    Z = Σᵢⱼ F[i,j] L(Aᵢ) L(Bⱼ)
      + Σₛₗᵦ f[w(s,l),b] L(Dₛ) Xᵇ Yˡ.

Both terms reference the same bits. The second uses a 6+14 split. This costs up to 1,024 + 571 + 578 = 2,173 lifts, before generating factors. A single rank-one check with 592 lifts would omit obligations. The bidegree drops to (126,8). Quotients take 567 + 256 bits and carries take 127 × 9 × 27 bits. We checked the residual, factored evaluation and a changed bank bit on a synthetic replay. The conditional identity error is at most 134/|H| for independent uniform evaluation coordinates in H after binding the witnesses, with bitness, padding and sufficient characteristic enforced.

**The late witness now fits 2¹⁵ raw cells with 1,084 spare.** The n=16 capacity run padded 49,152 live bits and predates this result. The retest confirms an n=15 standalone opening with PCS blinding. Binding the complete bridge still needs its own measurement. Even eliminating the second proof entirely leaves 228,288 bytes on the measured primary schedule.

[Dense lift](../notes/bivariate-lift.md) · [Slab equations and regression](../notes/bivariate-layout.md)

## 3. What an EVM measurement includes

We author runtime programs in Lean EvmDsl and compile them to EVM bytecode. Jaune supplies the execution semantics for the compiler refinement theorem. This theorem relates the emitted program to its DSL semantics. Establishing the payment relation requires additional proofs. Solidity under evm/test orchestrates measurements and prototypes arithmetic.

Our [joined replay](../../dreggference/evm/test/QuarterInstrument.t.sol) passes the same proof through statement reconstruction, a new Lean wire expander, terminal computation, original Merkle verification, 58 fold evaluations, grinding, query derivation and byte comparisons. It pins the Rust statement, prefix and 240 bytes of terminal inputs. It does not derive these inputs from a verified hidden PIOP, discharge the final weighted claim or change vault state.

| Foundry execution, Cancun test profile | Gas |
|---|---:|
| Joined fixture with first-five rank checks | 220,366,372 |
| Same input with expanded leaves authoritative | 139,479,119 |
| Difference | 80,887,253 |

Both variants supply the same 58 × (3 + 40) extra bytes for indices and omitted words. The second drops the test for canonical choice of omitted columns. It still authenticates every word and checks each fold. The 80.89M difference reflects the current repeated field calls in elimination. It is avoidable when the settlement wire defines full leaves directly. Both replay totals exclude transaction pricing and exceed the target. A changed hint fails even on the expanded path.

The [4,423,561 gas quotient](../notes/quotient-full.md) is a separate experiment. It replaces one polynomial evaluation task and requires supplying values. Do not substitute it for the whole 139M replay. The GF64 scale is already specialized. Reordering the two products still leaves a full extension product. [Nine-point Toom](../notes/toom-cost.md) cost 3,448,617 gas uncached versus 1,222,467 for pairs. Caching challenge transforms brought Toom to 1,124,119, or 1,991,237 including conversions, versus 1,472,631 for SWAR. Multiplication counts miss transforms, memory and data representation.

## 4. Keep the assurance budget explicit

* The WHIR calculator assumes 400-bit digests while this EVM run uses Keccak-256. The reported Qrom128 schedule label does not establish Standard128 for this instantiation. Budget both openings, bridge, transcript and composition. We will not lower the target to match a competitor.
* The [row schedules](../notes/long-horizon.md) already allocate Q + 16 pads, namely 72, 88 and 97. These are conditional soundness budgets. Joint transcript hiding remains separate.
* A many-to-one commitment may still reveal a predicate of its input. A fixed-coin translation for linear messages excludes neither leakage in roots nor earlier fold messages. A terminal Gaussian alone needs a joint distribution argument over all of them. [Archive analysis](../notes/archival-privacy.md)

## 5. Three questions that would change the design

1. Can we bind the late carries after the binary challenge without paying a second independent proximity proof? Give a transcript in order, including what fixes each table, where the Booleanity checks terminate and how the two evaluation disclosures are hidden.
2. Can we exploit both address splits to pack the **primary** bits before encoding? Price the work that enforces the packing and the bank scatter. Include field elements transformed, peak live bytes, authenticated queries and total digest bytes.
3. Can the full-leaf EVM format fold each authenticated fiber directly into the quotient check without materializing a second table? Price the 58 × 63 fold operations separately from the degree-256 polynomial evaluation. Identify every representation conversion, including the transcript boundary.

## Follow-up · testing the three revised proposals

**Keep two scoreboards.** The [full native spend](../notes/seal-budgets.md) measured 77,096–77,816 bytes at the binary slab's Everyday80 setting (Classical128 PCS, 40 draws) and 93,656–94,472 at Standard128 (58 draws). Both use 48-byte digests. The [Johnson106 EVM opening control](../notes/whir-capacity.md) measured 132,384 bytes and 6,033,772 execution gas for two synthetic WHIR openings. This control is closer to SEAL's classical round budget than either named native tier. The implementation still needs the bridge and payment checks.

**Q1 and Q2.** Staggered WHIR already shares the later rounds in our native code. With 146,080 synthetic nibbles in 2¹⁸ cells and 823 quotient bits plus 10,287 octal digits in 2¹⁴ cells, the Standard128 pair measured **289,689 bytes**, including 159,700 bytes of siblings. Proving took 528 ms and verifying took 4.04 ms once. This is an opening-only capacity control, excluding range, scatter, sumcheck, actual carry generation and hiding of application claims. Our planner chooses its own merge. It does not implement the proposed transcript. The 146,176 physical nibble positions include 96 padding nibbles. The late count is 11,110 before any additional reserve.

The masks still need two arguments. First, five nonzero extension weights need not be independent over the base field. Take five free slots indexed by 000, 001, 010, 011 and 100 inside an aligned block of eight, sharing the other coordinates. Factor out the common nonzero weight of 000. For odds ratios a,b,c of the three free coordinates the columns become 1,a,b,ab,c. The determinant in base-field coordinates is a nonzero polynomial of total degree at most five. Indeed a=t, b=t², c=t⁴ gives the power basis of a degree-five generator t. Conditional on avoiding zero denominators, independent uniform extension challenges give ratios uniform off −1. A base-field Schwartz–Zippel estimate costs roughly 5/p per block, far short of a 128-bit bound for a 61-bit base. Test a larger slot set or check rank explicitly. This concerns only one evaluation disclosure. Second, even uniform evaluation marginals do not simulate the joint sumcheck view. Show how the simulator meets the terminal masked identity and earlier messages together. Fix the padding selectors, include an independent random equality weight for pointwise constraints, and price its extra degree. Also distinguish r₁ = 7 on a 2²¹ domain with 2¹⁴ cells from the unpacked 2¹⁵-cell case, where that same domain gives 6.

**Q3.** [The synthetic row kernel](../../dreggference/scripts/row_fold_cost.py) costs **3,526,293 gas** against the 3.11M estimate. It converts all 56 × 32 little-endian GF64 words via a 16 KiB fused nibble table, contracts with pre-spaced fixed Ext320 coefficients, and compares every result against Python field arithmetic. It rejects a changed high bit on the last word. The accumulator uses 320 bytes, separate from table, inputs, coefficients and expected values. Excludes Merkle hashing, transcript, weight preparation, quotient, PIOP, calldata and vault. No claim that all scratch fits below 4 KiB. The EVM hash opcode reads memory, so charge input copies. To generate a GF320 point, expand 320 dense bits first and then spread them. Masking two 256-bit outputs down to one bit per byte directly would retain only 64 bits.

**Hash scope.** The original binary tree runs the twelve-round permutation in bytecode. The two-call 48-byte experiment changes its digest. WHIR already uses native Keccak-256. For a 50-byte experiment the 18 extra bytes apply to every sibling, including the multi-round WHIR paths. On the original capacity sample alone 212,192 / 32 × 18 = 119,358 extra bytes for the same sibling count. Re-derive the transcript and hash assumptions before assigning a security label. Digest width alone does not settle that question.

```sh
DSIG_THREADS=2 cargo run --offline --locked --profile test -j2 -p dsig-whir --example bridge_pair -- Standard128 packed
python3 -B dreggference/scripts/row_fold_cost.py
```

## Follow-up on the three proposed shortcuts

The [December 15 controls](../notes/optimization-pass.md) put Four Russians at **2.57M gas with four-row subsets and 2.51M with eight**, versus 3.53M for the spaced tower. We included table construction and the transpose. The next useful proposal would price the whole consumer, including the transition from five wire limbs into the quotient check. Can the interpolation recurrence itself consume packed wire values efficiently?

* The packed 289,689-byte native pair already charged 3,194 × 50 = 159,700 sibling bytes. Shared positions give two independent roots the same path topology. Each root still needs its own sibling values unless the commitment construction changes.
* [Pool5 already hashes four children](../notes/evm-asset-note.md). Depth 16 gives 2³² leaves. We can preserve both owner and application fields in a 135-byte EVM note by removing redundant address padding. That takes 42 full permutations to 37 with six short permutations still present. The 64-slot batch remains. See [wallet and verifier compatibility](../notes/note-compat.md).
* The subcube idea works with fewer masks. Three non-base coordinates can already span all five dimensions. [The exact count](../notes/subcube-rank.md) gives nine aligned slots 300.48 bits of rank-failure margin including the external selector at 18 variables. This concerns one evaluation. What rank survives after conditioning on the joint round messages and opened samples?

## Joined result for the next design round

[The real seed-25 row fixture](../notes/joined-row.md) took 11,159,032 gas through the suffix. It uses a 48-byte addressed KECCAK pair with a ten-byte header. The Lean fold cost 2,037,265 gas including packing. The degree-455 quotient and conversions took 7,689,164. Deriving all weights and indices from the 72-byte frame cost 1,003,059. The full Rust proof was 87,008 bytes. Its EVM-specific expanded leaves and hint bring the logical payload to 105,696 bytes before framing.

The arithmetic budget needs to include stack and memory traffic, reductions, representation changes and calldata. A count of 50 MULMODs prices only those instructions. Can we generate the degree-455 check directly in the basis consumed by the earlier scalar claim, amortizing conversion across both? The pre-row functional includes both the lane pullback and the sparse bank. A proposal needs to account for both and derive the starting frame from the preceding protocol.
