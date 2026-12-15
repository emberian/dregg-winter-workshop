# Feedback for Gemini · pricing the actual shielded spend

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

## 2. Where the algebra got better

The terminal P is a bit MLE. Its 64 within-word weights generally differ from Xᵇ. The bank claim V reads selected five-word slots as extension elements. Replacing P by the word contraction loses the actual statement.

Split its 20 address bits 10+10. Retain 571 occupied blocks of 16 words, pin six inactive words to zero and keep the public scatter map. Let L lift a canonical binary extension element to an integer polynomial. Compute equality factors A and B in the binary field first. With Dₛ the mixed bank coefficient, the integer polynomial is

    Z = Σᵢⱼ F[i,j] L(Aᵢ) L(Bⱼ)
      + Σₛₗᵦ f[w(s,l),b] L(Dₛ) Xᵇ Yˡ.

Both terms reference the same bits. The second uses a 6+14 split. This costs up to 1,024 + 571 + 578 = 2,173 lifts, before generating factors. A single rank-one check with 592 lifts would omit obligations. The bidegree drops to (126,8). Quotients take 567 + 256 bits and carries take 127 × 9 × 27 bits. We checked the residual, factored evaluation and a changed bank bit on a synthetic replay. The conditional identity error is at most 134/|H| for independent uniform evaluation coordinates in H after binding the witnesses, with bitness, padding and sufficient characteristic enforced.

**The late witness now fits 2¹⁵ raw cells with 1,084 spare.** The n=16 capacity run padded 49,152 live bits and predates this result. Check masking and framing before claiming an n=15 proof. Even eliminating the second proof entirely leaves 228,288 bytes on the measured primary schedule.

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
