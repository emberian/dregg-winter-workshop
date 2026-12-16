# Fourteen payload bits by choosing adjacent rounding directions

[Full model measurements](binary-round.json) · [Encoder and controls](../../scripts/epoch27/binary_round.rs) · [Report generator](../../scripts/epoch27/binary_round.py)

On Ternary Bonsai 2.5 27B, 14 prescribed binary syndrome bits were achievable in **all 626,688 tested tiles** by changing at most three of 127 active rounding choices. The 128th lane stays untouched. Every prescribed target matched after the changed floats passed through the real quantizer. This requires a different rounding rule. Exact nearest rounding gave almost no choice. The syndrome is a public message, with no evidence of model identity by itself.

## Construction and obstruction

Take the low bit of each signed ten-bit integer in a 128-lane rotated FFN down input. Over GF(128) represented by X⁷ + X + 1, use binary columns (x, x³) for each nonzero field element x, in polynomial-basis order 1 through 127. Set the spare column to zero. The active code is the primitive [127,113,5] binary BCH code. The program enumerates the syndrome of every set of at most three edits. All syndromes occur, so the matrix has rank 14. Distinct supports of weight at most two have distinct syndromes, ruling out nonzero codewords of weight below five. A pair and disjoint triple with equal syndrome exhibit distance five.

| Minimum active edits | Number of syndromes | Choices through weight three per syndrome |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 127 | 1 |
| 2 | 8,001 | 21 |
| 3 | 8,255 | 21 |

The 21 choices are disjoint because overlapping supports would differ on at most four coordinates. Consequently up to 20 frozen coordinates leave a choice for every nonsingleton syndrome. A frozen singleton itself cannot be reached within radius three. If at most 20 coordinates are frozen, choose another free coordinate j. The remaining pair syndrome has 20 disjoint triples besides that pair, at least one free. This gives a four-edit escape, tested separately for each singleton. The GGUF runs count failures at radius three and never invoke the escape.

Parity extension changes the count. For an even code with 14 syndrome bits over 128 coordinates, 8,192 syndromes require even-weight errors. Only 1 + 128 × 127 / 2 = 8,129 even errors have weight at most three. At least 63 syndromes are missing. In particular a proposed extended even [128,114,6] code cannot cover radius three. The common extension of the active BCH code adds a check and has dimension 113. We used a spare lane with no such parity guarantee.

## What changed numerically

The payload is a reproducible 14-bit SplitMix64 test word indexed by case, position, layer and tile, independent of activation values. Compute the difference from the actual syndrome by XOR. Freeze all exact integer inputs and all codes of magnitude 511, preserving the absmax anchors. Each eligible flip takes the other neighboring integer. If the nearest-rounding residual has magnitude d, the additional squared error is (1−d)²−d² = 1−2d in quantizer units. Minimize the sum over legal weight-zero through weight-three supports, with enumeration order breaking ties. The engine requantizes the chosen values and checks every integer and scale against this contract. The intervention covers each of the 64 FFN down projections. Later layers consume the changed outputs.

We used the [Walsh experiment's](walsh-quality.md) same six texts, portable ColMaxNorm7 at ten bits, ChunkBuf8, all layers, full 248,320-way vocabulary and no drafting. For all 37 actual next tokens we supplied the true prefix. Baseline decisions and log losses match the earlier run. The tiny stress set cannot predict whole-corpus accuracy.

| Natural text measure | Observed |
|---|---:|
| Coded tiles | 322,048 |
| Frozen active lanes, saturated / other integer | 2,375 / 306 |
| Tiles with frozen active lanes | 2,675 |
| Tiles using 0 / 1 / 2 / 3 edits | 20 / 2,424 / 30,947 / 288,657 |
| Edited integers | 930,289 of 41,222,144 |
| Mean edits per tile | 2.889 |
| Extra squared error vs nearest on these inputs | 5.32% |
| Reduction in extra error vs first valid shortest choice | 54.91% |
| Mean KL from baseline | 0.00001971 nats |
| Perplexity, original / changed | 72.3573 / 72.2963 |
| Changed top decisions | 0 of 37 |

The low average error hides a considerable change in admissible rounding. For each tile we also minimized the worst distance from any changed coordinate to its pre-rounded scaled value. The column below counts reachable targets under that distance cap.

| Maximum legal distance | Reachable of 322,048 |
|---|---:|
| 0.5 | 20 |
| 0.5 + 1/1,024 | 25 |
| 0.5 + 1/32 | 2,386 |
| 0.5 + 1/8 | 95,522 |
| 0.5 + 1/4 | 302,978 |
| 1 | 322,048 |

All 20 exact-half successes already matched with zero edits. The minimum-squared-error choices included a changed coordinate at distance 0.999969. The model sees an occasional nearly full quantization step of error despite the favorable mean.

Two longer teacher-forced paths repeated garden and coffee through the known close decisions with new payloads. These add 35 positions, including repeated prefixes, and 304,640 tiles. Neither path changed any top decision. The portable top-two gap changed from 0.03981 to 0.06149 on garden draw two and 0.00853 to 0.03081 on coffee draw twenty. Matching a top token does not imply matching logits.

## Limits and replay

A provider can construct a different legal set of flips with the same public syndrome. Without checking the exact adjacent-integer relation a change of two on any active lane is invisible, as is any change to the spare lane. A check of the payload alone cannot authenticate the underlying computation or the choice of minimum-cost representative.

Compile `binary_round.rs` beside `walsh_quality.rs` with the same Rust externs as [slack.rs](../../scripts/epoch27/slack.rs). Run `./binary_round MODEL.gguf > rows.jsonl`, then `./binary_round MODEL.gguf --edge > edge.jsonl` and `python3 -B scripts/epoch27/binary_round.py rows.jsonl edge.jsonl`. The `--test` build checks the frozen singleton, four-edit escape, aliases and shared Walsh controls. These runs measure distortion and coverage. Timings and memory overhead for production encoding remain open.
