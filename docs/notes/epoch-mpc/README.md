# Crossing a shared book

[Standing positions](../standing-positions.md) adds signed encrypted intake, a local quorum gate, allocation, rollover and masked terminal reports. Run `python3 -B docs/notes/epoch-mpc/check_positions.py` for that experiment. The aggregate benchmark below isolates the public price and its costs.

[Run the experiment](bench.py) with `python3 -B docs/notes/epoch-mpc/bench.py` and NumPy. [The circuit](cross.py) takes **three aggregate rows only**. A client forms a dense row and splits every word into three additive shares modulo 2³². Each party adds its own incoming rows. The benchmark checks the result against a separate clear calculation over the original synthetic orders.

To run the ladder on existing shares, pass three equally sized files of little-endian unsigned 32-bit words, without headers. Each file contains one party's shares of the counts at ticks 0 through G−1, followed by its share of K, the initial number of Y-backed units. G must be at least two. Output is one JSON object with zero-based `price` and circuit measurements.

```sh
python3 docs/notes/epoch-mpc/cross.py ladder party0.bin party1.bin party2.bin
```

**Use fixtures only.** This local simulator has access to all three rows and dealer randomness. It executes the masked openings and nonlinear gates with separate party rows in one process. It provides no physical separation. Input validity is assumed, including nonnegative counts, total ≤ 2³¹−1 and 0 ≤ K ≤ total. A bad share can silently falsify the price. A deployment would need enforceable bounds, funded input commitments, private authenticated distribution, protection against active parties, and a recovery path. This experiment stops at the public price. It does not allocate fills or produce a proof of settlement.

## Two rules, two outputs

**Position ladder.** Merge asks, bids and LP edges in the count row. K includes bids and initially sold LP units. The uniform price is the tick of the (K+1)th cheapest edge. A fully Y-backed or empty book yields the public upper grid endpoint. At each tick except the last, test whether K minus the inclusive prefix is negative. Append a true bit. XOR adjacent flags, starting with an implicit false bit, to get a shared one-hot winner. Each party locally XORs selected tick addresses before opening just the binary price. This uniform rule differs from paying the sum of traversed marginal prices in the [reversible ladder](../dark-ladder.md).

**Call auction.** For `auction`, the row contains G bid amounts by limit followed by G ask amounts. It returns both price and volume following Breadstuffs' `fhegg-solver/src/clearing.rs::crossing`. Demand D is a suffix sum, supply S a prefix sum. The lowest price maximizing V = min(D,S) is the last strict rise of V, defaulting to tick 0. Indeed, a rise at i > 0 requires and suffices for both S(i) and D(i) to exceed S(i−1), since D never increases. Once S exceeds D there can be no more rises. These two predicates use only the new ask quantity and a difference. A shared suffix OR scan finds the last rise even across plateaus. For example, D = (9,9) and S = (5,20) peak at tick 1 despite D ≥ S only at tick 0. After revealing the winning tick the parties use one precomputed secret comparison there to select the smaller quantity and open the volume. They never reveal which side limited it.

## What runs

* For each signed difference x, a trusted offline dealer supplies a fresh uniform ring mask r in both additive word shares and XOR bit shares. Open x−r. Add its public bits to the shared bits of r. Computing the sign needs just the carry through the low 31 bits. A balanced reduction composes the carry functions in five layers, with two Beaver ANDs per merge. This gives 60 ANDs per sign. Each Boolean AND opens two XOR-masked differences against a fresh shared triple (a,b,a AND b).
* For the auction's final bit-times-word product xy, the dealer supplies a random bit b in both representations, a random ring word m and shares of bm. Open x XOR b and y−m together. Locally derive by = bm + b(y−m) and choose by or y−by according to the masked bit.
* With passive parties and a separate honest dealer who never sees the online messages, any two input shares are uniform and each masked opening uses independent randomness. Neither dealer collusion nor mask reuse is safe. Public outputs themselves can reveal inventory. No timing or side-channel defense is claimed.

## Measurements

One local arm64 macOS run with Python 3.15.2 and NumPy 2.5.4. Prices were sampled from a centered triangular distribution with equally probable bid/ask directions and uniform integer quantities 1 through 1,024. This is synthetic load. All 847 small checks passed, including every three-tick histogram with entries 0–2 and every valid K, every pair of such bid/ask histograms, the missed peak example, empty books and the signed bound. Seven fresh executions per large book matched the direct sorted-edge or exhaustive-volume oracle.

| Rule | Ticks | Word masks | ANDs | Offline B | Online B | Online rounds |
|---|---:|---:|---:|---:|---:|---:|
| Ladder | 64 | 63 | 3,780 | 5,769 | 7,194 | 7 |
| Ladder | 256 | 255 | 15,300 | 23,337 | 29,082 | 7 |
| Auction | 64 | 192 | 11,905 | 18,045 | 22,530 | 16 |
| Auction | 256 | 768 | 48,129 | 72,621 | 90,690 | 18 |

Bytes are protocol payload counts. Offline counts dealer delivery to three parties, including one mixed selector per auction. Online counts the six directed copies in each all-to-all opening, batching and byte-padding bits per sender per layer. Neither includes headers, authentication, client intake or transport latency. Dealer work is timed as correlations are generated on demand. Online time excludes that work. Both are local medians across seven runs. Intake includes one run creating and adding all three dense shares per order, excluding the oracle.

| Rule | Ticks | Orders | Intake B | Intake ms | Dealer ms | Online ms | Price | Volume |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Ladder | 64 | 1,000 | 780,000 | 7.33 | 0.150 | 0.178 | 31 | — |
| Ladder | 64 | 10,000 | 7,800,000 | 70.93 | 0.140 | 0.172 | 31 | — |
| Ladder | 256 | 1,000 | 3,084,000 | 15.42 | 0.269 | 0.399 | 126 | — |
| Ladder | 256 | 10,000 | 30,840,000 | 142.55 | 0.293 | 0.425 | 127 | — |
| Auction | 64 | 1,000 | 1,536,000 | 8.53 | 0.393 | 0.425 | 31 | 121,976 |
| Auction | 64 | 10,000 | 15,360,000 | 84.00 | 0.402 | 0.440 | 31 | 1,302,627 |
| Auction | 256 | 1,000 | 6,144,000 | 23.09 | 0.772 | 0.988 | 126 | 129,054 |
| Auction | 256 | 10,000 | 61,440,000 | 226.33 | 0.782 | 1.008 | 127 | 1,290,399 |

For 10,000 positions at 256 ticks, dense ladder intake moves about 1,060 times the online crossing payload. Compressing or aggregating intake upstream would matter more for bytes than reducing the number of carry gates. Round trips may still dominate elapsed time over a real network.
