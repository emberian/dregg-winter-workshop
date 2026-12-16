# A smaller signed ticket for a private price

[Experiment](ingress.py) · [Checks](ingress_check.py) · [Raw timings](ingress.jsonl) · [Standing positions](../standing-positions.md)

At 4,096 ticks a dense signed position takes 33,076 bytes. A pair of
one-hot vectors takes 1,036 bytes including the same three HPKE boxes,
slot number and Ed25519 signature. The saving on the client link is about
32×. Counting dealer distribution and the extra exchange between roles
reduces the saving to **6.1×** on 100,000 tickets.

This is a single price for a book of already active, unit-size positions.
The [standing venue](positions.py) also retains every row to rank ties,
allocate, roll and report. This experiment keeps only the shared histogram.
It cannot supply those later functions by itself.

## Factor the address, then sum products

Flatten the two sides into an address `bid * G + tick`. Choose r near
√(2G) and c large enough for rc ≥ 2G. Pad c by one if necessary to make
r+c even for the existing [row codec](positions.py). A client puts one
mark in the address's row and another in its column. The two concatenated
vectors use the original two seeded shares and one dense correction. A
separate signing and encryption context hashes the original registration,
including the true grid, with a factor-specific tag.

For N tickets in one chunk, stack the row vectors into X of shape N×r and
the column vectors into Y of shape N×c. The desired histogram is XᵀY.
Each outer product contributes one mark. Drop padding, split at G, and use
the same [ladder circuit](cross.py) on the summed ticks and bid count.
Everything stays in the ring modulo 2³². The signed comparisons still need
fewer than 2³¹ lots.

1. A separate offline dealer supplies additive shares of random A and B of
   the same shapes as X and Y, and of C = AᵀB. Three independent 32-byte
   seeds expand the role shares of [A | B] via SHAKE256. Two fresh seeds
   mask C. The last role receives the dense correction for C.
2. In one all-to-all exchange open D = X − A and E = Y − B. Role i computes
   Cᵢ + DᵀBᵢ + XᵢᵀE. Summing these expressions gives
   AᵀB + (X − A)ᵀB + Xᵀ(Y − B) = XᵀY.
3. Accumulate the results of all chunks locally before opening any price.
   The harness processes chunks sequentially to bound memory. A synchronized
   implementation could batch the independent openings into one round at
   greater memory cost.

The dealer computes one matrix product and the three roles compute six.
Arithmetic work is still linear in tickets times grid width. For d = r+c
and L chunks, the measured wire format gives these payload counts.

| Intake traffic | Dense bytes | Factored bytes |
|---|---:|---:|
| Signed clients | N(308 + 8G) | N(308 + 4d) |
| Offline dealer | 0 | L(160 + 4rc) |
| Online exchange | 0 | 24Nd |

The exchange counts six directed copies of the masked vectors, like
`MPC.open`. It dominates the factored total. Neither column counts network
framing, delivery replication, setup, consensus or the common price circuit.
Per-ticket report seeds and their HMAC computations stay in both codecs,
although no report is published.

## What ran

Local arm64 macOS, Python 3.15.2 and NumPy 2.5.4. Each pair used the same
2,048 synthetic independent uniform ticks and directions, in four chunks
of 512. Both sides use real signing, signature checks, HPKE and fresh masks.
Each number is one sequential run. Times include issuing, freezing,
decrypting, dealer generation and accumulation. Setup and the common
ladder are excluded from the times. Each run checks every histogram cell
and the resulting MPC price against an independent clear calculation.

| Ticks | Dense B | Factored B | Dense ms | Factored ms | Price |
|---:|---:|---:|---:|---:|---:|
| 64 | 1,679,360 | 2,009,968 | 983 | 1,011 | 31 |
| 128 | 2,727,936 | 2,470,528 | 1,058 | 986 | 63 |
| 256 | 4,825,088 | 3,277,696 | 1,039 | 1,007 | 128 |
| 1,024 | 17,408,000 | 5,940,912 | 1,164 | 1,011 | 482 |
| 4,096 | 67,739,648 | 11,200,512 | 1,944 | 1,098 | 2,028 |
| 16,384 | 269,066,240 | 22,034,608 | 3,934 | 1,213 | 8,516 |

The sampled byte crossover is between 64 and 128 ticks. Substituting full
512-ticket chunks into the formulas gives the first saving at 106 ticks.
At 105 and 106 ticks alike the factors have 14 and 16 coordinates. The
dense correction grows from 840 to 848 bytes per ticket, passing the
factored cost of 840 bytes plus 1,056 bytes per chunk. The small timing
differences there are weak evidence for a speed crossover. At 16,384 ticks
the two methods differed by 2.72 seconds on this host.

The **100,000-ticket** run used 4,096 ticks and 49 chunks of up to 2,048.
It returned price 2,043. Clients sent 103,600,000 B, the dealer supplied
1,630,720 B and roles exchanged 436,800,000 B. Total intake was
542,030,720 B. The corresponding dense size is 3,307,600,000 B by formula.
Only the factored method was timed at this size. Of 50.118 seconds,
25.497 went to issue, 8.466 to freeze, 13.290 to intake, 0.659 to dealer
preparation and 2.206 to accumulation. Setup took another 3.157 seconds.
These are local costs for all roles in one process. Link capacity and
round trips could change the comparison considerably.

## Privacy boundary and controls

This keeps the passive two-of-three threat model with a separate trusted
dealer. Under pseudorandom seed expansion, any two roles lack an independent
mask share and an independent pad on the product. The opened differences
hide the two coordinates jointly. A dealer that sees the openings can
recover the coordinates immediately. A second use of the same masks would
reveal differences between tickets. Use fresh material for every chunk.

Only the combined price is a market output. Chunk boundaries, roster,
roles, ticket counts and grid remain visible. Each chunk has its own
authenticated setup and complete local freeze. A global commitment to
the chunk list, a quorum decision, enforceable escrow and recovery remain
outside this harness. The process sees all keys and reconstructs the whole
histogram for testing. Use synthetic inputs only.

[Controls](ingress_check.py) cover 14 matrix domains including padding and
16 signed books including ties and one-sided flow. Changed signatures,
missing tickets and wrong decryption keys fail. A signer can still add a
second row mark, encrypt and sign correctly, and count twice. A dishonest
dealer can alter the result too. A validity check would need to bind the
actual encoded shares to one marked row, one marked column, an unpadded
address and one funded slot.

## Reproduce

From the repository root with NumPy and cryptography including HPKE, run

```sh
cd docs/notes/epoch-mpc
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B ingress_check.py
python3 -B ingress.py --tickets 2048 --batch 512 --grids 64 128 256 1024 4096 16384
python3 -B ingress.py --tickets 100000 --batch 2048 --grids 4096 --factor-only
```
