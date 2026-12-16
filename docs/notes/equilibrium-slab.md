# Proving an equilibrium winner with one residual

[Runnable circuit](../../panzk/crates/panzk-voleith/examples/sealed_decision/equilibrium.rs) · [Release format and hiding backend](sealed-decision.md)

On a 128-coordinate ReLU ring, replacing 15 solver steps with one residual check reduced a median Standard128 slab receipt from **107,472 to 76,920 bytes**. The verifier learns the same winning index under the same model pin, query and job ID. Both circuits certify the unique winner of the **real fixed point**. Only the replay circuit additionally constrains the solver trace.

## What the proof checks

The public query consists of 128 signed bytes u, interpreted in two's complement. The provider has 128 secret signs d. The public release digest uses the existing tagged, salted SHA-256 trit encoding. Both circuits restrict every trit to ±1 and use the very same wires for hashing and inference. The verifier fixes the graph, digest, query, 32-byte job ID and claimed seven-bit index. The graph's validity bit must be zero.

The real state satisfies, with indices taken modulo 128,

```text
x* = F(x*)          F_i(x) = max(0, u_i + d_i x_(i+1)) / 2.
```

Rotation and sign changes preserve the maximum absolute coordinate. ReLU cannot increase distances, so F contracts by 1/2 in the infinity norm. It maps [0,127]¹²⁸ into itself and has a unique fixed point there. This architecture makes the contraction a consequence of the sign check and public wiring. Applying the method to a learned dense recurrence would require a corresponding bound for its pinned weights.

Work in units of 1/256. Write v = 256 x* and G_i(y) = max(0, 256 u_i + d_i y_(i+1)), so 2v = G(v). Both circuits rank 15-bit unsigned coordinates y, keeping the two largest with multiplicity. A certificate requires **best > second + 4**. Ties and insufficient margins give no receipt.

* **Replay** starts at zero and computes y ← floor(G(y)/2) fifteen times. Each rounding costs at most 1/2 in these units. The maximum error after k steps is at most 32512 / 2ᵏ + 1 − 1 / 2ᵏ, which is below 2 at k = 15. The circuit uses this bound directly and pays for no extra residual evaluation.
* **One residual** takes y as 1,920 private input bits. It evaluates G once and checks that each signed difference rᵢ = 2yᵢ − Gᵢ(y) is a sign-extended two-bit integer, from −2 through 1. Since 2‖y−v‖∞ ≤ ‖r‖∞ + ‖G(y)−G(v)‖∞ ≤ 2 + ‖y−v‖∞, the error is at most 2. The asymmetric range saves a comparison. It suffices for the same absolute error bound.

An error of at most 2 in each coordinate costs at most 4 in any pairwise difference. Hence either graph's accepted index is strictly best at v. In fact the fifteen-step candidate always passes this residual check. The first step moves by at most 16,256. Each successive maximum displacement is at most the ceiling of half the preceding displacement, hence step fifteen moves by at most one. Its residual equals G(y₁₄) − G(y₁₅) minus the discarded low bit of G(y₁₄), giving the required range.

The argument holds for arbitrary supplied candidates. The signed preactivation lies in [−65535,65279]. After clipping, 2y − G(y) lies in [−65279,65534]. Both fit signed 17-bit words. The solver shifts the clipped value right once, so a 15-bit word suffices at every step. The margin comparison retains the sixteenth bit of second + 4.

## Measurements

Apple M2 Max, rustc 1.99.1, two workers. One unmeasured warm proof per graph, then nine fresh proofs per graph in rotating order. Columns show independent medians. The release control includes SHA-256 (23,296 rows), trit validity and sign checks, with no decision or job. Proof bytes exclude the public statement. Proving includes wiring setup, commitment, both hidden checks, opening and serialization. Verification includes wiring setup and decoding. Graph construction, clear solving and wire assignment precede these timers.

| Graph | XOR-AND rows | Wires | Padded segment bits | Proof bytes | Prove ms | Verify ms |
|---|---:|---:|---:|---:|---:|---:|
| Release only | 23,680 | 24,448 | 32,768 | 75,680 | 36.559 | 5.837 |
| Replay 15 | 93,525 | 95,573 | 131,072 | 107,472 | 46.612 | 6.957 |
| One residual | 42,197 | 46,165 | 65,536 | 76,920 | 39.660 | 6.668 |

The one-residual circuit removed 54.9% of total rows, 28.4% of median bytes and 14.9% of median proving time. After subtracting the common registration rows, 69,845 decision rows became 18,517. The prover still has to register the release and open the slab. Byte ranges for registration and the residual overlapped, at 74,496–76,240 and 75,000–77,208 respectively. Replay took 105,296–109,552 bytes. Proving took 44.1–55.2 ms for replay and 38.8–41.6 ms for the residual. Verification times overlapped at 6.54–7.94 and 6.35–7.36 ms. Host load varies. These measurements give no reliable verifier speedup.

The clear fifteen-step solve averaged 5.7 microseconds over 4,096 runs. Single wire assignments took 681 and 592 microseconds for replay and the residual. The experiment uses the same clear solver for both. The residual path permits any other candidate generator. No change to a model defined by a finite trajectory follows from this result.

## Cases that distinguish the claims

The timed job sets u₀ and u₆₄ to 127. Each is followed by eleven 80s, a 96 and −128. The first eleven signs starting at each leader are positive. Signs at offsets 11 are opposite, with a random orientation. The remaining inputs lie in [−63,63]. The two leaders tie through the first twelve steps. At step fifteen their gap is six scaled units. Reversing the two distinguishing signs reverses the winner. The program checks the answer independently with 32 exact dyadic steps, where the neglected tail is at most 127 in units of 2⁻³².

In 64 additional cases including zero, both signed-byte extremes and seeded random inputs, both circuits certified 62 and abstained on two. All 62 agreed with the independent dyadic calculation and its tail bound. Directed cases check that both circuits reject a gap of four, accept a gap of five and reject a zero trit even under its matching release digest. Verification rejects changed pins, queries, job IDs, winners, damaged or truncated receipts, and substitution of the other graph's receipt.

Two deliberately weakened circuits each issue and verify a genuine proof of a false winner. For each, the full residual graph rejects both the receipt and the underlying candidate when its constraints are evaluated directly.

* **Omit the margin.** The scaled equilibrium's leading values are 4096.25 and 4096. A candidate with 4095 and 4096 passes the residual check and chooses the wrong index.
* **Omit the residual.** With a true leader at 16,256 and all other coordinates zero, set an isolated losing coordinate to 32,767. The margin passes. The residual there is 65,534, which would also alias to −2 if the subtraction were narrowed to sixteen bits.

On the second input, lowering the true leader by one passes the full check even though that candidate never occurs in the solver. This illustrates the extra freedom in the proved statement. As in the [sealed decision experiment](sealed-decision.md), the caller must authenticate the release and manage freshness. The provider sees the input. The winner and whether a certificate was available can reveal information. The experiment establishes neither adaptive privacy nor a cost estimate for a transformer.

## Eight causal decisions under one release

The [block experiment](../../panzk/crates/panzk-voleith/examples/sealed_decision/equilibrium_block.rs) uses the same near-tie fixture as its first query. The verifier fixes one release pin, one 128-byte prompt, one job and eight ordered seven-bit answers. In the joint graph, each equilibrium winner feeds the next query through its **actual output wires**. For byte i and winning ID a the update is

```text
q_next[i] = q[(i + 1) mod 128] XOR rotl8(128 OR a, i mod 8).
```

This inexpensive synthetic rule uses only XOR, constants and wiring. Each byte is then interpreted as a signed input to a new equilibrium on the same 128 hidden signs. Induction applies the one-decision argument to the full continuation. A successful proof determines all eight real equilibrium winners without revealing the private candidates. The joint residual graph takes 15,360 private candidate bits. Its row count is exactly 23,680 + 8 × 18,517. All eight decisions wait for a common receipt.

The separate verifier requires exactly eight receipts. For each position it reconstructs the query from the original prompt and previously claimed IDs. Its per-position job tag is SHA-256 over the fixed domain `epoch27/equilibrium-block/prefix/v1`, release pin, original job, initial prompt, one-byte prefix length and ordered prefix IDs. A single receipt establishes the result on a supplied history. Checking the entire sequence establishes that each predecessor really occurred.

The distinction matters even for identical queries. Changing the first two IDs a,b to a XOR 1,b XOR 2 leaves the third query unchanged because the two modifications cancel. A fresh receipt on this false history has the **same query and same answer**. It verifies alone and fails when inserted into the authentic sequence. Crossing or omitting the first two feedback inputs also produced valid standalone receipts on different queries with different answers. Both substitutions failed the third slot even after changing its proposed answer, and placing their private candidates into the joint graph violated its constraints. Changed answers in all eight positions, a short continuation, missing or reordered receipts and changed prompt, pin, job or proof bytes were rejected.

The fixture selects a fully certifiable continuation with distinct first two IDs and distinct third decisions for the crossed and omitted histories relative to the authentic third decision. Every accepted answer was also checked with the exact dyadic reference above. This is a diagnostic example and gives no estimate of how often an arbitrary eight-token block will certify.

The same host and profile ran three plans in rotating order. Repetition zero warms each plan. Each column gives the median of repetitions one through six. Timings exclude clear solving and graph construction. Witness time includes preparing the request and wire values. Verification includes reconstructing all standalone prefix requests. Bytes sum the serialized receipts, excluding the public statement and any transport framing.

| Plan for eight decisions | Rows | Proof bytes | Witness ms | Prove ms | Verify ms |
|---|---:|---:|---:|---:|---:|
| Eight separate residual receipts | 337,576 | 609,056 | 1.815 | 313.757 | 51.822 |
| One receipt replaying all 120 steps | 582,440 | 176,552 | 3.063 | 142.814 | 24.309 |
| One receipt checking eight residuals | 171,816 | 135,664 | 0.957 | 67.348 | 9.704 |

Sharing registration and the slab opening saved 77.7% of median bytes against separate residual receipts. Holding that sharing fixed, replacing replay with eight residuals saved 23.2% of bytes and 52.8% of proving time. The faster joint plan still enforces all seven causal transitions. Only the internal solver iterations disappear.

## Reproduce from the repository root

```sh
CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=8 \
  cargo build --offline --locked -j2 --release -p panzk-voleith --example sealed_decision
DSIG_THREADS=2 RAYON_NUM_THREADS=2 target/release/examples/sealed_decision --equilibrium
DSIG_THREADS=2 RAYON_NUM_THREADS=2 target/release/examples/sealed_decision --equilibrium-block
```
