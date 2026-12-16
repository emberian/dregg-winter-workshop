# How far ahead can generation run?

**Try eight decisions per block, with two independently owned buffers and a fresh challenge per sealed block.** On the [64-draw Radeon run](../epoch27-vulkan-replay.json) this gives a worker about **793 ms** between blocks. This is a target. We have no measured private 27B prover. The two buffers buy overlap while the slower stage determines sustained throughput. A single challenge at the end of the answer changes the storage plan entirely.

[Deterministic schedule](../../../scripts/epoch27/syndropil/schedule.py) · [GPU recorder](../../../scripts/epoch27/vulkan_receipt.cpp) · [Exact CPU replay](../trajectory-replay.md) · [Seam failure](../trajectory.md)

## What runs concurrently

The provider generating clear outputs knows the private release and sees the request, state and trace. Its GPU can generate later tentative IDs from its own earlier claims. A provider-side worker prepares the proof and a separate verifier checks it. The verifier should learn only the permitted public statement, outputs and proof. Giving a remote worker plaintext traces expands the custody boundary. Protecting the input from the operator requires a separate computation over protected data and a new arrival measurement. For encrypted output, keep decryption and any observable retries behind acceptance.

1. Reserve a block slot **before** generating. Bind the ordered request, registered model, arithmetic, sampler and stop policy, predecessor commitment, base position, ordered output claims, end state and all witness tables the protocol needs fixed. Stream commitment work as data arrive. Seal before drawing fresh challenges. The first block consumes the prompt plus T−1 generated IDs. Subsequent blocks begin with the previous block's last ID. The terminal ID is never fed back.
2. The worker reads immutable rows or regenerates them exactly from checkpoints. It must prove that the same hidden wires connect transformations, cache reads and writes, and every decision and successor. Sharing IDs alone allowed a [wrong layer-37 cache](../trajectory.md) to pass six subsequent greedy decisions. Require a hiding, binding state commitment and equality to the preceding output inside the composed verification. Bind the prior statement when sealing so a proof can run ahead of earlier acceptance. A dependency on the previous *finished proof* instead needs its own schedule.
3. Advance the accepted prefix in order. On failure, stop release, invalidate tentative successors and recover at the last verified cut. Keep that checkpoint or the means to reconstruct it. Retire each slot after acceptance. The release pin, request, ordered transcript, receipt and authenticated state survive the cut. A terminal-only client can discard continuation state. These timings address fixed-length greedy decisions. A probability claim or sampling law needs additional constraints and separate measurements.

## Capacity and delay

The [native reference](../whole-bonsai.md) generated 64 IDs in 6,419.763 ms including 174.894 ms through the first decision. The program spreads the remaining time evenly over 63 decodes, 99.125 ms each. It adds no capture, transfer or proof work to generation. These are warm medians from two trials. The native batched GPU checker changed honest decisions on other prompts. Its timing cannot stand in for an exact verifier.

Let G be T decode times, R the nonblocking delay from sealing to challenge delivery, P one serial worker's post-challenge service and V an independent verifier's serial service. For K reserved slots, the deterministic steady interval after prefill is

    max(G, P, V, (G + R + P + V) / K).

Each stage waits for its input and for its previous job. Generation also waits for acceptance K blocks back. The four terms are the three stage intervals and the time to recycle a slot divided by K. At full generation rate, require P,V ≤ G and K ≥ ceil((G+R+P+V)/G). Budget headroom for jitter. With m independent proof workers a necessary condition is P ≤ mG, assuming independent blocks and no contention. Additional rounds that occupy a worker belong in its service. One interactive challenge per block costs 64/T challenge exchanges, plus delivery and acknowledgments. Local Fiat–Shamir can avoid that network delay under an appropriate transcript and security argument. Proof lengths and verification costs at 27B remain unknown.

The table sets **P = G**, R = V = 0 and K = 2. This is the break-even case with independent resources. Times run from request start. Each first result releases the entire first block.

| Draws T | Blocks | Service budget ms | First seal s | First accepted s | Final accepted s |
|---:|---:|---:|---:|---:|---:|
| 1 | 64 | 99.12 | 0.175 | 0.274 | 6.519 |
| 8 | 8 | 793.00 | 0.869 | 1.662 | 7.213 |
| 64 | 1 | 6,343.99 | 6.420 | 12.764 | 12.764 |

If the same saturated GPU performs both stages, its work per block adds. Serializing proof immediately after each seal gives 12.764 s for T=8 at the same budget. Shared memory bandwidth can degrade even separate CPU and GPU workers. In the [16-draw capture control](../epoch27-vulkan-receipt.json) CPU hashing overlapped enough to fit 55.4 ms of hash work into a 1,654.3 ms run versus 1,643.5 ms clear, with 3.1 ms final drain. Only hashing and capture were demonstrated. The [encrypted synthetic FFN](../whole-bonsai.md#single-server-fhe-and-cpugpu-overlap) saved 10–14% through overlap and still took at least 1,998× the corresponding clear time.

## A slower worker

Use [packed CPU replay](../trajectory-replay.json) as a service-duration stress test. It implements **different arithmetic on another prompt**. It is neither a private proof nor a checker for these GPU outputs. Divide each actual 64-draw wall time evenly across its blocks, including prefill. Assume no contention and zero delay and verification time. The packed serial reference took 24.818 s. Each CPU call invokes a trunk projection on one or more positions. A kernel may reread a weight tile within one call.

| T | CPU calls | CPU replay s | Mean service ms | Two-slot generation ends s | Last accepted s | Slots to avoid blocking for 64 draws |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 16,384 | 24.818 | 387.77 | 24.316 | 24.992 | 49 |
| 8 | 2,048 | 16.704 | 2,088.02 | 14.190 | 17.573 | 6 |
| 64 | 256 | 16.039 | 16,038.78 | 6.420 | 22.459 | 1 |

At T=8, six slots remove 7.770 s of producer stalls on this request and **save zero time through final acceptance**. For an indefinitely long stream at that rate no finite buffer prevents stalls. T=64 saves 0.665 s of total CPU work over T=8 yet finishes 4.886 s later because all post-seal work starts after generation. The service samples include the head and causal recurrence. The amount of work per block may differ substantially in the first block, and no model here predicts the actual tail latency distribution.

## What occupies a slot

The three columns below price alternative payloads in MiB. Each reservation covers up to two blocks of T decisions, capped at the whole request, plus prompt positions preceding the first decision. Shapes come from the recorder, [portable trace](../trajectory-replay.json) and [256 matrices](../trajectory-precision.csv).

| T | Native layer inputs, readout and logits | Portable 65 boundary rows | Portable projection inputs and integer results |
|---:|---:|---:|---:|
| 1 | 9.434 | 10.156 | 152 |
| 8 | 40.469 | 27.930 | 418 |
| 64 | 146.875 | 88.867 | 1,330 |

* Native capture uses 64 × 5,120 binary32 words per input position plus 5,120 readout words and 248,320 logits per draw. Its five-token prompt adds four input positions. The actual two-frame hashing queue can recycle after hashing. It cannot supply fresh post-commitment openings by itself.
* Portable replay uses a seven-token prompt, so the first T=8 block spans 14 positions. Keeping 65 × 5,120 binary32 words per position costs 10.156 MiB per subsequent block and permits layer-local replay given the authenticated starting state. Keeping 2,162,688 i16 activations and 3,899,392 i32 pre-rounding results costs exactly 19 MiB per position or 152 MiB per subsequent block. The first block alone costs 266 MiB in this format. Neither subset suffices for the entire proof.
* Add weights, live cache, recoverable checkpoint, commitment randomness, authentication paths, scratch, any additional nonlinear witnesses and device staging. A [separate portable rollback test](../../../scripts/epoch27/rollback.md#replaying-48-recurrent-layers) retained 627,063,168 bytes for one snapshot across 48 recurrent layers alone. Do not assume checkpoints are cheap.

A whole-answer challenge with no spill or regeneration **deadlocks** the two-slot T=8 plan. Block three cannot start before block one retires, but block one needs a challenge that requires block eight. Either seal and challenge blocks independently with linkage and a composed soundness budget, or archive enough to reopen the whole request. A digest alone cannot reconstruct challenge-dependent folds. Exact replay from a retained input and registered deterministic evaluator can substitute additional computation for storage.

## Run and discriminate

```sh
python3 -B scripts/epoch27/syndropil/schedule.py
python3 -B scripts/epoch27/syndropil/schedule.py --slots 64
python3 -B scripts/epoch27/syndropil/schedule.py --width 8 --shared
```

Use `--width` with `--proof-ms`, `--delay-ms` and `--verify-ms` for a measured block. The program checks equal-rate, overloaded, delayed and shared-resource controls, then compares the capacity formula with simulated acceptance times across 384 parameter combinations. The next discriminating experiment is to time one exact arithmetic contract alone and under joint load. Record seal, challenge, proof, acceptance, queue occupancy, blocked time, peak bytes and final drain per block. Reject a crossed predecessor even if its tokens match. Compare two and six slots at equal service, then run long enough to saturate both. If the worker grows slower under load, use the concurrent service times in the budget.
