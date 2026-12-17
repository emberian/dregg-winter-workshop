# How much of the BSGS window must stay on a phone?

**Keep the secret seed for each matrix, pack its image and stream one private window at a time.** A separate change can fit each decryption phase in a u32 by exploiting the measured output range. It leaves both ciphertexts and all verifier equations unchanged. These are design estimates and an integer arithmetic check, without device measurements.

## Resident choices

The [current client](../../../hfhss/crates/dark-pouw/src/stream_reinspire/window_client.rs) checks the supplied corrections against the private adjoint, forms the selected input and phase products, then discards the adjoint and public mask. For the [256 shapes](../../../scripts/epoch27/plan.py) let K = 2,162,688, N = 3,899,392 and T = 3 × 256 tags per position. The [benchmark](../../../scripts/epoch27/window.rs) uses five prefill rows together and four separate decode passes.

| Buyer arithmetic payload in bytes | Reusable | Per live position | Nine live | Four after prefill |
|---|---:|---:|---:|---:|
| Current u64 | 145,489,920 | 48,502,784 | 582,014,976 | 339,501,056 |
| Seeded ρ, lossless 58-bit U, inputs, phases and tags | 47,046,656 | 43,955,648 | 442,647,488 | 222,869,248 |
| Seeded ρ, u32 phases, other words u64 | 51,912,704 | 32,905,216 | 348,059,648 | 183,533,568 |
| Seeded ρ, u32 phases, other words packed at 58 bits | 47,046,656 | 31,282,624 | 328,590,272 | 172,177,152 |

Totals exclude the alternate-key control and the final wrong-key slot (48,683,032 additional bytes today), sessions, ledger, descriptors, scratch, pending copies, allocator and the rest of the model. The 58-bit counts use bit streams across records or rows with no per-row padding. All three proposals keep the worker protocol intact.

## What can be regenerated?

* **ρ.** [BsgsSubringServerLayer::build_sketch](../../../hfhss/crates/dark-pouw/src/stream_reinspire.rs) already draws a private 32-byte seed, expands each lane using the FREIVALDS domain, BSGS probe tag, layer, lane, configuration and rejection sampling, then drops the seed. Keep 8,192 bytes instead of 93,585,408. Refactor that exact derivation into one helper for setup and replay. Authenticate seed, U, adjoint or tags, pinned layer digest and plan together. This needs new provisioning or a versioned record. Existing explicit probes have no recoverable seed. Never substitute the public CRS or a session key. Check regenerated vectors against the originals before discarding the latter. Stream each lane once per batch across every participating row, costing 58,490,880 output residues across five passes, plus preflight if the originals are absent. One full layer's three lanes need at most 835,584 bytes of scratch. The ideal-field lifetime argument additionally needs a pseudorandomness assumption for seeded probes. Keep expansion timing private.
* **U = Wρ.** Its 51,904,512 bytes become 47,038,464 at 58 bits. A seed for ρ alone still leaves 72,980,889,600 coefficient products per regeneration and requires the authentic model. Instead read one authenticated private U per layer per pass, totaling 235,192,320 packed bytes over five passes. The largest layer needs 417,792 bytes expanded. Another option at fresh enrollment is one secret triple of width 34,816 shared by prefix across all matrices, avoiding repeated expansion. This couples retirement for *every matrix and session* on first failure and requires rebuilding U and the adjoints. See [probe lifetime](probe-lifetime.md). Independent seeds preserve today's isolation.
* **Input pads.** Replaying the seeded public A and private s, then identical slot-specific noise, needs no new public reads. The present [products loop](../../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_client.rs) computes 67,584 full degree-2,048 products per pass, expanding 138,412,032 public residues, even for a single decode slot. CBD(512) consumes another 276,824,064 pseudorandom bytes per position. Replaying all five passes multiplies the ring work by five. Reserve each slot durably before release and never issue two queries for it. Regeneration cannot authorize reuse.
* **Phase a = v A_pub.** Replaying requires 121,856 full products and 1,809,317,888 packed public bytes per pass. The pinned mask digest authenticates whole layers. To fetch smaller pieces independently requires authenticated block commitments or a prior verified local copy. A_pub depends on compiled weights. The public CRS alone cannot expand it. Replay also reintroduces online key reads. Preserve the preflight and reply gates. New keys still need their own adjoint-derived tags.
* **Private streaming.** Seal selected pads, phases and tags by model, epoch, session, layer and slot, then read each once in traversal order. Together with streamed U, the last row of the table costs 516,735,936 bytes of local reads over the job, excluding framing and seeds. At the widest prefill projection, even expanded u64 arithmetic for the active layer is only 2,556,024 bytes. This trades RAM for local storage and reads. Confidentiality, integrity and rollback-resistant consumption matter even if a cache lives off-device. A MAC alone exposes private values. Retire all derived material on rejection, including any recoverable seed copies. No fallback after a failed check.

## Folding a private phase into 32 bits

The [current finalizer](../../../hfhss/crates/dark-pouw/src/stream_reinspire/ntt_q_simd.rs) adds canonical phase a to checked canonical reply y, centers modulo q and rounds by Δ. Keep those full-field checks, including every row and lane. For the [measured 27B bound](../epoch27.md) require the pinned layer and accepted input range to imply |m| ≤ 511 × max column L1 ≤ 697,866,057. Require Everyday80, Δ = 2²⁶ and the noise margin below. Choose the storage format at preparation. Keep exact phases for unsupported parameters.

    q = 288230373735792641 = 3C + 2
    C = 96076791245264213
    S = 3 × 2²³
    h = floor(((a mod C) + S/2) / S)
    m̂ = round(center_C(y + hS) / Δ)

The maximum h is 3,817,748,676. Multiply in u64 and center in signed arithmetic. For an honest equation y + a = Δm + e + tq, canonical representatives give t ∈ {0,1,2} when |e| < Δ/2. Reducing modulo C leaves only 2t from the unknown wrap. Replacing a mod C with hS introduces at most S/2 additional error. Hence |e| < Δ/2 − S/2 − 4 = 20,971,516 suffices. Since Δ(697,866,057 + 1/2) < C/2, centering modulo C preserves the intended signed value plus that error. No independence of rounding and noise is assumed. A different model can violate the range condition.

For k ≤ 17,408 and |Wᵢⱼ| ≤ 128, the existing coherent norm formula gives L² ≤ 17,408 × 128² + 2,048 × 9 × 64² × (8 × 4² + 4) = 10,250,878,976. The existing derivation's conservative tail radius is at most 18,590,460 for 2³⁰ cells. Substituting the smaller threshold into the same CBD(512) bound gives

    log₂ Pr[any noise failure] ≤ 31 − 20,971,516² / (512 × L² × ln 2) ≤ −89.89.

This is conditional on the existing noise model and lifetime accounting. The current certificate computes a different threshold. Add an explicit format-specific check before claiming the bound in code. The representation is lossy outside the guaranteed event. A u32 truncated ciphertext or truncated dot product does not enjoy this argument.

I checked 1,715 integer boundary combinations and 100,000 pseudorandom triples against the formula. The boundary set varied a near 0, C, 2C, 3C and q, including half-step ties, m at both signed extremes and near zero, and e through ±20,971,515. All recovered m. To distinguish implementation errors, compare fresh paired clients on identical coins and inputs for all 1,280 calls, force wraps t = 0, 1, 2, reject changed replies before phase access, and exercise unsupported bounds and stale sealed records. Measure cold and warm reads, peak RSS, per-pass expansion, latency and energy separately from worker computation.
