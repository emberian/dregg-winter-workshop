# A client without Bonsai

I would prove a sealed **cohort** of independent public jobs under a single authenticated private release. Reuse one projected weight vector per matrix across the cohort. Move four output bits into each row commitment to reduce the client's group work. Keep the exact first-ID decision but replace the five-digit gap lookup with three digits. The [executable](../../../scripts/epoch27/syndropil/private_prover.py) checks the new commitment layout on small examples and prices the [64-token fixture](../trajectory-replay.json). **There is no full private Bonsai prover here.** The 9,632-byte weight opening below omits most of the proof.

## What to check

1. Pin a release authority, arithmetic and graph version, public dimensions, generator derivation, commitment manifest and verifier independently of the prover. The authority must authenticate the original checkpoint's prescribed preparation including legal trits, 7-bit group factors, private scales and bounds, embedding, norms, recurrent and attention parameters, head and other live constants. Alternatively prove this once against a hiding release commitment. Keep the file, its private decoding witness and any revealing preparation proofs at the provider. The public checkpoint supplies dimensions and tests. Anyone recognizing an already published model can of course fetch it.
2. The fast provider sees the prompt and returns 256 provisional bytes per job. Bind ordered job IDs and nonces, prompt IDs, fresh initial state, the 64 answer IDs per job, zero temperature, fixed length without EOS stopping and public cohort order. The client checks its own inclusion, release and policy. Provider-side teacher forcing processes the seven prompt IDs and first 63 replies in each job, with separate state and position counters. [Portable ChunkBuf width 8](fast-head.md) is the target arithmetic. A fresh private proof must constrain every embedding read, all 64 layers, normalization, rotations, quantization, products, rescaling, recurrence, attention, residuals and the 64 decisions. The final ID is an output only.
3. Keep trace commitments hiding, and fix **all** jobs' operands, results, endpoint bands, score digits and histogram before evaluating the lookup pole. Commit inverses next. Prove the joint score relation below. Its terminal vocabulary point supplies four shared output bits for the trunk. Use fresh remaining trunk output coordinates and multilinear time points over the concatenated positions, with authenticated zero padding. Reduce each of the 257 products as in [streaming proofs](streaming-proofs.md), including one for the head at its terminal score claim. Synchronize all 15 padded input rounds, binding every round's messages before its challenge. Authenticate the trace evaluations and prove knowledge of openings of the **same** 257 evaluation commitments used in the weight check. Bind these before drawing weight mixing coefficients. Reject missing or mismatched components. Shared challenges give no independent per-matrix amplification.
4. A candidate uses the Ristretto scalar field throughout, with hiding sumchecks and a private arithmetic argument for their remaining constraints. The client can check the weight opening outside that argument because its public queries are random points. It must check the argument too, including agreement with the challenge transcript and the registered private tables. Unmasked rounds, histograms, model evaluations or a disclosed winner score would break this boundary. A different proof field requires a proved conversion. [Consumer bridge](consumer-bridge.md) implements only a small floor decision. Neither full trace authentication nor joint Fiat–Shamir security follows from that test.

The result concerns exact decisions on the supplied history. A terminal-only proof can discard state after acceptance. Continuation requires authenticating the complete hidden final cache, subsequent import and last ID feedback, with opening material retained or reproducible. The [layer-37 cross](../trajectory.md) defeats linkage by IDs. A public client retains the release pin, public cohort, receipt and any continuation commitment. No provider execution identity, protection of requests from operators or stochastic sampling guarantee follows.

## Sixteen outputs per committed row

Let output index j = 16h + l and input index i. Register one independently blinded [vector commitment](log-opening.md) per h on the row

    T[h,16i+l] = W[16h+l,i].

Use the actual input width in each commitment. All 257 output widths are multiples of 16. Split the output basis into high weights H and common low weights B. For input basis R the desired evaluation is

    Σ_h H[h] Σ_i Σ_l T[h,16i+l] R[i] B[l].

Thus every matrix uses a prefix of one right vector indexed by 16i+l. The equivalent conventional projected vector for its sumcheck comes from collapsing l with B. Preserve the uncollapsed high-axis projection for the later random mix. Otherwise repeat the full weight projection. Bind the layout and widths at registration. The head uses the exact pre-scaled rows below. Trunk rows retain the original integers because the first binary64 multiply can [round before scaling](scale-absorption.md).

| Outputs per row | Enrolled points | Row bytes | Generator points | Projected bytes retained | Standalone opening B |
|---:|---:|---:|---:|---:|---:|
| 1 | 4,147,712 | 132,726,784 | 17,408 | 69,369,856 | 9,376 |
| 8 | 518,464 | 16,590,848 | 139,264 | 554,958,848 | 9,568 |
| 16 | 259,232 | 8,295,424 | 278,528 | 1,109,917,696 | 9,632 |
| 32 | 129,616 | 4,147,712 | 557,056 | 2,219,835,392 | 9,696 |

Sixteen minimizes rows plus generators over power-of-two tiles here. The two main multiscalar products fall from 4,165,120 terms to 537,760. A client caching compressed generators adds 8,912,896 bytes. The provider needs row blinds as well. The opening counts 257 points, 19 pairs and six terminal words at 32 bytes each. A mandatory external knowledge check saves 96 bytes. There is extra group work for endpoint and transcript checks. Eight is worth testing on a memory-constrained prover. Registration still processes all 25,598,361,600 live coefficients and needs separate authentication of the rest of the model.

## Three digits for the exact rounded head

[The original derivation](../band-head.md) uses A = a·2³⁸ for the private column scale a, with 0 < A < 2²⁶ integral. Enroll AW once. For the head alone, |d| ≤ 332,272,640 implies that multiplying the unscaled dot by the binary32 activation scale s = m·2ᵉ is exact in binary64. Thus the common function on scaled ticks v = Ad is F(v) = RN32(RN64(vm)·2^(e−38)). Enforce the finite scale domain, exact exponents, nearest-even order and output comparisons. For each winner c, check hidden L ≤ U in [−M,M], F(L) = F(U) and L = −M or F(L−1) < F(L). Require gaps L−1−vⱼ for j < c and U−vⱼ otherwise, plus the lower sentinel v_c−L, all nonnegative. This needs at most 192 endpoint evaluations for 64 draws. All 15,892,480 actual scores still participate.

Here M = 511·127·5120·(2²⁶−1) = 22,298,439,076,408,320. Good gaps are at most 2M < 2⁵⁶. Negative gaps reduce to at least p−2M−1 > 2⁵⁷ for either the original p61 or the larger scalar field. Three 19-bit digits therefore work without a high-limb restriction. Verify the [candidate plus sentinel equation](../band-head.md) in addition to upper exclusions. Two 28-bit limbs would need a much larger flat table.

| Bits per limb | Padded occurrences | Histogram bins | Digit and inverse arrays at 32 B per element |
|---:|---:|---:|---:|
| 12 | 83,886,080 | 4,096 | 5 GiB |
| 14 | 67,108,864 | 16,384 | 4 GiB |
| 19 | 50,331,648 | 524,288 | 3 GiB |
| 28 | 33,554,432 | 268,435,456 | 2 GiB |

One 19-bit packed digit array takes 114 MiB, one field-valued histogram 16 MiB. An inverse per bin costs another 16 MiB. Generate the initial inverse values by indexing that table before folding, or regenerate them for openings. The table above prices literal materialization only. The [joint reduction](../trajectory-fold.md) takes 18 vocabulary and six time rounds, 72 bare cubic scalars, with six terminal digit and inverse evaluations. It must preserve the time-weighted candidate indicator. The rational lookup numerator degree bound is 50,855,935 for one job. A single small base field would lose substantial soundness here. Reprice the full argument before choosing a radix.

## What a cohort buys

| Jobs | Entries in one weight projection per job | Head lookup occurrences total | Raw trunk input and dot arrays total | Joint head cubic scalars |
|---:|---:|---:|---:|---:|
| 1 | 25,598,361,600 | 50,331,648 | 1,394,606,080 B | 72 |
| 8 | 3,199,795,200 | 402,653,184 | 11,156,848,640 B | 81 |
| 64 | 399,974,400 | 3,221,225,472 | 89,254,789,120 B | 90 |

Use one private projection sweep and weight proof per cohort. All users can verify the same public statement and receipt. Each independent verifier still incurs the full check. A later arrival requires a fresh cohort. The additional input-axis reductions cost 257 × 15 × 2 bare field messages. These and the cubic counts omit hiding, commitments and other operations. Interactive use adds ordered coordinate exchanges and 19 group folds. Fiat–Shamir could make these local dependencies with one final receipt transmission.

The replay still has 1,784,256,921,600 dense MACs per job, 151,388,160 trunk i16 inputs and 272,957,440 i32 results, each result entering the rescaling relation. At one 32-byte field element per input and result those two arrays alone cost 12.65 GiB per job. The raw table excludes caches, masks, scales, nonlinear witnesses and proof workspace. Retaining [65 hidden boundaries](streaming-proofs.md) costs 88.87 MiB per job and allows layer regeneration. A separate [48-layer recurrent snapshot](../../../scripts/epoch27/rollback.md) already costs 627,063,168 bytes. At eight jobs the initial **head** digit and inverse arrays alone would take 24 GiB in the literal layout. Stream or regenerate witness chunks under the same commitments before increasing batch size. Each full regeneration adds a causal traversal. A sealed cohort adds waiting time for arrivals and fails collectively if a job is invalid.

## What ran

* [CPU replay](fast-head.md) took 18.641 and 18.927 s for the 64 decisions on six shared Ryzen threads, including 0.173 and 0.167 s for the packed head. The [72-draw control](../trajectory-fold.md) on one Ryzen core used 4.057 s setup and 34.238 s joint folds for four base lanes with five digits. It supplied direct oracle access and used three 24-draw groups. Neither measures a hidden consumer.
* The [native GPU run](schedule.md) took 6.420 s for another arithmetic contract and prompt. Its batched checker changed some answers. [Sable and zk-Sable](proof-systems.md) measure different models, lengths, weight exposure and arithmetic. No measured CPU/GPU comparison supports a speed estimate for this proof.
* The mixed-width toy accepted one 704-byte Ristretto opening on 48×3 and 32×5 synthetic matrices, checked both scalar values against direct evaluation, and rejected a shifted tile, reversed query and changed request. A [separate Dalek microbenchmark](../../../scripts/epoch27/syndropil/private_prover.rs) took 1.736, 1.695 and 1.714 s in the first run and 2.145, 1.967 and 2.160 s on rerun on this M2 Max for **one** 537,760-term variable-time multiscalar product with synthetic public scalars and decompressed points. It excludes point preparation, transcript, other proof terms and consumer. No measured full verifier latency follows.

Run from the repository root with libsodium and cached Cargo dependencies.

    python3 -B scripts/epoch27/syndropil/private_prover.py --toy
    cargo +nightly -Zscript run --release --offline -j 2 --manifest-path scripts/epoch27/syndropil/private_prover.rs

The next useful test is one complete hidden 64-draw head on authenticated hidden readout inputs. Compare 14- and 19-bit digits including table preparation, openings and peak memory. Substitute a legal runner-up, drop the sentinel, replay a valid opening on a different hidden input and alter a dot without changing its rounded result. Require rejection under the full relation. Then time one complete recurrent layer with rescaling and cache linkage. The raw workload counts make those two missing measurements more consequential than another reduction in weight packet size.
