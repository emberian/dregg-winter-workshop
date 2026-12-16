# Can a decoder emit evidence as it computes?

16 December 2026. The [streaming receipt](sparse-bonsai.md) commits to an answer using 32 extra bytes with no retained activation tape. A provider can make a commitment to a wrong answer just as cheaply. These experiments test what makes the difference visible.

See [gluing, geometry and hidden random checks](bonsai-gluing.md) for the subsequent experiments.

## Two signals through the whole 27B trunk

[The experiment](../../scripts/epoch27/syndrome.rs) attaches two scalar checks to each output row over M31, the field modulo 2³¹−1. For an integer matrix W and input row x, take the sum of y and its first moment with respect to output index j. Compare them with x times the two precomputed columns W·1 and W·j. Accumulate discrepancies with bitwise OR to prevent cancellation across operations.

The two extra columns for 256 matrices cost **16.5 MiB** versus 6,287,392,768 packed matrix bytes. The discrepancy state takes eight bytes across all rows. On persvati, two shared-host CPU trials spent 30.5 and 36.4 ms checking the 2,304 actual projection rows over all 64 layers. The corresponding scan times were 4.087 and 1.597 s. Column preparation took 24.50 and 6.35 s once, excluding GGUF decode and pack. These costs omit controls. The final trial took 26.73 s including load, setup and controls. The process peak RSS reported by time was 6,715,644 KiB. The 16.5 MiB figure counts coefficient payload only. Both transcripts matched. The gate covers trunk projections only. It does not check the head, embedding or nonlinear transitions.

[Lean](../../hfhss/lean/Hfhss/BonsaiSyndrome.lean) proves detection of any one or two nonzero residue changes at distinct indices within the field. Three consecutive edits (+1, −2, +1) have both moments zero. More generally two balancing coordinates suffice for an arbitrary tail of field deltas. Ternary weights impose additional restrictions.

**A real alternate matrix also passed.** In matrix 255, input index 12, output columns 144–146, three legal trit changes at a shared integer scale of 101 left both precomputed columns identical. The checks agree on every possible input, even if the checksums are computed faithfully. The actual final-position output changed by (−2121, +4242, −2121). Four fresh private projections of the original weights rejected the changed row. The control ran on a second in-memory matrix beside the original computation. It did not modify the GGUF or feed the changed row into generation.

This rules out those public checksums as a model identity test. Adding the quadratic moment would catch this particular change. Any small linear map with fewer outputs than inputs still has a kernel over the field. Whether a given kernel contains allowed weight substitutions is an additional question. Independent verification must bind its challenge to the actual trace and the pinned model.

## What one small opening checks

The [FFN experiment](../../dreggference/crates/dreggference-node/examples/ffn_audit.rs) commits to the post-mixer residual and FFN output per layer and position. A verifier challenges after commitment and recomputes the norm, gate, up, nonlinearity, down and residual using the same portable implementation as generation. The record binds a fresh job nonce, model plan, prompt, outputs and Merkle root. One proof of inclusion and an output digest cost 352 bytes on top of a 20,480-byte vector. The formula at T positions is 20,512 + 32⌈log₂(64T)⌉ bytes. At 4,096 positions that is 21,088 bytes.

| Actual full-model fixture | FFN mismatches / 576 | Changed FFN outputs / 576 | Matching tokens / 5 | Median check |
|---|---:|---:|---:|---:|
| Pinned 10-bit | 0 | 0 | 5 | 6.010 ms |
| 8-bit FFN activations | 576 | 576 | 5 | 5.914 ms |
| 8-bit mixer activations | 0 | 576 | 5 | 5.909 ms |

The last row is why checking the incoming state matters. A correct function can faithfully consume a substituted input. These timings require resident public weights, with 58,490,880 packed bytes for the two FFN projections per layer. The example stores the trace for arbitrary openings, tests every leaf, and rejects incorrect paths, altered inputs, changed output digests, wrong indices and truncation. It is separate from the hash-only provider. Combining their guarantees needs a link between the two commitments.

## A policy across requests

Freeze 64 ordered receipts, privately shuffle them, and draw independent uniform six-bit offsets a and b. At rank r check layer (r+a) mod 64, plus both endpoints. If (r+b) mod 64 is zero, instead recompute the entire job from the pins. Every layer is covered, one request is fully replayed, and each request gets the same marginal distribution. The target is repeated substitution. A batch in which every trace violates the pinned computation must fail. Each job has a chance of being fully checked. A persistent faulty layer is also guaranteed to be checked at that index, possibly inside full replay.

* [BonsaiTrace](../../hfhss/lean/Hfhss/BonsaiTrace.lean) connects canonical replay, a causal token draw, exact trace agreement and a first-disagreement witness. It shows why a noncausal fixed point is insufficient.
* [BonsaiSampling](../../hfhss/lean/Hfhss/BonsaiSampling.lean) counts the challenges. For b > 0 bad layers and correct endpoints the miss fraction is 63(64−b)/4096 for fixed valid/invalid edges. With one bad edge, detection is **127/4096 ≈ 3.10%**. Any distribution over local inspections leaves some layer with detection probability at most the mean inspection count divided by 64. This is a bound on local inspection coverage, independent of the cost of the endpoints. Two independent draws with replacement and deduplication have the same expected 127/64 layer cost and better per-request coverage when 2–63 layers are bad. They give up the scheduled full replay.
* [BonsaiPolicy](../../hfhss/lean/Hfhss/BonsaiPolicy.lean) proves the scheduling and transfer to semantics. Even a provider selecting its openings after seeing the challenge can pass on at most 3,969 of 4,096 challenge pairs for a non-exact pinned job. This assumes successful openings bind to the committed values, batching agrees on reachable states and the verifier requires the specified checks. The result allows withholding only as a failure. A claim about weights used physically cannot be recovered from a valid behavioral trace.

The permutation does not affect the individual marginals. It keeps a provider from arranging faults in a known order that line up with a single offset, for example always altering layer r of request r whenever it cheats. Shared offsets correlate jobs. Independent repetition bounds in BonsaiSampling do **not** apply within this batch. A failed audit blocks a batch-wide all-clear. It does not implicate every user. The detection bound is conditional on the stated checks. It does not give a posterior probability of correctness after a pass. The proof concerns a sampled policy over authenticated statements. It does not verify the Rust arithmetic, BLAKE3, GGUF decoder, entropy source, OS, transport or enforcement. The sampling proof does not depend on the public checksum experiment.

### Repeat it

Use the pinned public fixture and build commands from [sparse replay](sparse-bonsai.md). The example binary loads one GGUF for the whole batch. The verifier's private manifest is a list of 64 lowercase provider roots, in job order. Each job's local directory `archives/0` to `archives/63` holds its pins and requested openings under the names emitted by `export`. Keep both the manifest and the generated plan on the verifier side. A production service needs signed non-equivocating job identities with fresh challenges, real traffic and refusal penalties. The example uses the same fixed public prompt and greedy draw count throughout.

```sh
umask 077
scripts/epoch27/audit-plan manifest >private.plan
"$bin" "$model" screen private.plan archives
```

The [Lean command](../../scripts/epoch27/Audit.lean) consumes the fixed manifest before drawing entropy. It calls the proved schedule. The Rust executor rejects malformed permutations and checks each opening against the plan's root. Protect that plan just like the pinned model. Replacing it changes the test. The 64-slot honest experiment used 64 copies of a real Pinned record. The negative experiment used 64 copies of the real Single record. These exercise the schedule and full arithmetic against a repeated fault, not 128 distinct generations. The former passed, the latter rejected on both the layer-37 spot check and the full replay. A 63-line manifest was refused. No network or payment ran.

Build `ffn_audit` like `sparse_audit` and pass the GGUF as its only argument. [The epoch build](../../scripts/epoch27/build) also builds `syndrome`. In a fresh private directory use the same trusted index as open replay, then run `"$bin/driver" "$model" france 5 "$bin/syndrome"`. The Lean files use the toolchain in hfhss/lean. They were checked by the Lean kernel with only standard axioms reported.

## A signal-processing alternative for future models

[Radio attention](https://arxiv.org/pdf/2611.13146) gives a self-consistency relation for the bandwidth of a locked receiver in equations 10–12. [RadioLock](../../hfhss/lean/Hfhss/RadioLock.lean) specifies an integer variant. Let s be the squared bandwidth grid point and let each token supply nonnegative integers a and b. Sum ⌊a/(b+1+s)⌋. Each term is decreasing or flat. A prover can send the largest s at which the total reaches a fixed positive target. A verifier accumulates totals for s and s+1 in a single pass. Silence requires that zero already falls below target.

Lean proves that the two accumulators implement these sums, and that exactly one certificate is accepted. This uses constant many arbitrary-precision accumulators and one scalar or silence. It avoids reproducing a search for the bandwidth. It still reads every term, performs divisions and needs authenticated terms and a verified value readout. It changes the arithmetic, is untrained, and is not a claim about Bonsai or accuracy. The design lesson is to pick nonlinear operations whose answers can be checked more cheaply than they can be found.

## Research context

The local [audit theorem](https://github.com/emberian/zkml-research/blob/87f6f33fbb0159494ddc013b08102763738d6031/notes/audit-theorem-statement.md) motivates fixing commitments before live coins and charging failures. [CommitLLM](https://federicocarrone.com/articles/commitllm/) combines private linear fingerprints with replay. [Seal, Then Sample](https://arxiv.org/abs/2609.27367) binds boundaries before sampling layer chunks. [Verity](https://github.com/compute-verification/verity/blob/66a76f326df502047360dbbfa9eec6e104d71f03/verity/protocols/proof/README.md) uses sampled circuit proofs. The policy here addresses a narrower, public-weight setting with an independent replay verifier. It does not establish Verity's two-stage cryptographic composition. Research used one Kagi query through research.py plus the local paper archive, source trees and web checks.
