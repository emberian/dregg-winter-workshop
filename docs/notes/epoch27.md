# What can a Bonsai 27B worker do before a prompt arrives?

16 December 2026 · Local prototype on persvati · Ternary Bonsai 2.5 27B PTQ1_0 MTP

An untrusted worker can compile each public matrix before there is a buyer. After a buyer supplies a public key-switch upload, the worker can prepare masks for future positions before seeing their activations. The buyer can also prepare query noise, verification corrections and most of its own ring products. Each position still needs a new encrypted matrix product and a separate check. The client still owns the nonlinear steps.

The first full experiment used two independent keys, a worker child process, a five-position prefill and four dependent decode passes. All **1,280 projection calls** agreed bit for bit with the local quantized engine. A separate local run, the Vulkan R1 control and the optional supplier experiment gave exactly the same activation and logit transcript. The [numbers](epoch27.json) include setup, work left online and controls.

See [the service experiments](epoch27-service.md) for buyer-only masks, local placement, whole-model speculative decoding, numerical fidelity, recovery, transport and pricing.

## What the buyer waits for

| Matched nine-position workload | First step, 5 prompt rows | Median of next 4 decode steps | Generation after preparation | Measured job wall time including audit |
|---|---:|---:|---:|---:|
| R1, all nine GPU packs staged | 8.37 s | 2.04 s | 19.24 s | 1,065.20 s |
| First BSGS | 17.19 s | 3.05 s | 31.44 s | 2,186.17 s |
| Optimized BSGS, sandboxed | **6.75 s** | **1.13 s** | **12.68 s** | **1,266.59 s** |
| Two suppliers, different trust assumption | 6.85 s | 1.61 s | 14.76 s | 183.96 s |

The optimized job has the fastest prepared decode among the four arms in this table. R1 still completed the cold job sooner. A recurring buyer benefits only if it can retain private verifier material and the worker can keep or distribute public tables. The nine-row job does not repay cold compilation.

The first three timing columns subtract separately timed local audits and alternate-key controls from the live run. Generation also includes transcript bookkeeping and sampling. The last column sums the timed preparation and timed driver processes, including load, audit and extra controls. It excludes separate test jobs such as comparing the two public inventories, external checksum checks, compilation of binaries and the reference process. The raw optimized generation took 37.717 s including 17.336 s of local audit and 7.704 s of alternate-key control. No WAN round trips are included. These measurements should not be read as an isolated speedup over native inference. The local dev-profile oracle ran under concurrent load.

For optimized BSGS, loading and distributing the records and reading the weights took about 41 s. Restoring keys and preparing the client products took 4.65 s, staging noise another 2.47 s and the verification tags 0.65 s. The first checked response from each matrix pays for all destination slots. After prefill the four ordinary decode positions averaged 10 ms for query construction, 903 ms for the worker call including local pipe transfers, and 11 ms for verification and decryption across the full trunk. The last live row took 0.977 s in the projection pipe, versus 7.704 s to repeat just its 256 projections with uncached client arithmetic. This same-process comparison does not include the initial cost of filling the caches.

## Setup across all 256 matrices

| Seconds unless marked | First BSGS | Optimized BSGS |
|---|---:|---:|
| Load and expand weights | 69.63 | 63.71 |
| Compile public tables | 1,459.53 | 860.18 |
| Build private sketches | 337.48 | 145.68 |
| Apply two key uploads | 54.17 + 53.23 | 88.13 together |
| Full preparation, including encoding and writes | **2,003.40** | **1,175.88** |
| Preparation peak RSS, GiB | **6.28** | **1.06** |

The public compilation is still 73% of preparation. The time reduction across both jobs was 41.3%. The 2× reduction in forward digit transforms did not halve the key application time. The first job ran the two key contractions separately, so it also tells us the 256 parts actually needed for inference took 52.75 seconds. The optimized run applied **both keys to every matrix** to support the independent control and cannot separate those costs.

These are observations on a Ryzen AI 9 HX PRO 370 with a Radeon 890M and shared host load. Both preparation jobs used the same CPU affinity (0–11) and resource controls. The comparison includes differences in library builds and competing jobs. No isolated causal speedup is attributed to one kernel.

## SIMD and Vulkan follow-up

**The public GPU rebuild took 423.79 s across all 256 matrices.** All 249,561,088 public coefficients and all 499,122,176 personalized coefficients matched the CPU inventory used for the successful generation. This rebuild is a separate experiment. The public compilation and two-key personalization overlap, and the job includes compression, restoration, full comparisons and writing all down projections. It excludes the buyer's private sketch generation, so comparing 423.79 s directly to the cold 1,175.88 s as a speedup would be misleading.

| Overlapping stage | Cumulative seconds |
|---|---:|
| Producer including GGUF input, window generation, quantization, copies and GPU | 419.55 |
| Device kernel time within producer | 289.77 |
| CPU fold, digit generation, NTTs and public mask construction | 109.95 |
| Encode and decode | 9.77 + 9.76 |
| Contract restored digits with both uploads | 104.92 |

We retained the 64 down-projection tables, totaling 5,473,566,720 bytes. A new process read them, decoded them and reproduced all 41,943,040 personalized values in **10.51 seconds**, including comparison with the saved answers. Reads took 1.26 s, decoding 0.58 s, and both-key application 6.77 s. No cache flush, cold-storage or network measurement was attempted. No GPU compilation was needed on replay. This is the measured subset of the cache, not a full-trunk disk replay. An independent Vulkan test also checked every coefficient at all 2,048 shifts with extreme signed inputs, including slab boundaries and the negacyclic wrap.

The first compiler did a degree-2,048 transform per 32-weight input tile and output column. The CPU version in the table instead uses AVX-512 VNNI to compute those correlations directly. Its remaining transform-domain fold evaluated 32 terms at 2,048 slots for each of 32 rotations across 121,856 output blocks. That is 255,550,554,112 modular products just for the inner sum.

The next [coefficient fold](../../hfhss/crates/dark-pouw/src/stream_reinspire/coeff_fold.rs) uses signed shifts. For a baby automorphism a and an inverse giant automorphism b, form the sum of the input polynomials shifted by a⁻¹bj. Each shift is two contiguous spans with the negacyclic sign at the wrap. Apply a once and divide by 32. Since q ≡ 1 mod 32, adding the appropriate small multiple of q makes division a right shift. The temporary sum including the correction is at most 63q, below 2⁶⁴. The fallback still handles other shapes. The inner digit loop also used to request 8,984,199,168 tiny temporary vectors across the model. It now writes biased radix-128 digits directly. Weight registration and sketch creation each retain one weight digest check and no longer repeat that traversal inside the same operation.

A stride-four diagnostic over 96 output blocks on each real geometry shortened the 17,408-wide correlation from 0.794/0.771 to 0.583/0.569 seconds. Visiting the overlap in that order retains seven of eight packed words. The shorter input widths did not consistently benefit. A more elaborate 16-start SIMD tile gave 0.604/0.623 seconds on the wide input and was dropped. These are kernel diagnostics only.

The [Vulkan rebuild](../../scripts/epoch27/rebuild.rs) uses the existing [GPU scan](../../dark-pouw/stream-gpu.cpp) on 128-row slabs of centered public polynomials with 31 negated halo coefficients. The GPU producer reads the GGUF and computes the next matrix while the CPU folds the preceding result, encodes and decodes the digit cache, and contracts both public uploads. Only one matrix can be handed off at a time. The CPU job compares the restored digits to the fresh digits before use. It then compares every public polynomial and both sets of 64 masks against the saved 27B CPU run. This checks compiler and cache equivalence. It does not rerun token generation or build private sketches. Timers overlap, and device time is included in the producer timer. After this measurement a copy of the coefficient columns was replaced with a borrow and duplicate hash traversals were removed. The recorded wall time gives neither change any speed credit.

The [cache codec](../../hfhss/crates/dark-pouw/src/stream_reinspire/digit_cache.rs) stores nine balanced digits in 58 bits by combining the eight low-digit biases and using the allowed centered interval to recover the high digit. Each 663,552-byte block takes 534,528 bytes. The 60.66 GiB total covers digits only. The separate public output masks, verifier material and per-key masks are additional. Cache decoding checks canonical representation. A real deployment must separately authenticate cache identity and contents. This test uses independent, previously computed response banks as its oracle. It reconstructs only public uploads from the local test seeds. It never reissues an activation query.

## The dependency that matters

For a row and a public integer matrix W, abbreviate the input ciphertext as b and the key-switch upload as K. Suppress the slot extraction in this equation.

```
b  = Δ x − (s A − e)
b* = b W + H′(W, CRS) K
```

The worker can build the public linear operator H′, represented by the signed digit tables, without knowing x, s or K. A new buyer needs a new contraction with K. An untrusted worker can perform it. The 58-bit response b* is checked by the buyer before use. The same (session, matrix, slot) must never encrypt two input rows. Repeating it would cancel both the mask and the deterministic noise.

| Time | Public or worker computation | Buyer computation |
|---|---|---|
| Publish the model | Expand the fixed public polynomials, compile each registered weight to key-switch digits and public output mask | Derive the private sketch from pinned weights and independently computed tables. Keep its random probes private. |
| Set up an epoch | Transform the uploaded keys once. Transform each digit once across the batch of uploads. Produce the slot masks. | Compute s A, optionally fold in e for a planned prefix, and precompute the per-slot probe terms. |
| First valid answer per matrix | Scan b W, add the corresponding mask and return b* | Check all three probes for each row. Only then compute v times the public output polynomial and retain all its slots. |
| Later answers | Scan new encrypted rows against the same W | Recheck each answer before reading the cached phase. Round, rescale and run the model's local operations. |

Caching is an opt-in [buyer API](../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_client.rs). Both cached and streaming queries use the session's existing slot ledger. The cached products are as sensitive as keys. A failed relation retires the sketch, so even a previously pending honest reply cannot revive it. A malformed response fails the shape check. The client must obtain its sketch locally or from an independently authenticated source. A worker-provided sketch would give the worker the probes.

Every one of the 249,561,088 public output-mask coefficients and all 256 layer descriptors matched between the two builds under fresh keys. The operator is public, and the verifier sketch is secret. The benchmark computes both inside a buyer-controlled provisioning job. Keeping every compiled table would require **75.30 GiB** of signed digits alone. This run compiled one matrix at a time, used both uploads, wrote the private record and the two resulting mask banks, then dropped the digits. This bounds memory but loses the ability to add another buyer cheaply once a matrix has been discarded. The two prepared banks cannot be sold to an arbitrary later buyer.

## Workload and checks

The checkpoint SHA-256 is `e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431`. The [driver](../../scripts/epoch27/driver.rs) takes the projection order from the GGUF engine. There are 48 Gated DeltaNet layers and 16 full-attention layers. The four matrices in each layer are the fused mixer inputs, mixer output, fused gate/up and down projection. This is 24,326,963,200 trunk weights after accounting for the checkpoint's other tensors. Each arm uses all 256 projections on prefill as well as decode. The embedding, normalization, GDN, attention, SiLU, residual additions, untied 248,320-way readout and greedy selection run locally. The optional Q4_0 draft block is unused.

We used the node's portable ChunkBuf definition, width 8, 10-bit absmax inputs and ColMaxNorm7 weights. The prompt IDs `[760, 6511, 314, 9338, 369]` are “The capital of France is”. The fixture deliberately continues through end-of-turn so the ninth input position tests generation after a recurrent flush. The five selected IDs are `[11751, 13, 248046, 198, 248045]`. The final DRGVTOK2 digest is `71374c34827f83545ac25958675ceb014546d1aef12a867845a893c756992691`.

* The driver checks each returned FP32 vector against the original packed GGUF execution on the same live input. This audit is additional to the private checks. A separate all-local pass checks the chained result. This tests fidelity to the specified quantized engine. It does not establish equivalence to full-precision weights or measure general model quality.
* Each BSGS key serves 128 matrices for nine positions. On the last pass we also take the actual input of every matrix through the other key, uncached, at slot 63, and compare every integer output. The final down projection must reject a duplicate slot and then a mask from the wrong key. There are 1,537 worker requests including these controls. The duplicate slot is refused locally.
* The [profile's estimator](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs) assumes m ≤ 2²⁴. For conservative accounting we count ciphertext coefficients and the 108 × 2,048 uploaded coefficients against it. A full trunk row has 2,162,688 inputs. One key for nine whole rows would exceed that count. Each of the two keys here sees at most 10 × 1,081,344 + 221,184 + 17,408 coefficients including controls. A 64-slot polynomial alone does not establish a 64-token security budget across this model. This accounting is not an independent cryptanalysis of the construction.
* In the [separate-worker arm](../../scripts/epoch27/epoch.rs), the model driver and buyer helper exchange clear floats locally. Only the worker pipe carries masked inputs and responses. The worker uses public weights and receives the precomputed mask banks. The first run used a shared account. The optimized run launches the worker through Bubblewrap in separate mount, network and PID namespaces, exposing the two public files, executable, runtime libraries and private procfs. The executable checks that it cannot open either host seed or any of the 256 private records. Neither run protects against compromise of the buyer or the host kernel. No real transport, receipts, payment, remote attestation or transferable ZK proof is exercised. A public proof still needs to bind the nonlinear transitions and state to the public model and chosen output.

## Accounting

The nine-position trunk alone sends 155,718,656 bytes of live queries and returns 280,756,224 bytes on the worker pipe, with four header bytes per call and eight bytes per residue. The actual counters including the extra slot-63 comparisons and wrong-key test are 173,160,452 and 311,992,320 bytes. The separate logical packed counters use 58 bits per residue, including their own headers. They exclude the two 1,603,584-byte public key uploads.

The original provisioning process supplied 3,992,977,408 bytes of worker masks, including a second bank to run the controls. A single bank for the live schedule is 1,996,488,704 bytes. A worker holding the public tables could contract the uploads locally instead. The buyer files include 3,172,786,688 bytes of encoded records. In memory the client caches 3,103,784,960 bytes of input and phase products. The worker's trit planes, scale columns and full mask banks occupy 10,280,370,176 bytes before allocator overhead. [Selecting public windows](../../scripts/epoch27/mask_window.rs) keeps slots 0–8 of the primary key and 63 of the alternate key on each matrix. The final matrix also needs slot 9 from the other key for the fault test. This gives 311,992,320 mask bytes including controls, of which 280,756,224 are used by generation. The optimized worker retained 6,599,385,088 bytes of tables. The two complete banks were still computed and the harness wrote them to disk. This reduces worker transfer and residency only. Peak RSS reported by GNU time for a process tree is not the sum of resident memory across its processes.

### R1 and optional suppliers

The Vulkan control packs nine independent keys for each matrix during one residency. It spent 596.31 s packing across the model, including 103.62 s on the first row. The buyer adjoint took 304.77 s including the pause. It uses the buyer's trusted GPU for the local adjoint and the same initial CPU scan as the first epoch experiment. The helper accepts at most 16 ring blocks and 64 MiB per request. Splitting the wide matrices on complete output blocks preserves the same layer id, probe offsets, signs and response order. The down matrix requires the helper to accept k = 17,408. All 256 matrices used device Horner. A brief pause for a live service purchase fell in the adjoint setup interval. No GPU timing here is an isolated device limit.

The [two-supplier experiment](../../scripts/epoch27/stock.rs) is optional. Each supplier samples a seed and precomputes r W modulo 2³¹−1 before there is a verifier or prompt. Later, the buyer verifies both delivered correlations with four private projections, burns them before emitting a query, checks the worker's answer and subtracts both corrections. The largest actual column L1 bound times 511 was 697,866,057, below half the modulus. The two suppliers performed 18 scans per matrix before the nine online rows. Filling stock took 10.77 and 10.75 seconds respectively. The buyer verifier setup took 56.59 s and redemption 1.28 s. Their packets totaled 280,903,680 bytes. Online payload adds 218,234,880 bytes.

This alternative requires at least one honest supplier independent of the worker, confidential authenticated delivery and one-time allocation. The experiment simulates all roles on one machine. A TEE could fill a supplier role only with a separate design for measurement, attestation, confidential delivery, rollback-resistant consumption and key destruction. No TEE was used. The BSGS path requires no such supplier.

## What the optimization changes

* [Public compilation](../../hfhss/crates/dark-pouw/src/stream_reinspire/compile_fast.rs) evaluates the short negacyclic correlations in coefficient space on AVX-512 VNNI. It then transforms each completed polynomial once. The previous per-input-tile transform remains the fallback and oracle. A signed/unsigned operand reversal suggested during review would break the scan. The signed-digit path deliberately puts biased weights on the unsigned side. The ±1 basis test on hardware, followed by the full packed CPU comparison, distinguishes the two conventions.
* [Buyer sketch construction](../../hfhss/crates/dark-pouw/src/stream_reinspire.rs) retains one adjoint accumulator per worker range. The largest fused projection formerly needed 1,088 accumulators of 5.0625 MiB each. Twelve ranges need 60.75 MiB. The 7-bit digit tables, probes and weight buffers are additional.
* [Key batching](../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_batch.rs) transforms the 108 key polynomials once per upload and shares each public digit transform across the two uploads. That cuts the digit transforms for these two banks from 78,962,688 to 39,481,344. Each key still has its own pointwise products and inverse transforms. The bounded output stream API can limit in-flight output storage. It still requires the compiled input layer.
* [The client](../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_client.rs) can stage the noise for just the nine planned slots. For each slot it subtracts the exact noise from the cached input mask. That gives the identical query at use time. A query spanning the end of the prefix generates fresh noise for the remaining positions. [Check tables](../../hfhss/crates/dark-pouw/src/stream_reinspire/epoch_check.rs) compute all three probe contributions at all 64 shifts by negacyclic correlation with the uploaded key. The tags take 384 KiB across all 256 projections. They only replace the key-dependent term of the equation.
* [The scan](../../scripts/epoch27/scan_fast.rs) uses signed radix-256 digits and unsigned biased weights. The worker subtracts the common correction of 128 times the centered input sum. The five-row prompt shares unpacking in groups of three and two. The CPU oracle, old projection code and separate one-row cases exercise both signs and tails.

### What to keep between buyers

The [key planner](../../scripts/epoch27/plan.py) uses consecutive ranges of matrices. It minimizes key count then peak sample count. A dynamic program checks the schedule across lengths 1–64. For 64 positions the projection is nine keys with different matrix ranges, versus ten successive whole-model keys. This would build 256 matrix/key pairs instead of 2,560 and generate 1.86 GiB of masks instead of 18.59 GiB before controls. **This is a schedule calculation.** The measured run uses nine positions with two keys and a slot-63 control.

A cache for public work could start with the 64 down projections. Their initial compilation cost 299 seconds for 6.33 GiB of digits. The mixer output projections cost 122 seconds for the same space. With the new compiler, the two totals were 186 and 68 seconds respectively, so the ranking survived. Retain only public data, identified by weight digest, geometry, profile, CRS, layer and block. Public preprocessing does not authorize a new worker to supply a private verification key. Efficient onboarding of a stranger who lacks an authenticated sketch is open.

One possible proof would commit the model-dependent digit tables before seeing the buyer key. Linear parts of the compiler can be checked on random combinations of the 121,856 output blocks, using one challenge per block and the corresponding combination of weights. Recomposition in the field alone cannot establish the canonical signed radix. A complete proof would need digit admissibility, binding to the registered weights and openings of the folded table in the correct field. No such proof over 80,857,792,512 stored digits was run here.

### Failures caught during integration

A targeted reproducer previously accepted the wrong plaintext when a query made in one session was verified in another with the latter's mask. A different public setup seed could fail in the same way. These were client state mixups. We now bind pending state to its originating session, require the setup seed to match and bind the sketch to the whole layer digest. A wrong session is rejected before reading the decryption secret. The verifier also rejects malformed mask banks and mutated descriptors, and never retries a failed tag check with the slower verifier. An invalid seed is refused before slot allocation. These checks preserve the serialized sketch format. Reconstructing a session from the same secrets would still reset its in-memory ledger. The local benchmark makes exclusive, durable claims before issuing queries and refuses to resume a claimed directory.

## Reproduce

Use a private build tree on a designated Linux build host with Bubblewrap and GNU time. The worker namespace must succeed. The default test fails closed if it cannot start. The default arm is `epoch`. Use separate new private directories for `stock` and `r1`. Keep the directories private, especially `private-*`, `layer-*` and the manifest. Each run is single-use. Never copy an epoch directory to reset its allocation ledger.

```sh
bin="$PWD/target/epoch27"
model="$HOME/models/Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf"
export SWARM_MEM_MAX=31G RAYON_NUM_THREADS=4
swarm-build scripts/epoch27/build "$bin"
swarm-build scripts/epoch27/run "$bin" "$model" "$HOME/mdpool/bonsai-new" epoch
python3 scripts/epoch27/report.py "$HOME/mdpool/bonsai-new"
python3 scripts/epoch27/plan.py --check --positions 64 --index "$HOME/mdpool/bonsai-new/index"
```

To compare public data across two completed epoch jobs, run `"$bin/check_public" FIRST_DIR SECOND_DIR` on the buyer host. Only the public descriptors and masks are compared. Never send the complete records to the worker. The default run script uses fresh benchmark seeds, checks the fixed model pin, verifies the index geometry and records a local manifest against accidental file changes. It cannot provide anti-rollback against an attacker who controls the directory.

The regression suite checks the two ring sizes, sparse and signed-digit kernels, caller and key binding, mask slicing, sketch retirement and wrong-key responses. It exercises the range accumulation on a single thread as well. The setup helper accepted a 17,408 × 2,048 down slice and refused a 17,536-wide operand and a buffer over 64 MiB. To rerun the CPU tests on the host, use `swarm-build cargo test --locked --release -p dark-pouw --lib -- bsgs epoch_ adjoint_tiles compile_fast --test-threads=1`. Set `REQUIRE_VNNI=1` for the harness build on the tested x86 host to require the hardware canary.

To opt into the Vulkan rebuild after a fresh epoch run, set `GPU_REBUILD=1`. With `RETAIN_DOWN=1` the benchmark also retains the public tables for the 64 down projections and checks their replay from disk. To repeat only that replay, run `"$bin/rebuild" --replay-down` inside that private directory. The rebuild is a local diagnostic against existing records and needs the same optional Vulkan build as R1.

For the optional R1 build, set `EPOCH_DPW_BUILD` to the directory containing `libdark-pouw.a` and the CMake test target's flags, and `EPOCH_GGML_LIB` to the directory containing `libggml.so` and the matching backend libraries. An existing compatible node rlib in a Cargo deps directory can be supplied via `EPOCH_NODE_RLIB`. The toolchain must match its compiler. This run used the resident dev-profile node library and optimized cryptographic helpers, including a private build without target-cpu=native after a compiler crash in unrelated dependencies. The first offline job used an earlier warm release library. The arithmetic counters and equality checks are stronger comparisons than isolated speed ratios under these conditions.
