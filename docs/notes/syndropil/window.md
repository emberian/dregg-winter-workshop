# A bounded buyer window for the public 27B trunk

[Run data](window-run.txt) · [Owning client](../../../hfhss/crates/dark-pouw/src/stream_reinspire/window_client.rs) · [Buyer](../../../scripts/epoch27/window.rs) · [Trusted refresh](../../../scripts/epoch27/fresh_window.rs) · [Prior resident design](../epoch27-bootstrap.md) · [Further estimates](window-next.md)

The fresh single-worker encrypted trial matched every one of 1,280 calls and all 35,094,528 rescaled outputs across 256 matrices. The activation and logit transcript matched the separately executed clear reference. Five input rows and four further positions produced five greedy decisions. This [public prompt workload](../whole-bonsai.md#common-workload) uses the standard 64 layers with portable ColMaxNorm7, ten-bit activations and ChunkBuf width eight. It tests the encrypted linear operations with client-side nonlinearities. No claim about hiding a known prompt, a private model, network metadata or full FHE is implied.

## Why the large tables can leave live memory

For each output probe ρ the client normally verifies ρ·b* = (Wρ)·b + tag for a row. Here b* = bW + M, with M the key-dependent correction. The trusted client uses its row-zero adjoint and the public key-switch upload to derive the tag for each planned slot. It first checks ρ·M = tag, without creating an encryption of zero or touching the destination secret. Only after all planned masks pass does it form the destination phase products. The layer descriptor, public polynomial, probes and scales require trusted enrollment. Checking the mask identity cannot authenticate the original weights by itself.

The client owns the record. It keeps only the scheduled rows of the noisy input product, the phase and the tags, together with ρ and Wρ. The full row-zero adjoint and public mask can now leave live memory. Each query burns its slots in the original session ledger before dispatch. Each reply still has to pass every probe before the corresponding cached phase is read. On reply failure the client drops every window sharing those probes. Only one request per client may be outstanding. If a reply never arrives the client has to be abandoned. The benchmark reserves both job files with exclusive creation and sync before use. Recovery and concurrent independent copies require an external lifetime policy.

## Measured space and time

K = 2,162,688 input and N = 3,899,392 output coordinates per position. For three probes and R remaining rows the primary live payload is 8[3(K+N) + R(K+N+768)] bytes. The full resident comparator holds 6,605,111,296 bytes of arithmetic arrays including all 64 slots. It is an inventory calculation. Neither number is end-to-end client memory.

| Point | Primary live bytes | Including diagnostic rows |
|---|---:|---:|
| Before prefill | 582,014,976 | 630,698,008 |
| After five input rows | 339,501,056 | 388,184,088 |
| After first decode | 290,998,272 | 339,681,304 |
| After second | 242,495,488 | 291,178,520 |
| After third | 193,992,704 | 242,675,736 |
| After fourth and alternate-key checks | 145,489,920 | 145,670,168 |

The helper's measured high-water mark was 759,872 KiB. Its RSS stayed near 704,056 KiB during generation even as live payload fell. Allocators do not guarantee immediate page return. The driver still holds the GGUF for independent audits, the local head, embeddings, recurrent state and other computation. A separate worker holds the public packed model. The process-tree maximum reported by GNU time was 6,716,504 KiB. Do not sum these peaks or quote the payload as a phone footprint.

One run on the shared Ryzen AI 9 HX PRO 370 with integrated Vulkan, fresh two-key Everyday80 test and 64 cached public down-projection digit tables. A trusted local compiler rebuilt the other 192 tables on the GPU. It used previously registered public descriptors and checked every public mask, discarded the original probes and generated fresh ones. Previous personalizations were never used. Fresh preparation took 523.51 s, excluding the original registration and GGUF pin verification. Overlapping stage totals include 211.19 s GPU kernels, 112.49 s folding or decoding, 152.93 s creating probes and 99.63 s applying both uploads. The extra key window in each matrix is an equivalence control.

The next process took 61.67 s including startup, loading and independent audits. Setup to readiness took 45.87 s, including 16.20 s reading and decoding records and 29.34 s checking and preparing both key windows. Worker initialization overlapped. Generation took 13.050 s including 6.194 s of independent projection audits and 0.395 s of alternate-key checks. Subtracting those timers gives **6.461 s** of generation by accounting. The separate local packed-GGUF reference took **8.380 s** of generation in that run. The two paths use different kernels, process layouts and cache states. There is no measured end-to-end speedup. With local pipes, the 1,280 ordinary encrypted calls spent 0.148 s constructing requests, 2.831 s in the worker round trips and 0.164 s verifying and decrypting. Ordinary traffic remains 155,718,656 bytes up and 280,756,224 bytes down. WAN latency remains decisive.

The alternate-key check on slot 63 agreed at all 256 matrices. Reusing a slot failed and a wrong-key correction at the final matrix retired both of its windows. No phase-key counter advanced during online generation. The separate library tests exercise three profiles, uneven dimensions, a staged-prefix boundary, identical ciphertexts, direct integer results, duplicate sessions, partial overlaps through both APIs, wrong-key prepared data, changed and malformed replies and retirement. The private-verdict [lifetime result](probe-lifetime.md) concerns an ideal check. It does not certify this implementation's timing, noise distribution or restart behavior.

## Reproduce

Use the [epoch instructions](../whole-bonsai.md#tpu-status-and-reproduction) with `window` as the last argument of `scripts/epoch27/run`. By default the helper prepares everything locally from the pinned model, with a new buyer directory. Set `EPOCH_SHA2_RLIB` to the matching sha2 rlib if multiple versions coexist. For the measured refresh variant build with the existing Vulkan setup variables, use AVX-512BW, and set `EPOCH_TRUSTED_REGISTRATION` to the absolute buyer-owned completed epoch directory. The optional public-down subdirectory must contain trusted compiled digits. File integrity checks do not establish authenticity. The refresh test used eight logical CPUs for execution, ten for preparation and an existing [authenticated public scale cache](first-use.md).

```sh
cargo test --offline --locked -p dark-pouw --lib stream_reinspire::window_client
cargo test --offline --locked -p dark-pouw --lib stream_reinspire::epoch_client
scripts/epoch27/build "$bin"
scripts/epoch27/run "$bin" "$model" "$new_private_directory" window
```
