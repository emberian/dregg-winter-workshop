# First use of the public 27B checkpoint

The buyer needs 3,899,392 column scales to rescale verified integer projections. [epoch.rs](../../../scripts/epoch27/epoch.rs) also decodes 24,326,963,200 trits and rounds 190,054,400 group factors to obtain those scales. Those two steps can stay on the compiler and worker.

[Scale extraction](../../../scripts/epoch27/first_use.rs) checks each binary16 scale, takes the largest encoding per column and stores that exact 16-bit maximum. Nonnegative finite halves sort like their unsigned encodings after normalizing signed zero. Divide by 127 in FP32 **after** restoring the maximum. Storing the rounded quotient as binary16 would change the model. Sort pieces by file offset while hashing the GGUF, then restore projection order including fused tensors. Replay needs a pinned index and an independently authenticated 7,798,784-byte public file. The benchmark pins both digests for this checkpoint. No secrets, activation rows or masks are cached here.

| Buyer scales only | Seconds | Peak process KiB |
|---|---:|---:|
| Existing columns(), authenticated GGUF | 10.061 | 280,744 |
| Scale pass, authenticated GGUF | 0.498 | 25,392 |
| Full 6,232,818,944-byte checkpoint SHA-256, extraction, cache write and sync, unpack | 4.414 | 25,100 |
| Cache read, hash and unpack | 0.0162 | 25,552 |

All FP32 vectors in projection order hashed to SHA-256 `8132c4765b34eb00075ab7d4d02286127a86f362e914069dd09ce3259d7618aa`. Supplying the index in place of the public cache failed. The local head, other local tensors, private sketch and session state are separate. The original worker still loads the model. Faster buyer startup need not reduce critical path time when those loads overlap.

## Faster matrix preparation

[Compiler test](../../../scripts/epoch27/first_use_weights.rs) and [shared expansion](../../../scripts/epoch27/tiled.rs). Transpose 26 packed bytes across 64 columns before expanding them. For byte v, trit sign is negative below 86 and positive from 171. Multiply by three modulo 256 for each subsequent plane. AVX-512BW selects signed group factors directly into contiguous rows. Count nonzero trits in each 128-entry group while decoding. For factor q and count c, the column norm contributions are cq and cq². A zero count contributes nothing to the maximum magnitude. Four threads write disjoint row ranges. This removes a full expanded temporary and a second matrix scan.

The existing weights() path took 77.739 s and 369,708 KiB peak RSS. Tiled expansion took 4.248 s and 255,636 KiB. Process wall including the additional comparison digest was 84.26 s and 10.69 s respectively.

Each run covers every input byte of the 256 projection matrices, expansion, quantization and norm preparation. BLAKE3 over the ordered geometry, maximum norms, maximum weight, quantization level, scales and integer matrix bytes was `2337321d4deee0b902dca87d3f9a4e4dd9c8bf6127457820b2d92d22f59a204e` for both. Digest comparisons are additional validation outside the stage timers. The matrix test assumes a pinned GGUF and index. Charge the full checkpoint pass above once for a fresh buyer running both tests.

This changes the load/expand stage of [the epoch experiment](../epoch27.md). It leaves public BSGS compilation, private sketch generation, per-key contractions, online computation, slot budgets and enrollment trust unchanged. The checkpoint, scales, public compiler products and one buyer's authenticated verifier have distinct reuse scopes. Keep per-session ledgers and private products with their original buyer. Never replay a consumed session/matrix/slot.

## Reproduce

On persvati, copy `first_use.rs`, `first_use_weights.rs`, `weights.rs` and `tiled.rs` from scripts/epoch27 into a fresh directory. Use the matching release libraries from the epoch build. Run inside `SWARM_MEM_MAX=7G RAYON_NUM_THREADS=4 swarm-build taskset -c 6-9 bash` with a pinned model and its driver index. The specific library filenames below are from this build. Shared host, warm files, one trial per row. The scales trials overlapped the baseline matrix test.

```sh
flags=(--edition=2021 -C opt-level=3 -C target-cpu=native -C overflow-checks=yes
       -L dependency="$lib/deps" --extern dark_pouw="$lib/libdark_pouw.rlib"
       --extern bonsai_model="$lib/libbonsai_model.rlib")
rustc "${flags[@]}" --extern sha2="$lib/deps/libsha2-0e810b469b3a029d.rlib" first_use.rs
rustc "${flags[@]}" --extern blake3="$lib/deps/libblake3-a55f2b8543ca3ef7.rlib" first_use_weights.rs
for mode in publish replay pinned old; do
    /usr/bin/time -v ./first_use "$model" "$index" "$mode" scales.bin
done
for mode in reference tiled; do
    /usr/bin/time -v ./first_use_weights "$model" "$index" "$mode"
done
```
