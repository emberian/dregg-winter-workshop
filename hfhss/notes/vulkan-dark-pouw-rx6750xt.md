# Vulkan `dpw_mine` on an RX 6750 XT

`crates/dark-pouw/shaders/dpw_mine.comp` is the fused K-loop Dark-PoUW miner for PTQ1_0 ternary weights as a
Vulkan compute shader. `src/vulkan_ffi.rs` loads `libvulkan.so.1` with `dlopen` (no build-time dependency) and
`src/vulkan_miner.rs` drives it. `src/bin/vulkan_dark_pouw_bench.rs` runs it on real layer-0 weights and checks every
plane against the CPU miner.

## What the kernel computes

One workgroup (256 invocations) owns a `128 x 128` output tile `(i, j)` of one prime plane and loops over the
K-slabs `l`. Per slab:

- `M = [A'_l | P_l] (128 x 256) * [W_l ; F_{R,j}] (256 x 128) mod p` with `P_l = A'_l F_{L,l}` from the host. This is
  `A'_l B'_l` for `B' = W + F_L F_R`, which is never formed.
- `W_l` is decoded from the PTQ1_0 bytes (28 B per 128 trits) in workgroup memory. The integer group scale
  `q` multiplies the accumulator columns once after the `W` half (`A'_l T_l diag(q)`), so the decode is trits only.
- Operands are centered int8, 4 consecutive depths per word. With `-DDPW_DOT4` the inner product is
  `dotPacked4x8AccSatEXT` (`v_dot4_i32_i8`); the bound `|sum| <= 4,032,000 < 2^22` means it never saturates.
- `mod p` by multiply-high: for `x < 2^23`, `floor(x * (floor(2^32/p) + 1) / 2^32) = floor(x / p)` (checked
  exhaustively for the ten primes used).
- `C' += M mod p` in registers (one byte per entry), the byte tile in workgroup memory, 64 sub-tile tickets from
  the header midstate, best `(ticket, l, sub-tile)` and winner count in registers. Nothing per slab goes to device
  memory. Workgroup memory: 4.1 KB + 4.1 KB + 16 KB.

Ticket modes:

- `DigestMode::TurboShake256` (consensus default): `TurboSHAKE256(0x13; prefix || t,i,l,j,su,sv || 256 bytes)`,
  two permutations from the midstate.
- `DigestMode::NhUniversalTurboShake` (labelled fast mode): Toeplitz-NH, 4 x 64 bits over the 64 little-endian words
  of the reduced sub-tile with one unstructured key per header `(sigma, eta, root)`, then
  `TurboSHAKE256(0x18; prefix || t,i,l,j,su,sv || NH digest)`, one permutation. This is the replacement in section
  4.5 of the compressor audit: universal hash over the reduced bytes, at least 128 bits, keyed once per header,
  followed by one sponge call that binds the header and tile index. Winning-tile proofs verify in either mode, and
  a proof is accepted only under the mode it was mined in.

## Correctness

- `vulkan_miner::tests::ptq1_dataflow_matches_mine_plane_fused`: a CPU model of the kernel's exact dataflow
  (PTQ1_0 blocks with scales, `[A' | P][W ; F_R]`, centered arithmetic, midstate tickets) equals
  `cheater::mine_plane_fused` on `B' = (W mod p) + F_L F_R` bit for bit: `C'`, best ticket, coordinates, winners,
  sub-tile count, for two primes, both transcript modes and both ticket modes.
- On the GPU the benchmark compares every plane with `mine_plane_fused` and exits non-zero on any difference.
  All runs below matched on every plane.
- Controls: a flipped weight trit changes `C'` in exactly its output column and re-hashes those sub-tiles; NH tickets
  change with the sub-tile, the tile index and the header, and differ from full-mode tickets; an NH winning-tile
  proof fails under full mode, with a changed sub-tile byte, and with a changed strip byte.

## Measurements

Real `language_model.model.layers.0.mlp.gate_proj` of Ternary Bonsai 2.5 27B (`K = 5120`, `N = 17408`, integer
scales `lq = 12`, `max |W| = 16`); `A` is a uniform residue matrix (what the miner sees of a ciphertext);
`ProductTile`; 5 planes `p in {251, 241, 239, 233, 229}`. Device: AMD Radeon RX 6750 XT, Mesa RADV (NAVI22),
Vulkan 1.3.289, int8 dot-product build. CPU reference: `mine_plane_fused` on 16 threads of an i9-12900 (AVX2).
Kernel time is the median submit-to-fence wall time. MACs count the 256-deep product per slab (`2 M K N`).

| `M` | Mode | GPU ms / plane | Effective TMAC/s | M tickets/s | CPU ms / plane | Bit-exact |
|---:|---|---:|---:|---:|---:|---|
| 128 | full TurboSHAKE | 13.1 - 14.0 | 1.6 - 1.7 | 25 - 27 | 57 - 65 | 5 / 5 |
| 128 | NH + TurboSHAKE | 11.1 - 11.7 | 2.0 - 2.1 | 30 - 32 | 85 - 211 | 5 / 5 |
| 512 | full TurboSHAKE | 30.3 - 30.8 | 3.0 | 45 - 46 | 241 - 375 | 5 / 5 |
| 512 | NH + TurboSHAKE | 23.3 - 24.0 | 3.8 - 3.9 | 58 - 60 | 356 - 484 | 5 / 5 |

Raw rows: `validation/results/vulkan_dark_pouw_gate_m128.json`, `validation/results/vulkan_dark_pouw_gate_m512.json`.

Notes on these numbers:

- At `M = 128` the grid is 136 workgroups for 40 compute units, so the last wave of workgroups is partly empty, and
  the short dispatches vary with the GPU clock state (minimum runs were 6.4 - 10.5 ms). `M = 512` is steadier.
- Without tickets the same dispatch takes about 8.3 ms at `M = 128` and about 17 ms at `M = 512`. At `M = 512`
  full-byte hashing therefore costs about 13 ms of the 30 (the products cost 17), and NH about 7 ms of 23.5.
  Hashing runs on 64 of the 256 invocations after each slab while the other 192 wait at the barrier.
- The CPU column includes no noise generation or `B'` construction. Host preparation of `A'` and `P` for one plane
  (header noise, `M K r` MACs) took 30 - 50 ms at `M = 128` and is not offloaded yet.
- Driver matters. The same SPIR-V under AMDVLK 2025.Q2.1 ran at about 37 ms per plane at `M = 128`, while an earlier
  revision of the kernel (scalar `% p`, scale in the decode) ran at 15 ms there. The table is RADV only.
- The scalar build (no `-DDPW_DOT4`, for devices without `shaderIntegerDotProduct`) ran at 26.5 ms per plane at
  `M = 128` under RADV.
- glslang 14.3 cannot compile the `-DDPW_DOT4` variant (`GL_EXT_integer_dot_product`); glslang 16.6 can, and the
  module passes `spirv-val --target-env vulkan1.3`.

## Reproduce

```sh
cd crates/dark-pouw
glslangValidator -V --target-env vulkan1.3 -DDPW_DOT4 shaders/dpw_mine.comp -o dpw_mine_dot4.spv
cargo build --release --bin vulkan_dark_pouw_bench
VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/radeon_icd.x86_64.json \
  target/release/vulkan_dark_pouw_bench --spv dpw_mine_dot4.spv --dot4 --proj gate --m 512 --planes 5 --reps 5 \
  --json out.json
```

The model directory is `$BONSAI27B_DIR`, else `$HOME/models/Ternary-Bonsai-2.5-27B`. `--synthetic K,N` runs
without the weights, `--probe-gemm` also times the dispatch without tickets, and `--no-check` skips the CPU
comparison.

## Open

- Hashing is the largest overhead at `M = 512` (above). Prefetching the next chunk's global words into registers
  during the current chunk's products was tried and measured: products 17.4 -> 16.6 ms, total unchanged, so it was
  not kept.
- `A'` and `P` on the GPU (both are `M x K x r` products on the host today).
