# BinPcs proofs on the browser's GPU

The parallel stages of a `BinPcs` prover run on WebGPU, on the user's device. The proof is the same bytes with the GPU and
without, and the verifier is not changed. Proving a spend of a shielded note (`Pool5Spend`, the wallet's prover) takes 25 to 37
percent less time on one thread, and committing to a large table is about nine times faster.

## What the GPU does

| Shader | Job |
|---|---|
| `gf64_lch_fft.wgsl` | The additive transform of a committed table, or of a folded polynomial of three or five limbs a symbol |
| `turboshake_merkle.wgsl` | The addressed TurboSHAKE256 leaves and nodes over that code |
| `gf64_product.wgsl` | The matrix product in the check that an opening's coins hide the witness |
| `gf64_eliminate.wgsl` | The rank in the same check, with its factors |
| `pow_grind.wgsl` | The least nonce of a grinding of 15 bits or more |

`gf64.wgsl` is the field, `X^64 + X^4 + X^3 + X + 1` on pairs of 32-bit words with window tables in workgroup memory, and
`keccak.wgsl` the permutation. No optional feature is used and at most 16,384 bytes of workgroup memory, which every WebGPU
device has.

The sum-checks stay on the CPU. An opening folds its first five or six variables on tables of 32 or 64 positions, and what is
left takes 2.5 ms for a table of 2^18 words. Each round would wait for the GPU once, and a round trip takes 1.5 ms or more.

## What is checked

* A wrong code or tree makes a proof its verifier refuses, where the queries open it. Elsewhere it is not in the proof.
* No verifier would see a wrong product or rank, so the prover checks both against a vector before it uses them. The rank is
  certified from below by the factors. One reported too low makes the prover try again.
* A device that is lost, runs out of memory or does not answer throws a `GpuError`. Nothing is computed again on the CPU.

These catch faults. The GPU and its driver see the coefficients of the committed table, which hold the witness, so use this on a
device you trust with it. The shared buffer, and the
GPU's buffers that held the table, are zeroed after each job, and dropped when one fails. Copies a browser or a driver makes on
the way are out of reach. The worker has no network code.

## Use it

`dsig_binfield::pcs::with_code_device` runs a prover with a `BinCodeDevice`; `wasm/src/device.rs` is the one for WebGPU
(`with_webgpu`). On the page's side, in the worker that runs the prover's module:

```js
import { GpuError, openGpu } from "./bridge.js";

const gpu = await openGpu(deviceUrl);          // a GpuError when there is no hardware adapter
const { exports } = await WebAssembly.instantiate(module, { ...imports, dregg_gpu: gpu.imports(() => exports.memory) });
gpu.proving(() => exports.prove(...));
```

`deviceUrl` serves `device.js` bundled with its shaders as text. The page must be cross-origin isolated. After a `GpuError` drop the
module's instance.

## Measure it

With Chrome, the web dependencies, and Playwright where Node finds it (`NODE_PATH`), from this directory:

```sh
./build.sh
node bench.mjs --only=commit --rounds=9
node bench.mjs --only=spend --rounds=11
node bench.mjs --tamper
```

`--trace` prints the prover's phases. December 22, 2026, Chrome 161.0.8212.0 headless on an Apple M2 Max (adapter `apple`, `metal-3`,
not a fallback), median and best in ms. Other work kept the machine's load above 100 on 12 cores, so read the ratios with
care.

| Commitment | CPU, 1 thread | CPU, 4 threads | GPU, 1 thread | GPU, 4 threads |
|---|---|---|---|---|
| 2^14 words | 10.1 (9.8) | 8.9 (8.3) | 3.9 (3.6) | 3.9 (3.5) |
| 2^15 | 21.6 (20.5) | 9.5 (8.7) | 3.9 (3.6) | 5.2 (4.7) |
| 2^16 | 45.8 (44.7) | 20.1 (17.7) | 6.9 (6.3) | 8.3 (8.2) |
| 2^17 | 99.7 (94.4) | 34.4 (29.0) | 12.8 (11.4) | 12.4 (10.7) |
| 2^18 | 113.1 (101.0) | 37.3 (34.7) | 12.8 (11.5) | 13.0 (12.6) |

The parameters choose the rate for each size. The last two rows encode to the same length, 2^20 symbols.

| `Pool5Spend` of a swap intent | Proof | CPU, 1 thread | CPU, 4 threads | GPU, 1 thread | GPU, 4 threads |
|---|---|---|---|---|---|
| Everyday80 | 104,152 B | 600.8 (584.7) | 298.1 (253.4) | 448.2 (441.3) | 254.9 (245.8) |
| Standard128 | 177,640 B | 563.4 (522.9) | 260.8 (235.9) | 357.4 (325.0) | 206.1 (191.9) |

The committed table of a spend is 2^15 words: its code and tree are about 25 of the 600 ms. The check of the coins was 270, and is
where the GPU helps. What is left is mostly the word constraints' inner sum-check (`word inner` in the trace) and the first
stage of the opening (`Gamma`).

The modules are 3,443,655 bytes (1,299,888 gzipped) and, for threads, 3,508,844 (1,306,999). `device.js` with its 21,050 bytes of
WGSL is 28,437 (9,605).

The Solana verifier's proof of the same circuit (`dsig-solana-wire`) is another prover, over the tower basis with Keccak-256, and does
not use this.
