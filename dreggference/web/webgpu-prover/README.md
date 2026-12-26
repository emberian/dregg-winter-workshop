# BinPcs proofs on the browser's cores and GPU

A prover of the page runs on the threads that the browser has, and its parallel stages on WebGPU, all on the user's device. The proof is
the same bytes with any of them, and the verifier is not changed.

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

## What the threads do

`threads.ts` is the host of a module that is built for `wasm32-wasip1-threads`: it starts the workers, answers `wasi.thread-spawn`, and gives Rust's
standard library a clock, randomness and two variables. The engine's own pool (`dsig_field::par`) does the rest. Shared memory needs a page that is
cross-origin isolated, as `solana-squared front` serves it. In any other a page fetches the module for one thread, which the extension has as well.

`run.ts` keeps a pool of initialized prover instances and threads. The wallet starts a session when idle and can reuse it for later proofs. If a device fails during a proof, the worker reports the error and discards the session. When automatic device selection cannot open an adapter, it reports the startup error and uses the CPU. A thread that stops says so on a channel, since whoever waits for it can say nothing, and
the page then ends all of them.

## What the GPU sees

A GPU's driver sees what it is given. The coefficients of a committed table hold the witness. So a wallet's proofs give the GPU only jobs on numbers that
the proof's verifier has as well (`device::WebGpu::PUBLIC`): the product and the rank of the check of an opening's coins, whose matrices are functions of the
transcript's challenges (`UniformPlan::general_position` reads nothing of the table), and the grinding, whose state is the transcript's. That is most of
what the GPU saves on a proof of this size. Public mints can use `WebGpu::ALL`. Private mints and trait proofs use `WebGpu::PUBLIC`.

## What is checked

* A wrong code or tree makes a proof its verifier refuses, where the queries open it. Elsewhere it is not in the proof.
* No verifier would see a wrong product or rank, so the prover checks both against a vector before it uses them. The rank is
  certified from below by the factors. One reported too low makes the prover try again.
* A device that is lost, runs out of memory or does not answer throws a `GpuError`. Nothing is computed again on the CPU.

These catch faults. The shared buffer, and the
GPU's buffers that held the table, are zeroed after each job, and dropped when one fails. Copies a browser or a driver makes on
the way are out of reach. The worker has no network code.

## Use it

```ts
import { compiled, run } from "./run";

const module = await compiled({ one: urlOfOneThread, threads: urlOfThreads });   // one of them is fetched
const proof = await run(module, channelName, (exports, { gpu, threads }) => { … });
```

In Rust, `dsig_binfield::pcs::with_code_device` runs a prover with a `BinCodeDevice`; `wasm/src/device.rs` is the one for WebGPU. The host says that
there is a GPU by calling `ssq_gpu`. `wallet-ext/module.sh` builds a prover's module both ways.

## Measure it

With Chrome, the web dependencies, and Playwright where Node finds it (`NODE_PATH`), from this directory:

```sh
./build.sh
node bench.mjs --only=spend --rounds=7          # the prover alone, warm; --trace prints its phases
node bench.mjs --only=commit --rounds=9
node bench.mjs --tamper
node ../scripts/provers-check.mjs --rounds=5    # the page's workers, with all modules in ../src/wasm
```

The custody fixtures include the flow encryption check and the receiver's verification of each completed proof. Generate the signed jobs with the prover crate's `prover` and `trade` tests, setting `SSQ_WASM_BENCH_DIR` to the fixture directory. To time the final showing after the holder has signed, use the same fixtures for CPU and GPU.

```sh
node custody-bench.mjs ../src/wasm/prover.wasm --threads=../src/wasm/prover.threads.wasm --gpu=cpu "$FIXTURES"/{flow,sdjwt,mdl,pq}.job
node ../scripts/art-gpu-policy.mjs
```

On December 25, 2026, Chrome on an M2 Max returned these warm medians in milliseconds over three measured runs at the Everyday80 tier. The GPU column forces WebGPU using `--gpu=required`. Both runs used eight threads and returned identical proof bytes per fixture. The credential times exclude authenticator and network latency.

| Completed and verified proof | CPU | CPU with Metal |
|---|---:|---:|
| Flow spend | 175 | 166 |
| Zero-scope SD-JWT | 1,474 | 1,445 |
| Zero-scope mDL | 910 | 877 |
| Scoped ML-DSA-65 | 1,538 | 1,462 |

In a separate built-page run, the median of five approvals took 178 ms for the proof and 213 ms from approval through the test node's answer. In both art modules, Chromium verified the private and public mint. The GPU received zero witness-table uploads for the private mint and two for the public mint.

December 24, 2026, Chrome 162 headless on an Apple M2 Max (12 cores, adapter `apple`, `metal-3`), the machine otherwise at a load of 4 to 20.

What a visitor waits for once the module is there: a new worker, an instance of its own, the circuit read, the proof, and the check that the prover makes of it.
Median of five, ms. The bytes are the same in each row, and the page's own thread is held for 6 to 14 ms at most.

| Proof | 1 thread | 8 threads | 8 threads and GPU |
|---|---|---|---|
| A spend of a private note, 80 bits | 681 | 238 | 242 |
| The same, 128 bits | 592 | 205 | 211 |
| A spend for the program on Solana, 80 bits | 795 | 242 | 250 |
| The same, 128 bits | 1,203 | 326 | 351 |
| A picture of the studio, by program: agate | 2,099 | 879 | 891 |
| bloom | 2,083 | 731 | 725 |
| weave | 1,640 | 685 | 700 |

The prover alone, warm:

| `Pool5Spend` of a swap intent | Proof | CPU, 1 thread | CPU, 4 threads | GPU, 1 thread | GPU, 4 threads | GPU, 8 threads |
|---|---|---|---|---|---|---|
| Everyday80 | 104,312 B | 549 | 199 | 389 | 171 | 151 |
| Standard128 | 177,272 B | 477 | 179 | 297 | 148 | 142 |

So the threads give most of it, and the GPU helps most where there are few of them: with eight fast cores what it saves is what it takes to open the device.

Commitments, December 22, on the same machine at a load above 100, median and best in ms: read the ratios with care.

| Commitment | CPU, 1 thread | CPU, 4 threads | GPU, 1 thread | GPU, 4 threads |
|---|---|---|---|---|
| 2^14 words | 10.1 (9.8) | 8.9 (8.3) | 3.9 (3.6) | 3.9 (3.5) |
| 2^15 | 21.6 (20.5) | 9.5 (8.7) | 3.9 (3.6) | 5.2 (4.7) |
| 2^16 | 45.8 (44.7) | 20.1 (17.7) | 6.9 (6.3) | 8.3 (8.2) |
| 2^17 | 99.7 (94.4) | 34.4 (29.0) | 12.8 (11.4) | 12.4 (10.7) |
| 2^18 | 113.1 (101.0) | 37.3 (34.7) | 12.8 (11.5) | 13.0 (12.6) |

The parameters choose the rate for each size. The last two rows encode to the same length, 2^20 symbols.

The committed table of a spend is 2^15 words: its code and tree are about 20 of the 550 ms on one thread. The check of the coins is 245, and is
where the GPU helps. What is left is mostly the word constraints' inner sum-check (`word inner` in the trace).

The Solana verifier's proof of the same circuit (`dsig-solana-wire`) is another prover, over the tower basis with Keccak-256. It has the
threads and makes no job for the GPU.
