# Bonsai and encrypted verification on one TPU v5e

The [whole-model follow-up](whole-bonsai.md) includes compiler memory estimates for full 27B decode, capture, prefill and replay. Physical timings here cover kernels.

16 December 2026. We ran seven benchmark groups on one Cloud TPU v5e with JAX 0.12.0.1. The [measurement records](tpu-vfhe-v5e.json) contain synchronized timings and correctness results. All groups passed. The inputs on the TPU were deterministic synthetic arrays. The encrypted verification kernels also have separate CPU checks, including a comparison on actual ciphertext digits. No model, prompt, client key or live ciphertext fixture went to the cloud.

Two different problems have different winners here.

The spot VM was deleted and its absence confirmed. Wall time from provisioning request to confirmed deletion was 9.27 minutes. Using the prior campaign's estimated spot rate gives approximately $0.056, not a billing statement. The batch ran by startup metadata with no changes to firewall rules, network, IAM or quota.

## Keeping the ternary model resident

The 27B trunk has 24,326,963,200 projection weights. It takes 22.66 GiB at int8, so keeping all expanded matrices on this chip is infeasible. Repacked two-bit trits with one 7-bit scale in a byte per 128 weights take 5.84 GiB. Retaining 26 base-three bytes per group and the same one-byte scale takes 4.78 GiB. All three estimates omit final column scales, other parameters, model state and work buffers.

The following are median times in milliseconds for one projection, with data already on device. The inputs are signed 10-bit integers, the weight codes are trits times a seven-bit integer group scale, and every reported kernel produces the same integer accumulator. The final token and column float scales, Hadamard transforms, attention, GDN, nonlinearities and vocabulary head are outside the timed region. These results do not measure tokens per second.

| Matrix | Rows | Int8 | XLA two-bit | XLA base-three | Fused two-bit 256 | Fused two-bit 1024 |
|---|---:|---:|---:|---:|---:|---:|
| Gate and up, 5120 × 34816 | 1 | 0.371 | 1.011 | 26.479 | 0.627 | **0.361** |
| Gate and up | 128 | 0.441 | 1.086 | 26.566 | 0.768 | — |
| Gate and up | 256 | 0.677 | 1.344 | 26.819 | 1.046 | — |
| Down, 17408 × 5120 | 1 | 0.174 | 0.404 | 11.344 | 0.383 | **0.264** |
| Down | 128 | 0.285 | 0.518 | 11.339 | 0.458 | — |
| Down | 256 | 0.424 | 0.660 | 11.468 | 0.616 | — |

The first three columns share a [12-repeat harness](../../scripts/epoch27/tpu_ternary.py). The [fused harness](../../scripts/epoch27/tpu_u2.py) times 16 repeats and has its own int8 control. At tile width 1024 it measured 0.392 ms and 0.177 ms for the int8 gate/up and down matrices. The fused pair took 0.625 ms against 0.569 ms for its own int8 pair, about 10% more time for a much smaller representation. At width 256 it took 1.011 ms. Use a wider tile for decode. For prefill, the fastest tested arithmetic was resident int8. Repacking and moving weights would need to be charged in an actual service.

Pallas keeps unpacking in local memory. For one-row gate/up, ordinary XLA reported 267,483,648 temporary bytes in the two-bit arm. The fused 1024 arm reported zero. This memory metric excludes output, arguments and local scratch. Independent host int64 checks cover 32 columns including extremes, then every compressed output is compared to int8. No downloaded model code ran on the VM. [GwenTsang's Bonsai 2 engine](https://github.com/GwenTsang/bonsai-tpu/blob/8345ca30e4d4664c35d2f27805b7932b04dd1cac/research/REPORT.md) inspired the layout comparison. Its checkpoint and activation contract differ. A separate routed decode variant was added after the bundle launched. It matched CPU references and compiled for v5e, with no silicon timing.

## Checking the encrypted operations

[The C127 verifier](vfhe-ffn.md) works with a 30-bit prime chain. The weights on this path are synthetic public int8 matrices. The following tests exercise parts of that path, independently of the ternary tests above.

* [Channel fold](../../scripts/epoch27/tpu_channel_fold.py) handles the verifier's private W_out r projections of centered key-switch digits into Montgomery form for every surviving prime. The same input digit goes to all primes and all seven probes in one signed-byte dot. Incorporating both 2⁶⁴ and 256⁴ into the table permits four cheap divisions by 256. Since q ≡ 1 mod 256, dividing x=256h+l modulo q is h−l·((q−1)/256) modulo q. This avoids int64 instructions on the device. Across 24 source digits the sums of medians were **4.209 ms padded** and **4.294 ms flat**, 16 calls per digit. Both checked 19,611,648 coordinates exactly against a host oracle. Each layout also matched all coordinates of a separate three-block encrypted fixture on CPU. Padding to eight channels on v5e adds a dummy zero, with no additional security. The v6e selection uses the flat layout based on compiler estimates only. Both choices had zero entry copies and zero temporary bytes in their respective compiler reports.
* [Ring projection](../../scripts/epoch27/tpu_ring_check.py) checks a different proposed route into a proof. It computes five 28-bit probes, each as two 14-bit pieces, for both ciphertext components together. It produced all 117,120 checked values across 45 prime groups with a **15.630 ms** sum of synchronized medians. Signed-byte matrix multiplication and carry handling run on the TPU. Host-side [witness checks](../../scripts/epoch27/ring_check.py), transfers, commitments, nonlinear operations, key switching and proving are excluded. A changed output word failed.
* [Encrypted-residue GEMM baseline](../../scripts/epoch27/tpu_matvec.py) uses the earlier zkml-research kernel package. One prime and one component at 18,432 positions took 0.261 ms XLA / 0.272 ms Pallas for the joined 64→256 gate/up, 0.207 / 0.203 ms for 128→64 down and 14.372 / 22.632 ms for 5120→5120. The small gate/up pads K to 128. All outputs agree between backends. The large shape has an independent check on 12 columns and eight sign projections. This baseline starts from packed 7-bit planes.

For a rough comparison, weighting the small XLA times by 2 × (24 gate/up and 21 down) gives 21.22 ms. Adding the 15.63 ms ring projection gives **1.74× for these isolated kernel costs**. This is a calculation from separate timing runs on separately prepared arrays. It is not a measurement of fused execution, the full verifier or any proof. The 4.21 ms channel fold belongs to the private checker and cannot be substituted for the ring projection. A client must keep the private probe table from the untrusted evaluator.

## Reproduce on an allocated TPU

Use Python 3.12 and JAX 0.12.0.1 with libtpu. Place the [prior kernel package](https://github.com/emberian/zkml-research/tree/aa2377b90be8c4b892306e5dde5ff61cc1a87fa6/notes/tpu-perf/tpu_matrix_fhe) on PYTHONPATH via its parent. Current source files and synthetic fixtures suffice. Each script checks its output before reporting success. A command selecting a topology only compiles.

```sh
cd scripts/epoch27
python3 tpu_ternary.py --platform tpu --reps 12
python3 tpu_u2.py --platform tpu --reps 16
python3 tpu_u2.py --platform tpu --reps 16 --bn 1024 --rows 1
python3 tpu_channel_fold.py --platform tpu --reps 16
python3 tpu_channel_fold.py --platform tpu --reps 16 --layout flat
python3 tpu_matvec.py --platform tpu --reps 12
python3 tpu_ring_check.py --platform tpu --reps 16
```

Relevant public work includes [CROSS](https://github.com/EfficientPPML/CROSS) for modular transformations and [Jaxite](https://github.com/google/jaxite) for TPU homomorphic encryption. The kernels here target our specific layout and exact arithmetic.
