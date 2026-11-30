# Three-Process Custody, Zero-Cleartext-`u` Validation and Scaling Sweeps (`validation/`)

This note is the home of the three-OS-process `validation/` cluster: what it enforces, what it measured, and
what has to land before any of its figures can be quoted as `[Measured]`. The in-process kernel and step
benches are Bench 3 in [`benchmarks-and-rtl-synthesis.md`](./benchmarks-and-rtl-synthesis.md) §3; the gate
status and build-provenance checks are G5 in [`gate-closure-audit.md`](./gate-closure-audit.md). The TM-HSS
and epoch design these runs instantiate is in
[`crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md).

## Target

Every row below that the README or another note quotes is re-run by

    HFHSS_CASES=headline HFHSS_BOX=<box> python3 validation/measure.py

and archived as `validation/results/validation_headline_<box>.json` (the full sweep goes to
`validation/results/scaling_<box>.json`). Neither file is in `validation/results/` yet, so **every figure in
this note is *reported***: a run whose output was not archived, on an `Intel Core i9-12900` (`x86_64` AVX2,
`rustc 1.99`). `measure.py` refuses a capture when the two binaries disagree on their build, when the
compiled-in target features differ from the host's, or when other load contests the cgroup (G5 lists every
check). Once the file lands, each table here cites it and the tag becomes `[Measured]`; the next comparison
is that archive against these reported rows and against later runs of our own, nothing else.

The headline case set (`headline_cases()` in `validation/measure.py`) is: `matrix` `tm`/`m1` at `d = 128`,
`H in {1, 16}`; `epoch` `full`/`adjoint` at `T in {64, 256}`; `network` at 16 cores, zero RTT, `B in {1, 32}`;
and the four `gdn` rows of §2. The `validate` invariants of §1 are pass/fail and come from
`run_scaling_suite validate` (`validation/src/bin/run_scaling_suite/cluster.rs`, `validate()`); archiving its
transcript beside the headline file closes the §1 table too.

An earlier single-server prototype (`dark_gdn_continual`, threshold BFV with per-step state proofs) took
`66,504.11 ms/step` on an Apple M2 Max. That run is ours but is not in this repository and was never re-run,
so it is *reported* and on another machine; this note quotes no ratio against it.

## 1. Security and custody architecture (`validation/src/custody.rs`, `validation/src/isolation.rs`, `cluster.rs`)

Three separate `custodian_worker` OS processes communicate only over framed `UnixStream` sockets, each confined to its own private `0700` directory via **Linux Landlock ABI 3** (`PR_SET_NO_NEW_PRIVS` + directory-scoped `LANDLOCK_ACCESS_FS_*`, verified by asserting `PermissionDenied` on parent-directory enumeration) and authenticated via kernel **`SO_PEERCRED`** PID/UID/GID checks:

1. **Odd-Conductor Subring `C_{127}^{(7)}` (`deg_W = 18`, `n_Y = max(d, 256)`, `N_sec >= 4,608`, `gcd(2 n_Y, 127) = 1`)**: Eliminates power-of-two subring splitting (`Falsifier T3`) across all dimensions $d \in [16, 512]$ over `q = 2^{27} * p_{61}`.
2. **Zero Cleartext `u` or `v` Exposure to Any Worker**: At each step, the client/dealer sends encrypted RLWE connector ciphertexts `ct_k`, `ct_q` and **per-worker additive secret shares `v_sh[c]`** (plus either public `k_t` in `pubk` mode or **per-worker secret shares `k_sh[c]`** in `shk` mode). Each worker `c` locally contracts `ct_k` to obtain `[p_t]_{p61, c}`, computes its own private residual share **`u_sh[c] = v_sh[c] - p_sh[c] (mod p61)`**, lifts `[u_t]_{p61} -> [u_t]_q` via the 2-round zero-oracle Riesel-61 7-bit top-slice protocol (`STEP_L1 -> STEP_L2 -> STEP_UPD`), updates its dual shares via rank-1 Beaver triples (`STEP_Y`), and proves the reverse-time adjoint sumcheck (`ADJOINT`) using zero-sum polynomial masks without ever revealing `u_sh[c]`.
3. **Crash/Replay WAL Latch, Malicious Range Rejection, `Falsifier P1` Tamper Check & Cryptographic Erasure (`run_scaling_suite validate`)**:

| Live Multi-Process Invariant (`validate`, *reported*) | Result |
| :--- | :--- |
| Committed epochs (`mode = 0` `pubk`, `mode = 1` `shk` w/ mid-commit `SIGKILL` recovery, post-recovery `mode = 0`) | **`5`** (`[5, 5]` across all 3 workers) |
| Crash-boundary anti-rollback & changed-input replay (`burned_attempts`) | **`[2, 3]` rejected (`STALE`)** after `SIGKILL` (`signal = 9`) |
| Malicious `DELTA` opening injection (`range-fault` on worker 1, Epoch 3) | **Rejected** (`"range sumcheck rejected"`, state uncorrupted) |
| Adaptive mid-epoch `p_t` lie with re-propagated `u_t, y_t, S_end` (`Falsifier P1`) | **Rejected** (`lie_claim != lie_sum`) |
| Distributed 3-party zero-sum-masked `ADJOINT` sumcheck + range proofs | **`14,400 B`** prover messages, **`119,056,664 B`** total control socket bytes |
| Replicated 3-party ring biometric adaptation (`9` sessions) + 2-of-3 secure erasure | **`9/9` exact**, survivor $\chi^2_{30} = \mathbf{27.44434}$ (`< 100`), $I = \mathbf{9.57 \times 10^{-5}\text{ bits}}$ (`< 0.002`), peak cluster RSS **`105,444 KiB`** |

---

## 2. Three-process 3-custodian `Dark-GDN` continual step (`d = 128, H = 16, T = 64`, *reported*)

Run end to end across **3 isolated `custodian_worker` OS processes** over `UnixStream` sockets (`N_sec = 4,608` `C_{127}^{(7)}`, `q = 2^{27} * p_{61}`), executing **all 6 online socket rounds per step** (`ct_k -> p_t -> u_sh -> 2-round Riesel lift -> Beaver dual-share update -> ct_q -> y_t`, verified bit-exact against clear recurrence on every step) plus amortized `T = 64` Reverse-Time Adjoint + Sumcheck proving and verification:

| Mode (`16` Heads $\times 128 \times 128$, *reported*) | Worker Threads | `p50` (`ms/step`) | `p95` (`ms/step`) | Throughput (`steps/s`) | Online Socket Traffic / Step | Amortized Proof / Step | Cluster Peak RSS |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`pubk` (public/committed `k_t`, secret-shared `v_t, u_t`)** | `3` | `245.615 ms` | `417.369 ms` | `3.82` | `15.14 MB` | `180 B` | `3.03 GiB` |
| **`pubk` (public/committed `k_t`, secret-shared `v_t, u_t`)** | **`16`** | **`95.084 ms`** | **`100.873 ms`** | **`10.47`** | `15.14 MB` | `180 B` | `3.03 GiB` |
| **`shk` (dual-shared `(k_sh, u_sh)`, zero cleartext `k_t` or `u_t`)** | `3` | `279.899 ms` | `405.614 ms` | `3.44` | `22.46 MB` | `180 B` | `3.10 GiB` |
| **`shk` (dual-shared `(k_sh, u_sh)`, zero cleartext `k_t` or `u_t`)** | **`22`** | **`119.080 ms`** | **`137.915 ms`** | **`8.24`** | `22.46 MB` | `180 B` | `3.10 GiB` |

---

## 3. Epoch verification scaling (`Full Witness` vs `Rank-1 Reverse-Time Adjoint`, `16 x 128 x 128`, *reported*)

Reported on the `i9-12900` (`1` thread, `21` samples per horizon $T \in \{1, 4, 16, 64, 256, 1024\}$; `measure.py` now takes `101` samples). The `adjoint` proof is the custodians' reverse-time adjoint sumcheck (`validation/src/epoch.rs`, `adjoint_sumcheck`); the public Symphony/WHIR epoch proof is not built, so these sizes are the sumcheck transcript, not a succinct public proof:

| Horizon $T$ | `Full` Witness `p50` | `Adjoint` `p50` | Wall-Clock Speedup | `Full` Witness Size | `Adjoint` Sumcheck Proof | **Proof Compression** | `Full` Peak RSS | `Adjoint` Peak RSS |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `3.387 ms` | `7.415 ms` | `0.46x` | `2,097,152 B` (`2.0 MiB`) | `0 B` *(terminal)* | $\infty$ | `9.2 MiB` | `6.8 MiB` |
| `4` | `13.087 ms` | `20.287 ms` | `0.65x` | `8,388,608 B` (`8.0 MiB`) | `3,840 B` (`3.75 KiB`) | **`2,185x`** | `15.7 MiB` | `7.2 MiB` |
| `16` | `79.621 ms` | **`17.577 ms`** | **`4.53x`** | `33,554,432 B` (`32 MiB`) | `7,680 B` (`7.50 KiB`) | **`4,369x`** | `41.4 MiB` | `8.5 MiB` |
| **`64`** | `212.977 ms` | **`25.922 ms`** | **`8.22x`** | `134,217,728 B` (`128 MiB`) | **`11,520 B` (`11.25 KiB`)** | **`11,651x`** | `144.1 MiB` | **`12.8 MiB`** |
| **`256`** | `1,186.870 ms` | **`82.755 ms`** | **`14.34x`** | `536,870,912 B` (`512 MiB`) | **`15,360 B` (`15.00 KiB`)** | **`34,953x`** | `555.8 MiB` | **`32.1 MiB`** |
| **`1024`** | `4,543.123 ms` | **`423.724 ms`** | **`10.72x`** | `2,147,483,648 B` (`2.0 GiB`) | **`19,200 B` (`18.75 KiB`)** | **`111,848x`** | `2.15 GiB` | **`105.4 MiB`** |

---

## 4. Matrix crossing and three-process network scaling (`d = 32..512`, `RTT = 0..30 ms`, *reported*)

The `TM-HSS` vs `M1` / `BSGS` columns compare our own kernels on the same run; they are not external baselines.

### 4.1 Matrix-Vector / GEMM Crossing Scaling (`16` Heads, `16` Threads, *reported*)

| Dimension $d$ | `TM-HSS` (`C_{127}^{(7)}`, `p50`) | `M1` (`2d^2` NTT, `p50`) | `RLWE BSGS` (`p50`) | `Ozaki-8` MatVec (`p50`) | `Ozaki-8` $d \times d$ GEMM (`p50`) | `TM-HSS` vs `M1` / `BSGS` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `32` | `1.738 ms` | `1.557 ms` | `41.504 ms` | `0.179 ms` | `0.357 ms` (`0.70 Gbps`) | `0.90x` / **`23.9x`** |
| `64` | `3.302 ms` | `3.706 ms` | `61.389 ms` | `0.194 ms` | `0.778 ms` (`1.28 Gbps`) | `1.12x` / **`18.6x`** |
| **`128`** | **`18.232 ms`** *(1-head: `1.794 ms`)* | `29.148 ms` *(1-head: `8.428 ms`)* | `102.472 ms` | **`0.437 ms`** | **`3.533 ms` (`1.18 Gbps`)** | **`1.60x` (`4.70x` 1H) / `5.62x`** |
| **`256`** | **`36.136 ms`** | `86.001 ms` | `122.089 ms` | **`0.247 ms`** | `25.884 ms` (`0.63 Gbps`) | **`2.38x` / `3.38x`** |
| **`512`** | **`58.366 ms`** | `391.329 ms` | `261.128 ms` | **`0.661 ms`** | `236.897 ms` (`0.28 Gbps`) | **`6.70x` / `4.47x`** |

### 4.2 3-Process `TM-HSS` Readout Crossing under Injected WAN RTT (`d = 128, H = 16`, `16T`, *reported*)

| Injected 1-Round RTT | Batch `B = 1` `p50` (`steps/s`) | Batch `B = 32` `p50` (`steps/s`) | Sustained Socket Bandwidth (`B = 32`) |
| :---: | :---: | :---: | :---: |
| `0 µs` (Unix socket, `22T`) | **`27.155 ms`** (`36.83 steps/s`) | **`331.720 ms`** (**`66.18 steps/s`**) | `1.46 Gbps` |
| `0 µs` (Unix socket, `16T`) | `29.883 ms` (`33.50 steps/s`) | `302.948 ms` (`66.03 steps/s`) | `1.46 Gbps` |
| `250 µs` (co-located LAN) | `27.950 ms` (`35.87 steps/s`) | `334.895 ms` (`61.87 steps/s`) | `1.37 Gbps` |
| `5,000 µs` (`5 ms` metro WAN) | `33.717 ms` (`29.33 steps/s`) | `372.954 ms` (`59.78 steps/s`) | `1.32 Gbps` |
| `30,000 µs` (`30 ms` cross-region WAN) | `58.739 ms` (`17.13 steps/s`) | `388.053 ms` (**`59.53 steps/s`**) | `1.32 Gbps` |

## What would move these rows

- **Archive** (above): the headline file and the `validate` transcript, then retag each table `[Measured]`.
- **Public epoch proof.** The `180 B/step` amortized proof in §2 is the custodians' adjoint sumcheck. The
  target is the Symphony/WHIR epoch proof over the same trace, from Lean-authored constraints, measured in this
  cluster as one more `gdn` column (prover ms per epoch, proof bytes, verifier ms); the design is in
  [`crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md) §3.
- **Real-model trace.** These runs drive synthetic bounded-integer `16 x 128 x 128` traces checked by
  `readout_budget_ok`. Driving the cluster from a real `Qwen3.5-0.8B` layer's `(k_t, v_t, q_t)` stream is the
  next row.
