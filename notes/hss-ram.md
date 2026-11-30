# Three-custodian oblivious RAM: `crates/dark-ram`

Oblivious read/write access by three custodians to large secret-shared state (`2^20` to `2^30` records) for agent
workloads: pointer chasing, key-value lookups and inserts, expert fetch. Three access backends sit behind one
interface (`dark_ram::RamBackend`): (a) a DPF scan with DPF write-back, (b) a tree ORAM driven by DPF/DCF gates,
(c) a garbled RAM from homomorphic secret sharing. This note gives each backend's protocol, security model and
costs; measured numbers are in the sections that cite their result files.

## State and sharing

Memory is `2^n` records of `W` words over `Z_{2^64}`, replicated-shared: `D = X_0 + X_1 + X_2`, component `X_k`
held by the two custodians other than `P_k`. Every custodian stores `2 W 8 2^n` bytes. Indices and values move
between accesses as replicated shares and are never opened. `Z_{2^64}` rather than `Fp61` because the scan rotates
DPF outputs by an opened shift `i - r mod 2^n`, which needs a ring that `2^n` divides.

## Backend (a): DPF scan with DPF write-back

`dark_ram::scan`, `dark_ram::dkg`, harness `dark_ram::cluster::Cluster`.

### Protocol

Roles rotate per access (`A, B, H`). Two DPF pairs `alpha, beta` at independent uniform points `r_alpha, r_beta`:
`A` holds `a^alpha, a^beta`, `B` holds `b^alpha, b^beta`, `H` holds a copy of `a^alpha` and of `b^beta`. The
shifts `s_k = i - r_k mod 2^n` are opened to everyone; every DPF vector is used rotated by its shift.

| step | `A` | `B` | `H` |
|---|---|---|---|
| read share | `<X_h, a^alpha> + <X_b, a^beta>` | `<X_h + X_a, b^alpha>` | `<X_a, a^alpha> + <X_b, b^beta>` |
| add `Delta` (`v = u + c t`, `c = Delta - beta` opened) | `X_b += a^alpha_v`, `X_h += a^beta_v - a^alpha_v` | `X_a += b^beta_v`, `X_h += b^alpha_v - b^beta_v` | `X_b += a^alpha_v`, `X_a += b^beta_v` |

Each component is dotted with both keys of one pair, so the read shares sum to `D[i]`; the two `X_h` increments
are equal because `a^k_v + b^k_v = Delta e_i` for both pairs, so replicas stay equal, and the three increments sum
to `Delta e_i`. This is Duoram (Vadapalli, Henry, Goldberg, USENIX Security 2023) with its blinded copies
recognised as replicated shares and two DPF pairs per access instead of three. A write is a read and an add with
`c = M - old - beta` opened from the unreshared read shares.

### Security model

Semi-honest, one corrupt custodian. No custodian can deal the preprocessing: every DPF pair is evaluated by all
three, so the dealer would learn the index from the opened shift. `dkg::access_preps` generates the pairs among
the custodians (Doerner–shelat level by level, the access's `H` supplying commodity OTs and Beaver triples and
receiving nothing during generation); `scan::TrustedDealer` is an ideal functionality kept for tests and
benchmarks. Against a malicious custodian only the stored state is checked: the replica check (commit-then-reveal
coin, then a 2x32-bit `Fp61` sketch per shared component) catches a custodian whose copy diverged, for example by a
wrong write increment. Not covered: a malicious custodian changing its own read share, opened contributions or DKG
messages (the read output is not authenticated, a malicious `H` can make DKG keys wrong).

### Costs per access (exact, from the code)

| | online bytes sent per custodian | rounds | preprocessing per custodian |
|---|---|---|---|
| read | `32 + 8 W` | 2 | 2 keys of `28 + 16 (n - 3) + 64` bytes (dealer) |
| add | `32 + 32 W` | 1 | 2 keys with `L = 1 + W`, `2 W` words of `beta` shares |
| write | `32 + 32 W` | 2 | as add |

Local work per read: `A` and `H` evaluate two keys, `B` one; each custodian reads its two components once per
pass, whatever the batch size. A full evaluation of a key with payload `L` costs `2^n / 4` AES blocks for the tree
and `2^n L / 2` for the leaves (8 slots per leaf, 2 words per block): `0.75 * 2^n` blocks for a read key. At
`n = 28`, `W = 1` a read moves 4 GiB per custodian per pass and evaluates `0.75 * 2^28` blocks per key. Dealer-free
preprocessing adds one tree expansion per key at `A` and `B` and `1 + 2 (n - 3) + 5` rounds per batch of pairs.

## Backend (a) on accelerators (cost model; CPU rows measured below)

Per read, per custodian, `N = 2^n` records of `W` words. Both read paths move the same memory, `2 W 8 N` bytes
(the custodian's two components, once per pass whatever the batch); they differ in the PRG work and in what the
bulk arithmetic is.

| path | PRG blocks per key | bulk arithmetic | online bytes per custodian |
|---|---|---|---|
| 1D scan | `0.75 N` (A and H evaluate two keys, B one) | `2 N W` 64-bit multiply-adds against DPF outputs | `32 + 8 W` |
| tensor (`R x C = N`) | `0.75 (R + C)` | `2 N W` multiply-adds as `u^T X`, a matrix-vector product (a matrix product for a batch) | about `5 * 8 C (W + 1)` / 3 on average |

Public specs used (HBM bandwidth, capacity, dense int8/FP8 matrix rate): NVIDIA B200 8 TB/s, 180 GB, 4.5 POPS;
GB300 8 TB/s, 288 GB; AMD MI300X 5.3 TB/s, 192 GB, 2.6 POPS; MI355X 8 TB/s, 288 GB; Google TPU v6e 1.64 TB/s,
32 GB, 1.8 POPS; TPU v7 7.4 TB/s, 192 GB, 4.6 POPS (FP8). GPU AES without AES instructions: 0.88 Tbit/s table-based
(Tezcan, ePrint 2021/646) and about 1.5 Tbit/s bitsliced (TPDS 2019) on 2019–2021 GPUs, i.e. about `1e10` blocks/s;
this model allows `5e10` blocks/s for a current GPU.

At `N = 2^30`, `W = 1` (16 GiB of shares per custodian):

- **Memory floor**, both paths: 2.1 ms on B200, GB300, MI355X; 2.3 ms on TPU v7; 3.2 ms on MI300X; 10.5 ms on
  TPU v6e (the shares fill half its HBM).
- **1D scan PRG term**: `2 * 0.75 * 2^30 = 1.6e9` blocks, about 32 ms at `5e10` blocks/s, 15x the memory floor.
  On GPUs and TPUs the 1D scan is bound by the PRG, not by HBM, and batching does not help (each read brings its
  own keys).
- **Tensor PRG term** at `R = 2^20, C = 2^10`: `1.6e6` blocks, about 0.03 ms. The `2^31` multiply-adds over
  `Z_{2^64}` as eight int8 limbs need 36 limb products each, `7.7e10` int8 multiply-adds: 0.03 ms at 4.5 POPS. The
  read is at the memory floor; a batch of `B` reads turns the product into a GEMM whose matrix term grows with `B`
  while the memory term does not, so on B200 the two meet near `B = 64`. Communication is about 80 KB per read at
  `C = 2^10`, 6.5 us on a 100 Gb/s link.
- **Writes** exist only on the 1D path (a rank-one increment cannot be split between replicas), so a write on an
  accelerator stays PRG-bound: about 32 ms at `2^30` on the assumed GPU AES rate, plus twice the memory traffic.

What would change this: an AES rate an order of magnitude above `5e10` blocks/s (dedicated units), or a
GPU-friendly PRG for the GGM tree. The DPF's security argument holds for any PRG, so swapping the PRG is a
construction change with its own tests, not a measurement change.

## Backend (a) measured on CPU

`validation/results/dark_ram_bench_shared/` (commit `6c6c205`, `bench_dark_ram`, `-C target-cpu=native`, bb2 through
the dispatcher's shared queue: load 11 to 29 on 32 threads, 8 threads used; the timing queue had not started a job
for hours). Calibrated in the same run: one thread's read bandwidth 33 GB/s, eight threads 51–100 GB/s; the GGM's
MMO path costs 3.1–4.8 ns per AES block on one thread (`X86AesNi`).

One custodian's read pass (`role 0`, batches start at access 0 so the role mix is A, H, B), `W = 1`:

| `n` | batch | threads | s per pass | ns per record per read | memory floor s | AES floor s |
|---|---|---|---|---|---|---|
| 20 | 1 | 8 | 0.0064 | 6.1 | 0.0002 | 0.0009 |
| 24 | 1 | 8 | 0.044 | 2.6 | 0.0030 | 0.015 |
| 24 | 8 | 8 | 0.280 | 2.1 | 0.0030 | 0.105 |
| 28 | 1 | 1 | 3.33 | 12.4 | 0.129 | 1.92 |
| 28 | 1 | 8 | 0.615 | 2.3 | 0.047 | 0.240 |
| 28 | 8 | 8 | 2.84 | 1.3 | 0.047 | 1.68 |
| 28 | 32 | 8 | 15.2 | 1.8 | 0.047 | 6.48 |

The pass is bound by DPF evaluation, not memory: the AES floor exceeds the memory floor 15x to 140x and the
measured time is 1.6x to 2.9x the AES floor. The AES floor itself is the MMO wrapper's rate (3.1 ns/block against
well under 1 ns for pipelined AES-NI on this core), so the next speedup is in `Aes128::mmo_blocks` and the
per-level copies of `AesGgm::expand`, not in the scan. The add pass (`X += u + c t`, reading and writing both
components) costs 1.5x to 2.5x the read pass at the same size.

Three custodians end to end (`Cluster`, three threads each with `th` workers on one box, so the parties compete for
cores), per read:

| `n` | path | batch | ms per read | online bytes per custodian | rounds | dealer bytes per custodian |
|---|---|---|---|---|---|---|
| 20 | 1D | 8 | 5.4 | 40 | 2 | 744 |
| 20 | tensor `2^10 x 2^10` | 8 | 0.76 | 27,392 | 3 | 848 |
| 24 | 1D | 1 | 98.6 | 40 | 2 | 872 |
| 24 | 1D | 8 | 71.9 | 40 | 2 | 872 |
| 24 | tensor `2^14 x 2^10` | 1 | 11.2 | 27,392 | 3 | 976 |
| 24 | 1D, dealer-free | 1 | 488 | 3,096–4,104 (preprocessing included) | 27 | 0 |

Measured bytes match the exact counts (`32 + 8 W` per read, `32 + 32 W` per add, `3 x 27,392 = 5 * 8 * 2^10 * 2` plus
the shifts for the tensor path). On CPU the tensor path is 6x to 12x faster per read at `2^20` and `2^24` for 685x
the bytes and one more round; writes have only the 1D path (an add at `2^24`, batch 8: 145 ms per add). Dealer-free
preprocessing costs 2.3x to 5x a dealer-preprocessed read at these sizes (A and B each expand the whole tree once
more) and its rounds grow as `2 (n - 3)` per batch. Not yet measured: `2^30` (16 GiB per custodian; separate job),
quiet-core timings, and the cluster on three machines over a real link.

## Backend (c): garbled RAM from HSS in the three-custodian setting

The construction is Fickes, He, Lin, ePrint 2026/1998 (no implementation in the paper). Its setting is a garbler
that garbles a public RAM program, its input and its memory, and one evaluator that runs it.

### Who plays the garbler

The garbler knows everything it garbles (memory, inputs, the program's masks), so no custodian may be the
garbler. The design here distributes the garbler's state and keeps one custodian as evaluator per program run:

- **Secrets.** The HSS/aHMAC secret `s`, the PRF key `sk` for wire masks and the garbler's MAC keys
  `<s * x>_G = k_x` are additively shared: `s = s_0 + s_1 + s_2` (a distributed RLWE key generation, each custodian
  publishing `a s_j + e_j`), `sk = (sk_0, sk_1, sk_2)` with masks `r = PRF_{sk_0}(id) xor PRF_{sk_1}(id) xor
  PRF_{sk_2}(id)` and keys `k_x = sum_j PRF'_{sk_j}(id)`. Masks and keys are then local to compute.
- **Public data.** `pd` encrypts `sk` under `s`: each custodian encrypts its own `sk_j` bits under the joint
  public key (RLWE encryption is linear in the key share), so `pd` needs no interaction beyond key generation.
  `F_hgate(sk)` evaluates three PRFs and XORs them, three times the PRF cost of one garbler.
- **Per-gate garbler messages.** `HGate.Garble` ends in the garbler's HSS evaluation, which rounds: with the
  garbler's share split three ways, four parties' shares meet in one rounding, and local rounding then fails with
  constant probability (`notes/high-speed-hss-ahmac-and-hybrid-fhe.md`, Irwin–Hall: 1/3 for four parties). The
  custodians therefore combine their garbler shares by an MPC modulus conversion (carry-extracted rounding, as
  `dkop27_round_to_p61` does) before the evaluator rounds, per output coefficient of every gate.
- **Evaluator.** One custodian `E` (rotating per run) evaluates. Its view is the evaluator's view of the GRAM
  (masked wire values, the ORAM-compiled access pattern) plus its own share of the garbler state; the other two
  shares stay uniform to it.

Security model: semi-honest, one corrupt custodian, under the paper's circular-power RLWE (or DDH/Paillier)
assumptions. Two colluding custodians reconstruct the garbler and learn everything, as for every backend here.

### What this costs against backend (a)

The paper's communication is `O(T (W + lambda) log N) + W^2 poly(lambda)` bits and its computation
`O(T W^2 log N poly(lambda))` for both parties; `lambda` is a ring element for RLWE ("ten or even hundreds of KBs")
and a few thousand bits for DDH/Paillier. The distributed garbler adds the conversion rounds per gate output.
Backend (a) sends `32 + 8 W` bytes per custodian per read and does `O(2^n)` local work. Backend (c)'s garbled
program embeds a tree ORAM, so its evaluator does `O(log N)` gates per access and needs no interaction once the
program is garbled; the interaction moves into garbling (one conversion per gate output among the custodians).
Whether that pays depends on the per-gate cost measured in the HSS gate section.
