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

`validation/results/dark_ram_bench_shared/` (commit `6c6c205`, `bench_dark_ram`, `-C target-cpu=native`, a 32-thread EPYC Milan build box through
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
more) and its rounds grow as `2 (n - 3)` per batch.

Larger sizes (`validation/results/dark_ram_bench_shared_30/`, same box and queue, load 22–25): one custodian's read
pass at `2^30` (16 GiB of shares, peak RSS 16.75 GB) takes 2.61 s with 8 threads, 2.4 ns per record, and 2.0 ns
per record per read at batch 8; its AES floor is 0.57 s and its memory floor 0.23 s. End to end at `2^28`, the 1D
read takes 1.57 s and the tensor read (`2^16 x 2^12`) 0.18 s (0.17 s per read at batch 8), 8.7x faster, for
98–115 KB per custodian per read against 40 B.

The calibrated AES rate is MMO over a 16 MiB buffer, so it includes copy traffic; the measured passes sit above
even that floor, so the conclusion (DPF evaluation, not memory, bounds the scan) does not depend on it. Not yet
measured: quiet-core timings (the timing queue did not start a job during this lane), and three custodians on
three machines over a real link.

Doing the MMO feed-forward in place in `dpf::eval_subtree_into` (commit `d48a934`, no temporary copy or separate
XOR pass per level) showed no consistent change against `97bfe75` in an interleaved before/after run on the same
box (`validation/results/dark_ram_eval_inplace/`, load 22–31): rows moved both ways by up to 27%. The copies are
not what bounds the pass at this noise level; a quiet-core run is needed to rank the remaining costs (AES rounds,
per-node control-bit handling, the dot products).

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

## HSS gate cost

The HGate of Fickes–He–Lin (Algorithm 1) and the HSS it needs are built in `crates/dark-ram/src/hss/`
(two parties, garbler `G` and evaluator `E`, semi-honest): RLWE HSS in the BKS19 style (`bks`), the RLWE aHMAC
(`ahmac`), the wire-mask PRF evaluated inside the HSS (`prf`), the privacy-free and private HGate (`hgate`), and
Paillier HSS (`paillier`, Orlandi–Scholl–Yakoubov 2021). The benchmark is `bench_hss_gate`; every row prints the
exact operation count, the floor those operations cost at the box's measured single-operation times, and the
measured time. Error analyses are in the module docs; the tests check every product against the clear value and,
at a reduced rounding gap, check the observed failure count against `sum_j |noise_j| / Delta` (BKS: 117 observed,
122.1 predicted; aHMAC: 412 observed, 434.0 predicted).

### Parameters and what one gate is

- `p = P61`; HSS `q = p * Q62A` (`log q = 123`); aHMAC `q = p * Q62A * Q62B` (`log q = 185`). Both need
  `N >= 2^13` for 128-bit RLWE (HE-standard table for ternary secrets, which does not cover the circular samples);
  `N = 2^12` appears only as a cache-resident timing point.
- **Privacy-free 2-input gate**: one aHMAC product (2 operand NTTs and 1 inverse in each of 3 limbs: 9 length-`N`
  NTTs per party), then a linear map. No message.
- **Private 2-input gate**: the same, then ExtEval of the PRF-masked table: `5 (k 2^{k-1} + 1) = 25` HSS
  multiplications (8 NTTs each), 209 NTTs per party, and a 1-bit garbler message. Both parties run the same HSS
  program on their own shares, so the garbler pays what the evaluator pays.
- **PRF**: a Goldreich-style local function (`XOR_3 + AND_2`) applied as `(-1)^PRF` in 5 HSS multiplications.
  Public data is two input encodings per key bit (0.5 MB at `N = 2^12`, 1 MB at `2^13`, 2 MB at `2^14`); a
  `2^30`-wire circuit wants a key of `n >= 2^22` bits, i.e. 4 to 8 TB of public data. The per-gate compute does not
  depend on `n`; where that data lives does.
- **Paillier Mult**: `ell + 1 = 4` exponentiations mod `N^2` with an exponent of `(ell - 1) B_sk + |N|` bits
  (5980 at `|N| = 2048`, 9053 at 3072) and 4 DDLogs per party; the key holder can use CRT.
- **Sizes** (packed): a wire tag or key is `N log p` bits (61 KB at `N = 2^13`); an HSS input encoding is 4 ring
  elements mod `q` (492 KB at `2^13`); the aHMAC public data is 3 ring elements (555 KB at `2^13`); a Paillier input
  is `ell + 1` ciphertexts mod `N^2` (2 KB at `|N| = 2048`). Per gate message: 0 bits privacy-free, 1 bit private.

### Measured (CPU, through the dispatcher, `-C target-cpu=native`)

Scalar radix-2 Montgomery NTT from `hfhss-benches`, 61/62-bit limbs; `num-bigint` for Paillier. Per party.
Box A = i9-12900 (Alder Lake, no AVX-512), one timing core, commit `d7b8b44`. box B = EPYC Milan (no AVX-512),
8 timing cores (their SMT siblings were 5–100% busy with other jobs, so the box B rows are noisier), commits `d19d19d` and
`ce4e2a2` (the `2^13` rows).
The floor is the exact count times this box's single-operation times (NTT, pointwise product, PRG word, rounding);
additions, lifts and copies are not in it, which is the measured/floor excess.

| operation | `N` | NTTs | floor (box A) | box A 1 thread | box B 1 thread | box B 8 threads, per item |
|---|---|---|---|---|---|---|
| HSS Mult | `2^12` | 8 | 0.69 ms | 0.64 ms | 1.00 ms | 0.32 ms |
| HSS Mult | `2^13` | 8 | 1.25 ms | 1.39 ms | 2.14 ms | 0.58 ms |
| HSS Mult | `2^14` | 8 | 2.59 ms | 2.93 ms | 4.58 ms | 1.04 ms |
| privacy-free AND2, `E` | `2^12` | 9 | 0.76 ms | 0.79 ms | 1.38 ms | 0.27 ms |
| privacy-free AND2, `E` | `2^13` | 9 | 1.36 ms | 1.71 ms | 2.74 ms | 0.43 ms |
| privacy-free AND2, `E` | `2^14` | 9 | 2.83 ms | 3.36 ms | 6.40 ms | 1.04 ms |
| privacy-free 4-input gate, `E` | `2^14` | 57 | 20.2 ms | 25.3 ms | 35.5 ms | 6.9 ms |
| PRF mask inside HSS (5 Mults) | `2^13` | 40 | 6.26 ms | 7.15 ms | | |
| private AND2, `E` | `2^12` | 209 | 18.1 ms | 17.6 ms | 28.6 ms | 5.5 ms |
| private AND2, `E` | `2^13` | 209 | 32.6 ms | 37.4 ms | 57.5 ms | 9.2 ms |
| private AND2, `E` | `2^14` | 209 | 67.5 ms | 79.0 ms | 118 ms | 21.1 ms |
| Paillier Mult, `E` | `|N|=2048` | 4 modexp | 114 ms | 114 ms | 211 ms | 48.8 ms |
| Paillier Mult, key holder (CRT) | `|N|=2048` | 8 half modexp | 21.7 ms | 21.8 ms | 38.8 ms | 9.7 ms |
| Paillier Mult, `E` | `|N|=3072` | 4 modexp | 393 ms | 393 ms | 713 ms | 171 ms |
| Paillier Mult, key holder (CRT) | `|N|=3072` | 8 half modexp | 68.6 ms | 68.7 ms | 125 ms | 23.4 ms |

Single-operation rates on box A: NTT 57–67 us at `2^12`, 123 us at `2^13`, 257 us at `2^14`; pointwise product
1.6 ns per residue; PRG 1.9 ns per word; rounding 5.6–6.4 ns per coefficient. Modexp mod `N^2`: 27.8 ms (2048,
5980-bit exponent), 97 ms (3072). The gates run at 1.0–1.25x their floor: the cost is the NTTs.

### Accelerators and an IFMA CPU (cost model, not measured)

Formula, per gate per party, throughput over many independent gates:
`t = max( n_NTT (N/2) log2(N) c_bf / R_int32 , n_NTT 2 * 4N / BW , B_pd / BW )`, with the matrix-unit variant
`n_NTT * 2 * 16 N (N_1 + N_2) / R_int8` (four-step NTT, `N_1 N_2 = N`, 31-bit residues split into four 8-bit digits,
16 digit products per product) where it is cheaper. GPUs use 31-bit RNS limbs (HSS 4, aHMAC 6), so the private
AND2 is 418 limb-NTTs and the privacy-free AND2 18; `c_bf = 8` int32 operations per Shoup/Montgomery butterfly.
The middle term is one HBM read and write per limb-NTT (unfused). `B_pd` is the public data streamed per gate:
25 HSS input encodings (13.3 MB at `N = 2^13`) for the private gate. Spec numbers, as in the section above, plus
int32 vector rates: B200 75 Tops/s, 4.5 POPS int8, 8 TB/s; GB300 75 Tops/s, about 0.15 POPS int8 dense (307 TOPS
sparse), 8 TB/s; MI300X 81.7 Tops/s, 2.6 POPS, 5.3 TB/s; MI355X 157 Tops/s, 5.0 POPS, 8 TB/s; TPU v6e 1.8 POPS int8,
1.64 TB/s; TPU v7 4.6 POPS FP8 (exact only on 4-bit digits, so a quarter of that), 7.4 TB/s. The IFMA CPU is
52-bit limbs (HSS 3, aHMAC 4), 6 IFMA per 8-lane butterfly at one 512-bit IFMA per cycle per core, 3 GHz, 128 cores.

| platform | privacy-free AND2, `N = 2^13` | private AND2, `N = 2^13` | private AND2, `N = 2^14` |
|---|---|---|---|
| B200 | 0.15 us (NTT traffic; int32 compute 0.12) | 3.4 us (NTT traffic 3.4, public data 1.7, compute 2.7) | 6.9 us |
| GB300 | 0.15 us | 3.4 us (its int8 route would be 141 us) | 6.9 us |
| MI300X | 0.22 us | 5.2 us | 10.3 us |
| MI355X | 0.15 us | 3.4 us (compute 1.3) | 6.9 us |
| TPU v6e (int8 MXU) | 0.72 us | 16.7 us | 33.4 us |
| TPU v7 (FP8 MXU, 4-bit digits) | 0.79 us | 18.3 us | 48.8 us |
| IFMA CPU, 128 cores | 1.4 us | 36 us | 77 us |

The private-gate rows assume the PRF public data is in HBM. At `n = 2^22` key bits it is TBs, so it streams
from the host: 13.3 MB per gate at about 60 GB/s host-to-device is about 220 us per gate, and batching gates does
not create reuse (each gate touches 25 random encodings of a multi-TB set) until the batch is comparable to the key.
Latency is a separate number: a private gate is a chain of HSS multiplications (5 deep per mask character), and
each step is an NTT plus a rounding, so one gate on the critical path of a RAM step costs several kernel launches.

### Outcome against the 1 us target

- **Privacy-free RLWE HGate**: built; at `N = 2^13` (the smallest secure size) the model puts it at 0.15–0.22 us per
  gate on B200/GB300/MI300X/MI355X (bound by the NTTs' HBM traffic unless the 18 limb-NTTs are fused on chip) and
  0.7–0.8 us on TPU v6e/v7, and about 1.4 us on a 128-core IFMA socket. That
  is a model: no GPU NTT was measured here, and the CPU NTT measured is scalar (1.36 ms per gate floor on one box A
  core at `2^13`).
- **Private RLWE HGate**: built; loses at `N = 2^13` on every platform in the model (3.4 us on B200/GB300/MI355X,
  bandwidth-bound) and by about 200x once the PRF public data has to stream from the host, because each gate needs
  25 HSS multiplications whose input encodings are 512 KB each and drawn from a multi-TB key encoding.
- **Paillier**: built; loses by about 5 orders on one core with `num-bigint` (114 ms per Mult at 2048 bits; a tuned
  RNS/Montgomery library is one to two orders faster by published single-multiplication rates, which leaves
  milliseconds), and the private gate is 25 such multiplications.
- **CPU as measured**: loses at every size; the measured gate is within 1.25x of its NTT floor, so the gap is the
  scalar NTT (about 8–10x slower than published IFMA NTTs) times the operation count.

What would change these, from the study-design review: interval (SIMD) packing of `sqrt(N)` gate slots per ring
element (Kim–Li–Lin–Liu, ePrint 2026/485, about 10x on their garbling gate, with a new noise proof for the packed
keys) is the only lever that shrinks both the private gate's compute and its public data; a cheaper PRF predicate
saves at most 5/3 on the HSS part; a measured GPU NTT (the Vulkan NTT kernel in `dark-pouw`'s `c127_gpu`, on the
Radeon of a build box) and an IFMA NTT on an AVX-512 box would replace the two modelled columns with
measurements. None of the three is run here.
