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
