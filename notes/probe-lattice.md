# Probe: lattice-native shortcuts for the compression floor and ML-DSA-65

Three ideas from an outside model's proposal ("Automorphism Gram-Folding + INT8-GEMM Ajtai:
Breaking the 232 KiB Lattice Floor (<55 KiB)"), each with a falsifier written down before it
ran. The proposal claimed: the LaBRADOR opening to about 54 KiB, one ML-DSA-65 proof from 3.7 MB
to about 42 KiB, and Ajtai commitments in under 6 ms on a consumer GPU.

| idea | verdict | one line |
|---|---|---|
| (b) exact `sigma_{-1}` / l2 folding without gadget decomposition | **kill** the <60 KiB claim; **needs** an extraction bound for a 15% variant | best variant 166.8 -> 141.6 KiB at root-Hermite 1.0039; 54 KiB is below the fixed per-round cost |
| (a) ML-DSA-65 as a native Module-SIS relation | **kill** the lattice route; **promote** its residue inside the PIOP, which **needs** challenge-derived columns in the IR | the NTT row machine is 67.5% of the committed cells; removing it saves about 10% of proof bytes and 2.6x prover cells |
| (c) CRT-24 int8-GEMM Ajtai commitments on the RX 6750 XT | **kill** | about 5x more GPU instruction slots than the NTT kernel we already have, and at most 21% of the prove |

## (b) Exact l2 folding in the last LaBRADOR rounds

**What is actually in the crate.** `labrador.rs` is not LaBRADOR in the [BS23] sense: it has no
Gram ("garbage") terms and no JL projection. Every round folds `a = 4` blocks with a challenge
`x` of sixteen `+-1` coefficients, bounds the result in worst-case l_inf
(`(1 + 16 + 16^2 + 16^3) * 2^12 = 2^24.1`), and re-decomposes into two base-`2^13` digits so the
next round starts at `2^12` again. So the idea, applied here, is: in the last `R` folds skip the
decomposition (the witness then shrinks by 4 instead of 2), and bound the norm in l2, exactly,
instead of in worst-case l_inf.

**Falsifier set beforehand.** Under `params.rs`'s own criterion
(`delta_0 = 2^((log2 beta_2)^2 / (4 kappa n log2 q)) <= 1.0045`), find the best proof size over
`R` and the round count. Kill if nothing reaches 60 KiB. Promote if some variant beats the
shipped 166.8 KiB model by more than 10% with `delta_0 < 1.0043`.

**Growth, measured** (`probe-lattice/fold_growth.py`, 400 folds of uniform digits): honest l2
growth per fold is `2^7.15`, not the `2^6` that `E||x^k||^2 = 16^k` would give (`x^2` and `x^3`
have `E||x^k||^2` of 489 and 21,484, not 256 and 4,096). Honest max-abs growth averaged `2^7.6`
(worst sample `2^8.7`) against the `2^12.1` the verifier must allow today.

**Size, modelled** (`probe-lattice/gram_model.py`; its shipped row reproduces the 166.8 KiB of
`compress/size_model.py`). Every commitment folded into the final check `A z = T_z` is priced at
the rank that binds the final norm. Decomposed rounds stay at rank 12, and a 256-coordinate JL
projection (1.5 KiB) is charged per intermediate tail round. "Slack" multiplies the norm SIS must
bind, standing in for the knowledge extractor's loss, which nobody has computed for this fold:

| LaBRADOR witness | variant | slack | rounds | rank | final witness | KiB |
|---|---|---|---|---|---|---|
| 6444 rings (2^20-bit opening) | shipped | | 4 | 12 | 202 x 26 bits | 166.8 |
| | R = 2, l_inf | 1 | 4 | 18 | 101 x 38 | 178.7 |
| | R = 2, l2 | 1 | 3 | 12 | 202 x 29 | **141.6** |
| | R = 2, l2 | 2^8 | 3 | 17 | 202 x 29 | 160.7 |
| | R = 3, l2 | 1 | 3 | 16 | 101 x 36 | 148.6 |
| | R = 4, l2 | 1 | 4 | 21 | 26 x 43 | 207.7 |
| 2425 rings (`Phi_71` design size) | shipped | | 2 | 12 | 304 x 26 | 124.7 |
| | R = 2, l2 | 1 | 2 | 12 | 152 x 29 | **98.8** |
| | R = 2, l2 | 2^8 | 2 | 16 | 152 x 29 | 114.1 |

The best variant is `R = 2` with an exact l2 bound: `log2 beta_2 = 32.3`, rank 12,
`delta_0 = 2^(32.3^2 / (4 * 12 * 64 * 61)) = 1.0039`. It saves 25 KiB (15%) at 6444 rings and
26 KiB (21%) at 2425. Skipping more decompositions loses: each skipped round adds about 7 bits to
every final coefficient and pushes the rank of every commitment in the tail upward. Skipping in
l_inf, which is all the crate's verifier can check today, never pays.

**Why 54 KiB cannot happen in this shape.** A round sends `4 * 12` commitment rings and
`3 * 6` cross terms, 66 rings of 488 bytes: 31.4 KiB a round, before any final witness. The
note's "~18 KiB of Gram matrices and JL guards" is also off: a JL projection is 256 integers,
1.5 KiB. And the constant-term identity cannot certify the final norm here anyway:
`||z||_2^2 = 2^64.6 > p61`, so `ct(z sigma_{-1}(z))` wraps mod `q`. The final `z` is sent in the
clear, though, so the verifier computes its l2 norm over the integers and needs no identity. The
penultimate `z` (`||z||_2^2 ~ 2^50`) does fit under `q / 2`.

**What would change the verdict.** An extraction bound for the l2 tail. Over `X^64 + 1`
mod p61 challenge differences are not invertible (the ring splits fully), so extracting the
penultimate blocks from the final `z` loses a factor nobody has computed. At slack `2^8` the
saving drops to 4 to 8%. Over `Phi_71`, a field, differences are invertible and the bound should
be clean. That makes this a candidate for the `Phi_71` LaBRADOR (`lab.rs`, owned by the
dsig-compress lane) rather than the shipped ring. **Build plan if promoted:** in `lab.rs`, let
the last two folds keep `z` undecomposed; the verifier checks `||z_final||_2 <= beta` over the
integers, plus a JL projection of the penultimate `z` batched into the linear lanes; prove the
extraction loss in Lean next to `Phi71Field.lean`'s fold-error statements; then rerun
`bench_lab_rings`.

## (a) ML-DSA-65 verified as a Module-SIS relation

**What the circuit is.** `mldsa65_circuit.rs` proves knowledge of a *private* signature
`(c_tilde, z, h)`. HVZK is the point, and the lattice opening in this repo is binding, not
hiding (`notes/compress.md`, "What is not done"), so a native lattice proof of `A z - c t1 2^d`
would first need a hiding LaBRADOR, which is not built.

**Falsifier set beforehand.** Kill the proposal's figure if the part a lattice relation can
absorb is not most of the proof *bytes*, as opposed to most of the cells.

**Where the cells are** (`cargo run -p dsig-realcrypto --example mldsa65_cells`, pinned
descriptor; a committed column is `4 rows` cells in the batch, a bus term `5 * 4 rows` in `psi`):

| table | what | committed cells | batch cells | psi cells |
|---|---|---|---|---|
| `m` | 18 NTTs mod `q` and the pointwise products of `A z - c t1 2^d` | 3,670,016 (67.5%) | 14,680,064 | 11,796,480 |
| `kf`, `kin`, `kout`, `kpin`, `kpout` | eight Keccak-f[1600] (`mu || w1Encode(w1)` and `H(c_tilde)`) | 1,310,720 | | |
| `h` | Decompose, UseHint, hint weight | 253,952 | | |
| `st`, `sp`, `sb` | SampleInBall | 200,896 | | |
| total | | 5,435,584 | 21,742,336 (2^25) | 20,851,200 (2^25) |
| without `m` | | 1,765,568 | 7,062,272 (2^23) | 9,054,720 (2^24) |

The relation that is not linear stays whatever happens to `m`: `c_tilde = H(mu || w1Encode(w1))`
with `w1 = UseHint(h, w')` (seven absorbing permutations), `c = SampleInBall(c_tilde)`, the
canonical decomposition of `w'` (its range must be exact, or `w1` is not unique and the hash input
is the prover's choice), and `||z||_inf < gamma1 - beta`, an l_inf bound that a LaBRADOR-style l2
bound does not imply. A lattice-native route would also need a commit-and-prove link carrying
`c` and `w'` between the lattice witness and the PIOP. The proposal also has the quotient wrong:
over the integers `|A z| <= 5 * 256 * q * gamma1 = 2^52.3`, so `||k||_inf` is about `2^29.3`,
not 256.

**What that does to bytes.** One WHIR opening (calculator, `dsig-whir` `size_breakdown`, zero
knowledge, shipped `cheapest_proven`): 765.0 KiB at 2^23, 1653.0 KiB at 2^24, 1807.2 KiB at
2^25. The jump between 2^23 and 2^24 is the fold-4 schedule falling back to unique decoding, not a
property of the size: `notes/explore-pcs.md` prices a Johnson-linear plan at 2^25 at 849.0 KiB.
Compared under the same regime, taking `m` out moves each opening from about 849 to about 765 KiB,
roughly 10% of the proof. The 42 KiB figure would need the hashes, decomposition and sampling
proved in about 40 KiB, which no opening in this repository is near.

**The residue worth building, inside the PIOP.** The 18 NTTs exist only because the IR cannot
multiply polynomials any other way. Every term of `A z - c t1 2^d - w'` is below `2^52.3` in
absolute value, so the identity

    A z - c t1 2^d - w' = q k + (X^256 + 1) h      over Z[X]

holds over the integers iff it holds over Fp61. Checked at a random point `rho` of Ext5 by
Schwartz-Zippel (degree 510, error `2^-296`), it replaces the `m` table's NTT rows with
coefficient columns `z` (1280), `w'` (1536), `k` (1536, 30-bit range checks), `h` (1530, no range
check needed). That is about 2.6x fewer committed cells for the prover (batch plus psi 42.6M ->
16.1M, an upper bound on the residue since the new columns add a few thousand) and a ~10% smaller
proof. The ML-DSA prover's 10 GB peak heap (`notes/prover-memory.md`) is the bigger prize than
the bytes. **Needs:** the IR has no columns derived from a verifier challenge (the "deferred"
public columns of `PiopSoundSat` are read from the commitment, not from Fiat-Shamir), so
evaluating committed coefficients at `rho` needs an IR extension: a challenge-derived
preprocessed column (`rho^j`) and a row-sum constraint, with its soundness term in `piop_sound`.
The Lean side replaces `SoundNtt` with the bounded-integer lifting lemma above. Making `psi`
reach 2^23 as well (9.05M, 0.66M over) would need `kin` / `kout` / `sb` to carry fewer bus terms.

## (c) CRT-24 int8-GEMM Ajtai commitments on the GPU

**Falsifier set beforehand.** Kill if Ajtai commitment is a small share of prove time
(Amdahl), or if the int8 GEMM cannot beat the NTT kernel `dsig-vulkan` already has.

**Share of prove time** (persvati, `bench_akita`, release, `target-cpu=native`, one thread, load
average about 10 on 24 cores during the run, so these are upper bounds): at 2^20, commit 19 /
51 / 77 ms (one-hot / bit / Fp61 columns) against prove 528 / 491 / 489 ms, and the whole
LaBRADOR part (`bench_lab_rings`, every commitment and fold) is 43 ms. Ajtai products are
therefore at most `(77 + 43) / 566 = 21%` of commit plus prove; the rest is the opening sumcheck
and the tier folds over Ext5. A perf profile was refused by the box (`perf_event_paranoid`), so
the split inside `prove_open` is bounded, not measured.

**Against the kernel we have.** `crates/dsig-vulkan/results/rdna2_dsig_bench.json` (RX 6750
XT): `akita_tier1_commit_fp` at 2^20 is 1.81 ms of kernel and 6.29 ms end to end, against
24.6 ms on 22 CPU threads. Most of what remains is transfer. The RX 6750 XT is RDNA2: it has
`v_dot4_i32_i8` (four int8 MACs per lane per clock), but WMMA is RDNA3. Per witness coefficient,
the schoolbook form needs `12 * 64` MACs against eight byte planes of the 61-bit matrix and two of
the 11-bit digit, 12,288 int8 MACs or about 3,072 dot4 slots. The NTT form needs about 3
butterflies plus 12 pointwise products, roughly 15 mulmods of 61 bits at about 42 full-rate slots
each (`v_mul_lo/hi_u32` are quarter rate), about 630 slots. The GEMM loses by about 5x before
memory traffic. CRT-24 does not rescue it: three 24-bit primes need three byte planes of `A` per
prime, `768 * 3 * 2 * 3 = 13,824` MACs, the same order. CRT-24 *as the modulus* would also change
the ring away from p61, which the bridge to Fp61 (`dsig-compress::bridge`) depends on.

**What would change the verdict.** A GPU with an int8 matrix unit (RDNA3 WMMA, tensor cores) at
16x or more of its int32 rate, and a prover in which commitment, not the Ext5 sumcheck, is the
critical path. Neither holds for the box we have.
