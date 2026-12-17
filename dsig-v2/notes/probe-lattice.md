# Probe: lattice-native shortcuts for the compression floor and ML-DSA-65

Three ideas from an outside model's proposal ("Automorphism Gram-Folding + INT8-GEMM Ajtai:
Breaking the 232 KiB Lattice Floor (<55 KiB)"), each with a falsifier written down before it
ran. The proposal claimed: the LaBRADOR opening to about 54 KiB, one ML-DSA-65 proof from 3.7 MB
to about 42 KiB, and Ajtai commitments in under 6 ms on a consumer GPU.

| idea | verdict | one line |
|---|---|---|
| (b) exact `sigma_{-1}` / l2 folding without gadget decomposition | **kill** the <60 KiB claim; **needs** an extraction bound for a 12 to 23% variant | X^64+1: 160.5 -> 141.6 KiB at root-Hermite 1.0039; `Phi_71`: 132.7 -> 113.3 KiB at 1.0041; 54 KiB is below the fixed per-round cost |
| (a) ML-DSA-65 as a native Module-SIS relation | **kill** the lattice route; **promote** its residue inside the PIOP, which **needs** challenge-derived columns in the IR | the NTT row machine is 67.5% of the committed cells; removing it takes the batch 2^25 -> 2^23 and `psi` 2^25 -> 2^24 (bytes below) and cuts prover cells 2.6x |
| (c) CRT-24 int8-GEMM Ajtai commitments on the RX 6750 XT | **kill** | about 5x more GPU instruction slots than the NTT kernel we already have, and at most 21% of the prove |

## (b) Exact l2 folding in the last LaBRADOR rounds

**What is actually in the crate.** `labrador.rs` is not LaBRADOR in the [BS23] sense: it has no
Gram ("garbage") terms and no JL projection. Every round folds `a = 4` blocks with a challenge
`x` of sixteen `+-1` coefficients, bounds the result in worst-case l_inf
(`(1 + 16 + 16^2 + 16^3) * 2^12 = 2^24.1`), and re-decomposes into two base-`2^13` digits so the
next round starts at `2^12` again. `lab.rs` does the same over `Phi_71` with arity 3, weight-34
challenges and base-`2^15` digits (`(1 + 136 + 136^2) * 2^14 = 2^28.2`). So the idea, applied
here, is: in the last `R` folds skip the decomposition (the witness then shrinks by `a` instead of
`a / 2`), and bound the norm in l2, exactly, instead of in worst-case l_inf.

**Falsifier set beforehand.** Under `params.rs`'s own criterion
(`delta_0 = 2^((log2 beta_2)^2 / (4 kappa n log2 q)) <= 1.0045`), find the best proof size over
`R` and the round count. Kill if nothing reaches 60 KiB. Promote if some variant beats the
shipped protocol by more than 10% with `delta_0 < 1.0043`.

**Growth, measured** (`probe-lattice/fold_growth.py`, 400 folds of uniform digits per ring):

| ring | `E ||x^k||^2`, k = 0.. | honest l2 growth | honest max-abs growth (mean / worst sample) | worst case the verifier allows |
|---|---|---|---|---|
| `X^64 + 1` | 1, 16, 489, 21,484 | `2^7.15` | `2^7.58` / `2^8.70` | `2^12.09` |
| `Phi_71` | 1, 85, 29,474 | `2^7.34` | `2^7.75` / `2^8.88` | `2^14.19` |

(`x^2` and `x^3` over `X^64 + 1` are not `16^k`: their coefficients are correlated.)

**Size, modelled** (`probe-lattice/gram_model.py`). Its widest-width rows reproduce
`compress/size_model.py` (166.8 and 145.0 KiB, the latter printed there as 144.9). The baseline
below is the shipped protocol with the final `z` packed at its actual width, which is what
`labrador.rs` sends (`final_width`); for `X^64 + 1` the model gives 160.5 KiB, exactly what
`bench_lab_rings` measures. Run at the round counts the code uses, the model gives every
measured `bench_lab_rings` row to within 1 KiB (`X^64 + 1`: 160.5 and 115.2; `Phi_71`: 147.1
against 146.2 measured, and 192.9). The commitments sent for a round's input blocks are priced at the
rank that binds that round's fold output (at least 12). A 256-coordinate JL projection (1.5 KiB)
is charged per intermediate tail round. "Slack" multiplies the norm Module-SIS must bind in the
tail, standing in for the knowledge extractor's loss there, which nobody has computed:

| ring, LaBRADOR witness | variant | slack | rounds | ranks | final witness | `delta_0` | KiB |
|---|---|---|---|---|---|---|---|
| `X^64 + 1`, 6444 rings | shipped (baseline) | | 4 | 12 | 202 x 22 bits | 1.0024 | 160.5 |
| | R = 2, l_inf | 1 | 4 | 12, 12, 12, 18 | 101 x 38 | 1.0045 | 167.2 |
| | R = 2, l2 | 1 | 3 | 12 | 202 x 29 | 1.0039 | **141.6** |
| | R = 2, l2 | 2^4 | 3 | 12, 12, 14 | 202 x 29 | 1.0033 | 145.4 |
| | R = 2, l2 | 2^8 | 3 | 12, 12, 17 | 202 x 29 | 1.0028 | 151.2 |
| | R = 3, l2 | 1 | 3 | 12, 12, 16 | 101 x 36 | 1.0042 | 133.4 |
| | R = 3, l2 | 2^8 | 3 | 12, 17, 22 | 101 x 36 | 1.0031 | 154.4 |
| `Phi_71`, 2425 rings | shipped (baseline) | | 4 | 12 | 240 x 24 bits | 1.0026 | 132.7 |
| | R = 2, l2 | 1 | 3 | 12 | 180 x 32 | 1.0041 | **113.3** |
| | R = 2, l2 | 2^8 | 3 | 12, 12, 17 | 180 x 32 | 1.0029 | 121.1 |
| | R = 3, l2 | 1 | 3 | 12, 12, 16 | 90 x 39 | 1.0044 | 101.8 |
| | R = 3, l2 | 2^8 | 3 | 13, 17, 23 | 90 x 39 | 1.0030 | 122.2 |

**A cheaper finding on the way: `lab.rs` stops too late.** Its `STOP_WIDTH = 128` takes 2425
rings through six rounds (block widths 809, 540, 360, 240, 160, 107): 146.2 KiB measured. A
recursing `Phi_71` round costs 40 rings (21.4 KB) and removes a third of the final witness, about
`70 * bw` bytes at 24 bits a coefficient, so it pays only while `bw > 305`. Stopping at 240 (four
rounds) gives 132.7 KiB in the model, 13.5 KiB less with no protocol change: `STOP_WIDTH` about
300, as `labrador.rs`'s own `LAB_STOP_WIDTH = 309` comment already works out for `X^64 + 1`. The
`Phi_71` baseline in the table is that four-round optimum, not the six rounds the code runs.

Against the baseline, `R = 2` with an exact l2 bound saves 18.9 KiB (11.8%) over `X^64 + 1` and
19.4 KiB (14.6%) over `Phi_71`, both under `delta_0 < 1.0043`. `R = 3` saves more (17%, 23%) but
only at `delta_0` 1.0042 to 1.0044, at or past the bar. With slack `2^8` the savings fall to 6 to
9%. Skipping in l_inf, which is all the crates' verifiers check today, never pays: each skipped
round adds the worst-case 12 to 14 bits to every final coefficient. The promote criterion is met
only at slack 1, so the verdict waits on the slack.

**Why 54 KiB cannot happen in this shape.** A recursing round sends `a * kappa` commitment rings
and `lanes * (2a - 2)` cross terms: 66 rings of 488 bytes (31.4 KiB) over `X^64 + 1`, 40 rings of
534 bytes (20.9 KiB) over `Phi_71`, before any final witness, and a 2^20-bit opening needs three
or four of them to bring the witness down to a few hundred rings. The proposal's "~18 KiB of Gram
matrices and JL guards" is also off: a JL projection is 256 integers, 1.5 KiB. And the
constant-term identity cannot certify the final norm here anyway: at `R = 2`,
`||z||_2^2 = 2^64.8 > p61`, so `ct(z sigma_{-1}(z))` wraps mod `q`. The final `z` is sent in the
clear, though, so the verifier computes its l2 norm over the integers and needs no identity. The
penultimate `z` (`||z||_2^2 ~ 2^50`) does fit under `q / 2`.

**What would change the verdict.** An extraction bound for the l2 tail, in either ring. Over
`X^64 + 1` mod p61 challenge differences need not be invertible (the ring splits fully). Over
`Phi_71` they are, which makes the extracted witness unique, but `(x - x')^{-1}` is not short:
the opening extracted from two transcripts is still relaxed by `x - x'`, and the norm SIS must
bind grows by however much that relaxation costs over the tail's folds. That number is the
"slack" column, and it decides between promote (slack up to about `2^4`) and kill (`2^8` or more).
**Build plan if promoted:** in `lab.rs` (owned by the dsig-compress lane), let the last two folds
keep `z` undecomposed; the verifier checks `||z_final||_2 <= beta` over the integers, plus a JL
projection of the penultimate `z` batched into the linear lane; prove the extraction loss in Lean
next to `Phi71Field.lean`'s fold-error statements; rerun `bench_lab_rings`.

## (a) ML-DSA-65 verified as a Module-SIS relation

**What the circuit is.** `mldsa65_circuit.rs` proves knowledge of a *private* signature
`(c_tilde, z, h)`. HVZK is the point, and the lattice opening in this repo is binding, not
hiding (`notes/compress.md`, "What is not done"), so a native lattice proof of `A z - c t1 2^d`
would first need a hiding LaBRADOR, which is not built.

**Falsifier set beforehand.** Kill the proposal's figure if the part a lattice relation can
absorb is not most of the proof *bytes*, as opposed to most of the cells.

**Where the cells are** (`cargo run -p dsig-realcrypto --example mldsa65_cells`, pinned
descriptor; a committed column is `4 rows` cells in the batch, a bus term `5 * 4 rows` in `psi`;
the batch also carries one Libra mask block, which is small and does not change its power of two):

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

**What that does to bytes.** Without `m` the batch commitment shrinks to 2^23 and `psi` to
2^24, so both openings shrink. Per opening, zero knowledge, 128 QROM bits, from the WHIR
calculator (`dsig-whir` example `size_breakdown 23 24 25`, KiB):

| schedule | 2^23 | 2^24 | 2^25 | two openings today (2 x 2^25) | without `m` (2^23 + 2^24) | saved |
|---|---|---|---|---|---|---|
| shipped (`cheapest_proven`, fold 4) | 765.0 | 1653.0 | 1807.2 | 3614 | 2418 | 33% |
| unique decoding, best plan at the shipped domain | 1336.2 | 1477.1 | 1631.5 | 3263 | 2813 | 14% |
| Johnson-linear, best plan at the shipped domain | 716.8 | 777.8 | 849.0 | 1698 | 1495 | 12% |
| Johnson-linear, optimized (rate 1/4) | 444.7 | 521.5 | 634.1 | 1268 | 967 | 24% |

The shipped row's 33% mostly reflects the fold-4 schedule falling back to unique decoding at
2^24 and above (765 KiB at 2^23 against 1653 at 2^24). Under any one regime the saving is 12 to
24%. Changing the schedule alone (shipped to Johnson-linear at the same domain, no circuit change)
saves more, 3614 -> 1698 KiB; the two compose (967 KiB of openings with both). Add about 99 KiB of
sumchecks and evaluations to every column. The proposal's 42 KiB would need the hashes,
decomposition and sampling proved in about 40 KiB, which no opening in this repository comes near.

**The residue worth building, inside the PIOP.** The 18 NTTs exist only because the IR cannot
multiply polynomials any other way. Every term of `A z - c t1 2^d - w'` is below `2^52.3` in
absolute value, so the identity

    A z - c t1 2^d - w' = q k + (X^256 + 1) h      over Z[X]

holds over the integers iff it holds over Fp61. Checked at a random point `rho` of Ext5 by
Schwartz-Zippel (degree 510, error `2^-296`), it replaces the `m` table's NTT rows with
coefficient columns `z` (1280), `w'` (1536), `k` (1536, 30-bit range checks), `h` (1530, no range
check needed). That is up to 2.6x fewer committed cells for the prover: batch plus psi go from 42.6M to
16.1M plus the new columns, which add about 0.2M batch cells (`k`'s 30-bit range check as bit
columns is the largest part). The ML-DSA prover's peak heap, about 10 GB (`notes/prover-memory.md`), is held by the
committed tables' WHIR states and shrinks with them. **Needs:** the IR has no columns derived from a verifier challenge (the "deferred"
public columns of `PiopSoundSat` are read from the commitment, not from Fiat-Shamir), so
evaluating committed coefficients at `rho` needs an IR extension: a challenge-derived
preprocessed column (`rho^j`) and a row-sum constraint, with its soundness term in `piop_sound`.
The Lean side replaces `SoundNtt` with the bounded-integer lifting lemma above. Making `psi`
reach 2^23 as well (9.05M, 0.66M over) would need `kin` / `kout` / `sb` to carry fewer bus terms.

## (c) CRT-24 int8-GEMM Ajtai commitments on the GPU

**Falsifier set beforehand.** Kill if Ajtai commitment is a small share of prove time
(Amdahl), or if the int8 GEMM cannot beat the NTT kernel `dsig-vulkan` already has.

**Share of prove time** (a 24-core x86 build box, `bench_outerlab`, release, `target-cpu=native`, one thread, load
average about 10 on its 24 cores during the run, so these are upper bounds): at 2^20, commit 19 /
51 / 77 ms (one-hot / bit / Fp61 columns) against prove 528 / 491 / 489 ms, and the whole
LaBRADOR part (`bench_lab_rings`, every commitment and fold) is 43 ms. Ajtai products are
therefore at most `(77 + 43) / 566 = 21%` of commit plus prove; the rest is the opening sumcheck
and the tier folds over Ext5. A perf profile was refused by the box (`perf_event_paranoid`), so
the split inside `prove_open` is bounded, not measured.

**Against the kernel we have.** `crates/dsig-vulkan/results/rdna2_dsig_bench.json` (RX 6750
XT): `outerlab_tier1_commit_fp` at 2^20 is 1.81 ms of kernel and 6.29 ms end to end, against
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
