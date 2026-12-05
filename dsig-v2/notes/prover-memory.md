# Prover memory and proof size of the HVZK PIOP (`dsig_piop::prove_zk`)

What the zero-knowledge prover holds, phase by phase, for the four `dsig-realcrypto` provers,
and what each change did to it. Every number is measured against our own previous commit.

## How the numbers are taken

- `cargo test --release -p dsig-realcrypto --features dsig-field/memstat --test <circuit> <honest test>`,
  built with `-C target-cpu=native`, one test thread, on the build box (32-core EPYC, 123 GiB).
  The `memstat` feature installs a counting global allocator; `prove_zk` closes a phase at each
  marker and prints, per phase, the **peak live heap during the phase** and the **live heap at its
  end** (bytes requested from the allocator), then the proof's byte length and Keccak-256.
- Peak RSS is `/usr/bin/time -v` over the whole test (witness, prove, verify).
- The proof digest is the byte-identity check: under a seeded rng the proof bytes are a
  function of the witness, so an equal digest means the change altered nothing the proof
  carries. `crates/dsig-piop/tests/zk_piop.rs::seeded_proof_bytes_are_pinned` pins two small
  fixtures the same way.
- Measurement scripts: clone at the commit, build, run the four honest tests
  (`sha256_circuit honest_abc_block_proves_fips_digest`,
  `aes128_gcm_circuit honest_kat_file_vector_verifies`,
  `p256_ecdsa_circuit ecdsa_honest_rfc6979_proves`,
  `mldsa65_circuit honest_kat_passes_verify_zk`).

Circuit sizes (committed columns `C_hat` are `4 rows` cells, the three extra copies are
blinding):

| circuit | committed tables (log rows, committed columns) | committed cells (raw) |
|---|---|---|
| SHA-256 compress | round (7, 310) | 39,680 |
| AES-128-GCM, KAT vector 3 (m = 7) | gh (10, 419), aes (4, 1091), sbox (8, 36) | 455,728 |
| P-256 ECDSA | ec (9, 3652), fin (1, 3592), key (1, 2718) | 1,882,444 |
| ML-DSA-65 verify | m (16, 56), h (11, 124), sb (14, 12), kout (14, 11), kin (14, 7), st (7, 31), and one more | 4,419,776 |

## Baseline: `bef58d1` (instrumented, before any change)

Peak / end-of-phase live heap in MiB.

| phase | SHA-256 | AES-128-GCM | P-256 ECDSA | ML-DSA-65 |
|---|---|---|---|---|
| before prove (witness) | 1.8 / 0.8 | 9.7 / 6.6 | 38.8 / 38.8 | 93.9 / 93.4 |
| blind columns | 2.1 / 2.1 | 20.8 / 20.8 | 97.3 / 97.3 | 264.5 / 264.5 |
| commit tables | 19.8 / 16.3 | 174.5 / 146.0 | 659.5 / 551.4 | 1,388.6 / 1,359.3 |
| commit Libra | 17.2 / 17.0 | 147.7 / 147.4 | 553.1 / 552.8 | 1,363.1 / 1,362.4 |
| commit psi | 21.1 / 20.5 | 303.6 / 275.1 | 562.7 / 560.9 | **11,019.5 / 9,195.5** |
| zerochecks | 30.8 / 20.7 | 347.2 / 276.4 | 891.9 / 569.0 | 9,810.5 / 9,195.8 |
| inverse checks | 29.9 / 21.0 | 348.5 / 277.9 | 582.5 / 569.8 | 9,690.8 / 9,196.5 |
| channel check | 21.7 / 21.3 | 305.6 / 279.6 | 571.3 / 570.4 | 10,251.5 / 9,197.0 |
| WHIR openings | 50.2 / 5.1 | 626.0 / 43.1 | 1,381.9 / 104.4 | **21,151.1** / 943.6 |
| **peak RSS (MiB)** | 90 | 1,091 | 2,060 | 21,351 |
| **proof bytes** | 1,695,582 | 4,199,074 | 3,966,104 | 9,180,058 |
| proof keccak256 | `9349d65c…` | `88de6fe6…` | `e6c0e998…` | `45abb195…` |

Reading: for ML-DSA-65 the `psi` commitment is 8 GiB of the 9 GiB live heap. Every bus term's
five limb columns were padded to `4 * 2^n_max` cells (`n_max = 16`, the `m` table) and stacked,
so the terms of the 2^7..2^14-row tables paid for the 2^16-row one, and the limb columns, their
stacked copy and the WHIR state were held at once. The WHIR openings then run all commitments in
parallel, so their peaks add.

## Change by change

Largest phase peak of the prove (MiB), peak RSS of the whole test (MiB), proof bytes. A digest
`=` means the proof bytes equal the previous row's. Prove times on the shared queue are noisy
(the box carried other jobs) and are only quoted where a change was about time.

| commit | change | SHA-256 peak / RSS | AES peak / RSS | P-256 peak / RSS | ML-DSA peak / RSS | proof bytes SHA / AES / P-256 / ML-DSA | digests |
|---|---|---|---|---|---|---|---|
| `bef58d1` | baseline | 50 / 90 | 626 / 1,091 | 1,382 / 2,060 | 21,151 / 21,351 | 1,695,582 / 4,199,074 / 3,966,104 / 9,180,058 | |
| `d7c0569` | blind and extend only committed columns | 50 / 102 | 624 / 1,073 | 1,381 / 2,070 | 21,115 / 21,449 | same | = |
| `8dcc78c` | each WHIR stack built in place, no `stack_columns` copy | 51 / 99 | 628 / 1,006 | 1,388 / 2,071 | 21,136 / 21,354 | same | = |
| `031b993` | masked sumcheck's first round reads base-field columns in place | 51 / 94 | 625 / 1,045 | 1,388 / 2,127 | 21,136 / 22,324 | same | = |
| `795eb7b` | bus terms stay at their own table's size (lifted layout) | 51 / 97 | 632 / 1,046 | 1,388 / 2,128 | 21,136 / 21,120 | same | = |
| `a580862` | WHIR residue over the nonzero monomials only | 48 / 71 | 564 / 734 | 1,388 / 1,623 | 21,136 / 21,652 | same | = |
| `45aa382` | later rounds drop their bit-reversed codeword | 44 / 68 | 555 / 732 | 1,313 / 1,551 | 19,936 / 20,376 | same | = |
| `198f61a` | one batched commitment and opening, one block per table | 79 / 104 | 634 / 872 | 2,459 / 2,507 | 19,772 / 19,701 | 1,477,496 / 2,829,712 / 2,820,986 / 4,023,322 | new |
| `3574322` | `psi` limb columns packed at their own sizes | 79 / 104 | 620 / 828 | 2,458 / 2,519 | 9,747 / 10,104 | 1,477,496 / 2,572,032 / 2,632,976 / 3,652,186 | new |
| `31d5eb5` | one batch block per committed column | 41 / 62 | 320 / 480 | 1,263 / 1,355 | 9,747 / 10,015 | 1,403,066 / 2,368,566 / 2,521,496 / 3,656,296 | new |
| `e428b72` | codewords permuted into fiber order in place | 37 / 56 | 279 / 437 | 1,098 / 1,208 | 8,418 / 9,139 | same | = |
| `7c8eef1` | committed coefficients freed after the first fold | 33 / 53 | 247 / 417 | 970 / 1,143 | 7,394 / 8,551 | same | = |
| `422c7f2` | sumchecks read `psi` from its committed limb columns | 33 / 53 | 245 / 416 | 969 / 1,142 | 7,249 / 8,474 | same | = |
| `661b844` | later WHIR rounds keep coefficients, codewords streamed by block | 27 / 38 | 206 / 297 | 739 / 759 | 4,498 / 5,464 | same | = |
| `448a342` | streamed blocks computed in waves when small and many | 27 / 40 | 206 / 297 | 739 / 752 | 4,498 / 5,467 | same | = |
| `e6c0094` | shipped plan table (Johnson-linear where cheaper, same initial domain) and the ML-DSA-65 batch/psi pair opening; measured A/B against `2b157c1` on an x86_64 Linux workstation, see notes/explore-pcs.md section 7 | | RSS 39 -> 41 | RSS 242 -> 225 | RSS 670 -> 624 | RSS 4,890 -> 5,712 (peak phase 5,055, `zk/whir-open`) | 1,403,066 -> 701,565 / 2,368,566 -> 1,278,607 / 2,521,496 -> 1,413,917 / 4,167,880 -> 2,055,324 | new |

Per-phase effects that the largest-peak column hides (MiB):

- `031b993`: P-256 zerocheck phase peak 898 to 748 over the same 575 live; ML-DSA 9,796 to 9,499.
- `795eb7b`: ML-DSA channel-check phase peak 10,750 to 9,364.
- `a580862`: peak RSS falls (P-256 2,128 to 1,623, AES 1,046 to 734) while the largest phase
  peak of the heap does not move (it is set by a later phase). The change removed a dense
  monomial table per claim and worker; why the resident set fell by more than the heap peak
  (allocator retention of those buffers is the likely reason) was not measured. Prove times fell
  with it (P-256 16.9 s to 12.8 s, AES 11.7 s to 7.3 s, ML-DSA 48.7 s to 41.9 s).
- `198f61a`: one block per table doubled P-256's committed table. Its stacks are 8,454,144 cells
  (each table rounds its column count up to a power of two) and the batch rounds the sum up again
  to 16,777,216. `31d5eb5` packs one block per column: 7,529,776 cells, rounded to 8,388,608.
- `3574322`: ML-DSA's `psi` commitment fell from about 8 GiB live to about 2 GiB.
- `661b844` took ML-DSA from about 21 s to 116 s on the box. Late rounds have many small blocks
  and they were computed one after another, each with its own parallel NTT and hash where large
  enough; the cause of the slowdown was not profiled. `448a342` computes many small blocks in
  waves of one block per thread (P-256 locally at four threads: 5.5 s back to 5.1 s, 4.6 s
  before streaming). On the box ML-DSA then proved in 38.9 s: back from 116 s, but not to the
  21 s before streaming, on a loaded queue (AES-128-GCM took 16.7 s in the same job against 7 to
  11 s in earlier ones). **Open:** the streamed oracle's time cost on ML-DSA-65 is not settled; an
  idle-box timing of `422c7f2` against HEAD is the measurement that would.

## HEAD (`661b844`) phase by phase

| phase | SHA-256 | AES-128-GCM | P-256 ECDSA | ML-DSA-65 |
|---|---|---|---|---|
| before prove (witness) | 1.8 / 0.8 | 9.7 / 6.6 | 38.8 / 38.8 | 93.9 / 93.4 |
| blind columns | 2.8 / 2.8 | 22.7 / 22.7 | 103.1 / 103.1 | 349.4 / 349.4 |
| commit batch | 18.5 / 17.0 | 147.3 / 134.8 | 601.3 / 551.3 | 2,341.7 / 2,141.7 |
| commit psi | 20.6 / 20.2 | 170.1 / 166.9 | 558.5 / 557.7 | 4,389.8 / 4,189.8 |
| zerochecks | 27.2 / 20.4 | 205.2 / 167.9 | 739.2 / 563.1 | 4,497.8 / 4,190.1 |
| inverse checks | 26.4 / 20.6 | 206.0 / 168.8 | 570.6 / 563.3 | 4,438.1 / 4,190.6 |
| channel check | 21.1 / 20.8 | 173.1 / 169.6 | 564.0 / 563.6 | 4,372.5 / 4,191.0 |
| WHIR openings | 24.1 / 2.5 | 180.3 / 9.6 | 607.2 / 42.3 | 4,373.7 / 97.7 |

Against the baseline: peak heap 4.7x lower for ML-DSA-65, 1.9x for P-256, 3.0x for AES-128-GCM;
proofs 2.5x, 1.6x and 1.8x smaller. The openings no longer set the peak: the committed tables'
WHIR states do, held from commitment to opening.

## What is left, measured

- **The batch rounds up to a power of two.** ML-DSA-65 commits 17,679,104 cells of columns and
  the batch is 33,554,432 cells. The per-table commitments it replaced summed to 20,465,664.
  Splitting the batch into the largest power of two it fills exactly plus a remainder (two
  commitments, one more opening) would make it 17,825,792. That trades proof size against memory,
  and one commitment was the goal, so it is not done.
- **WHIR state per committed cell.** From commitment to opening the prover holds the batch
  evaluations (8 bytes a cell) for the sumchecks, the coefficients (8), the initial codeword in
  fiber order (16: rate 1/2 and the blinding cells push the domain to 2^(vars + 1)), the mask
  values and the Merkle tree. Keeping the coefficients only, or the evaluations only, would need
  `dsig_whir::commit` and `open` to change their interface, which other crates call.
- **The initial oracle lives until `open` returns.** It must coexist with round 1's commitment
  (Fiat-Shamir order: round 0's queries depend on round 1's root). In these four circuits the
  opening phase peaks no higher than the sumcheck phases before it, so freeing the initial oracle
  after round 0 was not tried; whether it would matter for another schedule is not measured.
- **Two concurrent openings.** Running the batch and `psi` openings one after the other was
  tried on AES-128-GCM and raised the opening peak (271.6 against 244.9 MiB at two threads): each
  opening alone gets every thread and its per-thread transients.
