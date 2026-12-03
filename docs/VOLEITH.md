# VOLE-in-the-head + Quicksilver for XOR-AND rows

`crates/panzk-voleith` proves the XOR-AND row systems of `crates/panzk-xorand`
(`w(out) = A(w) B(w) + C(w)` over `GF(2)`, Lean `PanZk.Zkvm.XorAnd`) by VOLE-in-the-head (the
FAEST line) with a Quicksilver check. Unlike the spine (`XorAndCo` + BinPcs), the proof is
zero-knowledge by construction. It costs about `tau` bits per committed wire, with no Merkle
queries. This note covers the construction, how each parameter was chosen, what is proved and
what is assumed, and the measurements. It ends with where the construction stops paying.

## 1. The construction

**Statement.** An `Instance` is a circuit, input wires fixed to public bits, and claims
`L(w) = b` on forms. For SHA-256 the fixed wires are `H_in`, and the claims are the 256 output
forms equal to the digest.

**Committed wires.** These are the secret inputs and the output of every row whose `A` and `B`
both read wires. A row whose `A` or `B` reads no wire is linear in the wires below it. Its output
is *derived*: tag and key are the same linear combination, and the row needs no check. A fixed
input has tag `0` and key `b Delta`. The SHA-256 circuit commits 23,208 wires (512 block bits and
22,696 AND rows; 600 of its rows are linear). The zkVM program's lowered table has 2,050 linear
rows out of 7,042.

**VOLE commitment** (`vole.rs`). There are `tau` GGM trees, tree `i` of depth `k_i`. Its leaves
give seeds and commitments from the random oracle (TurboSHAKE256, 400-bit digests). The seeds
expand by AES-CTR (AES-128 with 128-bit keys for the FAEST-128 sets, AES-256 with 256-bit keys
for the QROM sets) to `lhat`-bit vectors. `convert` (FAEST's `ConvertToVOLE`) turns them into a
small VOLE `(u_i, V_i)`. The corrections `c_i = u_0 + u_i` give every tree the same `u`. The
`n_Delta = sum k_i <= 320` columns, stacked, are one VOLE over `E = GF(2^320)`
(`dsig-binfield`'s `BinExt`, the spine's and WHIR's challenge field; column `c` is basis bit
`c`). Wire `t` has tag `v_t`, and the verifier's key is `q_t = v_t + u_t Delta`, where `Delta` is
the hidden leaves' bits. Then `d = w + u` on the committed wires moves the keys onto the witness.

The VOLE layout is:

* `ell` witness bits, padded to a multiple of 320 (`ell1`);
* 320 Quicksilver-mask bits;
* `320 r` hash-mask bits, where `r` is the number of hash rows.

**Consistency check.** The hash is `H(x) = (sum_i alpha_{j,i} y_i)_{j < r} + x1` over the
320-bit blocks `y_i` of `x0`, with the `alpha_j` uniform in `E` from `chall1`. For nonzero `x0`
each row is uniform, independently, so the family is `2^-(320 r)`-universal at every input
length. The prover sends `u~ = H(u_0)` and `h_V = RO(H(V_col))`. The verifier recomputes
`H(Q_col) + Delta_col u~`. The round's error is FAEST v3 Corollary 10.27: a union bound over the
triples of the at most `2^{n_Delta}` openings. This needs `320 r >= 3 n_Delta + B` (§2). Up to
`2c58630` the hash had 144 bits, taken from FAEST v1. That fails this bound even at the
classical level, where it needs 490 bits at `n_Delta = 121`. The bound the note cited for it was
vacuous, and `086e56b` replaced the hash. Lean records the failure as
`faest128s_old_hash_not_ok`.

**Quicksilver.** Each nonlinear row and each claim is a constraint `A B + C' = 0`, where `C'` is
`C + wire(out)` for a row and `L + b` for a claim. The verifier's value is
`q_A q_B + Delta q_C' = a0 + a1 Delta + defect Delta^2`, with `a0` and `a1` known to the prover.
The constraints are batched with independent uniform `chi_k` drawn from `chall2`. The prover
sends `A~ = sum chi a1 + u*` and `B~ = sum chi a0 + v*`, where `(u*, v*)` is the VOLE of the 320
mask bits. The verifier checks `sum chi (q_A q_B + Delta q_C') + q* = B~ + A~ Delta`.

**Fiat-Shamir.** The challenges are:

* `chall1 = H(statement, iv, h_com, c)`;
* `chall2 = H(chall1, u~, h_V, d)`;
* `chall3 = H(chall2, A~, B~, ctr)`.

`chall3` is 384 bits. Its low `n_Delta` bits are the hidden leaves, and the `w_grind` bits above
them must be zero.
The openings follow: `k_i` path siblings and the hidden leaf's commitment for each tree.

## 2. Parameters, and why

Every challenge round's round-by-round error must be at most `2^-B`. `B` is 127 at the
classical level, FAEST-128's. At the QROM level it is 265: at `t = 2^64` quantum queries the QROM
envelope charges `t^2 eps` per round (FAEST v3 Theorem 10.46, `[CDHZ25]`; Grover makes it tight),
and `dsig-whir`'s instance needs `eps <= 2^-264.35` for 128 bits. The three rounds, which
`Params::check` and Lean `Params.ok` both enforce:

| round | error | condition |
|---|---|---|
| `chall1`, consistency hash | `(2^{n_Delta})^3 2^-(320 r)` | `320 r >= 3 n_Delta + B` |
| `chall2`, batching `chi` | `2^-320` | `320 >= B` |
| `chall3`, `Delta` with grinding | `2 * 2^-(n_Delta + w_grind)` | `n_Delta + w_grind >= B + 1` |

| set | level | `tau` | `w_grind` | `n_Delta` | tree depths | keys, PRG | `r` |
|---|---|---|---|---|---|---|---|
| `everyday_80` | Everyday80 (`>= 80b` QROM@`2^40`, `>= 128b` classical) | 16 | 12 | 160 | 16 × 10 (`16,384` leaves) | 256-bit, AES-256 | 3 |
| `faest_128s` | classical | 11 | 7 | 121 | 11 × 11 (`22,528` leaves) | 128-bit, AES-128 | 2 |
| `faest_128f` | classical | 17 | 8 | 120 | 1 × 8, 16 × 7 (`2,304` leaves) | 128-bit, AES-128 | 2 |
| `qrom_s` | QROM-128 (`t = 2^64`) | 22 | 16 | 250 | 8 × 12, 14 × 11 (`61,440` leaves) | 256-bit, AES-256 | 4 |
| `qrom_f` | QROM-128 (`t = 2^64`) | 33 | 16 | 250 | 19 × 8, 14 × 7 (`6,656` leaves) | 256-bit, AES-256 | 4 |

* **Pair-seeded 3-custodian collaborative VOLEitH (`crates/panzk-voleith/src/collab.rs`):** assigns
  one GGM VOLE forest to each pair of custodians `{(0,1), (1,2), (2,0)}`, so every share `(u^(ab), V^(ab))`
  is held by two custodians (2-of-3 RSS under 1-of-3 active corruption). Duplicate-pair commitment
  checks and a witness-independent `GF(2^320)` QuickSilver cross-term sacrifice catch any deviating
  custodian (including `V` shifts in `Msg3`) with identifiable abort before opening `Msg3`, closing
  selective-failure abort leakage with zero punctures spent.

* **Why the FAEST-128 sets are classical.** `n_Delta + w_grind = 128`. Grover on `chall3` finds
  an accepting `Delta` for a cheating prover in about `2^64` quantum queries. They stay as the
  classical alternative and as the comparison with earlier commits.
* **The QROM sets.** `tau` is FAEST-256's (22 for `s`; FAEST-256f's 32 rounded to 33 for `f`).
  With grinding at the cap of 16 bits, `n_Delta = 250` gives `n_Delta + w_grind = 266`. Four
  hash rows give `1280 >= 3 * 250 + 265`. Keys and the PRG are 256-bit so that the hidden
  leaves stay hidden against a quantum search (zero knowledge), which `check` requires at the
  QROM level.
* **Digests are 400 bits**: leaf commitments, `h_com`, `h_V` and the challenges. A quantum
  collision search at `t^3 / 2^400` stays far below `2^-128`. This is the width `dsig-whir`
  uses.
* **Structural limits.** Trees are 1 to 16 deep, `w_grind <= 16` (`2^16` hashes to grind), and
  `tau <= 256`, so a GGM node's PRG tweak never equals a leaf expansion's.
* **The MAC field is 320 bits**, so one batch meets `chall2` at both levels. A 128-bit field
  would need a second batch or grinding on `chall2` at the QROM level.
* **Differences from FAEST v3, and why.**
  * Trees are separate per repetition (v1 and v2 style), not one BAVC tree with `T_open`
    rejection.
  * Leaf commitments come from the random oracle, not from v3's PRG commitments.
  * There are no CRT masks, because `Delta` lives in the low `n_Delta` basis bits of `E` and the
    root bound holds on any subset of keys.
  * The consistency hash is `r` inner products over `E` rather than v3's `VOLEHash`. Its
    universality does not degrade with input length, so the `ell <= 2^12` condition of v3's
    Lemma 4.6 does not arise.

## 3. Zero knowledge

`simulate` is the honest-verifier simulator. Given the three challenges, it builds the GGM trees
honestly, samples the corrections, `d`, `u~` and `A~` uniformly, and solves the verifier's two
equations for `h_V` and `B~`. `tests/small.rs` checks that the interactive verifier accepts
what it outputs, and rejects it under another `chall1` or `chall2`.

In the real protocol, those four uniform messages are one-time pads of PRG output from the hidden
leaves, at disjoint positions:

* the corrections, by tree `i`'s hidden leaf;
* `d`, `u~` and `A~`, by tree 0's hidden leaf, at the witness, hash-mask and Quicksilver-mask
  positions.

So the distributions agree up to PRG security and the ROM hiding of the hidden leaves'
commitments (the argument; it is not proved in Lean).

`tests/zk.rs` gives a distinguisher everything the verifier knows: `Delta`, every key, and
`chi`. A guess `w'` of the wires gives tags `q + w' Delta`, from which it recomputes
`sum chi a1`. Against `Masking::NoQsMask`, a deliberately non-hiding variant that is still
complete and sound, it names the secret for all 8 secrets. Against the real protocol it matches
no guess. The distinguisher's `a1` uses the prover's formula, so a mistake shared by both would
go unseen. What the test does catch is a missing or broken `u*` mask.

## 4. Soundness: what Lean proves, and what it assumes

Three files, over any `Lean.Grind.Field F` of characteristic 2, with no Mathlib. Axioms:
`propext`, `Classical.choice`, `Quot.sound`.

`lean/PanZk/Zkvm/VoleQs.lean`:

* `keys_corr` and `bits_holds`: the derived keys stay correlated with the extended assignment,
  and every derived row holds, for rows in the order `Ordered` states.
* `Cons.key_eq`, `batch_zero_of_three`, `accepting_keys_le_two`: if the batched defect is
  nonzero, then of the keys in any duplicate-free list, at most two accept.
* `batch_change_one`: two `chi` that differ only at a failing constraint do not both cancel the
  defect.
* `vole_binding`, `fixed_bits`: a key opens to one bit at two distinct `Delta`, which gives the
  fixed `H_in` wires' bits.
* `sat_of_defects`, `voleqs_sound`: an accepting run at three distinct keys, correlated on the
  non-derived wires, with a `chi` that does not cancel the defects, satisfies every row and
  claim.
* `voleqs_sha256` (through `sha256_of_sat` and `sha256_xorand_sound`): such a run gives
  `digest = sha256Compress hin (blockOf (bits rows w0))` for the block the commitment holds.

`lean/PanZk/Zkvm/ShaOrder.lean`: `shaCircuit_ordered` proves `hord`, the order of
`shaCircuit`'s rows, from the builder, one gadget at a time (`Grows`, `Rows`). There is no kernel
evaluation of the circuit: the file checks in about 6 s and under 0.5 GB. Evaluating the Bool
checker in the kernel was terminated under a 24 GB cap.

`lean/PanZk/Zkvm/VoleQsRbr.lean`: each round's error from the parameter set. `Params.ok` is the
table of §2; `qromS_ok`, `faest128s_ok` and `faest128f_ok` are checked by `decide`, and
`tests/small.rs` pins the Rust sets to those instances.

* `delta_round_sha256`: if the committed block does not compress to the claimed digest and the
  batched defect is nonzero, at most `2^(n_Delta + w) / 2^B` third challenges pass grinding and
  are accepted.
* `chi_round_sha256`: in that state a failing constraint `j` is fixed before `chi`. For every
  value of `chi`'s other coordinates, at most `|F| / 2^B` values of `chi_j` cancel the defect.
* `kos_round`, `kos_line`: for at most `2^{n_Delta}` openings fixed before the hash key, at most
  `|keys| / 2^B` keys are bad (FAEST v3 Lemma 10.26 over ordered triples). For a key that is not
  bad, the openings that pass lie on one line `q = v + Delta u`.

**Named hypotheses, not proved.**

* The step from `kos_line`'s line (`u` in `F`) to `hcorr`/`hstar` (`u` a bit vector, at every
  `Delta`). It rests on the GGM structure: each column of the keys is a bit vector
  reconstructed from the leaves, whose commitments the ROM extractor reads. The PRG, that
  extraction and that structure are not formalised.
* `hadd`, `hsmul`, `huniv`: the `H` of `kos_line`/`kos_round` is `VoleHash` extended to key
  vectors, `H q = sum_c VoleHash(Q_c) ⊗ basis(c)` over the bit columns `Q_c` of `q`. That `H` is
  `E`-linear and `2^-(320 r)`-universal on vectors nonzero below `lhat`. The argument is in the
  `VoleQsRbr` header; the extension is not formalised. `VoleHash` applied directly to
  `Nat → F` does not satisfy `huniv`.
* `hemb`: `Delta`'s bits embed injectively in `F`. There is no Lean model of `E`.
* The QROM envelope from per-round errors to a quantum adversary's success (FAEST v3 Theorem
  10.46), and the collision term of the 400-bit digests.
* The link between the Rust circuit and `shaCircuit`: `panzk-xorand-emit check` (the artifact is
  `renderCircuit shaCircuit` byte for byte), as for the spine backend.

## 5. Measurements

### 5.1 The QROM sets (`becbc7f`)

Single-threaded, built with `-C target-cpu=native`, on a shared build box through the dispatcher's
aux queue: **sizes are exact; times are indicative** (the box was not reserved). The spine column
is `XorAndCo` + BinPcs, which is not zero-knowledge.

| statement | `faest_128s` | `qrom_s` | `qrom_f` | spine |
|---|---|---|---|---|
| SHA-256, one compression | 36,067 B, 34 / 34 ms | 77,881 B, 104 / 92 ms | 112,751 B, 29 / 21 ms | 28,502 B, 37 / 10 ms |
| zkVM slice, 32 B payload | 43,555 B, 42 / 41 ms | 92,849 B, 110 / 107 ms | 135,199 B, 31 / 25 ms | 108,538 B, 32 / 11 ms |
| zkVM slice, 128 B payload | 113,069 B, 107 / 99 ms | 231,883 B, 262 / 258 ms | 343,753 B, 83 / 74 ms | 158,902 B, 76 / 19 ms |
| 4 compressions (96k wires) | 131,970 B | 269,704 B, 318 / 299 ms | 400,494 B | 86,918 B |
| 16 compressions (385k wires) | 514,782 B | 1,035,316 B, 1.29 / 1.20 s | 1,548,906 B | 205,064 B |
| 64 compressions (1.5M wires) | 2,046,430 B, 2.6 / 2.3 s, 658 MB | 4,098,604 B, 6.0 / 5.8 s, 687 MB | 6,143,834 B, 2.8 / 2.7 s | 341,152 B, 1.8 / 0.26 s, 737 MB |

(Times are prove / verify; the last column of the last row is peak RSS.)

* **Cost of the QROM bar:** `tau / 8 = 2.75` B per committed wire at `qrom_s` (the slope from 16
  to 64 compressions), against 1.375 at `faest_128s`, and about three times the prover time. On
  SHA-256 the commitment phase took 90 of the 104 ms, and the phase of grinding (`2^16`) and
  openings took 9 ms (`prove_timed` in the run's output). At 64 compressions verification costs
  about 3.9 µs per committed wire at `qrom_s` and 1.6 µs at `faest_128s`.
* **Cost of the field and hash change at the classical level:** `faest_128s` on SHA-256 went
  from 34,783 B at `2c58630` to 36,067 B (+3.7%). The new bytes are the wider consistency hash
  and its mask, 400-bit digests and 320-bit `A~`/`B~`.
* **Where it pays at the QROM level:** on the zkVM slice with a 32-byte payload, `qrom_s` is
  smaller than the non-hiding spine (92,849 against 108,538 B) and zero-knowledge. At 128 bytes it
  is larger (231,883 against 158,902). On SHA-256 alone the spine is smaller at every size. The
  ZK comparison is against the hiding spine. On the passkey's binary half (`PASSKEY.md`) that is
  1,124,490 B at 327,454 committed wires and 1,125,120 B at 465,630, both one `2^20`-bit
  segment. `qrom_s` is smaller at the first (914,752 B) and larger at the second
  (1,294,904 B), so the measured crossing is between those two shapes.
* A box run with reserved cores is queued, and will replace the times.

### 5.3 The aggregate (`c2f5812`)

`examples/agg.rs`: `M` SHA-256 compressions (each with `H_in = H0` fixed and its digest claimed,
its block secret) as one aggregate, against one leaf proved alone by the plain protocol. Single
thread, `-C target-cpu=native`, on the dispatcher's aux queue. **Bytes are exact; times are
indicative** until the reserved-core run lands.

| `M` | set | committed wires | table | aggregate (opening) | per leaf: bytes, prove, verify | standalone leaf |
|---|---|---|---|---|---|---|
| 1 | `qrom_agg` | 23,208 | `2^20` | 281,438 B (260,878) | 281,438 B, 67 ms, 22 ms | 109,581 B, 23 ms, 18 ms |
| 16 | `qrom_agg` | 371,328 | `2^24` | 617,908 B (596,548) | 38,619 B, 64 ms, 23 ms | 109,581 B |
| 256 | `qrom_agg` | 5,941,248 | `2^28` | 1,083,366 B (1,061,206) | 4,231 B, 79 ms, 33 ms | 109,581 B |
| 1 | `qrom_s` | 23,208 | `2^20` | 278,146 B (260,486) | 278,146 B, 142 ms, 82 ms | 77,881 B, 87 ms, 79 ms |
| 16 | `qrom_s` | 371,328 | `2^24` | 619,038 B (600,578) | 38,689 B, 102 ms, 64 ms | 77,881 B |
| 256 | `qrom_s` | 5,941,248 | `2^28` | 1,097,756 B (1,078,496) | 4,288 B, 127 ms, 82 ms | 77,881 B |

Peak RSS at `M = 256` is 4.3 GB.

* **The PCS opening is the aggregate's floor:** 93 to 98% of its bytes. It is 260 kB at a
  `2^20`-bit table, 597 kB at `2^24` and 1,061 kB at `2^28`. Everything else (GGM openings,
  hashes, sumchecks) is 20 to 35 kB. The table is padded twice, columns to a power of two and
  `lhat` to a power of two (`2^28` holds 32 × 5.94M bits of content in 268M), so a packed layout
  would save one doubling.
* **Against standalone leaves** (the smallest plain proof per leaf, `qrom_s`'s 77,881 B):
  * at `M = 1` the aggregate is 3.6 times larger;
  * at `M = 16`, 2 times smaller;
  * at `M = 256`, 18 times smaller (4,231 B per leaf), with prove time per leaf 79 ms against
    87 ms and verify 33 ms against 79 ms.

  The byte crossover is between 1 and 16 leaves.
* **Against one plain proof of the whole statement:** at `M = 256` (5.9M committed wires) plain
  `qrom_s` would be about 16.4 MB by its measured 2.75 B per committed wire (not run at that
  size). The aggregate is 1.08 MB and
  zero-knowledge, which covers statements well above the plain protocol's crossover with the
  hiding spine (3.3 to 4.7 × 10^5 committed wires, §5.1).
* **Not measured here:** the hiding spine and the non-hiding spine on these exact statements.

### 5.2 The protocol as of `2c58630`

**These tables are the protocol as of `2c58630`**: `GF(2^128)`, the 144-bit hash and 32-byte
digests, FAEST-128 sets only. The QROM sets' numbers replace them when the box run at `6449c0a`
lands.

All runs are on a 32-thread build box at `2c58630`, single-threaded (`DSIG_THREADS=1`), built with
`-C target-cpu=native`, with peak RSS from `/usr/bin/time -v`. The box was shared (load average
65 to 90 on 32 threads), so times are indicative. Sizes are exact. A second run on a 24-thread
box (load 15 to 50) gave identical sizes, with times within a factor of 1.6 of these. Each spine comparison uses
the same statement, proved by `XorAndCo` + BinPcs (`BinTarget::Qrom128`). That spine is not
zero-knowledge; VOLEitH is.

**One SHA-256 compression** (`examples/sha256.rs`, `examples/sha256_spine.rs`): `H_in = H0` and
the digest are public, the block is secret. VOLEitH commits 23,208 wires and checks 22,952
constraints; `lhat` is 23,568.

| backend | proof (bytes) | prove | verify | peak RSS |
|---|---|---|---|---|
| VOLEitH 128s | 34,783 (corrections 29,460, `d` 2,901, openings 2,288, rest 134) | 46 ms | 45 ms | 12.6 MB |
| VOLEitH 128f | 52,635 (corrections 47,136) | 16 ms | 15 ms | |
| spine | 28,502 (opening 24,102, coprocessor 3,160, wiring 1,240) | 36 ms | 9.5 ms | 18.1 MB |

At 128s the prover's time is almost all commitment (42.5 of 46 ms: GGM trees, AES, conversion,
transpose); Quicksilver is 2.7 ms. On this statement the spine is smaller and verifies faster.

**The zkVM slice** (`examples/slice.rs` against `panzk-zkvm`'s `slice K xorand`): a secret
message of the right format whose `8K`-byte payload hashes to a public digest. VOLEitH routes
the memory statically (§1, and the module doc), which is sound because the program is
oblivious. The spine proves the RAM with Twist.

| K | wires (committed) | VOLEitH 128s | VOLEitH 128f | spine |
|---|---|---|---|---|
| 4 | 33,666 (28,712) | 42,351 B, 55 / 51 ms | 64,331 B, 20 / 19 ms | 108,538 B (opening 97,178), 54 / 20 ms |
| 8 | 59,778 (53,200) | 75,972 B, 91 / 85 ms | 116,288 B, 35 / 34 ms | 144,828 B (opening 130,108), 87 / 27 ms |
| 16 | 87,938 (79,224) | 111,705 B, 127 / 115 ms | 171,509 B, 47 / 44 ms | 158,902 B (opening 139,862), 125 / 37 ms |

(times are prove / verify.) For the 32-byte payload of the lane's brief, the proof is 2.6×
smaller and zero-knowledge, and prover time is the same. Peak RSS is 32 to 58 MB, against 23 to
28 MB for the spine. The spine's opening covers its whole multi-segment table, which is why its
floor here is far above its floor on SHA-256 alone.

**Where it stops paying** (`examples/scale.rs`): `n` independent SHA-256 compressions in one
circuit, each with its own `H_in = H0` and digest.

| n | wires | VOLEitH 128s | VOLEitH 128f | spine |
|---|---|---|---|---|
| 1 | 24,064 | 34,783 B, 52 / 44 ms, 18 MB | 52,635 B, 22 / 15 ms | 28,628 B, 44 / 10 ms, 22 MB |
| 4 | 96,256 | 130,526 B, 169 / 141 ms, 43 MB | 200,602 B, 80 / 58 ms | 86,918 B, 129 / 23 ms, 60 MB |
| 16 | 385,024 | 513,338 B, 0.64 / 0.55 s, 139 MB | 792,214 B, 0.31 / 0.22 s | 205,064 B, 0.50 / 0.09 s, 212 MB |
| 64 | 1,540,096 | 2,045,066 B, 2.40 / 2.00 s, 527 MB | 3,159,430 B, 1.34 / 1.02 s | 341,152 B, 2.31 / 0.44 s, 738 MB |

VOLEitH's proof is `tau` bits per committed wire plus a constant: 1.38 bytes per wire at
128s and 2.13 at 128f. Its verifier is linear too. The spine's proof grows by a few tens of kB
per doubling. So:

* in size, VOLEitH pays only where the PCS opening dominates: up to about 10^5 committed wires
  for a statement whose spine table is a single segment (here not even at `n = 1`). On the slice,
  whose table has several segments, a linear fit of the three sizes puts the crossing near
  `K = 45` (360-byte payloads). That is an extrapolation, not measured;
* above about 2^17 committed wires the spine wins on every axis but memory. At 2^20 wires
  (`n = 64`) VOLEitH's proof is 6× larger and verifies 4.6× slower. WHIR/BinPcs stays the bulk
  aggregator;
* what VOLEitH buys at any size is zero knowledge with no hiding PCS, at prover cost close to the
  non-hiding spine's.

## 6. The passkey

**SHA-256.** The passkey's seven SHA-256 blocks already run on the XOR-AND backend inside the
passkey's spine table (`PASSKEY.md`), where they cost 22,120 bytes because the table's opening is
shared with P-256 and the rest. Proved separately by VOLEitH, at 1.38 bytes per committed wire,
they would be about 7 × 32 kB, ten times more. A separate proof also needs a cross-system link to
the P-256 input. VOLEitH therefore pays for the passkey's SHA-256 only as part of a passkey proof
that is zero-knowledge as a whole.

**P-256, and why not VOLEitH.** ECDSA verification is arithmetic in the 256-bit prime field. As
XOR-AND rows it is hundreds of millions of ANDs (each 256-bit modular product is 10^5-scale),
three orders of magnitude past where VOLEitH pays. VOLEitH over `F_p` itself (subfield VOLE with
`u in F_p`) would commit `tau × 256` bits per field element. At the 10^4-scale of field elements
an ECDSA verification commits, that is megabytes, more than today's 2.7 MB P-256 proof. Frigo
and shelat (ePrint 2024/2010) keep ECDSA in a prime-field proof (Ligero plus sumcheck) and
SHA-256 in `GF(2^128)`. They link the shared bits with a MAC `a x + b` computed in both systems
after both commitments (their Protocol 3.8), at a cost of a few gates per shared word.

The panzk analogue is:

* SHA-256 and the parsing automaton by VOLEitH, which is zero-knowledge;
* P-256 on the `F_p` side (the descriptor's own commitment, the change `notes/explore-zkvm.md`
  designs);
* the about 768 shared bits (the digest `e` and the key coordinates) linked by that MAC.

On the VOLE side the MAC of committed bits is a linear form, so it is free. passkey-zk built
that half: `prove_linked`, `verify_linked` and `link_challenge` take claims drawn after the
witness is committed (`tests/linked.rs`), and `panzk-passkey` calls them. That link challenge is
a fourth Fiat-Shamir round, which the three-round bounds of §2 do not count. Its error is the
MAC link's. The `F_p` half, a binary-field linear combination of the shared bits inside the
P-256 proof, is not built. It is owned by `passkey-zk` with `explore-zkvm`, and it is the next
step if the passkey is to be zero-knowledge.

## 7. Open

* The step from the consistency check's line to bit-valued `hcorr`/`hstar`, `huniv` for the
  concrete hash, and `hemb` (§4) are named hypotheses.
* The slice instance relies on the program being oblivious. A data-dependent program needs a
  memory argument in VOLE (for example a permutation check by a random-point product, of degree
  `> 2`), which is not built.
* The prover's state is not zeroized.
* Aggregation of leaf proofs from independent provers (§8.1) is costed, not built.

## 8. The aggregate (`agg.rs`)

**What is built.** `agg::prove_agg` / `agg::verify_agg` prove the same `Instance` as
`prove`/`verify`. The corrections `c_1 .. c_{tau-1}` and `d`, which a plain proof sends and which
make up about `tau` bits per committed wire, are committed as one table on `dsig-spine`
(BinPcs, `BinTarget::Qrom128`) and never sent. The verifier needs them only:

* through linear functionals: `H(c_i)` and the 320-bit mask block of each `c_i`;
* through the Quicksilver sum `S = sum_k chi_k (q_A q_B + Delta q_C')`, with every key
  `q_t = K_t + sum_i D_i c_i[t] + Delta d_t`. `K_t` is the key from the opened GGM leaves alone,
  and `D_i` is tree `i`'s part of `Delta`.

The coprocessor proves `S` and those functionals in `E`, with nothing compiled to boolean rows:

* an outer sumcheck over the constraints, of degree 3;
* a random batch of the three outer finals, every hash claim and every mask block into
  `sum_t P(t) y1(t) + W2(t) y2(t)`, proved by an inner sumcheck over the table positions, of
  degree 2. `P` reaches the committed positions by the adjoint of the derived rows;
* a merge of the columns' values at the inner point into one claim on the table, which the
  spine opens with everything else.

The other checks are the plain verifier's: GGM openings against `h_com`, `h_V` with
`H(Q_c) = H(V*_c) + h_c H(c_i)`, grinding, and `S + q* = B~ + A~ Delta`.

**Late claims.** `prove_agg_linked` / `verify_agg_linked` / `agg_link_challenge` take claims
whose forms come from a challenge drawn after the table root (which fixes `d`), the consistency
messages and an external commitment `ext`, as `prove_linked` does for the passkey's MAC link.
The late claims are absorbed before `chi` and proved in the same Quicksilver sum.

**Leaves.** `M` leaf circuits form one instance, sharing the trees, `Delta`, the table and one
opening. Their Quicksilver checks are one random combination, the "fold" of the proposal. The
prover holds every leaf's witness. Aggregation of leaf proofs from independent provers, by an
aggregator without their witnesses, is not built. Its cost analysis follows below.

**Zero knowledge.** Every aggregate message is a function of the plain transcript (which
contains `c` and `d`) and of the verifier's coins:

* `H(c_i)`, the mask blocks and the column values;
* the sumcheck messages, which use only keys the plain verifier holds;
* BinPcs's openings, which are codeword symbols of the table.

The plain simulator followed by the aggregate prover is a simulator, so the aggregate is
zero-knowledge with a non-hiding PCS.

**Soundness.** The table is bound before `chall1`. Every prover message precedes the challenge
that depends on it; `tests/agg.rs` lies inside Fiat-Shamir (`prove_agg_lying`) and each lie is
rejected by the check it targets:

* a wrong `H(c_i)`: the consistency hash, or the inner sumcheck's hash claim;
* a wrong mask block: the outer sumcheck;
* a committed table bit that the coprocessor does not use: the PCS opening.

Lean `VoleAggRbr` bounds the aggregate's rounds:

* `sumcheck_round`: a false round claim survives on at most 3 challenges;
* `affine_round` / `affine_vec_round`: the batching and column-merge coordinates;
* `AggParams.ok` and `agg_rounds`: every round is at most `2^-B`, with the plain rounds at the
  same parameter set.

The deployed bar is `B = 264`, the PCS's (BinPcs at `Qrom128` targets 264.35 bits). The plain
rounds meet 265.

**Named, not proved:**

* that `agg.rs`'s tables are the quantities these rounds bound (the adjoint and batching
  identities);
* the PCS's computed schedule;
* the QROM envelope;
* the plain protocol's hypotheses (§4).

**Parameters.** In the aggregate, `tau` costs table width rather than bytes, and the table pads
the columns to a power of two. `qrom_agg` (32 trees, `n_Delta = 250`, `w_grind = 16`) fills it
exactly and expands 7,424 GGM leaves against `qrom_s`'s 61,440, under the same round bounds.

### 8.1 Leaf proofs from independent provers: costed, not built

Proving a leaf proof's verifier in XOR-AND costs about `10^4` times the leaf when its
Quicksilver products are compiled to rows. Grok's study review gives the strongest variant:

* Quicksilver kept in `E`, which is what the coprocessor above does;
* outer challenges in place of the leaves' Fiat-Shamir;
* depth-1 trees.

That still leaves the PRG term, `n_Delta a` ANDs per VOLE bit, about 60 to 125 times the leaf at
an optimistic `a ~ 0.5`. The decisive experiment is that cell's aggregator memory and time
against sending the `M` leaf proofs. It is not run.
