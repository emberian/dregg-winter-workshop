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
give seeds and commitments from the random oracle (TurboSHAKE256). The seeds expand by
AES-128-CTR to `lhat`-bit vectors, and `convert` (FAEST's `ConvertToVOLE`) turns them into a
small VOLE `(u_i, V_i)`. The corrections `c_i = u_0 + u_i` give every tree the same `u`. The
`n_Delta = sum k_i` columns, stacked, are one VOLE over `GF(2^128)`. Wire `t` has tag `v_t`, and
the verifier's key is `q_t = v_t + u_t Delta`, where `Delta` is the hidden leaves' bits. Then
`d = w + u` on the committed wires moves the keys onto the witness.

The VOLE layout is `ell` witness bits, padding to a multiple of 128, 128 Quicksilver-mask bits,
and 144 hash-mask bits.

**Consistency check.** The hash is `H(x) = (sum alpha_i y_i, (sum beta_i y_i) mod X^16) + x1`
over the 128-bit blocks `y_i` of `x0`, with `alpha, beta` uniform from `chall1`. It is
`2^-144`-uniform on nonzero `x0` at every input length: FAEST v1 Propositions 4 and 1, with two
independent inner products in place of v1's polynomial hash. That hash's bound needs
`lhat <= 2^13`, and our circuits exceed it. The prover sends `u~ = H(u_0)` and
`h_V = RO(H(V_col))`. The verifier recomputes `H(Q_col) + Delta_col u~`.

**Quicksilver.** Each nonlinear row and each claim is a constraint `A B + C' = 0`, where `C'` is
`C + wire(out)` for a row and `L + b` for a claim. The verifier's value is
`q_A q_B + Delta q_C' = a0 + a1 Delta + defect Delta^2`, with `a0` and `a1` known to the prover.
The constraints are batched with independent uniform `chi_k` drawn from `chall2`. The prover
sends `A~ = sum chi a1 + u*` and `B~ = sum chi a0 + v*`, where `(u*, v*)` is the VOLE of the 128
mask bits. The verifier checks `sum chi (q_A q_B + Delta q_C') + q* = B~ + A~ Delta`.

**Fiat-Shamir.** The challenges are:

* `chall1 = H(statement, iv, h_com, c)`;
* `chall2 = H(chall1, u~, h_V, d)`;
* `chall3 = H(chall2, A~, B~, ctr)`.

The top `w_grind` bits of `chall3` must be zero; the low `n_Delta` bits are the hidden leaves.
The openings follow: `k_i` path siblings and the hidden leaf's commitment for each tree.

## 2. Parameters, and why

| set | `tau` | `w_grind` | `n_Delta` | tree depths | source |
|---|---|---|---|---|---|
| `faest_128s` | 11 | 7 | 121 | 11 × 11 | FAEST v3 Table 3.2 (FAEST-128s) |
| `faest_128f` | 17 | 8 | 120 | 1 × 8, 16 × 7 | FAEST v3 Table 3.2 (FAEST-128f), depths by Table 5.1 |

* **MAC field `GF(2^128)`, `X^128 + X^7 + X^2 + X + 1`.** This is `lambda = 128` as in FAEST-128.
  A degree-2 polynomial has at most 2 roots among the keys.
* **`tau` and `w_grind`** are FAEST v3's. The key has `n_Delta = 128 - w_grind` bits. Each
  Fiat-Shamir attempt at `chall3` costs `2^{w_grind}` hashes on average, so a forger's chance per
  attempt is `2 / 2^{n_Delta}` against a cost of `2^{w_grind}` hashes, `2^-127` per unit of work.
  `Params::check` refuses `w_grind > 16`, which keeps `n_Delta >= 112`, and refuses trees deeper
  than 16.
* **Hash output 144 bits (`B = 16`)**, as in FAEST v1 §4.2.3. The extra 16 bits cover the `tau^2`
  loss in the SoftSpokenVOLE-style proof of the consistency check.
* **Batching**: independent uniform `chi`, error `2^-128` (Lean `batch_change_one`), at any
  number of constraints. FAEST's ZKHash needs `ell <= 2^12` for its bound.
* **Differences from FAEST v3, and why.**
  * Trees are separate per repetition (v1 and v2 style), not one BAVC tree with `T_open`
    rejection. That costs `16 sum k_i + 32 tau` bytes of openings (2,288 at 128s), against
    about 1.6 kB for v3's `T_open = 102`. The difference is under 2% of a SHA-256 proof.
  * Leaf commitments come from the random oracle, not v3's PRG commitments, which are an
    optimisation of the signature's leaf hashing.
  * There are no CRT masks, because `Delta` lives in the low `n_Delta` bits of `GF(2^128)` and
    the root bound holds on any subset of keys.
* **Security level.** `lambda = 128` is FAEST-128's level: NIST category 1, with 128-bit
  classical security, and the quantum security of FAEST-128 under the QROM bound of FAEST v3
  §10.11. Security of 128 bits against quantum adversaries in the strict sense would need
  `lambda = 256` (FAEST-256: `tau = 22 / 32`) and a `GF(2^256)` MAC field. That set is not
  built.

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

`lean/PanZk/Zkvm/VoleQs.lean` works over any `Lean.Grind.Field F` of characteristic 2, with no
Mathlib. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

* `keys_corr` and `bits_holds`: the derived keys stay correlated with the extended assignment,
  and every derived row holds, for rows in the order `Ordered` states. `orderedFrom` is that
  order as a one-pass Bool checker, proved sound; `Circuit::parse` enforces a stronger order.
* `Cons.key_eq`, `batch_zero_of_three`, `accepting_keys_le_two`: if the batched defect is
  nonzero, then of the keys in any duplicate-free list, at most two accept.
* `batch_change_one`: for uniform `chi`, the batched defect vanishes on a failing assignment with
  probability at most `1/|F|`.
* `vole_binding`: a key opens to one bit at two distinct `Delta`. This is how
  `voleqs_sha256` obtains the fixed `H_in` wires' bits, which it does not assume.
* `voleqs_sound`: a run that accepts at three distinct keys, is correlated on the non-derived
  wires, and has a `chi` that does not cancel the defects, satisfies every row and every claim.
* `voleqs_sha256`: for `shaCircuit` with `H_in` fixed and the outputs claimed, such a run gives
  `digest = sha256Compress hin (blockOf (bits rows w0))`, for the block the commitment holds.
  The proof goes through `sha256_xorand_sound`, which closes the chain link from accepting
  transcript to SHA-256 output.

**Named hypotheses, not proved here.**

* `hcorr` and `hstar`, the VOLE correlation of the extracted `(w0, v0)` at every `Delta`. They
  come from:
  * the ROM extractor reading the GGM seeds from the oracle queries;
  * the PRG;
  * the consistency check's `2^-144`-universal hash (argued in `VoleHash`'s docstring);
  * the soundness of the VOLEitH consistency check with `tau` repetitions (Baum et al. 2023;
    FAEST v3 §10).
* `hord`, the order of `shaCircuit`'s rows. Compiled code enforces it: `panzk-xorand-emit check`
  (the artifact is `renderCircuit shaCircuit` byte for byte) and `Circuit::parse` (row `k`
  defines wire `inputs + k` and reads only below it, which implies `Ordered`). The kernel does
  not (§7).
* The Fiat-Shamir transform's state-restoration bound (FAEST v3 Theorem 10.46).
* The link between the Rust circuit and `shaCircuit`: `panzk-xorand-emit check` (the artifact is
  `renderCircuit shaCircuit` byte for byte), as for the spine backend.

## 5. Measurements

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

On the VOLE side the MAC of committed bits is a linear form, so it is free. On the `F_p` side it
costs computing a `GF(2^128)` linear combination of bits: about 64 multiplications per shared
bit, which is cheap at 768 bits. This is designed and not built. It is owned with `passkey-zk`
and `explore-zkvm`, and it is the next step if the passkey is to be zero-knowledge.

## 7. Open

* `hcorr`/`hstar` (§4) are hypotheses: the ROM extraction and the consistency-check soundness
  are not formalised.
* `Ordered shaCircuit.inputs shaCircuit.rows` is the `hord` hypothesis of `voleqs_sha256`.
  Compiled code enforces it: `panzk-xorand-emit check` and `Circuit::parse`. Evaluating
  `orderedFrom` on `shaCircuit` in the kernel was terminated under a 24 GB cap (rc 143) without finishing. A
  proof that the builder's gadgets emit ordered rows would close it, and is not written.
* The slice instance relies on the program being oblivious. A data-dependent program needs a
  memory argument in VOLE (for example a permutation check by a random-point product, of degree
  `> 2`), which is not built.
* `lambda = 256` (strict 128-bit quantum security) is not built.
* The prover's state is not zeroized.
