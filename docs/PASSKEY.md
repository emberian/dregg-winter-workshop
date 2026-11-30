# A passkey assertion verifier on the semantic zkVM

The first application of the semantic zkVM (`docs/SEMANTIC_ZKVM.md`): a proof that a WebAuthn
assertion passes a relying party's checks, built the way the human's design asks. The glue logic
is a Pancake program; every heavy step is a coprocessor on the same committed bit table.

**State in one line.** The proof is sound by the chain below, with the open links named. It is
**not zero-knowledge**: it uses the spine's plain commitment and non-hiding provers, so a proof is
not simulated. The hiding spine (§2.1) and zero-knowledge modes for Twist, the SHA-256 and P-256
descriptors and the automaton are what it waits for.

## 1. The statement

`lean/PanZk/Passkey/Relation.lean`, against W3C Web Authentication Level 3 (§7.2, with §5.8.1.1
for the client data and §6.1 for the authenticator data).

| | |
| --- | --- |
| public (`Statement`) | RP ID, challenge, origin (a `String`), stored counter (`UInt32`), whether UV is required, a key commitment (`Vector UInt8 32`); and, for the proof, `base` and the clientDataJSON length |
| secret (`Assertion`) | authenticator data, clientDataJSON, the COSE_Key, 32 blinding bytes, the signature `(r, s)` |

`verifies st a` checks: authData of at least 37 bytes, AT clear and ED set exactly when it is
longer; the client data read both ways (the §5.8.1.2 prefix *and* a JSON parse, `Json.parse`, in
which `type`, `challenge`, `origin`, `crossOrigin` occur once with the expected values and
`topOrigin` not at all); `rpIdHash = SHA-256(rpId)`; UP, UV if required, BS only with BE; the
counter under the strict policy; `SHA-256(COSE_Key ‖ blind)` equal to the commitment; and FIPS
186-5 ECDSA over `authData ‖ SHA-256(clientDataJSON)` under the key `es256Key` decodes. The proof
shows `Relation st := ∃ a, verifies st a`: an assertion for this challenge and origin, signed by
the key behind this commitment. Which key is not part of the statement; set membership (proving
the commitment is in a registered set) is a later step.

The client data is read both ways because the two readings disagree on texts no conforming client
writes: a second `"origin"` after the prefix passes limited verification and changes what
`JSON.parse` returns. The relation binds a relying party of either kind.

Not in the relation: credential lookup by ID and user handle (the commitment replaces it),
extension outputs, cross-origin assertions, keys other than ES256.

## 2. The construction

| part | what | where |
| --- | --- | --- |
| glue | loads, comparisons (rpIdHash, flags, counter, prefix and the byte after it, the last byte, the commitment), assembly of `authData ‖ hash` into word-aligned cells | `lean/PanZk/Passkey/Program.lean`, compiled to a binary gate table (45,193 gates for a 132-byte clientDataJSON) |
| SHA-256 ×3 | clientDataJSON, signed message (69 bytes), `COSE_Key ‖ blind` (109 bytes): one pinned compression descriptor per block, 7 blocks | `crates/panzk-passkey/src/sha.rs` |
| P-256 | the ECDSA descriptor with the key and digest deferred to committed bits | `crates/panzk-passkey/src/ecdsa.rs` |
| clientDataJSON parser | a 253-state automaton over bytes as a DFA routing descriptor, its word deferred | `lean/PanZk/Passkey/ClientDataDfa*.lean`, `crates/panzk-passkey/src/json.rs` |
| COSE_Key parser | 13 constant bytes pinned on what the P-256 call reads, the coordinates at fixed offsets; `es256Key_iff` proves this is the deterministic-CBOR decoder | `lean/PanZk/Passkey/Cose.lean` |
| memory | Twist over the trace: input cycles, then one cycle per event of the Lean-emitted schedule | `crates/panzk-passkey/src/system.rs` |
| wiring | everything that connects the parts, and every public bit | `System::wiring` |

The gate tables and schedules are emitted by `panzk-passkey-emit` from the program's plan, pinned
by SHA-256 and re-checkable byte for byte (`panzk-passkey-emit check`); the automaton's descriptor
by `panzk-passkey-dfa-emit`, loaded under its dCBOR pin. Rust restates no variable numbering.

## 3. The chain

| # | link | where | state |
| --- | --- | --- | --- |
| P1 | handlers accept and the externalized run ends with `result = 0` ⟹ `Relation st` | `Chain.passkey_sound` | proved, for every shape satisfying the statement check |
| P1a | the program's steps are well formed (`run_sound`'s hypothesis) | `Chain.program_wf` | proved |
| P1b | the source program ending with `result = 0` ⟹ the relation, with the assertion extracted from memory at fixed lengths | `GlueSound.glue_sound` | proved |
| P1c | the automaton's answer ⟹ `clientDataOk`, given the prefix, a nonzero last byte and an origin of scalar values | `ClientDataDfa.cdjDfa_sound` | proved; the last two discharged by the glue and by `originCps_scalar` |
| P2 | the automaton descriptor satisfied ⟹ the automaton accepts its word | `cdjDescriptor_sound` | proved (for public `sym`; deferral is link 15 of `SEMANTIC_ZKVM.md` §9) |
| P3 | the ECDSA descriptor satisfied with the key and digest as public limbs ⟹ ECDSA verifies | `p256Ecdsa_sound` (dsig-v2) | proved there (for public limbs; deferral is link 15) |
| P4 | COSE template ⟺ ES256 key | `es256Key_iff` | proved |
| P5 | the emitted gate table satisfied, the statement on its input rows, `result = 0` and `ok = 1` on its output rows, and the handlers ⟹ `Relation st` | `Gates.passkey_sound_gates` (with `binary_mexec`, `externalize_wf` for every shape) | proved |
| P6 | handlers accept ⟸ Twist, the coprocessors and the wiring | `system.rs` | tested (teeth below), not proved |
| P7 | the handlers reading responses from the input rows and requests and stored values from the output rows (as the wiring ties them) accept exactly when the step-time handlers do | `Final.passkey_run_eq_runF`, `passkey_sound_final` | proved, for every shape (link 7 of §9, for this program) |
| P8 | spine, sumchecks, BitZ bridges, `BinPcs`, Fiat–Shamir | `SEMANTIC_ZKVM.md` §9 links 14–21 | as stated there |

Every theorem above prints only `propext`, `Classical.choice`, `Quot.sound`.

The test vectors check the composition on real bytes. `lean/PanZk/Passkey/Vectors.lean` holds
20 vectors from passkey-rs's software client and authenticator: three valid ones and seventeen
negatives that each break one check. Each vector carries a `#guard` that the relation fails
exactly the recorded check. `ProgramVectors.lean` runs the glue's source semantics with the real
automaton on every vector and finds that it accepts exactly the ones the relation accepts.

## 4. Negative tests

`crates/panzk-passkey/tests/passkey.rs`. Each negative test is a table with one thing wrong. The real
checks reject it: either the verifier rejects the proof, or the honest prover refuses to write
one. Checks with exactly that constraint group removed prove and accept it.

| forgery | rejected by | accepted without |
| --- | --- | --- |
| another RP ID in the statement | wiring | the 256 constants of `SHA-256(rpId)` |
| another challenge of the same length | wiring | the prefix constants |
| the prefix loads return the claimed challenge (the memory holds the real one) | Twist | the memory argument |
| UP clear; counter replayed (the glue's result forged to 0) | gate rows | the gate rows |
| one bit of the ECDSA ladder's witness flipped | ECDSA descriptor | the descriptor |
| key B's COSE_Key and commitment with key A's signature | wiring | the copies between COSE bytes and key limbs |
| a COSE_Key whose alg byte is not ES256's, under a commitment to it | wiring | the 8 pins of that byte |
| clientDataJSON = prefix + `,` (limited verification accepts it) | automaton | the automaton |
| a second origin padded to Chrome's length | automaton | the automaton |
| the automaton's word continued into JSON in its padding | wiring | the pins of those padding symbols |

The Lean side has its own negative checks: the weak automaton without reserved-key tracking accepts a
second `origin`, `"origin"` and a `topOrigin`, and the glue without its counter check
accepts `counter_replay` (`GlueSoundTooth.lean`).

## 5. Measurements

`RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-passkey --example passkey -- VECTOR 3`,
median of 3, with dsig's thread count set by `DSIG_THREADS`. Proof sizes are deterministic.
The timings come from shared boxes and are noisy. The bb2 run's log is on that box, under the
lane's directory, and the hbox runs' are the build queue's job outputs.

| | `valid` (132-byte clientDataJSON) | `valid_chrome_member` (241 bytes) |
| --- | --- | --- |
| proof | 5,969,674 bytes | 6,281,342 bytes |
| committed table | 2^24 bits | 2^24 bits |
| glue gates | 45,193 | 50,569 |
| prove, bb2 (EPYC-Milan, 32 threads, load ≈ 10, `2fffd96`) | 33.5 s | |
| prove, hbox (i9-12900 pinned to 16 threads, load 6 → 23, `43dfe85`), 1 / 4 / 32 threads | 115.5 / 63.9 / 42.0 s | 76.3 s (32 threads) |
| verify | 0.38–0.55 s | 0.81 s |
| peak RSS (`/usr/bin/time -v`) | 10.2–10.6 GiB | |

Prover by phase (`valid`, bb2): P-256 19.1 s, SHA-256 (7 blocks) 8.6 s, automaton 3.4 s, opening
0.84 s, witness 0.74 s, wiring 0.59 s, commit 0.12 s, glue 0.04 s, Twist 0.03 s. At one thread
(hbox) P-256 is 90.7 s of 115.5 s; it scales 2.9× to 32 threads, the SHA-256 blocks 1.8×.

Proof by part: P-256 2,738,856; SHA-256 2,070,174; opening 730,732; automaton 418,112; Twist
7,160; glue 2,680; wiring 1,960.

**Against our own earlier slice** (`SEMANTIC_ZKVM.md` §8, its EPYC run): the slice spends about
300 kB and most of its prover time per SHA-256 block. The passkey's seven blocks cost 296 kB
each, the same descriptor at the same price. The glue costs 2,680 bytes and 0.04 s, as the
slice's program did at 2,360 bytes. So the 45,193 gates of Pancake are nearly free, and what
remains is the prime-field coprocessors. P-256 is 57% of the prover and 46% of the proof. SHA-256
is 26% and 35%. The automaton, whose committed lookup multiplicities fill a 2^16-row table, is 10%
and 7%. All three run over `F_p` and cross to the bit table through BitZ bridges, which is where
the next work is, as §3.3 says: moving SHA-256 to `GF(2)` carry chains, and the automaton to a
binary lookup.

**With the XOR-AND SHA-256 backend** (`ShaBackend::XorAnd`, `SEMANTIC_ZKVM.md` §3.5; bb2,
32 threads, `76c9961`, median of 3): the seven blocks prove in 0.26 s instead of 8.71 s and take
22,120 bytes instead of 2,070,174; the whole proof is 3,894,124 bytes in 24.8 s (verify 366 ms),
of which P-256 is 18.9 s and 2,734,416 bytes. `tests/passkey.rs` runs its suite against either
backend (`PANZK_SHA_BACKEND`).

**Where P-256's cost is.** The P-256 coprocessor alone on a spine (`tests/ecdsa.rs`,
`honest_fixed_statement_proves`, hbox, `DSIG_THREADS=4`, three runs): its proof is 3,362,046
bytes, and the ECDSA part of it is 2,737,828. That part splits into the descriptor's PIOP (445,162
bytes), the evaluations of its committed columns as bits (1,427,040), and the BitZ bridges
(865,626). The PIOP alone (`prove_deferring`, without the bit evaluations or bridges) takes 1.5 to
6.0 s of the 35 to 72 s that the coprocessor takes on that loaded box. So five sixths of the
P-256 proof, and most of its prover time, is the adapter that moves an `F_p` descriptor's columns
onto the bit table, not the ECDSA relation. A binary P-256 is too far off to count on, so the
cheaper fix is fewer committed bit columns: the descriptor commits every limb as bits.

**P-256 variant A** (`ecdsa::Variant::A`, the pinned `p256_ecdsa_a` with `p256EcdsaA_sound`: byte
limbs, `ec` range-checked by pulls into a 256-row table, products folded by the Solinas matrix,
`Q` pulled from `key`, so only `key` and `fin` defer public columns). Its committed cells are
341,980 against 1,882,444. On the spine it loses today: measured by `p256-descriptor` on the
P-256 coprocessor alone at dsig-v2 `c85f60d` (bytes exact), the table halves (`2^24` to `2^23`
bits) but the proof grows from 3,362,046 to 4,186,144 bytes. The ECDSA PIOP part grows from
445,162 to 1,092,736 bytes because the non-hiding LogUp sends four `Ext5` values per bus term per
layer and A has 548 bus terms. Folding the term index into the fraction tree, in progress there, is
the change under which A should win. The passkey keeps the 13-bit default; `examples/passkey.rs`
and `tests/passkey.rs` select A with an argument or `PANZK_P256=a`. The whole passkey proof with
each variant is queued on a build box.

## 6. Open, in order of what it would take

1. Zero knowledge: run on the hiding spine, and supply zero-knowledge modes for Twist, the
   `prove_deferring` coprocessors and the automaton.
2. P6, the handlers from Twist, the coprocessors and the wiring, in Lean. This is the spine-level
   part of the chain, shared with the slice.
3. Completeness, which is today a range of shapes. The program is emitted per clientDataJSON
   length and prefix length: two shapes have artifacts (132 and 241 bytes with the 131-byte
   prefix of the vectors' challenge and origin). The parts that would widen it:
   - authData only of exactly 37 bytes (no extensions);
   - top-level members of the client data past the fourth nest at most one level;
   - only ES256 keys, as the 5-entry COSE map.

## 7. Zero knowledge: the design and what is built

A zero-knowledge passkey proof is one whose transcript a simulator produces from the statement
alone. Today's proof is not one, and `tests/hiding.rs` shows it: an ECDSA signature `(r, s)` and
its twin `(r, n - s)` are two witnesses of one statement, the spine commits the table with no
randomness, and a distinguisher holding both twins recomputes both commitments and names the one
in the proof, which is whether `s` is above `n / 2`. The proving test
(`todays_proof_reveals_whether_s_is_high`) passed on a build box at `fe6788b`: for each twin the
distinguisher named the one the proof was made from (126 s for both proofs, peak RSS 10.9 GB).

**The binary half, built.** Everything but P-256 is one circuit of AND rows with XOR operands
(`crates/panzk-passkey/src/vole.rs`):

| part | rows | soundness |
| --- | --- | --- |
| the glue, its gate table lowered (`panzk-passkey-emit xorand`) | 30,793 | `binary_compile_sound_xorand` |
| SHA-256, one compression per block (7 blocks) | 7 × 23,296 | `sha256_xorand_sound` |
| the automaton on the clientDataJSON (`cdjCircuit`) | 138,996 | `cdjCircuit_sound`, through `dfaCircuit_sound` |

The automaton circuit keeps the state one-hot over the 252 states that are not the rejecting
sink, decodes each byte into 256 minterms (255 AND rows), forms the 51 byte classes as linear
rows, and spends one AND row per pair of states some class connects (747 per byte). Acceptance
after the zero padding is a linear form of the last state. `dfaCircuit_sound` is proved once for
every automaton over bytes with an absorbing sink, so no automaton table is evaluated in the
kernel.

There is no RAM argument: the glue is oblivious, the schedule fixes every event's cell, and
claims pin each request to its address. The builder replays the schedule over XOR forms, and
each load and each byte a call reads is claimed equal to its cell's form at that event.
`tests/vole.rs` checks the half on every vector of an emitted shape. It accepts exactly the
vectors whose failing checks are all the signature (`tampered_signature`, `swapped_key`),
because P-256 is not in it.

Proved by VOLE-in-the-head (`panzk-voleith`), at `afbc734` on a 24-core box under load 42
(times indicative; sizes exact). The FAEST sets are 128-bit classical; the QROM sets
(`GF(2^320)` MAC field, `n_Delta = 250`) are `panzk-voleith`'s answer to the QROM bar.

| shape | committed wires | FAEST-128s | FAEST-128f | QROM-s | QROM-f |
| --- | --- | --- | --- | --- | --- |
| 132 bytes | 327,454 | 454,498 B, 0.72 / 0.74 s | 701,262 B, 0.35 / 0.29 s | 914,752 B, 1.24 / 1.24 s | 1,368,062 B, 0.49 / 0.45 s |
| 241 bytes | 465,630 | 644,570 B, 1.09 / 0.97 s | 995,014 B, 0.43 / 0.43 s | 1,294,904 B, 1.74 / 1.67 s | 1,938,294 B, 0.75 / 0.58 s |

(prove / verify.) Peak RSS 206 to 292 MB. `tests/vole_zk.rs` gives a distinguisher the verifier's whole view
(`Delta`, every key, `chi`) and two valid counters (43 and 44): against the variant that sends
the Quicksilver sum unmasked it names the counter, and against the real protocol it names
neither.

**P-256 and the link.** P-256's key `(x, y)` and digest `e` are secret, and they are bits of the
binary half: `VoleSystem::instance` gives the 768 of them as forms. The link is a MAC after Frigo
and shelat (ePrint 2024/2010, Protocol 3.8). Both proofs commit `x`, `y`, `e` and masks; challenges
drawn after both commitments give, per repetition `r`, six `a_{r,j} ∈ GF(2^128)`; the prover
reveals `m_r = sum_j a_{r,j} X_j + b_r` over the six 128-bit blocks `X_j`.

* Algebra, proved (`lean/PanZk/Passkey/MacLink.lean`): binding per repetition
  (`mac_change_one`, probability `1/|F|`), hiding (`mac_hiding`), and the parity fact the `F_p`
  side computes each bit with (`parity_eq_xor`). Three repetitions (`mac::REPS`), because the
  link challenge is a Fiat-Shamir round of its own and one 128-bit MAC (`2^-128` per query) is
  below the QROM sets' `2^-265`; three give `2^-384`. Their independence is not formalised.
* The VOLE side, built (`mac.rs`, `VoleSystem::prove_linked` / `verify_linked`, on
  `panzk-voleith`'s late claims): 384 mask wires; each MAC bit is a `GF(2)`-linear form of
  committed wires, checked as a late claim. `tests/vole_link.rs`: the revealed MACs are those of
  the assertion's own key and digest, and the MACs of another key, of a digest one bit off, one
  bit off in any repetition, or under another external commitment are rejected.
* The `F_p` side, built standalone (dsig-v2 `lean/Dsig/Emit/P256/Link.lean`, `link_sound`; Rust
  witness and tests in `dsig-realcrypto`). dsig-v2's descriptors can now bind columns after a
  challenge (`second_phase`, `piop_sound_phase2`, a two-phase hiding prover and verifier). The link
  is one eval check per repetition, the integer identity `sum_j A_{r,j} X_j + B_r - M_r - g T_r -
  2 Q_r = 0` with `g = Z^128 + Z^7 + Z^2 + Z + 1`, checked by the prover's weighted sumcheck so the
  products are never committed; `x` is one committed bit column of 768, tied to the committed
  byte limbs of `qx ‖ qy ‖ e` by a second eval check. `link_sound`: a satisfying witness reveals
  exactly the MAC of the blocks the limbs spell. 5,632 committed cells at both one and three
  repetitions; as a separate hiding proof about 560 KB, almost all of it its two openings. Open:
  composing it into variant A's proof at the limb equality (it must share A's openings to cost
  little; `p256-descriptor`'s committed-key option and hook have not landed), and the hiding
  verifier's Lean model, which still refuses eval checks, so the hiding-mode soundness of the link
  is shown by the Rust tests only. Variant B' needs the key public and so does not fit a
  zero-knowledge proof.

The other route, everything on the hiding spine, needs a zero-knowledge prime-field coprocessor
(`prove_zk` with deferred columns and zero-knowledge BitZ bridges) instead of the link.

**The binary half on both backends, measured.** `examples/binary_zk_spine.rs` proves the same
rows on the hiding spine (`XorAndZkCo` and `WiringZk`, each claim as a linear row the wiring
fixes), at `065eebf` on the same box; the VOLE-in-the-head columns are the `afbc734` run above
(the same rows and the same box, load about 40, so the times are indicative and the sizes exact):

| shape | hiding spine | VOLE FAEST-128s | VOLE QROM-s |
| --- | --- | --- | --- |
| 132 bytes | 1,124,490 B (opening 1,115,450), prove 2.3 s, verify 0.54 s | 454,498 B, 0.72 / 0.74 s | 914,752 B, 1.24 / 1.24 s |
| 241 bytes | 1,125,120 B (opening 1,116,080), prove 2.6 s, verify 0.45 s | 644,570 B, 1.09 / 0.97 s | 1,294,904 B, 1.74 / 1.67 s |

The spine's proof is almost all its hiding opening, the same for both shapes because both fit
one `2^20`-bit segment. VOLE-in-the-head grows with the committed wires. Against the classical
FAEST sets VOLE-in-the-head is smaller and faster at both shapes. Against its QROM-s set, the
level of the spine's `qrom_128` commitment, it is smaller at 132 bytes and larger at 241: the
crossover lies between these two shapes (two points; the curve between them is not measured).
