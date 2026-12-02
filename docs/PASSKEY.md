# A passkey assertion verifier on the semantic zkVM

The first application of the semantic zkVM (`docs/SEMANTIC_ZKVM.md`): a proof that a WebAuthn
assertion passes a relying party's checks, built the way the human's design asks. The glue logic
is a Pancake program; every heavy step is a coprocessor on the same committed bit table.

**State in one line.** The composed zero-knowledge passkey verifier ([`ZkPasskeySystem`](../crates/panzk-passkey/src/zk_passkey.rs))
is built and verified end-to-end: a prefix-folded VOLE-in-the-head binary half (`VoleSystem`:
lowered Pancake glue, SHA-256, and reachability-pruned `clientDataJSON` DFA for any valid origin
and `1 <= prefix_len < cdj_len <= 256`) linked across only the 768 interface bits `(qx, qy, e)` by
a 3-repetition `GF(2^128)` Frigo–shelat MAC to the hiding WHIR `p256_ecdsa_a_linked` proof
(§7: `1,278 KB` total / `323 KB` VOLE half under `qrom-s`, `9.6 s` warm prove, `510 ms` verify,
`907 MiB` peak RSS, twin distinguisher advantage `0`). The legacy non-hiding spine (`System`,
§§2–5) remains documented below for comparison.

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
| P7a | prefix-folded `clientDataJSON` suffix XOR-AND DFA soundness for any valid WebAuthn origin and `1 ≤ prefixLen < cdjLen ≤ 256` | `DfaXorAnd.dfaCircuitPrefixFolded_sound`, `ZkPasskeySound.cdjSuffixCircuit_sound` | proved |
| P7b | 3-repetition `GF(2^128)` MAC link binding (`2^-384 ≤ 2^-265`) and 3-mask joint HVZK bijection + exact counting | `MacLink.mac_reps_sound`, `mac_passkey_reps_sound`, `mac_reps_hiding`, `mac_reps_hiding_count` | proved |
| P7c | composed `ZkPasskeySystem` soundness (`BinaryHalfHolds` + `PrimeHalfHolds` + 768-bit `MacLink` ⟹ `Relation st`) and composed RBR soundness taking deployed `qromS` (`B = 265`, `REPS = 3`, `BinExt320`) directly as an input | `ZkPasskeySound.zk_passkey_sound`, `zk_passkey_rbr_sound`, `zk_passkey_rbr_sound_qromS`, `zk_passkey_mac_hvzk` | proved |
| P7d | concrete `BinExt320` (`GF(2^320)`) field/embedding injectivity (`hemb`) and `VoleHash` key-vector extension linearity + `2^-(320 r)` universality (`hadd`, `hsmul`, `huniv`) discharging `VoleQsRbr` hypotheses | `BinExtVole.embBinExt320_inj`, `voleHashExt_add`, `voleHashExt_smul`, `voleHashExt_tensor_eq`, `voleHashExt_univ`, `VoleQsRbr.kos_round_voleHash_qromS` | proved |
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

1. Formal soundness links still open:
   - P6, the handlers from Twist, the coprocessors and the wiring, in Lean (shared with the slice),
     plus connecting Rust's `GF(2)` constant-propagation pass (`glue_gen::simplify_circuit_with_fixed`)
     to `PanZk.Passkey.Program` and `DfaXorAnd.dfaCircuitFrom` (prefix-folded suffix DFA soundness
     itself is now proved in `DfaXorAndSound.lean` / `ZkPasskeySound.lean`, and `glue_gen.rs` is
     cross-checked against Lean-emitted artifacts and `cdj_dfa.dsig.cbor`);
   - the hiding verifier's Lean model for `eval_checks` and two-phase descriptors (`p256_ecdsa_a_linked`
     is tested end-to-end in Rust, while its hiding-mode eval-check soundness awaits the Lean model);
   - the proof-system / RO / Fiat–Shamir links (P8). Note that multi-repetition (`REPS = 3`) MAC
     independence (`MacLink.mac_reps_sound`, `2^-384 ≤ 2^-265`), joint 3-mask HVZK
     (`mac_reps_hiding`), composed `ZkPasskeySystem` RBR soundness with deployed `qromS`
     (`ZkPasskeySound.zk_passkey_rbr_sound_qromS`), and concrete `BinExt320` + `VoleHash`
     embedding/universality hypotheses (`BinExtVole`, `VoleQsRbr`) are now mechanized in Lean.
2. Further proof-size and RSS reduction on the prime-field half: the binary VOLE half is now
   `323,409 B` (`qrom-s`) / `158,835 B` (`faest-128s`), whereas `p256_ecdsa_a_linked` still accounts
   for `~955 KB` of the `~1.25 MiB` total proof and drives peak RSS to `~907 MiB` (and ~53 s of
   one-time first-proof WHIR/PIOP table initialization before warm proving drops to `~9.6 s`).
3. Statement generality beyond the current WebAuthn L3 subset (arbitrary origins and
   `1 <= prefix_len < cdj_len <= 256` are now supported dynamically):
   - `authData` longer than 37 bytes (extensions);
   - top-level members of `clientDataJSON` past the fourth nested more than one level;
   - key types other than ES256 as the 5-entry COSE map.

## 7. Zero knowledge: the composed proof (`ZkPasskeySystem`)

A zero-knowledge passkey proof is one whose transcript a simulator produces from the statement
alone. The legacy spine proof (§§2–5) failed that bar: an ECDSA signature `(r, s)` and its twin
`(r, n - s)` are two witnesses of one statement, the spine commits the bit table deterministically,
and a commitment-replay distinguisher holding both twins identified whether `s > n / 2` with
advantage `1`.

`ZkPasskeySystem` (`crates/panzk-passkey/src/zk_passkey.rs`, runnable via `examples/zk_passkey.rs`)
closes that gap by composing two zero-knowledge halves across a 768-bit interface-only MAC link:

1. **Prefix-folded binary half (`VoleSystem`, `crates/panzk-passkey/src/vole.rs` + `glue_gen.rs`).**
   Everything outside P-256 is compiled into one `GF(2)` XOR-AND circuit proved by VOLE-in-the-head
   (`panzk-voleith`):
   - the glue program lowered to XOR-AND rows (`glue_gen::generate_lowered_glue`) for any valid
     `(cdj_len, prefix_len)` with `1 <= prefix_len < cdj_len <= 256` (matching the Lean-emitted
     `132/131` and `241/131` schedules byte for byte);
   - SHA-256 compression circuits (`sha256_xorand_sound`), skipping full public prefix blocks of
     `clientDataJSON` whose chaining state is fixed by the statement;
   - the reachability-pruned `clientDataJSON` suffix DFA (`glue_gen::build_cdj_xorand_after_prefix`)
     derived directly from the Lean-pinned `cdj_dfa.dsig.cbor` transition table starting from the
     deterministic state after `stmt.prefix()`, followed by `GF(2)` constant propagation over
     unconditionally fixed public inputs (`glue_gen::simplify_circuit_with_fixed`).
   There is no RAM argument: the glue is oblivious, and static schedule replay routes every load
   and coprocessor byte directly over XOR forms. Compared to the earlier unpruned circuit
   (`914,752 B` at 132 B under `qrom-s`), prefix folding and reachability pruning cut the VOLE half
   nearly 3× to `323,409 B` (`158,835 B` under `faest-128s`).
2. **Prime-field P-256 + MAC link (`EcdsaLinkedCircuit`, `p256_ecdsa_a_linked` in `dsig-v2`).**
   A single two-phase hiding WHIR PIOP proves FIPS 186-5 P-256 ECDSA verification over committed
   `(qx, qy, e)` (zero Phase-1 public columns) together with the 3-repetition `GF(2^128)`
   Frigo–shelat MAC link (`lean/Dsig/Emit/P256/Link.lean`, `link_sound`, composed into variant A
   with shared range pull).
3. **Interface-only 3-repetition `GF(2^128)` MAC link (`crates/panzk-passkey/src/mac.rs`).**
   Only the 768 interface bits `X = (qx, qy, e)` cross between the binary and prime-field proofs
   (never P-256's internal witness cells). Both halves commit `X` and the same fresh random 384-bit
   mask `b = [u128; 3]`, P-256 absorbs the binary VOLE commitment before squeezing its joint Phase-2
   challenge `c`, both halves derive the exact same 3×6 `GF(2^128)` challenges `a` via 400-bit
   `TurboSHAKE256` (`panzk-passkey/mac/v2`, `DOMAIN_IDEAL_ORACLE`), and both check the revealed
   one-time-padded MACs `m_r = sum_j a_{r,j} X_j + b_r` (48 bytes; algebra proved in
   `lean/PanZk/Passkey/MacLink.lean`: `mac_change_one`, `mac_hiding`, `mac_reps_sound`,
   `mac_passkey_reps_sound`, `mac_reps_hiding`, `mac_reps_hiding_count`, `parity_eq_xor`, and
   composed into `ZkPasskeySound.zk_passkey_sound` / `zk_passkey_rbr_sound_qromS`).
   - Hardening verified in `panzk-voleith` and `panzk-passkey`: `linked_commitment` and
     `link_challenge` validate `params.check_linked` and `check_shapes` before hashing into
     `chall1` / `commitment_digest`; `ZkPasskeySystem` enforces `LINK_RBR_BITS = 304` (minimum of
     the `2^-384` 3-rep MAC bound and the `p^5 > 2^304` `Ext5` Phase-2 challenge domain, both
     above `265`), compile-time `EcdsaLinkedCircuit::REPS == mac::REPS`, and `Zeroizing` cleanup
     of prover seeds, MAC masks, and `VoleLinked` witness bits (`tests/linked.rs`, `tests/vole_link.rs`).

**Hiding and soundness tests (`crates/panzk-passkey/tests/hiding.rs`).**
`the_twin_signature_is_a_second_witness` confirms both `(r, s)` and `(r, n - s)` satisfy the
wiring and that `p256_ecdsa_a_linked` exposes `0` Phase-1 public columns.
`zk_passkey_hides_whether_s_is_high_and_supports_arbitrary_origins` proves and verifies both twins,
confirms the commitment-replay distinguisher (`vole_com`, `macs`, `batch_commit`, `psi_commit`,
`phase2.commit`) has advantage **`0`** on both low-`s` and high-`s` twins, verifies soundness teeth
(tampering with a MAC bit, splicing VOLE and P-256 halves across proofs, changing `key_commitment`,
or changing `origin` all fail), and proves/verifies a custom origin
(`https://custom-passkey-origin.example.org`, `cdj_len = 178`) end-to-end (`vole = 362,988 B`,
`p256 = 957,531 B`, `mac = 48 B`, `total = 1,320,567 B`). `tests/vole_zk.rs`, `tests/vole_link.rs`,
`tests/vole.rs`, `tests/cdj_xorand.rs`, and `glue_gen::tests` cover the binary half and dynamic
lowering independently.

**Measured end-to-end (`examples/zk_passkey.rs`).**
Run with `RUSTFLAGS='-C target-cpu=native' cargo run --release -p panzk-passkey --example zk_passkey -- VECTOR PARAMS 3`
against `dsig-v2 @ 45c12b76` on a 32-core EPYC Linux machine (32 threads, load 6.9–16.7). Note that
the first proof in a fresh process pays ~53 s of one-time WHIR/PIOP table initialization (`61.8–66.5 s`
cold); steady-state warm prove times (`run 2–3`) are `9.3–9.9 s`. Exact proof sizes vary by a few
kilobytes across random seeds due to WHIR Merkle decommitment deduplication.

| vector (cdj len) | params | VOLE half | P-256 hiding WHIR | MAC | total proof | warm prove | verify | peak RSS (`/usr/bin/time -v`) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `valid` (132 B) | `qrom-s` | 323,409 B | 954,811–957,307 B | 48 B | 1,278,268–1,280,764 B (1,249 KiB) | 9.55–9.64 s | 509–511 ms | 907 MiB (928,560 KiB) |
| `valid` (132 B) | `qrom-f` | 481,039 B | 953,659 B | 48 B | 1,434,746 B (1,401 KiB) | — (62.6 s cold) | 225 ms | 902 MiB (924,044 KiB) |
| `valid` (132 B) | `faest-128s` | 158,835 B | 954,283–957,531 B | 48 B | 1,113,166–1,116,414 B (1,088 KiB) | 9.26–9.33 s | 269–274 ms | 900 MiB (921,260 KiB) |
| `valid` (132 B) | `faest-128f` | 244,319 B | 954,651 B | 48 B | 1,199,018 B (1,171 KiB) | — (62.2 s cold) | 190 ms | 899 MiB (920,956 KiB) |
| `valid_chrome_member` (241 B) | `qrom-s` | 640,202 B | 954,451–955,867 B | 48 B | 1,594,701–1,596,117 B (1,558 KiB) | 9.85–9.87 s | 877–891 ms | 958 MiB (980,832 KiB) |
| `valid_chrome_member` (241 B) | `faest-128s` | 317,228 B | 956,443 B | 48 B | 1,273,719 B (1,244 KiB) | — (66.5 s cold) | 438 ms | 951 MiB (973,948 KiB) |

Compared against the legacy non-hiding spine (`valid`: `5,969,674 B`, `33.5 s` prove, `10.2–10.6 GiB`
peak RSS), `ZkPasskeySystem` (`qrom-s`) delivers full zero-knowledge hiding while cutting total
proof size **4.7×** (`1.25 MiB`, with the binary VOLE half alone at `323 KB`), warm proving time
**3.5×** (`9.6 s`), and peak RSS **11.5×** (`907 MiB`).
