# Zero-knowledge WebAuthn assertions

`ZkPasskeySystem` proves that a WebAuthn assertion for a public challenge and origin was signed
by the ES256 credential behind a public key commitment. The signature, credential public key,
blinding bytes, authenticator data and client data are private. The relying party supplies the RP
ID, challenge, origin, stored counter, UV policy, commitment and client data length. The
`Statement` also fixes the base address used by the program. [Rust API](../crates/panzk-passkey/src/zk_passkey.rs) · [Lean relation](../lean/PanZk/Passkey/Relation.lean)

## Construction

Two security profiles ship side-by-side. `Standard128` is the default of every unsuffixed `prove_*` /
`verify_*` entry point and of `PasskeyProfile::default()`; the 80-bit tier is reached only by name
(`*_everyday80` or an explicit `*_with_profile`):

- **`PasskeyProfile::Everyday80` (opt-in):** `>= 80`-bit QROM (`[CDHZ25]` at `t = 2^40`) and
  `>= 104`-bit classical ROM at `t = 2^64`, using `32 B` (`256`-bit) TurboSHAKE256 Merkle trees and base-field
  `F_{p_256}` Circle-BaseFold scalars.
- **`PasskeyProfile::Standard128` (`QROM-128`, default):** `128`-bit `[CDHZ25]` QROM at `t = 2^64`, using
  `50 B` (`400`-bit) TurboSHAKE256 Merkle trees, `F_{p_256^2}` Circle-BaseFold scalars, and
  refereed `[BCIKS20]` Thm 1.5 Johnson list decoding on the circle side plus unique decoding
  (`rho = 1/8`, `delta = 7/16`) on the binary side.

The QROM figures credit half the proof-of-work grinding bits against a quantum adversary (Grover)
and the classical figures all of them, on both halves (`dsig-v2/lean/Dsig/Crypto/CircleP256.lean`
for the circle side: `Standard128` opens 104 queries standalone and 64 linked, the linked
opening at rate `1/256`). They are the
proof's own soundness against a quantum attacker, who cannot get a false statement accepted. They
do not make the passkey post-quantum: ES256 (P-256) is classical, a quantum adversary recovers the
credential's signing key from its public key, and the proof adds no post-quantum security to what
that signature vouches for (see "A bundle is the classical leg only" below).

Both halves commit the same 768 interface bits `(qx, qy, e)` and three random 128-bit masks
concurrently when multiple threads are enabled, bind the binary commitment root into the
sidecar's transcript before squeezing a 40-byte (`320`-bit) joint `link_challenge`, derive
3×6 `GF(2^128)` MAC challenges via `panzk-passkey/mac/v2`, and check the three revealed
one-time-padded MACs:

1. **P-256 half (`dsig-sidecar`'s linked mode, `P256Linked` / `P256LinkedProof`, magic `PL02`):**
   the circuit is authored and proved in Lean (`Dsig.Sidecar.P256.circuit`, `p256Sidecar_sound`:
   `e*G + r*Q - s*R = O` by the complete Renes–Costello–Batina formulas, canonical `< p_256` and
   `< n` checks in the circuit's layers) and emitted by `lake exe sidecar-emit`; the sidecar proves
   it by Zero-Knowledge Quad-GKR over `C(F_{p_256})` (`v_2(p_256 + 1) = 96`, twin-coset DIF
   Circle-FFT) with a multiplicative sign-encoded (`sigma(x) = 1 - 2x`) 3-rep `GF(2^128)` `MacLink`
   with zero Phase-2 commitment, and opens with one-round interleaved hiding Circle-BaseFold. The
   linked proof of one signature is 80,983 B at `Everyday80` and 156,121 B at `Standard128`
   (one seed; the paths of another differ by some hundred bytes). The earlier `F_p` constructions (the `Fp61` linked descriptor `p256_ecdsa_a_linked`
   with its WHIR and `Ring71`-tail openings, and the hand-written circle circuit) are deleted.
2. **Binary half (Unified `GF(2^64)` Binary Spine, `ZkSpinePasskeyProof`, magic `ZKP2`):** commits
   the wire-deduplicated Pancake glue, the SHA-256 compressions, and the `clientDataJSON` DFA on
   `dsig-spine`'s single-tree `GF(2^64)` `ZK-Ligero` + Frigo–shelat (`ePrint 2026/2770`) Trace
   Bit-Packing PCS (`rho = 1/8` unique decoding), running `XorAndZkCo` plus one batched linear
   coprocessor (`PasskeyLinearCo`) that checks fixed statement bits, output claims, and all 384
   `GF(2^128)` `MacLink` forms in one masked degree-2 sumcheck. It is the only engine: the
   VOLE-in-the-head mode (`ZkPasskeyProof`, magic `ZKV2`) was removed.

The implemented subset supports ES256 keys, 37-byte authenticator data, and
`1 <= prefix_len < cdj_len <= 512` (no WebAuthn extensions or cross-origin assertions). The bound is
`cdjMaxLen` in `lean/PanZk/Passkey/ClientDataDfa.lean` and `MAX_CDJ_LEN` in `glue_gen.rs`: the pinned
`cdj_dfa.dsig.cbor` is `cdjDescriptor 9`, the automaton on 512 symbols. Real assertions need it: Chrome adds a
random `other_keys_can_be_added_here` member that takes a localhost assertion from 135 to 244 bytes, and
Android and cross-origin assertions run to about 450.
[Binary circuit](../crates/panzk-passkey/src/binary_half.rs) · [P-256 circuit Lean](../../dsig-v2/lean/Dsig/Sidecar/P256.lean) · [circle schedules Lean](../../dsig-v2/lean/Dsig/Crypto/CircleP256.lean) · [Regression tests](../crates/panzk-passkey/tests/hiding.rs)

## Proof size and cost

Measurements use the 132-byte `valid` vector on 32-core Linux AMD EPYC-Milan (`DSIG_THREADS=32`,
`--release`, `RUSTFLAGS='-C target-cpu=native'`). Each row runs in a fresh process; Peak RSS is
measured via `/usr/bin/time -v` across setup, proving (2 runs), wire roundtrip, and verification.
Sizes are exact canonical wire lengths (`to_bytes().len()`).

| Build / Backend | Profile | Binary Half (B) | P-256 Half (B) | Total Proof (B) | Warm Prove | Verify | Peak RSS (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Legacy `Fp61` split WHIR | `qrom-s` (`QROM-128`) | 323,409 | 954,811–957,307 | 1,278,268–1,280,764 | 9.99 s | 656–713 ms | 932 |
| Legacy `Fp61` staggered WHIR (`cf2b6f1`) | `qrom-s` (`QROM-128`) | 323,409 | 787,100–787,420 | 1,110,557–1,110,877 | 10.58–11.12 s | 492–503 ms | 1,670 |
| Legacy `Fp61` WHIR+`Ring71` (`17c840e`) | `qrom-s` (`tau=14`, heuristic tail) | 199,235 | 292,636–293,145 | 491,919–492,428 | 7.41–7.59 s | 1,718–1,976 ms | 3,376 |
| Unified Binary Spine + hand-written circle P-256 | `Everyday80` (opt-in) | 114,846 | 81,677 | 196,580 (`192.0 KiB`) | 513.6 ms | 129.5 ms | 264 |
| Unified Binary Spine + hand-written circle P-256 | `Standard128` (`QROM-128`) | 175,622–177,022 | 157,153–158,753 | 334,232–335,382 (`326.4–327.5 KiB`) | 599.0 ms | 191.7–197.7 ms | 307 |
| **Binary Spine + sidecar linked P-256 (Lean-emitted circuit)** | **`Everyday80` (opt-in)** | **75,388** | **81,239** | **156,684** (`153.0 KiB`) | — | — | — |
| **Binary Spine + sidecar linked P-256 (Lean-emitted circuit)** | **`Standard128` (`QROM-128`)** | **106,428** | **156,221** | **262,706** (`256.5 KiB`) | — | — | — |

The two bold rows are the current construction: the P-256 half is the Lean-emitted circuit in the
sidecar's linked mode (2329569fb, 17b6a1a33). Sizes only, from `panzk-passkey`'s `proof_budget` test on
2026-12-26 (`docs/notes/proof-size-accounting.md` has where the bytes go;
`valid` vector, `clientDataJSON` 132 B; each total is the two halves, 48 B of MACs and 9 B of framing). At `Standard128` the
`valid_uv_required` vector is 265,092 B and `valid_chrome_member` (`clientDataJSON` 241 B) is
292,666 B. The rows above them are the hand-written circle circuit. The two hand-written unified rows' sizes were measured on 2026-12-12 (four seeds at `Standard128`, one at
`Everyday80`), after the ZK-Ligero leaf salts and query counts, the ZK-Ligero opening's committing
only the rows that hold payload, and the linked `Standard128` circle opening's move to rate `1/256`
(64 queries, `m = 24`). Their prove, verify and RSS columns are the earlier EPYC measurements, and
the browser table below predates all three. On a loaded Apple-silicon Mac (`DSIG_THREADS=1`, test
profile at `opt-level = 3`) the rate-`1/256` circle opening raised one `Standard128` proof from
0.36–0.59 s to 0.57–1.24 s and the process's peak RSS from 275 MB to 474 MB: its `2^21`-point circle
domain tables and codeword are four times the rate-`1/64` ones.

**Budget.** `STANDARD128_PROOF_BUDGET_BYTES` is 300 KiB (`307,200 B`). Every vector of the current
construction is inside it: 262,706 B for `valid` and 292,666 B for `valid_chrome_member` at
`Standard128`, 156,684 B for `valid` at `Everyday80`. The hand-written construction's `Standard128` row
was over it by `27,032–28,182 B`. `tests/proof_budget.rs` asserts a
`338,000 B` ceiling that may only be lowered (`scripts/fast_gate.sh` runs it), and carries the 300 KiB assertion as an ignored test
(`cargo test --release -p panzk-passkey --test proof_budget -- --ignored`).

Fresh-process `ZkPasskeySystem::new` setup (circuit construction and wire deduplication, no
embedded `Fp61` descriptor cache loading) runs in `324–393 ms`.

Standalone `dsig-sidecar` P-256 ECDSA (one signature, without `MacLink`), the bytes of 2026-12-26 and the
times, which are indicative, of persvati at load 43-64 at 17b6a1a33: `Everyday80` `68,554 B`, prove `22-23 ms`, verify
`15 ms`; `Standard128` (`QROM-128`) `126,734 B`, prove `52 ms`, verify `31 ms`. Linked: `80,983 B` /
`156,121 B`, prove `36-37 ms` / `216-219 ms`, verify `17 ms` / `35-37 ms`.

## In the browser (`wasm32`, `+simd128`)

[`crates/panzk-passkey-wasm`](../crates/panzk-passkey-wasm) compiles the same prover and verifier to
`docs/panzk_passkey.wasm` (`scripts/build_passkey_wasm.sh`, no imports, no JavaScript cryptography). The wasm is
not in Git: `scripts/emit-all panzk/passkey-wasm` builds it (`scripts/artifacts.tsv`).
[`docs/studio.js`](studio.js) calls `navigator.credentials.create()` and `.get()`, and a Web Worker
([`docs/passkey_worker.js`](passkey_worker.js)) feeds the authenticator's DER ES256 signature, `authenticatorData` and
`clientDataJSON` to `prove_webauthn_assertion`, then to `verify_webauthn_proof`. The 32-byte seed is
`crypto.getRandomValues`; there is one thread, so every `par` call site runs sequentially.

[`validation/passkey_wasm_playwright.mjs`](../validation/passkey_wasm_playwright.mjs) drives it in headless Chromium
with a CDP virtual CTAP2 authenticator, served from `127.0.0.1` (`localhost` mapped to it, since RP IDs cannot be IP
addresses). Measured on an Apple-silicon laptop, 3 runs per tier, `RUNS=3`:

| Tier | `clientDataJSON` | Prove | Verify | Proof |
|---|---|---|---|---|
| `Everyday80` | 135 B | `3.80–3.94 s` | `0.68 s` | `193.5–193.9 KB` |
| `Everyday80` | 244 B (Chrome's extra member; first run, cold) | `7.20 s` | `1.19 s` | `219.5 KB` |
| `Standard128` | 135 B | `4.75–4.93 s` | `0.81 s` | `328.1–328.9 KB` |

Tampering with one proof bit or one challenge bit is rejected in both tiers, and a proof made in WebAssembly verifies
under the native verifier. `cargo test --release -p panzk-passkey-wasm --test webauthn` proves real ES256 assertions of
195, 300, 450 and 512 bytes natively, and refuses 513.

### One-tap `WebAuthn prf` snapshot vault, `DRGDEL02` delegation bundles & Lean mechanization

- **Mechanized delegation & hiding (`lean/PanZk/Passkey/Delegation.lean`, `0 sorry`, `0 native_decide`):**
  `passkey_channel_delegation_sound` and `passkey_channel_delegation_rbr_sound_qromS` prove that verifying
  `ZkPasskeySystem` on `challenge = SHA-256("DRGCHN/PASSKEY-DELEGATE/v2" || pk_chan || epoch_le8 || channel_id || spend_cap_le8 || expiry_epoch_le8)`
  together with a `184 B` `DRGTAB01` (`DVCH0001` PayWord) `TabVoucherBinding` binds `(tab_id, allowance_id, tick <= max_ticks,
  preimage, chain_id, pay_root, max_ticks * unit_price <= spend_cap)` and `epoch <= expiry_epoch` to the ES256 credential
  behind the per-channel salted `pk_commit`. The scope is the Authmesh grant of
  `lean/PanZk/Passkey/DelegationGrant.lean` (root the passkey, holder the channel key, the channel's object, spending,
  `[0, spend_cap)`, until `expiry_epoch`), and the verifier decides it with `dregg-authmesh`'s linked `live` and
  `spend_admits` (`admitsSpend_iff`); the voucher's escrow is the channel's on all 32 bytes, since the address is its
  own 50-byte Authmesh object name (`channelTarget_inj`). It also proves `base64url` and `clientDataOk` challenge uniqueness (cross-context
  assertion reuse reduces to a 114-byte SHA-256 collision), establishes Solana legacy/`v0` transaction non-confusion, and
  proves non-vacuous salted-commitment witness-indistinguishability (`salted_commitment_witness_indistinguishable`,
  `salted_commitment_exact_count_wi`, `channel_salted_cross_channel_unlinkable`) plus HVZK on the `768`-bit `MacLink`
  interface (`delegation_cross_channel_mac_hvzk`).
- **Versioned `DRGSNAP1` encrypted session snapshots (`crates/panzk-passkey-wasm/src/chan.rs`):**
  `HKDF-SHA256` derives domain-separated `vault_key`, `wrap_key`, `kv_index_key`, and `latch_key` from the 32-byte `prf`
  secret, and `HKDF-SHA256(tab_id, sk_chan, "DRGTAB/PAYSEED/v1" || chain_id)` derives each tab's PayWord seed inside WASM
  linear memory. `DRGSNAP1` seals the latest monotonic `DRGTAB01` `176 B` `TabCheckpoint`
  `(tab_id, allowance_id, chain_id, pay_root, max_ticks, tick, unit_price, preimage)` (enforcing anti-rollback and
  `QSAGBLT1`-style latch verification on restore), private `Q8.7` residual-steering vectors, and blinded
  `HMAC-SHA256(kv_index_key, "DRGCHN/KV-PREFIX/v1" || prefix)` KV-cache indices.
- **Verifiable `DRGDEL02` `DelegationBundle` & live Devnet inspector (`crates/panzk-passkey/src/delegation.rs`, `docs/studio.js`):**
  Exports self-contained `DRGDEL02` bundles (statement, `ZkSpinePasskeyProof`, optional `184 B` `TabVoucherBinding`) with
  no `credentialId` or `prf` bytes; `DelegationBundle::verify` recomputes the challenge from `(pk_chan, epoch, scope)`,
  never trusting a supplied one, and checks any attached `DVCH0001` PayWord voucher directly against `dregg-tab` (zero
  Ed25519 voucher signing). The voucher layout matches `dreggference-wire`'s `DRGTAB01` `TabEscrow` settlement and
  `keygate`'s `TAG_RELEASE_TAB_TICK = 4`; `docs/` reads what the closed `dreggference-program`
  (`Dn9oFTTPeNFbHBmgBUZPr97NPVv3XkcfAFrKPUN9u3En`) left on Solana Devnet.
- **A bundle is the classical leg only.** It proves an ES256 (P-256) signature, which a quantum adversary can forge from
  the public key. `keygate` does not let it authorize a root custody action (channel enrollment or epoch move) alone:
  the same delegation `challenge` must also carry a signature by the post-quantum `Baggy` key that was pinned with the
  credential, and the pinned root id commits to both keys.

Porting to a 32-bit `usize` found two bugs the 64-bit targets hid: the Ligero geometry estimate multiplied
`queries * rows * 8` in `usize`, which wraps and chose a multi-gigabyte matrix, and a 400 KiB lookup table overflowed the
1 MiB wasm stack. WebAssembly has no carryless multiply, so `dsig-binfield` builds a `64 x 64` product from three
integer-multiply `32 x 32` products (`clmul_imul`), and `dsig-field` has a two-state `i64x2` Keccak kernel. Together they
took the prove from `5.9–7.1 s` to `4.0 s` in V8. A `i8x16_swizzle` nibble-table multiply was designed but not built:
it costs about as many operations as the table method it would replace, and the integer-multiply route measured faster.

## Reproducing

```sh
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid everyday80 2
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid standard128 2
```
