# Zero-knowledge WebAuthn assertions

`ZkPasskeySystem` proves that a WebAuthn assertion for a public challenge and origin was signed
by the ES256 credential behind a public key commitment. The signature, credential public key,
blinding bytes, authenticator data and client data are private. The relying party supplies the RP
ID, challenge, origin, stored counter, UV policy, commitment and client data length. The
`Statement` also fixes the base address used by the program. [Rust API](../crates/panzk-passkey/src/zk_passkey.rs) · [Lean relation](../lean/PanZk/Passkey/Relation.lean)

## What the verifier checks

The binary half proves the Pancake glue, the three SHA-256 hashes and the client data parser in a
single VOLE-in-the-head proof (`panzk-voleith`). Before constant propagation, `VoleSystem::new`
deduplicates redundant input wires (SHA-256 block/chaining wires, suffix DFA input wires, and
program load-response/constant words) directly to the secret memory cells and upstream coprocessor
outputs. It checks the RP ID hash, flags, counter, key commitment and ES256 COSE encoding,
verifies the expected WebAuthn prefix, and runs the JSON automaton on the remaining bytes. A
duplicate origin or an invalid suffix can pass a prefix comparison but fails the combined check.
Under `Params::qrom_s()`, the binary half uses `tau = 14` GGM trees (twelve depth-18, two
depth-17; `n_Delta = 250`, `w_grind = 16`, AES-256, 4 hash rows), preserving `>= 128`-bit
post-quantum QROM security across all four linked Fiat-Shamir rounds while cutting VOLE bytes from
323,409 B to 199,235 B. The implemented subset supports 37-byte authenticator data and
`1 <= prefix_len < cdj_len <= 256`. It excludes extensions, cross-origin assertions and keys other
than ES256. [Binary circuit](../crates/panzk-passkey/src/vole.rs) · [Test vectors](../crates/panzk-passkey/vectors/assertions.json)

The prime-field half proves P-256 ECDSA over the two key coordinates and the signed-message
digest. The halves commit the same 768 interface bits and three random masks (with the binary VOLE
and prime P-256 commit and finish phases running concurrently when multiple threads are enabled).
After the VOLE commitment is bound, both halves derive the MAC challenges and check the three
revealed 128-bit MACs. Under `dsig-v2 @ 0e813d5`, the prime verifier runs a unified linked P-256
sumcheck with `ec_collapse` and `fk_collapse` evaluation collapsing (shrinking column and inverse
evaluations from 397,320 B to 10,523 B), 61-bit/305-bit field-element packing, and a hybrid
three-commitment hiding **WHIR Round-0 (400-bit / 50-byte Merkle digests)** + **`Ring71` /
Outer-Committed `LaBRADOR` tail** (`WhirOpenings::Ring71Tail`). The late commitment still enters
the transcript after its challenge. Legacy split-batch `batch_rem_commit` dual-encoding
malleability is explicitly rejected on linked P-256, and `ZkPasskeyProof::to_bytes` / `from_bytes`
provide strict canonical wire serialization (`vole || macs || p256`) rejecting truncation,
trailing bytes, non-canonical limbs, and nonzero padding bits.
[MAC link](../lean/PanZk/Passkey/MacLink.lean) · [Prime verifier](https://github.com/emberian/dsig-v2/blob/0e813d526ebe78380b6dfb6c3f8735678cf952e9/crates/dsig-piop/src/zk.rs)

`zk_passkey_sound` derives the WebAuthn relation from the half-proof premises and the MAC link.
`zk_passkey_rbr_sound_qromS` instantiates the binary and link bounds for the deployed parameters.
`JointWhirP256.lean` and `ZkPasskeySound.lean` mechanize the deployed sub-500 KB hybrid schedule
`p256LinkedRing71TailSchedule` (`A: (20, d=26, k=5, q=85, eta=128)`,
`B: (17, d=25, k=3, q=64, eta=181)`, `Rem: (13, d=23, k=3, q=51, eta=183)`, single `grind = 26`,
`252,030 <= 2^18` `Fp61` limbs in the `Ring71` tail, 400-bit / 50-byte Merkle digests):
`p256LinkedRing71TailSchedule_ok` (kernel `decide +kernel`, `0 sorry`, `0 native_decide`, standard
axioms `[propext, Classical.choice, Quot.sound]`) and `zk_passkey_ring71_tail_rbr_sound` certify
every Round-0 and 3-way shift RBR term `<= 2^-264` and the `[CDHZ25]` QROM envelope `<= 2^-128` at
2⁶⁴ quantum queries, paired with the negative tightness check `p256LinkedRing71Tail_tight_rejected`.
`faest-128s` uses a classical binary parameter set (`n_Delta + w_grind = 128`). The Lean
composition has explicit premises for the halves; end-to-end mechanized soundness from Rust's
hiding `verify_zk`, `Ring71`/OuterLab tail, and VOLE ROM extraction to `Sat` remains open. The
twin-signature test exercises a specific commitment-replay distinguisher (`0` hits) against both
valid signatures and verifies canonical wire roundtrip, truncation/trailing-byte rejection,
altered MACs, spliced halves, missing phase-two opening, tampered PoW nonce, tampered `Ring71`
tail claim, legacy `batch_rem_commit` rejection, tampered `ec_collapse`/`fk_collapse` claims,
substituted late commitment, changed statement, and arbitrary custom origins.
[Joint WHIR + Ring71 tail](../lean/PanZk/Passkey/JointWhirP256.lean) · [Soundness statements](../lean/PanZk/Passkey/ZkPasskeySound.lean) · [Regression tests](../crates/panzk-passkey/tests/hiding.rs)

## Fresh-process initialization

Both linked P-256 descriptors load from embedded, reproducible IR images authenticated by pinned
TurboSHAKE256 digests, and each image binds the original dCBOR descriptor pin used in the
transcript. Regeneration starts from the fully validated dCBOR. The binary half builds,
deduplicates, and validates typed XOR-AND rows directly.
[Cache generator](https://github.com/emberian/dsig-v2/blob/0e813d526ebe78380b6dfb6c3f8735678cf952e9/crates/dsig-realcrypto/examples/p256_cache.rs)

On five fresh processes (`runs = 0`, shared Linux AMD EPYC-Milan host, load ~14.8), the linked
P-256 descriptor loaded in 180.34–254.41 ms, both P-256 descriptors together in 352.44–470.39 ms,
and full `ZkPasskeySystem::new` setup (including wire-deduplicated binary circuit construction)
took 518.29–648.43 ms (median 536.56 ms), compared to 0.67–0.68 s on the original build and
113.07–131.60 ms (median 113.93 ms) on the staggered-WHIR build (`403de4d`) before wire
deduplication and `Ring71` tail setup. These are process-cold measurements with normal
operating-system file caching.

## Proof size and cost

Measurements use the 132-byte `valid` vector on Linux, AMD EPYC-Milan, with 32 prover threads and
a release build using native CPU instructions (`RUSTFLAGS='-C target-cpu=native'`). Each profile
starts in a fresh process. Cold proving starts after system setup. Warm proving uses the same
process and a fresh seed. Peak RSS covers setup, proving and verification. Sizes are exact
canonical wire lengths (`ZkPasskeyProof::to_bytes`, equal to `size_breakdown().total_bytes`),
covering the encoded VOLE and P-256 halves and the 48-byte MAC payload. Merkle sibling
deduplication and `Ring71` tail coding make sizes vary slightly with the seed.

| Build | Binary profile | VOLE (B) | P-256 (B) | Total (B) | First prove (s) | Warm prove (s) | Verify (ms) | Peak RSS (KiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Original (split WHIR) | `faest-128s` | 158,835 | 954,283–954,627 | 1,113,166–1,113,510 | 62.16 | 9.30 | 265–268 | 925,820 |
| Original (split WHIR) | `qrom-s` | 323,409 | 954,811–957,307 | 1,278,268–1,280,764 | 66.50 | 9.99 | 656–713 | 954,644 |
| Staggered WHIR (`403de4d`) | `faest-128s` | 158,835 | 787,036–789,116 | 945,919–947,999 | 11.50 | 8.80–11.22 | 255–348 | 1,712,028 |
| Staggered WHIR (`403de4d`) | `qrom-s` | 323,409 | 787,100–787,420 | 1,110,557–1,110,877 | 11.45 | 10.58–11.12 | 492–503 | 1,710,032 |
| **Current (`0e813d5`)** | **`faest-128s`** | **151,341** | **292,139–294,198** | **443,528–445,587** | **7.29** | **7.67–7.89** | **352–456** | 2,645,532 |
| **Current (`0e813d5`)** | **`qrom-s`** | **199,235** | **292,636–293,145** | **491,919–492,428** | **7.87** | **7.41–7.59** | **1,718–1,976** | 3,456,748 |

**Both `faest-128s` (`~444 KB`, 433.1–435.1 KiB) and `qrom-s` (`~492 KB`, 480.4–480.9 KiB) are now
strictly under 500,000 bytes**, with 400-bit (50-byte) Merkle digests and 128-bit QROM on `qrom-s`,
while also cutting proving time from 11.5 s to 7.3–7.9 s via unified P-256 sumcheck + concurrent
VOLE/P-256 proving.

The trade-offs are explicit:
- Larger Round-0 WHIR domains, the `Ring71` tail, and deeper `tau = 14` GGM trees raised peak RSS
  to ~2.52 GiB (`faest-128s`) and ~3.30 GiB (`qrom-s`).
- `qrom-s` verification increased from ~0.50 s to 1.72–1.98 s due to reconstructing depth-17/18 GGM
  trees and verifying the `Ring71`/OuterLab tail.
- Proof size scales with `clientDataJSON` length: the 178-byte custom-origin regression vector in
  `tests/hiding.rs` measures 512,106 B (`500.1 KiB`) under `qrom-s` (218,263 B VOLE + 293,795 B
  P-256 + 48 B MAC).

Exact serialized P-256 component sizes on run 1 (seed 0):

| P-256 component | Original (B) | Staggered (`403de4d`, B) | Current (`0e813d5`, `faest-128s` seed 0, B) | Current (`0e813d5`, `qrom-s` seed 0, B) |
| --- | ---: | ---: | ---: | ---: |
| WHIR query values (61/305-bit packed) | 190,048 | 121,344 | 35,380 | 35,380 |
| WHIR leaf salts | 17,952 | 9,440 | 6,400 | 6,400 |
| Merkle siblings (400-bit / 50 B digests) | 290,304 | 214,816 | 142,050 | 140,450 |
| WHIR sumcheck values and masks | 2,560 | 1,880 | 954 | 954 |
| `Ring71` / Outer-Committed `LaBRADOR` tail | 0 | 0 | 90,776 | 90,814 |
| PIOP masked sumcheck values (unified) | 29,560 | 36,920 | 7,359 | 7,359 |
| Column and inverse evaluations (collapsed) | 410,920 | 397,320 | 10,523 | 10,523 |
| Roots, out-of-domain answers, nonces and framing | 12,939 | 6,948 | 756 | 756 |
| **Total P-256** | **954,283** | **788,668** | **294,198** | **292,636** |

To reproduce the measurements, run the release executable directly so compilation is outside
the memory and timing samples. The optional run count of zero measures initialization only.

```sh
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid qrom_s 3
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid faest_128s 3
```
