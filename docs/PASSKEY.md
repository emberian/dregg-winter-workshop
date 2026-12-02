# Zero-knowledge WebAuthn assertions

`ZkPasskeySystem` proves that a WebAuthn assertion for a public challenge and origin was signed
by the ES256 credential behind a public key commitment. The signature, credential public key,
blinding bytes, authenticator data and client data are private. The relying party supplies the RP
ID, challenge, origin, stored counter, UV policy, commitment and client data length. The
`Statement` also fixes the base address used by the program. [Rust API](../crates/panzk-passkey/src/zk_passkey.rs) · [Lean relation](../lean/PanZk/Passkey/Relation.lean)

## What the verifier checks

The binary half proves the Pancake glue, the three SHA-256 hashes and the client data parser in a
single VOLE-in-the-head proof. It checks the RP ID hash, flags, counter, key commitment and ES256
COSE encoding. It verifies the expected WebAuthn prefix and runs the JSON automaton on the
remaining bytes. A duplicate origin or an invalid suffix can pass a prefix comparison but fails
the combined check. The implemented subset supports 37-byte authenticator data and
`1 ≤ prefix_len < cdj_len ≤ 256`. It excludes extensions, cross-origin assertions and keys other
than ES256. [Binary circuit](../crates/panzk-passkey/src/vole.rs) · [Test vectors](../crates/panzk-passkey/vectors/assertions.json)

The prime-field half proves P-256 ECDSA over the two key coordinates and the signed-message
digest. The halves commit the same 768 interface bits and three random masks. After the VOLE
commitment is bound, both halves derive the MAC challenges and check the three revealed
128-bit MACs. The prime verifier authenticates the first-phase columns, grouped inverses and
late MAC columns with one staggered WHIR opening. The late commitment still enters the
transcript after its challenge. The previous split-batch encoding remains verifiable.
[MAC link](../lean/PanZk/Passkey/MacLink.lean) · [Prime verifier](https://github.com/emberian/dsig-v2/blob/375266304eb004edaeaca2dda2da496d38242182/crates/dsig-piop/src/zk.rs)

`zk_passkey_sound` derives the WebAuthn relation from the half-proof premises and the MAC link.
`zk_passkey_rbr_sound_qromS` instantiates the binary and link bounds for the deployed parameters.
The WHIR calculator checks the new schedule at 128.06 QROM bits for its modeled query budget of
2⁶⁴, using 16-bit grinding, 32-byte Merkle digests with salted leaves and final-leaf syndrome compression.
`faest-128s` uses a different binary parameter set. The Lean composition has explicit premises
for the halves. The twin-signature test exercises a specific commitment-replay distinguisher
against both valid signatures. It also checks altered MACs, spliced halves, a missing late
opening, a substituted late commitment and a changed statement. [Soundness statements](../lean/PanZk/Passkey/ZkPasskeySound.lean) · [Regression tests](../crates/panzk-passkey/tests/hiding.rs)

## Fresh-process initialization

The original first proof searched the WHIR schedule space in every new process. The new
loader rebuilds the chosen geometry through the same parameter checks. Both linked P-256
descriptors load from embedded, reproducible IR images authenticated by pinned TurboSHAKE256
digests. Each image also binds the original dCBOR descriptor pin used in the transcript.
Regeneration starts from the fully validated dCBOR. The binary half builds and validates
typed XOR-AND rows directly. [Cache generator](https://github.com/emberian/dsig-v2/blob/375266304eb004edaeaca2dda2da496d38242182/crates/dsig-realcrypto/examples/p256_cache.rs)

On five fresh processes, the linked descriptor loaded in 19.02–20.48 ms and both P-256
descriptors together in 37.31–43.36 ms. Full setup for the `valid` statement was
113.07–131.60 ms (median 113.93 ms). On the original build the linked descriptor took
221.99 ms, both took 400.87 ms, and full setup took 0.67–0.68 s. These are process-cold
measurements with normal operating-system file caching.

## Proof size and cost

Measurements use the 132-byte `valid` vector on Linux, AMD EPYC Milan, with 32 prover threads
and a release build using native CPU instructions. Each profile starts in a fresh process. Cold
proving starts after system setup. Warm proving uses the same process and a fresh seed. Peak RSS
covers setup, proving and verification. Sizes count the encoded VOLE and P-256 halves and the
48-byte MAC payload. Merkle sibling deduplication makes sizes vary with the seed.

| Build | Binary profile | VOLE (B) | P-256 (B) | Total (B) | First prove (s) | Warm prove (s) | Verify (ms) | Peak RSS (KiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Before | faest-128s | 158,835 | 954,283–954,627 | 1,113,166–1,113,510 | 62.16 | 9.30 | 265–268 | 925,820 |
| Before | qrom-s | 323,409 | 954,811–957,307 | 1,278,268–1,280,764 | 66.50 | 9.99 | 656–713 | 954,644 |
| After | faest-128s | 158,835 | 787,036–789,116 | 945,919–947,999 | 11.50 | 8.80–11.22 | 255–348 | 1,712,028 |
| After | qrom-s | 323,409 | 787,100–787,420 | 1,110,557–1,110,877 | 11.45 | 10.58–11.12 | 492–503 | 1,710,032 |

The smaller opening uses larger evaluation domains. Peak RSS rose from about 0.9 to 1.6 GiB.
Warm `qrom-s` proving rose from 9.99 s to 10.58–11.12 s. For the first `faest-128s` seed, the original pair opening cost 417,784 bytes and the
separate late opening cost 95,124 bytes. The joint opening costs 353,608 bytes. The field
values and authentication data below are actual serialized payload sizes.

| P-256 component | Before (B) | After (B) |
| --- | ---: | ---: |
| WHIR query values | 190,048 | 121,344 |
| WHIR leaf salts | 17,952 | 9,440 |
| Merkle siblings | 290,304 | 214,816 |
| WHIR sumcheck values and masks | 2,560 | 1,880 |
| PIOP masked sumcheck values | 29,560 | 36,920 |
| Column and inverse evaluations | 410,920 | 397,320 |
| Roots, out-of-domain answers, final polynomial, nonces and framing | 12,939 | 6,948 |
| **Total P-256** | **954,283** | **788,668** |

**The 500,000-byte target remains open.** Even removing the entire joint WHIR opening would
leave 593,943 bytes on this seed under `faest-128s`, and 758,517 under `qrom-s`. A further
reduction has to address the PIOP evaluation payload. The existing sub-64 KiB Ring71/OuterLab
result opens a committed binary Keccak-GKR table. Applying it here would also require a hiding
reduction for the linked prime-field claims and a soundness budget for the composed verifier.
[Upstream wrapper and byte accounting](https://github.com/emberian/dsig-v2/blob/23f1f45ccc3c4971b49f964b3380e672c5bc218b/crates/dsig-compress/src/wrap.rs)

To reproduce the measurements, run the release executable directly so compilation is outside
the memory and timing samples. The optional run count of zero measures initialization only.

```sh
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid qrom_s 3
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid faest_128s 3
```
