# Zero-knowledge WebAuthn assertions

`ZkPasskeySystem` proves that a WebAuthn assertion for a public challenge and origin was signed
by the ES256 credential behind a public key commitment. The signature, credential public key,
blinding bytes, authenticator data and client data are private. The relying party supplies the RP
ID, challenge, origin, stored counter, UV policy, commitment and client data length. The
`Statement` also fixes the base address used by the program. [Rust API](../crates/panzk-passkey/src/zk_passkey.rs) · [Lean relation](../lean/PanZk/Passkey/Relation.lean)

## Construction

Two security profiles ship side-by-side, with `Everyday80` as the default:

- **`PasskeyProfile::Everyday80` (default):** `>= 80`-bit QROM (`[CDHZ25]` at `t = 2^40`) and
  `>= 128`-bit classical ROM, using `32 B` (`256`-bit) TurboSHAKE256 Merkle trees and base-field
  `F_{p_256}` Circle-BaseFold scalars.
- **`PasskeyProfile::Standard128` (`QROM-128`):** `128`-bit `[CDHZ25]` QROM at `t = 2^64`, using
  `50 B` (`400`-bit) TurboSHAKE256 Merkle trees, `F_{p_256^2}` Circle-BaseFold scalars, and
  refereed `[BCIKS20]` Thm 1.5 Johnson list decoding on the circle side plus unique decoding
  (`rho = 1/8`, `delta = 7/16`) on the binary side.

Both halves commit the same 768 interface bits `(qx, qy, e)` and three random 128-bit masks
concurrently when multiple threads are enabled, bind the binary commitment root into the
`Circle-P256` transcript before squeezing a 40-byte (`320`-bit) joint `link_challenge`, derive
3×6 `GF(2^128)` MAC challenges via `panzk-passkey/mac/v2`, and check the three revealed
one-time-padded MACs:

1. **Native `Circle-P256` half (`dsig-circle-p256`):** exploits
   `p_256 + 1 = 2^96 * (2^160 - 2^128 + 2^96 + 1)` (`v_2(p_256 + 1) = 96`) to run twin-coset DIF
   Circle-FFT over `C(F_{p_256})`, a depth-9 Zero-Knowledge Quad-GKR circuit for
   `e*G + r*Q - s*R = O` (complete Renes–Costello–Batina projective formulas, canonical `< p_256`
   and `< n` binary trees, zero mod-`n` inversion), a multiplicative sign-encoded (`sigma(x) = 1 - 2x`)
   3-rep `GF(2^128)` `MacLink` with zero Phase-2 commitment, and 1-Round Interleaved Hiding
   Circle-BaseFold (`CircleLinkedProof`). This replaces `Fp61` limb emulation and the heuristic-FS
   `Ring71` tail on the passkey path.
2. **Binary half (Unified `GF(2^64)` Binary Spine — default — or `panzk-voleith`):**
   - **Default (`ZkSpinePasskeyProof`, magic `ZKP2`):** commits the wire-deduplicated Pancake glue,
     three SHA-256 compressions, and `clientDataJSON` DFA on `dsig-spine`'s single-tree
     `GF(2^64)` `ZK-Ligero` + Frigo–shelat (`ePrint 2026/2770`) Trace Bit-Packing PCS (`rho = 1/8`
     unique decoding), running `XorAndZkCo` plus one batched linear coprocessor (`PasskeyLinearCo`)
     that checks fixed statement bits, output claims, and all 384 `GF(2^128)` `MacLink` forms in
     one masked degree-2 sumcheck.
   - **VOLEitH mode (`ZkPasskeyProof`, magic `ZKV2`):** pairs `panzk-voleith` (`Params::everyday_80()`,
     `Params::qrom_s()` at `tau = 22` with `61,440` GGM leaves, or `Params::faest_128s()`) with
     `CircleEcdsaLinked`.

The implemented subset supports ES256 keys, 37-byte authenticator data, and
`1 <= prefix_len < cdj_len <= 256` (no WebAuthn extensions or cross-origin assertions).
[Binary circuit](../crates/panzk-passkey/src/vole.rs) · [Circle-P256 Lean](https://github.com/emberian/dsig-v2/blob/ba207995769ed9b02e5e55936a1765b323d8b224/lean/Dsig/Crypto/CircleP256.lean) · [Regression tests](../crates/panzk-passkey/tests/hiding.rs)

## Proof size and cost

Measurements use the 132-byte `valid` vector on Linux AMD EPYC-Milan (`bb2`, `DSIG_THREADS=32`,
`--release`, `RUSTFLAGS='-C target-cpu=native'`). Each row runs in a fresh process; Peak RSS is
measured via `/usr/bin/time -v` across setup, proving (2 runs), wire roundtrip, and verification.
Sizes are exact canonical wire lengths (`to_bytes().len()`).

| Build / Backend | Profile | Binary Half (B) | P-256 Half (B) | Total Proof (B) | Warm Prove | Verify | Peak RSS (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Legacy `Fp61` split WHIR | `qrom-s` (`QROM-128`) | 323,409 | 954,811–957,307 | 1,278,268–1,280,764 | 9.99 s | 656–713 ms | 932 |
| Legacy `Fp61` staggered WHIR (`403de4d`) | `qrom-s` (`QROM-128`) | 323,409 | 787,100–787,420 | 1,110,557–1,110,877 | 10.58–11.12 s | 492–503 ms | 1,670 |
| Legacy `Fp61` WHIR+`Ring71` (`0e813d5`) | `qrom-s` (`tau=14`, heuristic tail) | 199,235 | 292,636–293,145 | 491,919–492,428 | 7.41–7.59 s | 1,718–1,976 ms | 3,376 |
| **Unified Binary Spine + `Circle-P256`** | **`Everyday80` (default)** | **116,898–117,442** | **81,965–82,221** | **198,920–199,720** (`194.3–195.0 KiB`) | **513.6 ms** | **129.5 ms** | **264** |
| **Unified Binary Spine + `Circle-P256`** | **`Standard128` (`QROM-128`)** | **165,540–167,240** | **169,405–170,005** | **335,002–337,302** (`327.2–329.4 KiB`) | **599.0 ms** | **191.7–197.7 ms** | **307** |
| `panzk-voleith` + `Circle-P256` | `everyday-80` (`tau=16`) | 223,015 | 81,549–82,029 | 304,616–305,096 (`297.5–297.9 KiB`) | 171.1 ms | 122.8–167.2 ms | 197 |
| `panzk-voleith` + `Circle-P256` | `qrom-s` (`tau=22`, `QROM-128`) | 308,435 | 169,505–169,755 | 477,992–478,242 (`466.8–467.0 KiB`) | 455.3 ms | 222.1–250.5 ms | 285 |
| `panzk-voleith` + `Circle-P256` | `faest-128s` (classical) | 151,341 | 81,805–82,541 | 233,198–233,934 (`227.7–228.5 KiB`) | 188.0 ms | 141.5–154.5 ms | 191 |

Fresh-process `ZkPasskeySystem::new` setup (circuit construction and wire deduplication, no
embedded `Fp61` descriptor cache loading) runs in `324–393 ms`.

Standalone `dsig-circle-p256` ECDSA (without `MacLink`) on the same 32-core EPYC host
(`bench_circle_p256`, `DSIG_THREADS=32`, Peak RSS `124 MiB` across all four runs):
- `Everyday80`: `69,843 B` (`68.2 KiB`), prove `123.3 ms` (`289.5 ms` 1-thread), verify `25.7 ms` (`21.4 ms` 1-thread).
- `Standard128` (`QROM-128`): `130,929 B` (`127.9 KiB`), prove `193.9 ms` (`292.8 ms` 1-thread), verify `47.5 ms` (`43.8 ms` 1-thread).

## Reproducing

```sh
RUSTFLAGS='-C target-cpu=native' cargo build --locked --release -p panzk-passkey --example zk_passkey
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid everyday80 2
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid standard128 2
DSIG_THREADS=32 /usr/bin/time -v target/release/examples/zk_passkey valid vole_qrom_s 2
```
