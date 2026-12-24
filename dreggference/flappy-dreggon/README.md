# Flappy DREGGon — 60 Hz Rust-WASM Game & Fog-of-War Bounty Mapmaker

A crisp, deterministic `60 Hz` HTML5 Canvas + Rust-WASM (`+simd128`) arcade game and Dungeon Mapmaker powered by post-quantum symmetric cryptography from `dsig-slab`, `dsig-field`, and `dreggference-wire`.

## Cryptographic Primitives Under Every Mechanic

1. **Deterministic Q16.16 Fixed-Point Physics (`wasm/src/physics.rs`)**
   - Pure signed 32-bit Q16.16 integer physics (`16.6667 ms` ticks, `0` floating-point non-determinism).
   - Five distinct tile dynamics:
     - **Obsidian Pillars / Spikes**: lethal static geometry.
     - **Thermal Updraft / Downdraft Wind Tiles**: continuous vertical acceleration force fields.
     - **Crumbling Ash Tiles**: proximity-triggered countdown (`33` ticks) that cracks and collapses into a passable corridor.
     - **`DRGLINK` Wormhole Portal Pairs (A & B)**: instant momentum-preserving spatial teleport `(x1, y1) -> (x2, y2)`.
     - **Treasure Crystal Shards & Exit Gate**: collectible `+100` score crystals and `+500` dungeon clear trigger.

2. **Per-Frame Causal Silent-VOLE Witness Stream (`wasm/src/causal_vole.rs`)**
   - Every `60 Hz` tick executes an `Rmfe96_320` (`GF(2^320)`) QuickSilver circuit over `dsig_slab::streaming_vole::{StreamingVoleProver, StreamingVoleVerifier, SlidingReactionBitmap512}` in `VerifyMode::Immediate` (`0` lookahead), proving the exact 1-bit `flap` selector MUX and 3x32-bit parallel Q16.16 additions with authenticated carry shifts.
   - Live `VOLE µs/tick`, rolling sparkline, verified tick counter, and forged-tick rejection probe displayed in the HUD.

3. **Run attestation and bounty terms**
   - The [Lean circuit](../lean/Dreggference/FlappyRunSlabEmit.lean) binds 35 public words to a prover secret and enforces the clear and bounty policy. It commits to the input tape and causal VOLE root. **It is a signed score and does not prove a flight**: score, ticks, the cleared flag and the tape's digest are the prover's to choose. Whoever pays by it replays the tape.
   - The game derives an escrow tag and note commitment from Pool5 terms. The daemon acknowledgement records a nullifier. Neither operation deposits funds.

4. **Interactive Dungeon Mapmaker & Fog-of-War `FrustumMembrane` (`wasm/src/dungeon.rs`)**
   - Visual `64 x 12` grid editor with live 4-ary `TurboSHAKE256` `DungeonMerkleRoot` (`64 = 4^3` columns, depth-3 quad-tree), compact shareable `FD1:...` Base64 / JSON level export & import, 3 handcrafted built-in dungeons, and 1-click Test-Fly.
   - In **Fog-of-War** mode, `DungeonKeeper` withholds unrevealed columns while `PlayerFrustumView` renders only `[0 ..= player_col + 7]` after cryptographically verifying each `303 B` 4-ary `TurboSHAKE256` Merkle inclusion proof against `DungeonMerkleRoot` (with a live Keeper bait-and-switch attack test).

## Building & Running Locally

```bash
# 1. Build the +simd128 Rust-WASM binary into public/flappy_dreggon.wasm
bash scripts/build-wasm.sh

# 2. Serve the self-contained static app (zero CDN dependencies)
python3 -m http.server 8099

# 3. Open http://127.0.0.1:8099 in Chromium / Firefox / Safari
```
