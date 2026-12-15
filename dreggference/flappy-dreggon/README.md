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
   - The [Lean circuit](../lean/Dreggference/FlappyRunSlabEmit.lean) binds 35 public words to a prover secret and enforces the clear and bounty policy. It commits to the input tape and causal VOLE root. Replaying physics is a separate check.
   - The game derives an escrow tag and note commitment from Pool5 terms. The daemon acknowledgement records a nullifier. Neither operation deposits funds.
   - The [local sponsor](../crates/dreggference-node/src/bin/devnet/flappy_payout.rs) checks the proof and replays the run before transferring its own lamports.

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

## Local sponsored run

From the workshop root with Node 20+ and the checked-in WASM, run the
receipt control and both sponsor tests together.

```sh
node dreggference/flappy-dreggon/scripts/claim-display-check.mjs
DSIG_THREADS=2 cargo test -j2 -p dreggference-node --features litesvm-harness \
  --bin dreggfi-devnetd flappy_bounty_route_verifies -- --include-ignored --nocapture
```

The first Rust fixture signs synthetic run facts with a genuine Fast128
seal. The daemon accepts it and the sponsor refuses it when a replay
fails. The second fixture plays the game with the same fog-limited
[autopilot](engine.mjs) as the browser and exports a fresh Qrom128 seal.
The sponsor verifies the exported proof and plays back the disclosed
flaps using the game's native Q16.16 engine. It checks the exact input
commitment, tick count, clear, score, crystals and portals. The fixture
also checks a changed proof, changed and shortened tapes, duplicate
payment and an incorrect recipient key.

The sponsor agrees to pay 2,500,000 local lamports for a successful run
with a 250,000,000 micro-DRG challenge. These are distinct units. The
sponsor approves a specific wallet for the winner root, alongside the
prover commitment, escrow tag, note commitment, dungeon, proof profile
and both amounts. That mapping is sponsor policy. The player need only
provide public evidence. The recipient test retains its own signing key
and spends the full reward to a fresh account with fees covered by the
sponsor.

To save a local trial, set `RECIPIENT_PUBKEY` to a disposable Solana
wallet's public address. Keep the sponsored export separate from private
browser exports because `flapsHex` reveals every move, packed low bit
first. Only built-in dungeons of up to 1,600 ticks are eligible.

```sh
trial=$(mktemp -d)
node dreggference/flappy-dreggon/scripts/funded-run.mjs "$trial/run" "$RECIPIENT_PUBKEY"
DSIG_THREADS=2 cargo run -j2 -p dreggference-node --features litesvm-harness \
  --bin dreggfi-devnetd -- flappy-local-payout \
  --quote "$trial/run/quote.json" --bundle "$trial/run/bundle.json"
```

The runner writes the quote from pre-game public state. Review it as
sponsor input before replaying a saved bundle. A player-supplied quote
has no authority. Each CLI invocation creates a fresh local bank and
prints its transfer result. The once-only guarantee applies to one funded
escrow within that bank. The Rust test includes the recipient spend on
the same bank. The [shared payout host](../crates/dreggference-node/src/chain/artifact_bounty.rs)
controls the escrow key and pays through the System Program. Verification
and replay run off chain. The demo establishes no persistent on-chain
claim, human-play requirement or independent verification of the full
causal VOLE history.
