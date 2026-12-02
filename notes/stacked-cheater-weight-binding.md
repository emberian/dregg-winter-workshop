# The stacked-H cheater, and why it no longer pays

## 1. The attack

A Dark-PoUW miner commits a job `(A, B)` to a Merkle root, receives header noise `E_L, E_R, F_L, F_R` derived from `sigma`,
the nonce and that root, and hashes every `16 x 16` sub-tile of every product tile
`M_{i,l,j} = A'_{i,l} B'_{l,j}`, with `A' = A + E_L E_R` and `B' = B + F_L F_R` (`ProductTile`; `RunningSum` hashes prefix
sums of the same tiles). A sub-tile wins if its ticket is below the target, and the proof opens the `A` and `B` strips
against the root.

Nothing tied the job to useful work. A miner can commit `A = B = 0`. Then every tile factors as

`M_{i,l,j} = E_{L,i} (E_{R,l} F_{L,l}) F_{R,j} = H_{i,l} F_{R,j}`,

with a right factor `F_{R,j}` that does not depend on `l` (`cheater::solve_plane_stacked_cheater`). That miner skips the
product with the weight and keeps an `r x N` right operand cache-resident. Its winning proof verified: the strips it opens
are the zero strips of its own root. Our own measurements put it ahead of the honest miner:
- 1.35–1.67x on CPU in the llama.cpp fork (`DARK_POUW_ARCHITECTURE.md`, table 8.1);
- `c_eff` 1.16–1.39 on the Qwen3.5 layer-0 projections, and 0.66–1.64 on their skinny compact variant
  (`notes/dark-pouw-real-qwen35-e2e.md`).

The public copy said "you cannot win without doing the multiply". For this miner that was false.

## 2. The fix: the job's `B` is a registered weight, randomized

`crates/dark-pouw/src/weight_binding.rs`, and the C++ `register_weight` / `verify_tile_registered` in the fork.

- **Registry record.** `RegisteredWeight` holds the weight's `K`, `N` and tile size `r`, the plane primes, and the
  Merkle root over the same `B` strip leaves the job tree hashes, in the same order. Nothing else. An earlier version
  also stored a `min_block_rank` integer and trusted it. A cheater could register its own zero weight with that field
  edited to `r`, keep the true root, and pass. `rejects_edited_rank_field_cheater_wins_old_verifier_loses_new` (crate)
  and the fork test both replicate that check and show it accepting.
- **Opening.** The proof opens the whole winning block `W_{l,j}` of plane `t`: all `r / 16` strips with their paths
  against the registered root (`WeightOpening`, about 16 KiB at `r = 128`).
- **Verification.** `verify_winning_tile_registered`, on top of the root check, requires:
  - the dims and primes are the record's;
  - every opened strip verifies against the registered root;
  - the block's rank modulo `p_t`, computed by the verifier from the opened bytes, is at least `r - RANK_SLACK`
    (`RANK_SLACK = 1`, enough for the real weights' rank 127; zero blocks, where the stacked factorization is exact, and low-rank blocks fail);
  - the proof's `B` strip is strip `sv` of the randomized block `W_{l,j} S_{t,j}` (below).

  `chain::verify_block` uses it. The fork's verifier does the opening and the rank check, but not yet the randomizer.
- **Randomizer (crate).** The rank rule does not bound the cost of `X W`. A full-rank structured block, such as a
  permutation or a diagonal, makes it a gather (`permutation_block_weight_is_admissible_and_its_product_is_a_gather`).
  So a job does not mine `W` but `W~_t = W_t S_t`, with `S_t = diag_j(S_{t,j})`. Each `S_{t,j}` is an element of
  `GL_r(GF(p_t))` rejection-sampled from TurboSHAKE256 over the registered root, the plane and the column tile.
  - For invertible `W_{l,j}`, `S -> W_{l,j} S` is a bijection of `GL_r`, so the mined block is distributed exactly like
    `S` whatever `W`'s structure (`lean/Hfhss/WeightRandomizer.lean`: `randomizer_left_mul_bijection`,
    `randomizer_preserves_units`; over `GF(3)`, `r = 2`, a permutation's randomized block is a permutation exactly as
    often as a uniform block is).
  - `(X W) S` is itself a dense product, so gathering `X W` first does not help.
  - A registrant cannot pick `W` to make `W S` structured: `S` is a hash of the root that commits `W`.
  - The useful product is `C_t = (A W~_t) S_t^{-1}`, per plane, before the CRT.
  - `rejects_gather_miner_on_raw_permutation_weight_rejected_randomized_accepted`: a permutation weight mined as itself
    passes the pre-randomizer check and fails the current one. Mined as `W S` it passes.
- **Real weights pass the rank rule.** Every block of Ternary Bonsai 2.5 27B layer 0 has rank at least 127 of 128 modulo
  all five Q5 plane primes, for both the stacked `gate|up` weight (`5120 x 34816`) and `down` (`17408 x 5120`)
  (`validation/results/bonsai27b_layer0_registry_ranks.json`).

With `B` registered, every valid tile is `A'_{i,l} W~_{l,j} + (A'_{i,l} F_{L,l}) F_{R,j}` with `W~ = W S`, whatever left operand the
miner commits. Two remaining degrees of freedom do not help:
- **Choosing `A`.** `A` cannot cancel the noise: the noise is a hash of the root, which already commits to `A`.
- **Reusing work across nonces.** The noise absorbs the nonce.

A miner may still commit its own zero activations against the registered weight. That is a valid job, and on epyc_milan it ran
at 0.96-1.06x the best honest miner's time per nonce (section 3): binding gives parity with that miner, not a lower
bound on the work.

What this is not: a lower bound. It does not prove that no algorithm computes the transcript tiles faster than the honest
miner. It shows that the one structural shortcut found, choosing a degenerate `B`, is no longer a valid way to mine. Any
faster algorithm for the tiles `A'_{i,l} W_{l,j}` is open to the honest miner too.

## 3. The honest miner on a fair footing (operation counts)

For skinny jobs the old comparison measured a weak honest baseline. That miner formed the dense `B'` every nonce, which
costs `K N r` multiply-adds. It also ran the denoise every nonce, although the product is needed once, for the winning nonce.

- `cheater::mine_plane_honest` is one nonce of mining.
- `denoise_plane_honest` runs once.
- `mine_plane_honest_reassoc` computes the same tiles as `X W + P F_R`, with `X = A'` and `P_{i,l} = X_{i,l} F_{L,l}`, and
  never forms `B'`. That costs `2 M K N + 2 M K r` per nonce against `M K N + K N r + M K r`: fewer exactly when
  `M < N r / (N + r)`, about 4.4x fewer at `(16, 1024, 3584, 128)`. At the layer-0 `M = 2432`, forming `B'` is the
  cheaper schedule. The C++ fork mines the reassociated way.
- `reassociated_honest_miner_equals_honest_bit_for_bit` checks that its `C'`, best ticket, coordinates and winner count
  equal `mine_plane_honest`'s.

`stacked_cheater_binding` (one plane, `r = 128`, TurboSHAKE256 `ProductTile`, min of 5 after a warm-up,
`-C target-cpu=native`) times per nonce:
- the honest and reassociated honest miners;
- the stacked cheater on its zero job;
- the best registry-valid alternative known here: zero activations on the registered weight, in both schedules.

For each strategy's first winning nonce at the mining target, it records whether the root-only verifier and the
registered verifier accept the proof.

**Measured on epyc_milan** (AMD EPYC-Milan, 32 cores, `-C target-cpu=native`), at `2e745fe`, before the randomizer.
Times are ms per nonce, one plane, the minimum of 5 after a warm-up
(`validation/results/stacked_cheater_binding_epyc_milan_t{1,8,32}_2e745fe.json`). Ratios are against the best honest
schedule; "rejected"/"accepted" is the registered verifier's verdict on each strategy's first winning proof at the
mining target.

| threads | `(M, K, N)` | honest | honest reassoc. | stacked `A = B = 0` | zero `A` on `W` (best schedule) |
|---|---|---:|---:|---:|---:|
| 1 | `(128, 1024, 3584)` | 41.95 | 20.82 | 13.88 (1.50x), rejected | 20.79 (1.00x), accepted |
| 1 | `(128, 3584, 1024)` | 45.91 | 26.74 | 18.91 (1.41x), rejected | 26.71 (1.00x), accepted |
| 1 | `(16, 1024, 3584)` | 32.87 | 6.34 | 4.72 (1.34x), rejected | 6.37 (1.00x), accepted |
| 8 | `(128, 1024, 3584)` | 14.96 | 11.78 | 7.40 (1.59x), rejected | 11.08 (1.06x), accepted |
| 8 | `(128, 3584, 1024)` | 17.11 | 18.34 | 10.74 (1.59x), rejected | 17.69 (0.97x), accepted |
| 8 | `(16, 1024, 3584)` | 13.31 | 7.97 | 4.52 (1.76x), rejected | 8.32 (0.96x), accepted |
| 32 | `(128, 1024, 3584)` | 14.01 | 20.29 | 15.53 (0.90x), rejected | 14.13 (0.99x), accepted |
| 32 | `(128, 3584, 1024)` | 17.49 | 34.82 | 30.61 (0.57x), rejected | 17.61 (0.99x), accepted |
| 32 | `(16, 1024, 3584)` | 10.94 | 13.20 | 10.19 (1.07x), rejected | 10.82 (1.01x), accepted |

Measured against the faster honest schedule, the stacked miner on an unbound job is 0.57-1.76x as fast, and every one
of its proofs is rejected. The registry-valid zero-activation miner runs at 0.96-1.06x. **With the randomizer** (`c440cd7`, interleaved rounds:
every strategy is timed once per round, and each takes its minimum over 9 rounds;
`validation/results/stacked_cheater_binding_epyc_milan_t{1,8,32}_c440cd7.json`). An aux Lean build shared the host during
this run, and the zero-activation miner, which does the same work as the honest one, measured 0.84-1.02x of it, so
ratios within about 15% are noise. Within that:
- mining on `W S` costs the same per nonce as mining the raw dense weight, as expected, since the Rust miner exploits no
  weight structure;
- the stacked miner on an unbound job was 0.59-1.54x the best honest time, with every proof rejected;
- the one-time cost per registered weight is the `W S` product, 8-27 ms here (one to three nonces of mining), plus the
  registry tree, 3-18 ms;
- the per-job cost is `S^{-1}` on the product, 4-54 ms, about one more denoise (15-45 ms).

For a miner that does exploit weight structure (the C++ fork's ternary kernel), the randomizer would cost one extra
dense `r x r x r` product per tile. That port is not done.

## 4. Controls

- Crate (`weight_binding::tests`, `dark_pouw_suite`):
  - `rejects_edited_rank_field_cheater_wins_old_verifier_loses_new`: the trusted-rank verifier accepts the cheater's own
    zero-weight record with the rank edited to `r`; the current verifier rejects it with the cheater's own opening.
  - `admissibility_gate_and_slack_pinned`: on the winning block, rank `r - 2` is rejected and `r - 1` accepted; a
    full-rank block of the same weight passes.
  - `opening_must_be_the_winning_block`: a swapped strip, another block's opening, a truncated opening and a mismatched
    `B` strip are all rejected.
  - `identity_weight_zero_blocks_rejected`, `rank_mod_p_small_cases`.
  - `rejects_gather_miner_on_raw_permutation_weight_rejected_randomized_accepted`, `randomizer_round_trip`.
  - `stacked_cheater_proof_rejected_by_registered_weight`: the stacked cheater's zero-job proof passes the root-only
    verifier and fails the registered one, with either opening.
- The C++ test, at `M = 128, 48, 16`:
  - the old trusted-rank check accepts the cheater's own record and opening; the current verifier rejects them;
  - the slack, pinned on the winning block (`R - 2` rejected, `R - 1` accepted);
  - swapped strips are rejected;
  - the registered root equals the crate's.
- `chain::tests`:
  - re-parented, pre-mined and re-targeted blocks all fail;
  - a self-chosen loose target fails against the chain's.

## 5. Difficulty and `sigma`

`chain::BlockTemplate` derives `sigma` from the parent block's hash, the height, the target, the coinbase and the
transaction root. `verify_block` checks the parent link and the height, and requires the chain's target for that height.
A template only commits to the target; it does not set it.
- The bench used to fix the target after mining (`target = best + 1`). It now mines a template whose target is fixed in
  advance.
- The fork's test and bench verify at the target fixed before mining.
- `mine_and_settle5_on` mines a child template. In `bonsai27b_dark_pouw_e2e` the down projection's block extends the
  gate/up block.

## 6. Still open

- The randomizer is in the crate, not in the C++/Vulkan fork. Materializing `W S` there would cost a byte per parameter
  per plane (about 189 GB for a 27B model at 7 planes) and lose the ternary kernel. The fork-friendly form computes
  `(X W) S_{t,j}` per tile: the ternary product, then one dense `r x r x r` product, with no extra storage. That is about
  one extra dense product per tile, honest and cheater alike. It is not implemented; until it is, the fork's registered
  verifier checks raw strips, and a structured registered weight is cheap there.
- The web verifier (`docs/verifier.js`) compares the strip with the vector's weight bytes. It has neither the rank
  check nor the randomizer.
- The step from TurboSHAKE256 to uniform noise, tickets and `S` is the random-oracle model. It is not mechanized.
- The randomizer argument is distributional: a structured invertible block is mined exactly like a uniform invertible
  block. It is not a circuit lower bound on the dense product.
