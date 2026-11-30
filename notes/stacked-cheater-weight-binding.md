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

## 2. The fix: the job's `B` is a registered weight

`crates/dark-pouw/src/weight_binding.rs`, and the C++ `register_weight` / `verify_tile_registered` in the fork:

- **Registry record.** `RegisteredWeight` holds:
  - the weight's `K`, `N` and tile size `r`;
  - the plane primes;
  - the Merkle root over the same `B` strip leaves the job tree hashes, in the same order;
  - `min_block_rank`, the smallest rank of any `r x r` block `W_{l,j}` modulo any plane prime.

  The registry holds this record. The miner keeps the tree and opens the winning strip's path (`WeightOpening`).
- **Verification.** `verify_winning_tile_registered` requires, on top of the root check, that:
  - the dims and primes are the record's;
  - the proof's `B` strip opens against the record's root;
  - the record is admissible: `min_block_rank >= r - RANK_SLACK`, with `RANK_SLACK = 8`.

  `chain::verify_block` uses it. The C++ verifier applies the same rules and computes the same root: the fork's test reads
  the root from the crate's vectors. The web verifier (`docs/verifier.js`) compares the strip with the vector's weight
  bytes but does not run the rank rule.
- **Why the rank rule.** Binding only the winning strip is not enough when the registered weight itself has zero blocks:
  on those tiles the stacked factorization is exact (a low-rank block instead makes the `X W` half cheap). The identity matrix is full rank, yet seven in
  eight of its `128 x 128` blocks are zero at `K = N = 1024`. The rule excludes exactly that shape.
- **What the rank rule does not do.** It does not bound the cost of `X W`. A structured block that passes the rule makes that
  product cheap for every miner of the weight, honest or not: a permutation, a diagonal with up to 8 zeros,
  `I + u v^T`, or a banded matrix. At `(16, 1024, 3584, 128)` that is about 1.9x fewer multiply-adds per nonce. Such a
  weight is a cheap job, not a cheat, but it is cheaper work per ticket. No check on a weight certifies that its product
  has no fast algorithm. Which weights are registered is the registry's trust decision (published model weights), and
  nothing here makes registration permissionless.
- **Real weights pass.** Every block of Ternary Bonsai 2.5 27B layer 0 has rank at least 127 of 128 modulo all five Q5
  plane primes. That holds for both the stacked `gate|up` weight (`5120 x 34816`) and `down` (`17408 x 5120`)
  (`validation/results/bonsai27b_layer0_registry_ranks.json`). Both records are admissible and took 12 s and 6 s to build
  on the shared Mac.

With `B = W` registered, every valid tile is `A'_{i,l} W_{l,j} + (A'_{i,l} F_{L,l}) F_{R,j}`, whatever left operand the
miner commits. Two remaining degrees of freedom do not help:
- **Choosing `A`.** `A` cannot cancel the noise: the noise is a hash of the root, which already commits to `A`.
- **Reusing work across nonces.** The noise absorbs the nonce.

Structure an admissible weight still has, such as ternary entries and zeros, is available to every miner of that weight, honest
or not. It changes the work per ticket for that weight, not the honest miner's position against a cheater.

A miner may still commit its own zero activations against the registered weight. That is a valid job with the same
multiply-add count per nonce as an honest one (wall-clock not yet measured on an idle box): binding gives at best parity
with that miner, not a lower bound on the work.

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

**Not yet measured on an idle box.** The bb2 run of `stacked_cheater_binding` at `2e745fe` is queued. Runs on the shared
development Mac were dominated by host load: two strategies with identical work differed by up to 1.7x, so their ratios
are not reported.

## 4. Teeth

- `stacked_cheater_proof_rejected_by_registered_weight` (crate). The stacked cheater's zero-job proof:
  - passes the root-only verifier and fails the registered one, with either opening it can build;
  - is not rescued by a record with another prime or by an empty opening;
  - on a job that zeroes one strip of `W`, a proof on that strip fails and one on an intact strip passes.
- `identity_weight_is_not_admissible_random_weight_is` and `rank_mod_p_small_cases` (crate).
- The C++ test, at `M = 128, 48, 16`:
  - the cheater's zero-job proof passes `verify_tile` and fails `verify_tile_registered`;
  - a zero weight's own record is inadmissible;
  - the registered root equals the crate's.
- `chain::tests`:
  - a child's proof re-parented onto another block fails;
  - a block pre-mined on a guessed parent fails;
  - a proof re-claimed under a tighter template fails;
  - a block mined at a self-chosen loose target fails against the chain's target.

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

- The step from TurboSHAKE256 to uniform noise and tickets is the random-oracle model. It is not mechanized.
- The registry is a trust anchor: who may register a weight is not specified here. With permissionless registration, a
  structured weight that passes the rule (section 2) is a cheap job. The design that removes the dependence on the weight's
  structure is a dense, invertible, per-block right randomizer `S_j`, derived from `sigma` and the root but not the
  nonce. The miner mines `A' (W S + F_L F_R)`, computes `W S` once per block, and the useful product is
  `(A W S) S^{-1}`. It changes the proof (the verifier needs the `r x r` block `W_{l,j}`, not one strip), the C++ and
  Vulkan miners and the web verifier. It is not implemented.
