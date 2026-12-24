# A useful-work chain on the workshop's proof system

An inventory and a design, written 2026-12-17 by the `chain` seat in response to ember: "we should
build a nockchain competitor with our proof system! i remember the reason we started the Dark-PoUW
scheme was to try and one-up nockchain. we got so distracted that we may have blown way way way past
them." No code was changed. Every claim about the tree names a file. Each item is one of
**theorem** (Lean, built project), **measured** (a recorded number from real code), **test** (a cargo
test drives it; not run for this note), **dormant** (code nothing exercises) or **missing**.

## 0. What the reading shows

* The tree has more of a chain than "Dark-PoUW" suggests. `panzk/crates/panzk-zkvm/src/layerless_spine.rs`
  (6,998 lines) is a running ledger host whose blocks (`CheckpointBlock`, line 2417) carry shielded
  turns, a nullifier batch proof and a Dark-PoUW mining ticket bound to the block's content, with
  ASERT difficulty, cumulative-work fork choice and miners with a PQ signature, who are the ones that the
  genesis file lists: nobody can join, and the bond beside each is a number that no account paid. `panzk-spined` serves it
  over TCP. Its 24 in-file tests build blocks. What it lacks is everything between nodes: no peer
  network, no mempool, no block producer loop, no data availability, and fork tracking that nothing tests.
* Nockchain no longer uses a proof as its lottery ticket. Since height 147,500 a ZK-lane miner grinds
  a Tip5 hash and builds the STARK only for the winning nonce. Since height 126,000 it also runs a
  second puzzle, Pearl's matrix-multiplication work, with a recursive STARK certificate of about
  122 KiB. Contracts and privacy are on its roadmap (§1).
* Dark-PoUW is the cuPOW construction moved onto encrypted activations, measured on real
  Ternary-Bonsai-2.5-27B weights, with a 13,608-byte winning-tile proof that verifies in 1.2 to 1.9 ms
  (§2.1). The Lean theorems about its chain rules (fork choice, burn-governed useful bonus) are about a
  model of `chain.rs`, not the running code.
* Recommendation: keep matrix-product tickets as the work, because they are fine-grained and therefore
  progress-free. Use proofs for what only proofs can give: a validity receipt per block and a light
  client that holds one receipt. Proof-as-ticket either wastes all but one proof per block or reduces
  to Dark-PoUW's one-pass bonded tickets (§3, Q1).

## 1. The outside systems

Sources were read on 2026-12-17. `NC:` is `https://github.com/zorp-corp/nockchain/blob/master/` at
`9caa041cc1` (2026-12-16); `/Users/ember/dev/nockchain` is a stale checkout (2026-06-10, before the dual
puzzle) and was not used. `PR:` is `https://github.com/pearl-research-labs/pearl/blob/master/`. P
means primary (repo, spec, paper) and S means secondary.

### Nockchain (Zorp; National Compute Co for the AI puzzle)

| Question | Answer | Source |
|---|---|---|
| Launch | Mainnet 2025-05-21 | S nockchain.org/nockchain-is-live; P `NC:docs/vision/nockchain-eli5.md` |
| ZK puzzle | A fixed Nock program `powork(64)`: Tip5 sponge over (block commitment, nonce), 64 squeezed elements built into a tree, then 64 leaf fetches. "The program does not produce a useful result." | P `NC:hoon/common/ztd/eight.hoon`, `NC:docs/vision/zk-compute-network-eli5.md` |
| Target (v%5, from height 147,500) | `pow-v5 = Tip5(leaf + %zkpow-v5 + hash-proof([%5 [object-0] ~ 0]))` at most the target. Losing nonces build no STARK; the winner is proven once | P `NC:docs/protocol/upgrades/017-anthropos.md`, `NC:crates/apps/zk-pow-miner/README.md` |
| Before v%5 | The proof was the ticket: "A miner must therefore regenerate the complete proof before it can test another nonce"; about 450 million expected full proofs per block | P 017-anthropos.md, `NC:docs/protocol/upgrades/015-zoe.md` |
| Proof system | Hoon STARK over Goldilocks with a cubic extension, Tip5, FRI; blowup 64, folding factor 8, 8 spot checks; the project claims no more than "roughly 48-to-50-bit FRI parameter target" | P eight.hoon, 015-zoe.md |
| Proof size, prover time | Not found | — |
| Verifier time | 340.85 ms (%2) and 518.87 ms (%3) median, Apple M4 Max | P 015-zoe.md |
| Block time, difficulty | 150 s since height 65,500 (was 600 s); aserti3-2d with median-of-11 timestamps; per-puzzle ASERT lanes since 126,000; about 70% AI / 30% ZK since 147,500 | P `014-aletheia.md`, `016-logos.md`, 017-anthropos.md |
| Fork choice | Heaviest by accumulated expected work, AI work converted to ZK work at a fixed exchange rate (14,285,714 MAC per Tip5 hash from 154,500); heights 126,000 to 154,499 pinned to block ids published by an explorer | P 016-logos.md, 017-anthropos.md |
| AI puzzle | Pearl-compatible tiled INT8 matmul; certificate is a Plonky3 batch STARK (Goldilocks, BLAKE3) with a recursive layer and a compact BLAKE3 layer: about 122 KiB, about 28 s and 5.5 GiB on an M2 Max; verified by a Rust jet that needs a setup table of about 15 minutes; merge-mined with Pearl | P `NC:crates/lib/ai-pow-zk/docs/ARCHITECTURE.md`, `NC:crates/lib/ai-pow/docs/2026-07-17_DUAL_PUZZLE_CONSENSUS_AUDIT.md`, 016-logos.md |
| State | Bitcoin-style UTXO "notes"; M-of-N Schnorr over the Cheetah curve; NoteV1 adds a data field | P `NC:docs/architecture/tx-engine/01-utxo-model.md` |
| Light client | None found in the repository | P tree listing |
| Not yet | General Nock proofs in transactions ("This change has not happened yet"); privacy ("soon-to-be private"); the AI compute market is "we intend"; the Base bridge has withdrawals disabled | P zk-compute-network-eli5.md, nockchain-eli5.md, `NC:docs/vision/ai-compute-network-eli5.md`, `NC:crates/bridge/bridge/docs/architecture.md` |

Not verified: the Q1 date in the thread ember saw; Nockchain's tip height and hashrate.

### Pearl and cuPOW

| Question | Answer | Source |
|---|---|---|
| Paper | "Proofs of Useful Work from Arbitrary Matrix Multiplication", Ilan Komargodski and Omri Weinstein in v4 (2025-11-13), the current version; v1 to v3 also list Itamar Schen | P arxiv.org/abs/2504.09971 |
| Construction | Noise E = E_L E_R, F = F_L F_R from a random oracle on (σ, A, B); A' = A+E, B' = B+F; the ticket is a hash of every intermediate r×r block product; denoise C = C' − [(A F_L) F_R + E_L (E_R (B + F_L F_R))] | P §2, §6.5 |
| Hardness | Assumption 6.4, a conjecture: no algorithm computes all intermediate values of multiplying two random n×n rank-r matrices in time o(n^(ω_r+1)/r) ("a batch of low-rank random linear equations") | P §6 |
| Overhead | 1+o(1) over naive matmul (not over fast matmul); the first instantiation has α ≥ 3 | P §6.4 |
| Paper's verifier | Recomputes the transcript (Definition 5.1); Remark 2.2 proposes a SNARK instead | P |
| Pearl chain | Pearl Research Labs; Go node (btcd fork), XMSS signatures, SPV client with compact filters, vLLM miner plugin; genesis 2026-04-27; 3 min 14 s blocks, WTEMA difficulty; pools turn plain shares into Plonky2/STARKy certificates | P `PR:README.md`, `PR:node/chaincfg/genesis.go`, `PR:node/chaincfg/params.go`, `PR:docs/moe-fork-upgrade-guide.md` |
| Jackpot analysis | Youlong Ding, arXiv 2610.25347 (2026-10-18): the four-check jackpot policy is "rather ad hoc"; replaced by one sensitivity condition checked in O(n³(1+log\|S\|)), letting miners choose their noise magnitude | P arxiv.org/abs/2610.25347 |
| Usefulness in practice | Basu, arXiv 2606.04819: about 24 EH/s, about 320k GPU-equivalents, the dominant miner contains no inference code and random matrices are accepted by design | S (one preprint); also cited in `hfhss/paper-dark-pouw/main.typ:78` |

### Starknet, the reference for validity-proved contracts

S-two (Circle STARKs over M31) proves every block since about 2025-11-03 (S starknet.io blog). SHARP
aggregates by recursion and an L1 statement verifier registers facts (P docs.starknet.io/learn/protocol/sharp;
the docs still use the future tense). State is two height-251 Merkle-Patricia tries (P
docs.starknet.io/learn/protocol/state). Blocks of at most 9.5 s, three StarkWare sequencers; staking v3
(finality at 2/3 of stake) in progress, decentralised proving is "Phase 5" (P starknet.io/roadmap).
Confidential transactions through SNIP-36 in v0.14.2 (P starknet.io blog, 2026-04-20); shielded
ERC-20s live 2026-06-09 (S theblock.co/post/404008). No proof size or L1 gas figure was found.

## 2. What the tree has

### 2.1 Dark-PoUW (`hfhss/crates/dark-pouw`, started 2026-11-28 in `~/dev/hfhss`, imported 2026-12-05)

**What a block's ticket proves.** `pouw.rs` and `proof_freivalds.rs` follow cuPOW: a job commits A
(activation strips) and B (weight strips) in a TurboSHAKE256 Merkle tree; the header (σ, η, root)
seeds low-rank GL_r noise; every 16×16 sub-tile of every r×r tile product is hashed into a ticket.
`WinningTileProof` opens a 16×r and an r×16 strip with Merkle paths and the claimed sub-tile; the
verifier recomputes the noised strips from the header and checks the sub-tile, O(r²) work. It does not
show the whole product was computed; that rests on cuPOW's conjecture. `weight_binding.rs` requires the
B strip to come from a registered `PTQ1_0` ternary weight whose 128×128 block passes rank screens
(full rank ≥ 127, off-diagonal 32×32 ≥ 24, Kronecker unfolding ≥ 12), so the miner cannot choose
structured weights; signed Hadamard transforms still need a governance-attested registry
(`hfhss/README.md`, Assumptions).

**What "dark" adds.** The miner sees only encrypted activations: Matrix-LWE over Q5 with d = 2560
(`bonsai_ternary_pouw.rs`), sparse LPN over M31 with three custodians (`lpn_mask.rs`, `lpn_pouw.rs`),
or zero-custodian RLWE (`zero_custodian_pouw.rs`, `stream_reinspire.rs`). Weights are public and
registered. The buyer's product is settled before any key is used: Freivalds modulo p61 and M61
(`settle_integer_gemm`, `settle_q5_lift`) or pair-held probes (`LpnSettleKey`). So the useful work is
private inference on a public model, settled exactly.

**Useful versus idle tickets** (`chain.rs`). A useful ticket is one pass (η = 0) per (job, bonded
miner key), its σ binds the parent, height, target, job, payload and miner, and it earns the idle base
γW plus a bonus capped by fees burned for the job; an idle ticket grinds nonces on a registered weight
and earns γW (γ = 1/2 by default). The burn rate is governed by the chain's own trailing burn.

| Item | Class | Number | Evidence |
|---|---|---|---|
| GPU miner, `ffn_gate` 5120×17408, T = 2048, RX 6750 XT | measured | 61.87 ms (11.80 TOPS) vs stock ggml 66.26 ms | `hfhss/README.md` table; `hfhss/validation/results/` |
| Full 64-layer Bonsai-27B MTP, every matmul settled | measured | 13.19 s/token, 3,627/3,627 settled | `hfhss/README.md` |
| LPN-PoUW `gate_up` T = 4 | measured | 99.8 ms online vs 989.8 ms five-plane | `hfhss/notes/lpn-pouw-and-bounty-chain.md` §4 |
| Honest vs zero-activation shortcut | measured | c_eff ≤ 1.0031 kernel on 8 GPU configs | same, §5 |
| Winning-tile proof | measured | 13,608 B; verify 1.17 to 1.92 ms | `hfhss/validation/results/dark_pouw_gpu_chain_and_lpn.json` |
| Vulkan miner bit-exact with the CPU miner | measured | `all_gpu_cpu_bit_exact: true` | lpn-pouw note §2.2 |
| 20-block GPU chain run (ASERT, escrow) | measured, historical | 8.74 s on RX 6750 XT | lpn-pouw note §6; its binary `dark_pouw_chain_bench.rs` was deleted on 2026-12-06 (87fa6c249), so it cannot be rerun |
| `chain.rs` block templates and the ticket's own relation (`verify_dpwt_ticket`: signatures, bond at the era, registry, tile) | test | `dpwt_ticket_leaf_era_gate_weight_registry_and_both_signatures` | `hfhss/crates/dark-pouw/src/chain.rs`; ASERT, `ChainState`, the governor and the chain half of the checkpoint check were deleted when the spine host began evaluating the emitted chain class |
| `epoch_pouw` (one ticket per token, folded check) | test | designated-verifier check by custodians | `epoch_pouw.rs` |
| `skinny_denoise_exact`, `marginal_tile_uniform_bijection_mat`, `overhead_amgm`, `public_freivalds_sound_ratProb` | theorem (algebra, general) | | `hfhss/lean/Hfhss/DarkPouw.lean` |
| `lpn_pouw_e2e_exact`, `lpn_pouw_pair_coheld_sound` | theorem | | `hfhss/lean/Hfhss/LpnPouw.lean` |
| `settle_integer_gemm_sound` | theorem; hash-to-uniform not mechanized | | `hfhss/lean/Hfhss/SettlementSoundness.lean` |
| `dpwt_public_verify_sound_or_collision`, `bonded_one_pass_grinding_cap`, `asert_timestamp_jump_no_work_amplification` | theorem about a model of `chain.rs` | | `hfhss/lean/Hfhss/ConsensusTicketSound.lean` |
| `dpwt_fork_choice_rejects_timestamp_accelerated_fork`, `governed_self_deal_no_cheaper_than_idle` | theorem about a model; the second needs the burn floor at or above η times the cost of a block | | `panzk/lean/PanZk/Layerless/DpwtForkChoice.lean` |
| DPWT verified on Solana | missing | `pouw_receipt.rs:7-9` says so; no DPWT, PTJ1, PTC1 or erasure code exists in `dreggference-program` or `dreggference-col-dispute` | contradiction to fix |

The Manual has no Dark-PoUW chapter; ch14 mentions only a local helper binary.

### 2.2 The spine: a single-node chain

| Item | Class | Evidence |
|---|---|---|
| `NecessityState` (note MMR root, sorted-gap nullifier tree, era ring, fee excess, height, cum_work, weight registry root, mortal ring) and its one transition | test (24 tests, e.g. `layerless_spine_end_to_end_conservation_permuted_bushel_tab_nft_tct_dpwt_and_fork_choice`) | `panzk/crates/panzk-zkvm/src/layerless_spine.rs` |
| Same, in Lean (`spineStep_*`, `nf_reorg_invariant`, `price_path_independent`) | theorem about a model; the Rust is a hand mirror checked by value parity (`fake_exp_and_telescoping_match_lean_spine_transition`) | `panzk/lean/PanZk/Layerless/SpineTransition.lean` |
| One block as a cell-class step (ledger by `spineStep`, ticket statement as a leaf, ASERT, time window, content binding, governed work): `accepts_iff`, `valid_cumWork_lt`, `run_cumWork`, `prefers_trichotomous` | theorem (56482b105); emitted as `chain_step.{wprog,ports,hints,layout}` (`ChainProg.lean`, 718c09be0), evaluated by the spine host (`panzk-zkvm/src/chain_cell.rs`) | `panzk/lean/PanZk/Layerless/ChainBlock.lean` |
| Conservation kernel as emitted bytes | theorem about the artifact (`conservationWprg_sound_iff`, `permutedConservationSlab_sound`) | `WprgEmit.lean`, `PermutedConservationSlab.lean` |
| `panzk-spined` daemon: framed TCP, 26 opcodes incl. `APPLY_CHECKPOINT_BLOCK`, hash-chained journal | test (9) | `panzk/crates/panzk-zkvm/src/spined.rs` |
| `ForkTracker` (multi-branch, finality depth) and its block producer `produce_at` (`dark_pouw::chain::LpnProducer`) | test `three_nodes_agree_on_the_heaviest_chain_by_cumulative_work` (f319563b8; was dormant) | `panzk/crates/panzk-zkvm/src/spine_forks.rs` |
| Light-client checkpoint: a sheetpan proof that the nullifier tree took exactly the block's nullifiers and the burned fee | test (2) | `spine_sheetpan.rs`, `dsig-v2/crates/dsig-sheetpan/src/{block,nft_step}.rs`; does not cover turn validity |
| Spine throughput | missing ("3 ms" in `layerless_bridge.rs` has no measurement) | |
| `LAYERLESS-EXPERIMENTAL.md`, cited by `DpwtForkChoice.lean` | missing from the tree and its history | |

### 2.3 Proofs, recursion, light clients, lifted execution, inference

| Item | Class | Number | Evidence |
|---|---|---|---|
| BLAKE3 hash prover, one core | measured | 88.98 µs per compression (Plonky3 STARK 292 µs, 3.63 MB proof; Flock 19.3 µs, 361 KiB) | `~/.dww-xbus/arxfloor/STATE.md:211`; `dsig-v2/lean/Dsig/Cost/Baselines.lean` (still says 109.7) |
| Four-child join | test + measured | 12.3 s total, 352,400 B, decided in 35 ms (hbox, 4 threads) | `panzk/crates/panzk-zkvm/tests/cycle_shared.rs:98`; `docs/notes/cycle-budget.md` |
| Receipt size, verify | measured | 309,832 to 351,704 B; 31 to 47 ms | `docs/notes/cycle-budget.md` |
| Recursion soundness | theorem, conditional on `Residual`; some rows still hand-written Rust | | `panzk/lean/PanZk/Zkvm/CycleSound.lean:860-939` |
| 32-byte-digest profile (`common128`) | Lean model only: 2^26 rows to 122 KB | | `docs/notes/hyperparameters.md:264-311` |
| Ethereum: six sync-committee periods folded | test + measured | receipts 308,648 to 312,712 B, verify 72 ms; BLS aggregates stapled beside, 3,326,256 B for six | `panzk/crates/panzk-zkvm/tests/eth_light_cycle.rs:169`; `~/.dww-xbus/ethlc/STATE.md` |
| Alpenglow mainnet certificates | test + measured | 579 KB per certificate proof, 76 ms verify; join to bank hash is `run_finalizes` plus an emitter run, not inside a receipt | `dsig-v2/crates/dsig-sidecar/src/bls12381.rs:981`; `panzk/lean/Solana/AlpenglowBlock.lean:636` |
| EVM block 26651203 lifted | Lean census | 955,472 instructions, 205 transactions; no proof bytes yet | `~/.dww-xbus/evmlift/STATE.md:71-85` |
| EVM transactions between state roots | test (plain transfers, WETH9) | | `dreggference/crates/dreggference-sdk/tests/evm_plain_transfer.rs:108` |
| Solana lane form of TransferChecked | measured + theorem | 23.7 µs per lane (the compiled lifted path is about 152) | `panzk/crates/panzk-zkvm/tests/checked_lanes.rs:60-73`; `solana-lift/lean/SolanaLift/CheckedElim.lean:83` |
| RISC-V lift | missing (Lean ISA semantics just started) | | `~/.dww-xbus/rvlift/STATE.md` |
| fp16 Lean inference reference | measured | 2.3 to 4.0 s per token on the Mac | `dsig-v2/lean/Dsig/Infer/Reference.lean`; `~/.dww-xbus/zkreplay/STATE.md` |
| Priced proof, "1.5 min per token for a 2B model on 24 cores" | no source found in the tree, the lane STATE files or the bus | | |
| Lattice PCS (OuterLab71) | measured | 62,669 B at 2^20 (Everyday80) | `docs/notes/lattice-akita.md` §2 "Measured sizes" |

### 2.4 Payments, cells, transport

| Item | Class | Number | Evidence |
|---|---|---|---|
| Solana JoinSplit, Banked key | measured (LiteSVM) + test `joinsplit_d12_banked` | 39,229,704 CU, proof 268,890 B | `docs/notes/solana-workloads.md:146` |
| EVM S03 salted transfer | measured | 11,909,423 gas | `docs/notes/p3-salted-delivery.md:40-43` |
| `saltedDelivery_refines`, `paymentVault_refines` | theorem about the emitted bytecode | | `dreggference/lean/Dreggference/Evm/NativePayment.lean:353-405` |
| Voice, escrow, capability cells | theorem about the compiled circuits | escrow 22,322 rows | `panzk/lean/PanZk/Bushel/{VoiceCell,EscrowCell,CapCell}.lean` |
| Voice cell as a Lean-compiled Solana program | test (LiteSVM) | | `dreggference/crates/voice-cell-rs/tests/lean_sbpf_voice_litesvm.rs:505` |
| Tab escrow cell inside the spine | test `layerless_spine_settles_dvch0001_payword_voucher_end_to_end` | `tab_escrow.wprog` 39,784 B | `layerless_spine.rs` |
| Mesh market over iroh QUIC | test `market_settles_on_pool5_deposit_retain_onward_and_withdraw` | | `dreggference/crates/dreggference-node/tests/market_pool5.rs:135` |
| ZODA erasure-coded DA | test (3), attached to nothing | | `dsig-v2/crates/dsig-binfield/src/zoda.rs` |
| Onion relay and k-of-n Reed-Solomon transport | test | | `onion/crates/dregg-onion/src/{conveyor,coded}.rs` |
| Gossip, mempool, block propagation | missing | | |
| `/consensus` | verifies other chains (Votor, bank capture, Fulu finality); not a consensus of our own | | `consensus/src/votor.rs` |

Lineage outside the tree: `~/dev/breadstuffs/blocklace` (17,415 lines of Rust, a Cordial-Miners BFT
DAG, last touched 2026-08-09) and minidregg's Simplex consensus in Lean (`~/dev/minidregg/Kernel/GenericSimplex*`).
Ember's own words on the subject (`~/dev/collected-writings/prompts/by-project/breadstuffs.md`):
"nockchain is silly/foolish, compared to the dregg design" (2026-07-19); the "proof-native semantic
computer" frame (same day); a report that "STARKs don't work for pow/pouw" (2026-10-01, which
Nockchain's own move to hash-then-prove partly bears out); "can the consensus heartbeat cover traffic
be carrying zkpouw type payloads" (2026-10-01); and Morpheus's quiescence, no blocks without activity
(2026-05-23). In the Manual's terms (ch01), the workshop has built validity and recovery and has
borrowed ordering from Solana and Ethereum; a chain of our own is the ordering piece, so it belongs
to the crust that ember is solidifying first.

## 3. The design questions

### Q1. What is the work?

| Option | Progress-free? | Useful fraction | Security assumption | In the tree |
|---|---|---|---|---|
| (a1) Proof of a fixed puzzle, proof as ticket (Nockchain before v%5) | Yes per attempt, but each attempt is a whole proof | 0 | Random oracle and STARK soundness (Nockchain claims 48 to 50 bits) | Not built; Nockchain has abandoned it |
| (a2) Proof of a useful statement with a nonce, proof as ticket | Only if one proof is much shorter than a block | 1 per block out of all attempts: the losing proofs prove the same statement again | Proof soundness, plus the requirement that the nonce re-randomizes the whole proof (otherwise the miner reuses the commitments) | Not built |
| (a3) Each distinct paid proof job is one draw (one pass per job and bonded key) | Yes when jobs are short relative to the block interval | High if jobs are sharded among miners (HRW, as the Dark-PoUW paper proposes) | Proof soundness; sybil bound by bond (`bonded_one_pass_grinding_cap`); self-dealing bound by burn (`governed_self_deal_no_cheaper_than_idle`) | The DPWT ticket rules exist; the ticket would be over proof digests instead of tiles |
| (b) Dark-PoUW tile tickets | Yes: every 16×16 sub-tile is an independent draw | 1 + o(1) over naive matmul (paper); c_eff ≤ 1.0031 measured | cuPOW Assumption 6.4 (a conjecture), random oracle, weight admissibility plus a governed registry; privacy from Matrix-LWE or LPN with an honest custodian pair, or RLWE zero-custodian | §2.1, measured and tested |
| (c) Both, as two difficulty lanes | Each lane on its own | — | Both, plus the exchange rate between lanes (Nockchain fixes it by upgrade) | Idle and useful tickets already share one target at different weights |

How Nockchain kept proving fair: it did not; it stopped making the proof the ticket. Before v%5 every
nonce meant a full proof, which is memoryless but makes the fastest prover win in proportion to its
proving rate, and it left grinding paths (Merkle twiddling, partly closed by v%3). The usual answers
to the memory problem are a nonce inside the statement (a2), many short proofs, or a lottery over
proof digests; all of them either waste every losing proof or, to keep the losers useful, turn into
(a3), where each draw is a distinct job. (a3) is the DPWT useful ticket with a proof digest in place
of a tile, so the economics carry over unchanged; what does not carry over is a hardness argument that
a proof's digest cannot be had for less than the proving work. With a nonce in the Fiat-Shamir seed
and hiding masks drawn from it, a digest costs a proof, but a proof job is coarse (a child proof is
1.6 to 1.8 s, a join 5.4 s), so the draws per block are few and the variance high.

**Recommendation.** The work is (b): Dark-PoUW tickets on registered ternary weights, the LPN-M31
profile by default (one exact plane, 9.92× faster online than five-plane MLWE), useful tickets from
paid encrypted inference, idle tickets at γ. Proofs do what tickets cannot: each block carries a
validity receipt, and a proving market paid from fees produces it. That is useful proving paid by
demand, not by lottery. (a3) stays a research lane: a second ticket lane over the digests of paid
proof jobs, worth building once per-job proving is short and the miner set is large. State the cuPOW
dependency plainly: usefulness and fairness rest on a conjecture and on the registry refusing
structured weights.

### Q2. What is a block, and what does a light client hold?

Today a block is `CheckpointBlock { turns, nft_proof, mortal_proofs, ephemeral_links, dpwt, now_ms }`
(`layerless_spine.rs`); the DPWT ticket's `tx_root` binds the block's content (turns root, post
nullifier root, burned fee) through the chain class's `content`, `sigma` and `bound` hash ports
(`ChainClass::template`, checked as `why.unbound`), so the mining is bound to the block body. A full node checks every turn
proof; a light client checks only the sheetpan nullifier step, and the cursor a node exports is its
claim of the rest (`spine_sheetpan.rs`).

Recommended block: the same header, plus one receipt whose statement is "the spine went from state
root S to S' by these turns, these nullifiers and this ticket": turn proofs folded by four-child joins,
the nullifier insertion (the sheetpan block, already proved), the ticket's O(r²) strip check and the
ASERT and cum_work arithmetic. Per epoch, the block receipts fold into one chain receipt ("a receipt
at count n says there are n steps of this relation", `dsig-v2/lean/Dsig/Infer/Cycle.lean`). A light
client holds the tip header, one receipt (about 350 KB today; 122 KB modelled for `common128`) and the
note MMR peaks; a note owner rolls a membership witness forward from published commitments
(`spineRun_extends_note_witness`). State is cells: one receipt per cell, joins for joint actions (ember's
decision), notes for fungible value, shielded with Orchard-style nullifiers as the spine already does.
Contracts are cells written as Bushel classes in Lean, and lifted programs of other chains become cell
classes whose step relation is the lifted circuit (EVM transfers and WETH9 today; Solana lane forms).
Light clients of other chains (Ethereum, Alpenglow) enter as cells too, which gives the bridge.

### Q3. What is missing, by size

| Piece | Size | What exists |
|---|---|---|
| Peer network: turn and block gossip, state sync | Large | iroh QUIC in `dreggference-node`; onion relay; breadstuffs blocklace and minidregg Simplex as lineage |
| Block validity receipt (fold of turns, nullifiers, ticket, work arithmetic) | Large | Four-child joins, sheetpan nullifier step, conservation slab; the ticket check in a circuit is unwritten |
| Lean statement of the block relation over what runs (the spine is a hand mirror today) | Large | `SpineTransition.lean`, `DpwtForkChoice.lean` as models; conservation artifacts proved |
| Data availability | Medium | ZODA (`dsig-binfield/src/zoda.rs`) and k-of-n coding, attached to nothing |
| Block producer loop (miner to `DpwtCheckpointBlock` to `apply_checkpoint_block`) | Done for one process (f319563b8) | `ForkTracker::produce_at`, `LpnProducer::mine_useful` |
| Fork handling under test | Done (three trackers agree, f319563b8) | `ForkTracker` |
| Mempool and fee market | Medium | Era-pinned bucket fees and fee-excess telescoping (`price_path_independent`) |
| Genesis and upgrade (re-genesis) | Small / medium | `panzk-spined init`, `SpinedGenesis`; re-genesis appears only in `docs/foundations/survey/minidregg.md:488` |
| Economics: subsidy, issuance, custodian pay | Medium, needs ember | Burn governor (theorem about model); nothing on issuance |
| Finality beyond cumulative work | Open | None |

### Q4. Ahead and behind

| Axis | Nockchain | Pearl | Starknet | Us | Verdict |
|---|---|---|---|---|---|
| Live network | Since 2025-05-21 (S nockchain.org) | Since 2026-04-27 (P genesis.go) | Live L2 | Single node, no peers (§2.2) | Far behind |
| Useful work | Pearl matmul on cleartext INT8, 70% of blocks (P 017-anthropos.md) | Matmul, self-seeded in practice (S arXiv 2606.04819) | — | Encrypted activations, real 27B weights, every product settled (§2.1) | Ahead on privacy and settlement; not deployed |
| Ticket verification | AI certificate about 122 KiB, 28 s to make (P ARCHITECTURE.md) | ZK certificate by pools (P PR:docs) | — | 13,608 B, 1.2 to 1.9 ms, no certificate needed by full nodes | Ahead for nodes; a succinct form is needed only inside our receipts |
| Self-seeding economics | Not found | Self-seeding observed (S) | — | Useful bonus only from burned fees (`governed_self_deal_no_cheaper_than_idle`, about a model) | Ahead in design, unproven in deployment |
| Proof system | 48 to 50-bit FRI target; verify 341 to 519 ms (P 015-zoe.md) | Plonky2/STARKy | S-two, Circle STARKs | Classical128, 31 to 72 ms verify, conditional on CWYZ26 and `Residual` (§2.3); Flock is 4.6× faster per hash | Ahead of Nockchain; behind Flock on raw speed |
| Contracts | Roadmap (P eli5) | None | Cairo, general, live | Cells with theorems about compiled circuits; lifted EVM/Solana pieces (§2.4) | Ahead of Nockchain and Pearl; behind Starknet on generality and deployment |
| Privacy | Roadmap (P eli5) | None found | SNIP-36, shielded ERC-20s (P, S) | Shielded notes in the spine (tests); JoinSplit 39.2M CU; S03 11.9M gas | Ahead of Nockchain; level with Starknet in kind, not deployed |
| Light client | None found | SPV, compact filters (P README) | L1 verifier contract | Own chain: nullifier step only; other chains: Ethereum and Alpenglow in proofs (§2.3) | Mixed |
| Post-quantum signatures | Schnorr over Cheetah (P 01-utxo-model.md) | XMSS (P README) | Not assessed | ML-DSA-44 plus Ed448 on every DPWT checkpoint (`chain.rs`) | Ahead of Nockchain |
| Formal statements | Not assessed | Not assessed | Not assessed | Lean for fork choice, burn, conservation; artifacts for the kernel; models for the spine | Ahead in kind; the spine's theorems are not yet about the running code |

So ember's sense is half right: on work, privacy, contracts and the proof system the tree is past
Nockchain, in tests and measurements. On being a chain, it is behind, because nothing is networked
or deployed.

### Q5. The smallest true demonstration

Three spine nodes on one machine, then two. Each block is mined with LPN-M31 tickets over a real
Ternary-Bonsai-2.5-27B projection (`down`, 17408×5120, as in the 20-block run), with a paid encrypted
product settled for a buyer. Each block carries a receipt that a fresh receiver with only the genesis
state checks. Across the run, one shielded payment and one Tab escrow cell call go through.

| Part | Status |
|---|---|
| Spine state, turns, conservation proofs, tab cell, nullifier tree, DPWT verify, ASERT, cum_work | Exists (tests) |
| Miners, CPU and Vulkan, on real weights; three-custodian LPN settlement | Exists (measured) |
| Sheetpan nullifier checkpoint for the light client | Exists (tests) |
| Producer loop: miner output into `DpwtCheckpointBlock` bound to the turns root | Glue |
| `ForkTracker` in `spined`, with tests | Glue |
| Block and turn relay among three `spined` processes (iroh is in the tree) | Glue, small network layer |
| Fresh-receiver command: genesis plus blocks plus receipts gives the tip | Glue |
| Receipt per block covering turn validity, not only nullifiers | Build |
| Ticket strip check inside the receipt | Build (optional for the demo: the receiver checks it natively in about 2 ms) |
| Lean block relation over the emitted artifacts | Build (Lean leads) |

Order: (1) state the block relation in Lean over the emitted kernel and the DPWT check; (2) producer
loop and `ForkTracker` with three hosts in one process; (3) relay among processes; (4) the receipt per
block; (5) payment, cell call and the fresh receiver. Steps 2 and 3 need no new cryptography; step 4
is the real work, and it is the same work the polis needs (recursion with no host checks for many
small turns).

## 4. Corrections found on the way

* `hfhss/crates/dark-pouw/src/pouw_receipt.rs:7-9` claims DPWT and PTJ1/PTC1 are verified on Solana
  SBF; no such code exists in `dreggference-program` or `dreggference-col-dispute`.
* `panzk/crates/panzk-zkvm/src/layerless_spine.rs` gives `conservation_k4.wprog` as 28,246 B; the emitted file on disk
  (`panzk/crates/panzk-zkvm/artifacts/`) is 13,858 B.
* `SpineTransition.lean` lists 8 `NecessityState` fields; the structure has 9 (`mortalRing`).
* `DpwtForkChoice.lean` cites `LAYERLESS-EXPERIMENTAL.md`, which is not in the tree or its history.
* `hfhss/notes/lpn-pouw-and-bounty-chain.md` §7 runs `dark_pouw_chain_bench`, deleted in 87fa6c249.
* The cuPOW citation in `hfhss/paper-dark-pouw/main.typ:320` had "R. Schen" and the v1 title; corrected to v4 (two authors), noting that v1 to v3 list Itamar Schen.
* Manual ch18, ch20 and `docs/map/survey/wraps-recursion-chain.md` predate the cycle receipts and the
  light clients ("recursion is a hypothesis", "predicts no proving time").
