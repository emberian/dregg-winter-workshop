# dark-pouw chain / bounty pool / receipts review (read-only)

Lane: hfhss/crates/dark-pouw/src/{chain,bounty_pool,pouw_receipt,pouw,cheater,weight_binding}.rs in full, proof_freivalds.rs in full (settlement part), lpn_pouw::verify_lpn_winning_tile, panzk layerless_spine apply_block (caller of the verifier).

## 0. Is it live?

- BountyPool: zero callers outside bounty_pool.rs itself. rg for `BountyPool|bounty_pool` (excluding target) hits only dark-pouw/src/{lib,bounty_pool,chain}.rs doc comments, hfhss/notes/lpn-pouw-and-bounty-chain.md, hfhss/paper-dark-pouw/main.typ, hfhss/lean/Hfhss/ConsensusTicketSound.lean.
- accept_public_checkpoint: only bounty_pool.rs tests (1571).
- verify_block / mine_block / Block / BlockTemplate legacy path: only bonsai_ternary_pouw.rs (in-crate demo, :32,:936,:982) and chain.rs tests. panzk settlement_wire.rs:6,874 serialises `BlockTemplate` as a field of DPWT payloads, nothing else.
- LIVE-ish part: `verify_dpwt_checkpoint_block`, `ChainState`, `BondedWorkerSet`, `BurnGovernor`, `AsertParams`, `VerifiedDpwtCheckpoint`, `WeightRegistry` are consumed by panzk/crates/panzk-zkvm/src/layerless_spine.rs (apply_block :2474, apply_dpwt_checkpoint :3200) and spined.rs (the `panzk-spined` daemon, apply at :1893). dreggference-node/src/settlement.rs:51 imports `panzk_zkvm::spined::SpineRpcClient` for `SpinedSettlementBackend`, an ALTERNATIVE to `SolanaSettlementBackend` ("makes no Solana call", settlement.rs:12-14). So: dreggference-node can talk to a spine daemon whose checkpoint verifier is this chain; the Solana programs (dreggference-program, SBF, wire) do not depend on any of chain.rs/bounty_pool.rs. dreggference-node's other uses of dark_pouw are crypto helpers (stream_reinspire colshard, IntWeight, weight_digest_i8, Freivalds), not the chain.
- No production miner/caller of the spine checkpoint RPC found; spined checkpoints are produced in tests (spined.rs:2864, layerless_spine.rs tests). spined is a single daemon: no peer fork choice runs (prefers_chain has no non-test caller I found).
- Net: BountyPool design is an unwired second settlement design carried in the tree (bounty escrow, HRW sharding, slashing, EIP-1559 fee). The PoW checkpoint verifier is wired into the panzk "layerless spine", itself reachable from dreggference only through the optional Spined backend.

## Findings

### F1 (high, CONFIRMED) digest mode (and primes, dims) in a DPWT checkpoint are prover-chosen
- chain.rs:1281-1293 `DpwtProofPayload::{LpnM31{dims,dm}, MlwePtq1{dims,primes,dm}}`; chain.rs:1526-1533 verify passes `*dm`, `dims`, `primes` from the payload straight into verify_lpn_block / verify_ptq1_block. Nothing compares dm to TurboShake256.
- pouw.rs:27-37 documents TurboShake256 as "Canonical consensus ticket digest" and ArxFold as "heuristic benchmark control", NhUniversalTurboShake as "not the consensus default".
- Pool path: BountyKind carries `dm` (bounty_pool.rs:57-70), poster chooses it; post_job_with_fee (606-682) never restricts it; for MLWE only `primes == primes5()` is enforced (617).
- Attack: miner (or self-posted job) picks ArxFold (register-only fold, no Keccak) or NH: cheaper ticket hashing per sub-tile at same credited work; ARX universal fold is not a random oracle so ticket distribution/grindability is unanalysed. In the spine path nothing at all pins dm/primes.
- Fix: verify_dpwt_checkpoint_block takes `expected_dm`/`expected_primes`/canonical dims from chain params; reject otherwise; post_job rejects dm != TurboShake256.

### F2 (high, CONFIRMED) DPWT ticket does not commit to the block it is attached to; state not in PoW prev_hash
- sigma = H(prev_hash,height,target,coinbase,tx_root) (chain.rs:420). For UsefulBounty tx_root MUST equal derive_job_miner_sigma(...) (1499-1508); for IdleAudit tx_root is free and unconstrained. Signing digest (1376-1400) covers chain_id, kind, payload.block_hash, weight, pq key: no turns, no nullifier/commitment roots.
- layerless_spine.rs apply_block: `block.dpwt` is verified (2474) but never compared to `block.turns`/nft_proof (only tx_root hit in that file is a test at 3356). `self.dpwt_chain.tip_hash` = payload.block_hash (chain.rs:1539, apply 3200) which excludes the ledger; the state-committing `self.tip_hash = tip_digest_from(...)` (3191) is a different value and is not what the next ticket's prev_hash uses.
- Consequence: a valid signed ticket can be re-attached to any other turn list (censor, substitute own turns, choose fee_burned after the ticket is found: `fee_burned` is recomputed from attached turns, 2468-2473, not committed); the miner can equivocate content at the same dpwt tip at zero cost; two ledgers share one PoW tip hash and cum_work. Whether this bites depends on spined's trust model (RPC `Checkpoint` mutation is unauthenticated at parse_mutation, spined.rs:1870-1894), but the verifier's own doc claims "committee-free fork-choice".
- Fix: bind tx_root (for both kinds) to the block's content digest (turns_root || nft_root || fee_burned) and require it in verify_dpwt_checkpoint_block; make dpwt_chain.tip_hash the state-committing tip.

### F3 (medium-high, CONFIRMED) "now" for the future-drift rule is supplied by the block producer
- layerless_spine.rs:1933 `CheckpointBlock.now_ms`, serialised in settlement_wire.rs:1551/1590, passed to verify at 2479. chain.rs:716-724: ceiling = min(tip_time, now_ms) + 6*spacing. With now_ms >= tip_time the real clock never constrains anything, only "tip + 6 spacing per block".
- A producer sets now_ms = u64::MAX and timestamp = tip+6*spacing each block: schedule drift +5*spacing per block, target x 2^(5*spacing/halflife) per block (halflife 2*spacing => 5.6x/block, the test at chain.rs:1892 uses this very number), until max_target. Credited work follows the target so cum_work is not inflated, but the retarget/liveness guarantee and "bounded forward drift" are unenforced; honest later blocks must carry timestamps >= the warped tip. Pool path uses the node clock (bounty_pool.rs:880) so is fine; accept_public_checkpoint takes now_ms from its caller (578-583).
- Fix: validator's own clock, not a field of the block.

### F4 (medium, CONFIRMED) 1-pass useful tickets starve; "one pass" and era gate do not bound grinding
- Bounty tickets must have eta == 0 (bounty_pool.rs:892, 1046; chain.rs:1496) at the chain's required_target (883, 1037), i.e. the same difficulty an idle miner reaches with unlimited eta (idle: no eta rule, chain.rs:1524, bounty_pool.rs:1195-1209 only fixes tx_root/root). A pass wins with prob q = S*target/2^64 where S = subtiles; the target is set so ALL grinding hashrate yields one block per spacing, so q ~ 1/(passes per interval). A job gets (#eligible miners) passes per height, so it is served with probability ~ B*q per height: tiny whenever idle grinding is the bulk of compute. `expected_miner_ev` (561-569) models one draw each and so says useful dominates (test 1578-1600).
- Rationing is also bypassable: post_job_with_fee (606-682) has no per-client limit, allows duplicate payload_digest, fee burned only if the job settles, escrow refunded by expire_jobs (709-721). A miner can post K jobs for ~K locked tokens and get K independent sigmas (job_id in derive_job_miner_sigma, chain.rs:439-456) per height. Era gating (chain.rs:379-385) only limits identities, and a key registered in the last block of era e is active at the first block of e+1 (era_for_height, 332), so the delay is 1..era_len blocks.
- Fix: decouple job settlement from the block lottery (settle on Freivalds + bond independent of ticket), or give job tickets an easier job-specific target; if tickets stay, bind job issuance to a rate limit/fee at post time (burn at post, not at settle).

### F5 (medium, CONFIRMED) burn bonus guard depends on a calibration that defaults violate; burn is self-funded on the pool
- chain.rs:140: bonus = min(fee*rate, full-base) <= full-base: bounded at every path including rounding (floor), saturating_mul, zero fee (min_base_fee asserted >=1, bounty_pool.rs:424) and expiry (no burn on expiry). I found no path exceeding (1-gamma)*W.
- But the economic bound `eta*c <= ref` (chain.rs:177-180) is only a doc: DEFAULT_MIN_BURN_REF = 1 (152-154), BurnGovernor::new only asserts >= 1 (199-204). With defaults, burn_ema=0 so ref=1 and rate = idle*0.5; burning 2 fee units buys a full extra idle block of work (DEFAULT_BASE_FEE = 25 burns 25). On a private fork burn_ema decays to 0 under idle blocks (apply_verified_tip_with_work, 758), base_fee decays 12.5%/block to min 1 (bounty_pool.rs:835-837), and the wash job's burn is paid from block_subsidy minted by that same fork (972-973, 1135). In the pool the burn is not scarce; wash costs (base_fee - subsidy) and doubles that block's work (gamma=1/2): attacker needs ~1/3 not 1/2 of honest work. The spine path is better: burns come from real note fees (layerless_spine.rs:2468).
- Fix: require min_burn_ref >= eta * calibrated mining cost at construction (or derive from subsidy: make wash burn >= subsidy), and charge the burn at post time.

### F6 (medium, CONFIRMED) pool accepts any weight/registry root when none is pinned
- BountyPool::new leaves weight_registry_root None (bounty_pool.rs:354). accept_public_checkpoint (578-602) checks `pinned != *weight_registry_root` only `if let Some(pinned)`, otherwise verifies against the CALLER-supplied root, so a self-built registry of one's own weight passes. post_job_with_fee/submit_* skip UnregisteredWeight when root is None (624, 912, 1064). Idle audit weight is arbitrary (configure_idle_audit 778).
- Fix: registry root mandatory at construction.

### F7 (medium, SUSPECTED) work credit is independent of dims/weight size, but cost per ticket is not; miner picks the cheapest legal job
- target_work(target) = 2^96/target regardless of m,k,n (chain.rs:110). Per-ticket cost ~ 256*r*(1 + r/M + r/N) MACs (cheater.rs:243-244: per nonce M*K*N + K*N*r + M*K*r over S = M*K*N/(256*r) tickets). M=16 decode jobs cost ~10x per ticket more than a large-M audit. verify_dpwt for IdleAudit (1524) and the LPN verifier (lpn_pouw.rs:1014: only d.k==w.k, d.n==w.n, m multiple of SUB_R) put no bound on dims.m or on which registered weight; pool-side idle audit is pinned (1192-1198) but the public path is not. Could not confirm exact cost ratio for the LPN noise (lpn_noised_subtile_m31) but the MLWE form is stated in cheater.rs.
- Fix: price work by canonical (m,k,n) or pin one audit workload in chain params.

### F8 (low-medium, CONFIRMED) legacy API credits full W with no gating
- ChainState::advance (chain.rs:732) / apply_verified_tip (741-744) credit target_work(required_target) = W, double the idle gamma*W, with no bonded worker, signature or weight-registry check; verify_block (471) needs only a registered weight. pub fns; no non-test callers now. Latent: any chain mixing the two paths gives legacy blocks 2x.
- Fix: delete or make pub(crate) test-only.

### F9 (low, CONFIRMED) verification ordering and replay scope
- verify_dpwt_checkpoint_block runs Ed448 + ML-DSA verification (1462-1476) before the cheap worker/era/registry checks (1477-1491): unauthenticated CPU amplification; reorder.
- chain_id is only inside the signature digest (1384), not sigma (420): a ticket is portable between chains that share prev_hash/height/registry; signer can re-sign. Put chain_id in BlockTemplate::sigma.
- BountyPool::register_genesis_worker (447-462) is pub and gives an immediately-active worker at any time (bypasses era gate).

### F10 (receipts, medium, CONFIRMED) BonsaiAuditReceipt does not bind what the doc says
- pouw_receipt.rs:12-16 says it "binds" eight commitments. verify (878-960) only equates each digest to `exp.expected_statement` (verifier-supplied) and verifies four independent artefacts: DPWT tile (header/target/model root from expectation), erasure receipt, PTJ1 column opening. Nothing links: tile header root <-> row_tree_root/bc rows; settled_digest <-> output_tree_root (SettledStatement has a_digest, w_digest, context but no output digest, proof_freivalds.rs:374-384); response/prompt commitments <-> anything. `Settled` itself is not in the receipt and not re-verified. job_statement_digest (352-366) excludes claimant and source_job, which are free export arguments (423-437, 540-554), so an artefact is portable across Solana jobs with the same row root. Tests build the expectation from the receipt itself (1154-1165).
- The ix-0..4 "SBF machine" exercised in tests (1179-1311) is a Rust mirror of dreggference-col-dispute, not the program.
- Minor: `out.push(groups as u8)` (415) wraps at K=32768 (256 groups) if valid_col_dispute_dims admits K=32768.

## Sound (read, found no flaw)
- chain.rs: target_work, checkpoint_block_work arithmetic/caps, governed_work_per_burned_unit overflow (2^125), next_burn_ema_fp, asert_scale_target (poly at f=65535 gives 131071 < 2^17, shifts<64 cannot overflow u128 since scaled < 2^65, negative shifts clamp, div_euclid floor), asert_next_target negative deltas, timestamp median/monotone rule, block/ptq1/lpn hashes, sigma binding of prev/height/target/coinbase/tx_root, verify_block/verify_ptq1/verify_lpn parent/height/target checks, signing digest and conjunctive Ed448+ML-DSA, PQ key pinning, WeightRegistry Merkle membership, era arithmetic and checked_add.
- bounty_pool.rs: conservation accounting (escrow/burn/subsidy/slash), job state machine (Open->Settled/Expired, expiry bounds consistent), authenticate-before-slash (only the signer can be slashed), verify-before-decrypt order, MLWE payload/weight/root binding (922-939), M31/Q5 settlement gated before payout.
- proof_freivalds.rs: probes absorb context, operand digests, dims, bound, primes and full Y before sampling; M31 uses 6 independent GF(M31)^n probes (err <= M31^-6); integer settlement range bound check pins integer across p61*M61.
- weight_binding.rs: opening vs registered root, strip equality, admissibility on opened block, duplicate effective tile rejection; cheater.rs screens (rank/off-diag/Kronecker) are applied on the verification path (weight_binding.rs:208, 302 via verify_winning_tile_ptq1/registered, lpn_pouw.rs:1042 block_admissible_m31). Note cheater.rs solve_plane_* functions are benchmarks only, and the stacked cheater changes cache behaviour not MAC count (tile products still r^3 each), so admissibility is the only defence and it is checked only on the one opened winning block; registry membership does not imply all blocks admissible (all_blocks_admissible at 152 is registrar-optional, WeightRegistry::commit never calls it).
- pouw.rs: trivial; no findings.

## Not covered
- lpn_mask LpnSettleKey::settle_verified failure modes (can a client-supplied job make an honest miner slashed at bounty_pool.rs:1113-1124?).
- bonsai_ternary_pouw::settle_q5_lift challenge derivation; lpn_pouw noise/ticket cost for F7; hfhss_wire TileDisputeBundle parsing; dreggference-col-dispute program vs the Rust mirror; Lean files (ConsensusTicketSound).
- spine_forks.rs / prefers_chain callers; spined's authentication of Checkpoint mutation (F2 severity depends on it).
