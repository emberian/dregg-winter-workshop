//! One block of the useful-work chain as a cell turn, checked by a fresh receiver.
//!
//! A spine node (`SpinedGenesis::build_host`) produces its first block the way node 0 of
//! `three_nodes_agree_on_the_heaviest_chain_by_cumulative_work` does: an empty body and a useful
//! one-pass ticket whose template binds the body's content. The node decides the block by
//! evaluating the chain class Lean emitted (`chain_step.wprog`, `PanZk.Layerless.ChainProg`).
//! The same two calls, the chain's `open` and the block, are then turns of a cell of that class
//! (`Class::kit`), proved by `Cell::attest`. A receiver that registers the class on its own
//! checks the receipt against the proved statement and reads the cumulative work and the spine
//! tip from its state words: they are the node's.
//!
//! The other tests evaluate the emitted program alone, the way a node does, on statements the
//! test writes: its ASERT difficulty and its time window.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test chain_cell -- --nocapture
//! ```
use std::time::Instant;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::chain::{GENESIS_PARENT, LpnProducer, WeightRegistry, miner_pk_digest};
use dark_pouw::lpn_pouw::LpnJob;
use dark_pouw::pouw::Dims;
use dark_pouw::vulkan_miner::{Ptq1Weight, TILE};
use dark_pouw::weight_binding::Ptq1WeightTree;
use dregg_id::ed448::{Ed448SigningKey, SECRET_KEY_LEN};
use panzk_zkvm::bushel_host::{AuthCtx, AuthGrant, Target};
use panzk_zkvm::cell::{Cell, Class};
use panzk_zkvm::chain_cell::{CHAIN_STEP_PORTS, CHAIN_STEP_WPROG, ChainClass, ChainGenesis, ChainRules, ChainWords};
use panzk_zkvm::layerless_spine::NftBatchProof;
use panzk_zkvm::spine_forks::{ForkOutcome, ForkTracker};
use panzk_zkvm::spined::{SpinedGenesis, SpinedGenesisWorker};
use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed};

/// The host and its load averages, printed beside every measurement.
fn machine() -> String {
    let read = |path: &str| std::fs::read_to_string(path).map(|s| s.trim().to_string());
    let host = read("/proc/sys/kernel/hostname").unwrap_or_else(|_| "host".into());
    let load = read("/proc/loadavg")
        .map(|l| l.split_whitespace().take(3).collect::<Vec<_>>().join(" "))
        .unwrap_or_else(|_| "unread".into());
    format!("{host}, load {load}")
}

#[test]
fn one_block_of_the_chain_is_a_cell_turn_a_fresh_receiver_checks() {
    // The registered weight, the job and the bonded miner of the three-node test's node 0.
    let (k, n) = (256usize, 128usize);
    let mut s = 0x3C4A_1E55u64;
    let mut next = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (s >> 33) as u32
    };
    let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
    let scales = vec![0.01f32; n * k / TILE];
    let iw = IntWeight::from_ternary("chain_cell_test", &codes, &scales, n, k, 10);
    let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
    let wtree = Ptq1WeightTree::commit(&ptq);
    let dims = Dims { m: 16, k, n, r: TILE };
    let a_pad: Vec<u32> =
        (0..dims.m * k).map(|i| ((i as u64 * 1_000_003 + 19) % dark_pouw::lpn_mask::P31) as u32).collect();
    let job = LpnJob::commit_raw(a_pad, 16, dims, wtree.record.root);
    let registry = WeightRegistry::commit(vec![wtree.record.clone()]);
    let registry_proof = registry.proof_for(&wtree.record).unwrap();
    let sk = Ed448SigningKey::from_seed([0x11; SECRET_KEY_LEN]);
    let pk = *sk.verifying_key().as_bytes();
    let (pq_pk, pq_sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x11; 32]);

    let chain_id = [0x5A; 32];
    let mut genesis = SpinedGenesis::new(chain_id, 1);
    genesis.weight_registry_root = registry.root();
    genesis.genesis_time_ms = 1_000;
    genesis.genesis_workers = vec![SpinedGenesisWorker { miner_pk: pk, mldsa44_pk: pq_pk.clone(), bond: 200 }];
    let host = genesis.build_host().unwrap();
    let opened = host.chain().clone();

    // Node 0 produces height 0: an empty body and a useful ticket for job 1 at 1,200 ms.
    let producer = LpnProducer {
        chain_id: &chain_id,
        ed448_sk: &sk,
        mldsa44_sk: &pq_sk,
        mldsa44_pk: &pq_pk,
        job: &job,
        weight: &ptq,
        weight_i8: &iw.w,
        tree: &wtree,
        registry_proof: &registry_proof,
    };
    assert_eq!(producer.miner_id(), miner_pk_digest(&pk));
    let ledger = host.state().digest();
    let mut node = ForkTracker::new(host, 8);
    let made = node
        .produce_at(&producer, 1, 1_200, 1_700, Vec::new(), NftBatchProof::Empty, Vec::new(), Vec::new(), None)
        .expect("an empty block with a useful ticket");
    assert_eq!(made.outcome, ForkOutcome::Extended);
    let after = node.best().chain().clone();

    // The two calls as the node made them: `open` from the genesis, then the block.
    let chain = ChainClass::pinned().unwrap();
    let open = chain
        .open_call(&ChainGenesis {
            chain_id,
            rules: ChainRules::new(
                genesis.asert_target_spacing_ms,
                genesis.asert_halflife_ms,
                genesis.asert_min_target,
                genesis.asert_max_target,
            ),
            genesis_era: 1,
            era_length: genesis.era_len,
            ledger,
            cum_work: 0,
            tip: GENESIS_PARENT,
            time_ms: genesis.genesis_time_ms,
            initial_target: genesis.initial_target,
        })
        .unwrap();
    let nargs = chain.layout().slot("nargs").unwrap();

    // The chain's cell: the same calls as turns of the class registered for the cycle.
    let t = Instant::now();
    let class = Class::kit(CHAIN_STEP_WPROG, CHAIN_STEP_PORTS).unwrap();
    println!("chain class [{}]: Class::kit {:.2?}; {:?}", machine(), t.elapsed(), class.capacity());
    const CHAIN: Target = Target::index(40, 1);
    let ctx = AuthCtx::of_grant(AuthGrant::own(700), CHAIN, 3).unwrap();
    let signed = [7u8; 50];
    let mut cell = Cell::open(&class, CHAIN, [1; 32]).unwrap();
    let why = |public: &[u64]| public[class.args()];
    let opened_turn = cell.turn(&class, &ctx, 0, 0, 0, &open[8..nargs], &signed).unwrap();
    assert_eq!(why(&opened_turn.public), 0);
    assert_eq!(opened_turn.after, opened.0, "the cell opens to the node's chain words");
    let block_turn = cell.turn(&class, &ctx, 1, 1, 0, &made.applied.chain_operands, &signed).unwrap();
    assert_eq!(why(&block_turn.public), 0);
    assert_eq!(block_turn.after, after.0, "the cell's block turn reaches the node's chain words");

    let t = Instant::now();
    cell.attest(&class, [2; 32]).unwrap();
    let proved = t.elapsed();
    let (tip, receipt) = cell.proved();
    assert_eq!(tip.blocks, 2);

    // A fresh receiver: its own registration of the emitted class, the receipt, the statement.
    let receiver = Class::kit(CHAIN_STEP_WPROG, CHAIN_STEP_PORTS).unwrap();
    let t = Instant::now();
    receiver.verify(tip, receipt).unwrap();
    let verified = t.elapsed();
    let words = ChainWords(tip.state.clone());
    assert_eq!(chain.cum_work(&words).unwrap(), made.applied.cum_work);
    assert!(made.applied.cum_work > 0);
    assert_eq!(chain.spine_tip_of(&words).unwrap(), made.applied.tip_hash);
    assert_eq!(made.applied.tip_hash, node.best_tip());
    assert_eq!(chain.count(&words).unwrap(), 1);
    println!(
        "chain cell [{}]: 2 turns proved in {proved:.2?}, verified in {verified:.2?}, receipt {} bytes",
        machine(),
        receipt.len()
    );

    // A receipt does not carry over to another statement: the same history with other words.
    let mut other = tip.clone();
    other.state[chain.layout().slot("state.count").unwrap() - nargs] += 1;
    assert!(receiver.verify(&other, receipt).is_err());
}

/// A chain cell opened at `time_ms` with `rules` and target `initial`, on a ledger the test
/// names by its digest alone: the cell reads the ledger leaf's statement, not the ledger.
fn opened(chain: &ChainClass, rules: ChainRules, initial: u64, time_ms: u64) -> ChainWords {
    let (applied, words) = chain
        .open(&ChainGenesis {
            chain_id: [0x5A; 32],
            rules,
            genesis_era: 1,
            era_length: 32,
            ledger: [1; 50],
            cum_work: 0,
            tip: GENESIS_PARENT,
            time_ms,
            initial_target: initial,
        })
        .unwrap();
    assert_eq!(applied.why, 0, "open refused: {}", chain.why_name(applied.why));
    words
}

/// The chain's step on an idle ticket at `time_ms` over an empty body whose ledger leaf takes
/// the cell's ledger to the digest `[n; 50]`: its refusal code and the state after.
fn idle_block(chain: &ChainClass, state: &ChainWords, time_ms: u64, n: u8) -> (u64, ChainWords) {
    use dark_pouw::chain::DpwtTicketStatement;
    use panzk_zkvm::chain_cell::LedgerClaim;
    let registry = [0x77; 32];
    let coinbase = [0x33; 32];
    let template = chain.template(state, &coinbase, None, &[2; 50], &[3; 50], 0).unwrap();
    let ticket = DpwtTicketStatement {
        chain_id: [0x5A; 32],
        template,
        eta: 5,
        timestamp_ms: time_ms,
        job: None,
        block_hash: [n; 32],
        registry,
        era: chain.era(state).unwrap(),
        miner_id: coinbase,
    };
    let mut ledger = chain.ledger(state).unwrap();
    let claim = LedgerClaim {
        pre: ledger,
        post: [n; 50],
        pre_era: chain.era(state).unwrap(),
        registry,
        fee: 0,
        turns_root: [2; 50],
        post_nft_root: [3; 50],
    };
    let call = chain.block_call(state, &ticket, &claim).unwrap();
    let applied = chain.apply(&state.0, &call).unwrap();
    if applied.why != 0 {
        assert_eq!(applied.after, state.0, "a refused block leaves the chain as it was");
    } else {
        ledger = chain.ledger(&ChainWords(applied.after.clone())).unwrap();
        assert_eq!(ledger[..2], [n, n], "the cell holds the leaf's ledger after");
    }
    (applied.why, ChainWords(applied.after))
}

/// The emitted program's ASERT: a halflife of drift past the schedule doubles the target
/// exactly, and a chain mined at a constant rate from four times too easy a target settles
/// within 5% of the rate's equilibrium in 25 blocks.
#[test]
fn the_emitted_asert_doubles_on_a_halflife_and_converges() {
    let chain = ChainClass::pinned().unwrap();
    let rules = ChainRules::new(1_000, 4_000, 1, u64::MAX);
    let base = 1u64 << 48;

    let mut s = opened(chain, rules, base, 0);
    assert_eq!(chain.required(&s).unwrap(), base);
    let (why, next) = idle_block(chain, &s, 1_000, 1);
    assert_eq!(why, 0, "{}", chain.why_name(why));
    s = next;
    // The anchor is block 0's time; block 1 comes a spacing plus a halflife later.
    let (why, next) = idle_block(chain, &s, 1_000 + 1_000 + 4_000, 2);
    assert_eq!(why, 0, "{}", chain.why_name(why));
    assert_eq!(chain.required(&next).unwrap(), base * 2, "one halflife behind schedule doubles the target");

    let mut s = opened(chain, rules, base * 4, 0);
    let mut t = 0u64;
    for h in 0..=25u8 {
        let target = chain.required(&s).unwrap();
        t += ((1_000.0 * (base as f64 / target as f64)).round() as u64).max(1);
        let (why, next) = idle_block(chain, &s, t, h + 1);
        assert_eq!(why, 0, "block {h}: {}", chain.why_name(why));
        s = next;
    }
    let err = (chain.required(&s).unwrap() as f64 - base as f64).abs() / base as f64;
    assert!(err < 0.05, "ASERT did not settle within 5% after 25 blocks: {err}");
    assert_eq!(chain.count(&s).unwrap(), 26);
}

/// The emitted program's time window: a block's time is after the median of the last times and
/// at most six spacings after the tip, and a refused block leaves the chain as it was.
#[test]
fn the_emitted_time_window_takes_the_median_and_bounds_the_drift() {
    let chain = ChainClass::pinned().unwrap();
    let bad_time = chain.layout().slot("why.badTime").unwrap() as u64;
    let s = opened(chain, ChainRules::new(100, 1_000, 1, 100), 1, 1_000);
    assert_eq!(idle_block(chain, &s, 1_601, 1).0, bad_time, "more than six spacings past the tip");
    let (why, s) = idle_block(chain, &s, 1_020, 1);
    assert_eq!(why, 0);
    assert_eq!(idle_block(chain, &s, 1_020, 2).0, bad_time, "not after the median of the last times");
    assert_eq!(idle_block(chain, &s, 1_021, 2).0, 0);
    assert_eq!(idle_block(chain, &s, 1_019, 2).0, bad_time, "before the tip");
}
