// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real LiteSVM L1 proof-vault settlement for fixed-liquidity CLMM and house
//! orderbook taker fills signed with one-time keys (`step::orders::Order::said`).

use super::*;
use crate::core::taken_in;
use crate::l1_proof::{Claimed, Takes, Words, check};
use crate::l1_shown::Shown as OnL1;
use crate::markets::MarketAct;
use crate::wire::{ProverJob, ProverOutput, encode_claim_proof, encode_proving_tape, encode_told};
use panzk_zkvm::solana_squared::step::{Keys, home_of, orders};

const SOL: u64 = 1_000_000_000;
const FEE: u64 = 5_000;
const PLAIN: Root = [1, 0, 0, 0];

/// A batch with BOTH a concentrated-pool taker fill and an orderbook taker fill
/// (signed under one-time keys via `step::orders::Order::said`) proves through
/// `ProverJob::Child` + `ProverJob::Root` (0 leftover claims) and settles on the
/// real sBPF L1 proof vault in LiteSVM. Omitting or corrupting the proof is refused.
#[test]
fn fixed_clmm_and_orderbook_takers_settle_on_l1_proof_vault() {
    settle_trades(false)
}

#[test]
fn signed_limits_settle_on_l1_proof_vault() {
    settle_trades(true)
}

fn settle_trades(bounded: bool) {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        slot_len: 1,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = made.manifest;
    let L1ExecutionKind::L1ZkProof { room, root: Some(root_hex), .. } = &m.execution else {
        panic!("expected L1ZkProof with pinned root key");
    };
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.proved && t.member.claimless);

    let keys = (if bounded { [3, 4] } else { [1, 2] }).map(|seed| Keys::new([seed; 32]));
    let at = [0, 1].map(|i| home_of(&keys[i].vk(), None, &PLAIN, 0));

    // Batch 0: genesis pool + venue deposits (in exact bootstrap order) and create both trader accounts.
    // `bootstrap_l1` submits genesis deposits with default `refund_to: None` -> payer key (`028589af1c`).
    let payer_back = {
        use solana_signer::Signer as _;
        crate::config::load_solana_keypair(made.keys_dir.join("payer.key")).unwrap().pubkey().to_bytes()
    };
    let mut deposits0: Vec<([u8; 32], u64)> = m
        .genesis_pool
        .as_ref()
        .unwrap()
        .deposits()
        .unwrap()
        .iter()
        .map(|(k, n)| (k[..32].try_into().unwrap(), *n))
        .collect();
    deposits0.extend(m.genesis_markets.as_ref().unwrap().deposits().unwrap());
    deposits0.extend(m.genesis_agent.as_ref().map(|a| a.deposit()).transpose().unwrap());
    let entries0: Vec<Entry> = deposits0.iter().map(|(to, n)| Entry {
        of: Deposit { back: payer_back, ..Deposit::value(*n, solana_key(to)) },
        brings: vec![],
    }).collect();
    let create = |i: usize| MempoolAction::CreateAccount { vk: keys[i].vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
    let a0 = t.take(entries0, vec![create(0), create(1)], &[]);
    assert!(a0.results.iter().all(Result::is_ok), "{:?}", a0.results);
    assert!(a0.batch.claims().is_empty());

    let job0 = ProverJob::L1TransparentSpan {
        job_id: 1,
        first_seq: a0.header.seq,
        last_seq: a0.header.seq,
        room_name: room.clone(),
        tape_wire_hex: hex::encode(encode_proving_tape(&a0.tape)),
    };
    let ProverOutput::L1TransparentSpan { proof_words: proof0, post_root: post0, .. } =
        crate::core::execute_prover_job(&job0, m.bin_profile(), 0, false).unwrap()
    else {
        unreachable!()
    };
    assert_eq!(post0, a0.tape.post);
    let vault_key = crate::core::vault_key(&m).unwrap();

    // Batch 1: deposit 20 SOL into each trader account, then fill both an orderbook taker
    // and a CLMM taker in the same batch under one-time keys (`step::orders::Order::said`).
    let e = t.member.markets.as_ref().unwrap();
    let (clmm, book, asset) = (e.clmm, e.book, e.asset);
    let taker = |i: usize, venue: Root| {
        let owner_key = at[i];
        let until = t.state.ledger.slot + 3;
        let nonce = t.state.ledger.get(&owner_key).unwrap().as_vk().unwrap().nonce;
        let order = orders::Order { market: venue, asset, sell: false, amount: SOL, least: 1, fee: FEE, last: until };
        let limit = bounded.then_some(if venue == clmm { (1u128 << 96) - 1 } else { u64::MAX.into() });
        let sig = keys[i].sign(nonce, &order.said_with_limit(&t.member.inst, &owner_key, nonce, limit)).unwrap();
        MempoolAction::Market {
            act: MarketAct::Order {
                venue,
                owner_key,
                signer_pubkey_hex: String::new(),
                sell: false,
                amount: SOL,
                least: 1,
                fee: FEE,
                until,
                limit: limit.map(|p| p.to_string()),
                once: None,
                signature_hex: hex::encode(sig.to_bytes()),
            },
        }
    };
    let funds = at.map(|k| (address_of(&k), 20 * SOL));
    let a1 = t.batch(&funds, vec![taker(0, book), taker(1, clmm)], &[]);
    assert_eq!(a1.results.len(), 2);
    for (i, r) in a1.results.iter().enumerate() {
        let paid: u64 = r.as_ref().unwrap_or_else(|e| panic!("taker {i}: {e}"))["paid"].as_str().unwrap().parse().unwrap();
        assert!(paid > 0, "taker {i} must fill");
        assert_eq!(r.as_ref().unwrap()["proofMode"], "l1_proof");
    }
    assert_eq!(a1.batch.claims().len(), 4);
    assert!(OnL1::of(&t.member, a1.batch.claims(), &a1.proofs).unwrap().is_none());
    all_shown(&mut t.member, a1.batch.claims(), &a1.proofs).unwrap();

    // Prove Batch 1 through the real recursive span + L1 root prover pipeline.
    let inside: Vec<(u32, String)> = taken_in(&a1.proofs)
        .map(|(idx, p)| (idx as u32, hex::encode(encode_claim_proof(p).unwrap())))
        .collect();
    let child_job = ProverJob::Child {
        job_id: 2,
        seq: a1.header.seq,
        room_name: crate::core::SPAN_ROOM.into(),
        tape_wire_hex: hex::encode(encode_proving_tape(&a1.tape)),
        inside,
        // The second closing is over the first, which is more than one for L1 has room for: so this is folded, and a root settles it.
        closing_key: match &m.execution {
            L1ExecutionKind::L1ZkProof { closing, .. } => Some(closing.clone().expect("a new network names the key of closings")),
        },
    };
    let ProverOutput::Folded { child, .. } =
        crate::core::execute_prover_job(&child_job, m.bin_profile(), 0, false).unwrap()
    else {
        unreachable!()
    };
    let mut told = a1.tape.told().unwrap();
    told.claims.clear();
    let root_job = ProverJob::Root {
        job_id: 3,
        first_seq: a1.header.seq,
        last_seq: a1.header.seq,
        root_key: root_hex.clone(),
        told_hex: hex::encode(encode_told(&told)),
        span_hex: hex::encode(&child),
    };
    let ProverOutput::L1TransparentSpan { proof_words: proof1, post_root: post1, .. } =
        crate::core::execute_prover_job(&root_job, m.bin_profile(), 0, false).unwrap()
    else {
        unreachable!()
    };
    assert_eq!(post1, a1.tape.post);

    // Verify off-chain L1 proof check accepts valid root proof and refuses empty/corrupted proofs.
    let root_key = crate::core::root_key().unwrap();
    let takes = Takes::of(&m).unwrap();
    let claimed = Claimed {
        header: &a1.header,
        place: &a1.place,
        pre: &a1.header.prev_state,
        inbox: a1.inbox,
        deposits: &a1.tape.deposits,
        exits: &a1.tape.exits,
        shown: None,
    };
    check(&takes, Words { key: &root_key[0], book: &root_key[1], proof: &proof1 }, &claimed).unwrap();
    assert!(check(&takes, Words { key: &root_key[0], book: &root_key[1], proof: &[] }, &claimed).is_err());
    let mut damaged = proof1.clone();
    damaged[proof1.len() / 2] ^= 1;
    assert!(check(&takes, Words { key: &root_key[0], book: &root_key[1], proof: &damaged }, &claimed).is_err());

    // Settle BOTH batches on the real LiteSVM sBPF vault program (testing omitted proof
    // and corrupted proof refusal on-chain before accepting the real proof).
    crate::l1::tests::settle_batches(
        dir,
        made.keys_dir,
        m,
        vec![
            (vault_key, &a0, proof0, None),
            (root_key, &a1, proof1, None),
        ],
        true,
    );
}
