// SPDX-License-Identifier: AGPL-3.0-or-later
//! A job as the wallet makes it, proved, and checked from its bytes as a receiver has them.

use dreggference_wire::pool5::{ConsolidateWidth, DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Wallet;
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use solana2_prover::prove;
use solana2_prover::shielded_consolidate::{Consolidation, consolidate_circuit, consolidate_circuit_for};
use solana2_prover::shielded_note::{
    CIRCUITS, CONSOLIDATE_CIRCUIT, CONSOLIDATE_FOUR_CIRCUIT, CONSOLIDATE_TWO_CIRCUIT,
    ConsolidateJob, Consolidating, Job, Offer, Spending,
    consolidate_binding, exit_notes_from_total, intent_notes, note_asset, pay_to, receive,
};
use solana2_prover::shielded_spend::{Spend, spend_circuit};

const ASSET: u64 = 7_777;

fn job(profile: BinZkProfile) -> Job {
    let key = [7; 32];
    let wallet = Wallet::from_seed(&[8; 32], &pool5_pk_prf(&key));
    let address = |n: u8| wallet.address(&wallet.index(&[n; 8]));
    let (note, record) = pay_to(&address(1), 0, 3_000_000, &[9; 32]).unwrap();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    for i in 0..5 {
        tree.insert(DrgPool5Note::standard(note_asset(0), i, [i as u8; 32], [1; 24]).commitment()).unwrap();
    }
    let (at, _) = tree.insert(note.commitment()).unwrap();
    let owned = receive(&wallet, &key, &[record])[0].1;
    assert_eq!(owned.note, note);
    let offer = Offer { sell: false, amount: 1_000_000, least: 2_000_000, owner: address(2).owner_root(), salt_in: [3; 24], salt_out: [4; 24] };
    let made = intent_notes(ASSET, &owned, &offer, (address(3).owner_root(), [5; 24])).unwrap();
    let spending = Spending::new([1; 32], [2; 32], &owned, at, &tree, made, 0).unwrap();
    Job { profile, seed: [6; 32], circuit: *spend_circuit().digest50(), spending }
}

/// Deterministic synthetic jobs for cross-build and wasm replay. Compare
/// the complete response, including framing and the Fiat–Shamir suffix.
fn replay_case(name: &str, input: &[u8], response: &[u8]) {
    if let Some(dir) = std::env::var_os("SSQ_WASM_REFERENCE_DIR") {
        let dir = std::path::Path::new(&dir);
        assert!(std::fs::read(dir.join(format!("{name}.job"))).unwrap() == input, "{name} job changed");
        assert!(std::fs::read(dir.join(format!("{name}.proof"))).unwrap() == response, "{name} proof changed");
    }
    if let Some(dir) = std::env::var_os("SSQ_WASM_BENCH_DIR") {
        let dir = std::path::Path::new(&dir);
        std::fs::write(dir.join(format!("{name}.job")), input).unwrap();
        std::fs::write(dir.join(format!("{name}.proof")), response).unwrap();
    }
}

#[test]
fn the_wallet_knows_the_circuits() {
    let clearing = include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/swap_clear_16.slbc");
    let clearing = LoadedSlabCircuit::from_slbc_bytes(clearing).unwrap();
    assert_eq!(CIRCUITS, [*spend_circuit().digest50(), *clearing.digest50()]);
    // And the digest that the slab verifier on Solana seals the spend circuit's key under, which a key's way out names.
    let sealed = dreggference_wire::pool5_banked::banked_sbf_vk(dreggference_wire::pool5_banked::BankedCircuit::Spend, POOL5_QUAD_DEPTH).unwrap().1;
    assert_eq!(solana2_prover::shielded_note::SPEND_KEY_SBF, sealed);
    assert_eq!(CONSOLIDATE_CIRCUIT, *consolidate_circuit().digest50());
    assert_eq!(CONSOLIDATE_TWO_CIRCUIT, *consolidate_circuit_for(ConsolidateWidth::Two).digest50());
    assert_eq!(CONSOLIDATE_FOUR_CIRCUIT, *consolidate_circuit_for(ConsolidateWidth::Four).digest50());
}

#[test]
fn a_job_becomes_a_spend_its_receiver_takes() {
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let j = job(profile);
        let bytes = j.to_bytes().unwrap();
        assert!(bytes.len() <= 4096, "{} bytes: written once, in place", bytes.len());
        let t = std::time::Instant::now();
        let proved = prove(&bytes).unwrap();
        println!("{profile:?}: {} B in {:?}", proved.len(), t.elapsed());
        replay_case(if profile == BinZkProfile::Everyday80 { "everyday" } else { "standard" }, &bytes, &proved);
        let s = Spend::from_bytes(&proved).unwrap();
        assert_eq!(s.nullifiers[0], j.spending.nullifier());
        assert_eq!(s.made, j.spending.made.map(|n| n.commitment()));
        s.check(&[1; 32], 0, &[2; 32], profile).unwrap();
        // Another ledger, amount or binding, and another intent note, are other statements.
        assert!(s.check(&[0; 32], 0, &[2; 32], profile).is_err());
        assert!(s.check(&[1; 32], 1, &[2; 32], profile).is_err());
        assert!(s.check(&[1; 32], 0, &[3; 32], profile).is_err());
        let mut other = s.clone();
        other.made[0][0] ^= 1;
        assert!(other.check(&[1; 32], 0, &[2; 32], profile).is_err());
    }
}

/// Run alone with fixed thread counts in the integrator. The normal suite can run
/// several other proofs at once, so its individual wall times are not comparable.
#[test]
#[ignore = "dedicated performance gate"]
fn standard128_spend_budget() {
    use std::time::{Duration, Instant};

    let profile = BinZkProfile::Standard128;
    let circuit = spend_circuit();
    let (words, and_rows, _, reads, calls) = circuit.mosaic_cost_counts();
    let mul_and_sum: usize = circuit.mul_shapes().iter().map(|(_, n)| n).sum();
    let rows = and_rows + mul_and_sum;
    println!("DRGPOOL5 Standard128: {words} words, {and_rows} AND rows, {mul_and_sum} multiply/sum rows, {reads} reads, {calls} calls");
    let j = job(profile);
    let bytes = j.to_bytes().unwrap();
    let start = Instant::now();
    let proved = prove(&bytes).unwrap();
    let proving = start.elapsed();
    let start = Instant::now();
    let spend = Spend::from_bytes(&proved).unwrap();
    spend.check(&[1; 32], 0, &[2; 32], profile).unwrap();
    let verifying = start.elapsed();
    assert_eq!(spend.nullifiers[0], j.spending.nullifier());
    assert_eq!(spend.made, j.spending.made.map(|n| n.commitment()));
    println!("{} bytes, prove {proving:?}, decode and verify {verifying:?}", proved.len());
    // Let the production build exercise the same job in the shipped module.
    if let Some(dir) = std::env::var_os("SSQ_WASM_BENCH_DIR") {
        let dir = std::path::Path::new(&dir);
        std::fs::write(dir.join("standard128.job"), &bytes).unwrap();
        std::fs::write(dir.join("standard128.spend"), &proved).unwrap();
    }
    assert!(rows <= 12_220 && words <= 12_378 && reads == 0 && calls == 0,
        "spend circuit grew to {rows} rows, {words} words, {reads} reads and {calls} calls");
    assert!(proving <= Duration::from_millis(500), "spend proof took {proving:?}");
    assert!(verifying <= Duration::from_millis(75), "spend verification took {verifying:?}");
}

#[test]
fn a_job_that_does_not_add_up_is_not_proved() {
    let good = job(BinZkProfile::Everyday80);
    let refused = |j: &Job, why: &str| {
        let e = prove(&j.to_bytes().unwrap()).unwrap_err();
        assert!(e.contains(why), "{why}: {e}");
    };
    let mut j = good.clone();
    j.spending.made[1].amount += 1;
    refused(&j, "ConservationViolation");
    let mut j = good.clone();
    j.spending.owned.key[0] ^= 1;
    refused(&j, "OwnerRootMismatch");
    let mut j = good.clone();
    j.spending.path[3].siblings[0][0] ^= 1;
    refused(&j, "MerklePathMismatch");
    let mut j = good.clone();
    j.circuit[0] ^= 1;
    refused(&j, "another circuit");
    let b = good.to_bytes().unwrap();
    assert!(prove(&b[..b.len() - 1]).is_err() && prove(&[&b[..], &[0]].concat()).is_err());
}

#[test]
fn flow_job_binds_the_escrow_and_expiry() {
    use solana2_prover::flow_curve::{FlowKeyDeal, FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
    use solana2_prover::flow_keeper::{FlowPayee, KeeperFillCap};
    use solana2_prover::shielded_note::{FlowOrderCrowd, flow_order_binding, flow_order_binding_with};

    let mut j = job(BinZkProfile::Everyday80);
    let cap = KeeperFillCap {
        venue_id: [0x10; 32], spec: FlowOrderSpec { side: FlowSide::Buy, lot_qty: 100, limit_tick: 5 },
        collateral_per_lot: 10_000, amount: 1_000_000, owner: [0x31; 32], salt: [0x32; 24],
        to: FlowPayee { money_owner: [0x33; 32], goods_owner: [0x34; 32], salt: [0x35; 24] },
    };
    let key = FlowKeyDeal::deal_seeded([0x11; 32], 4, 3, 0, 16).unwrap().epoch_key.clone();
    let seed = [0x39; 32];
    let escrow = cap.escrow(&note_asset(0), &note_asset(ASSET));
    let (ct, _) = encrypt_flow_limit_order(&key, cap.venue_id, cap.spec, cap.collateral_per_lot, escrow, cap.to, &seed).unwrap();
    j.spending.made[0] = escrow;
    j.spending.binding = flow_order_binding(&j.spending.scope, &cap.venue_id, 75, &ct.to_bytes());
    let inner = j.to_bytes().unwrap();
    let legacy = cap.spend_job(75, &seed, &key.to_bytes(), &inner).unwrap();
    assert!(prove(&legacy).unwrap_err().contains("admission proof"));
    let ladder = solana2_prover::flow_keeper::FlowLadder { base: 10, step: 1, size: 1 };
    let other = cap.admit_spend_job(note_asset(0), note_asset(ASSET), ladder,
        solana2_prover::flow_admit::FLOW_ADMIT_MAX_LOTS, 76, &seed, &key.to_bytes(), &inner).unwrap();
    assert!(prove(&other).unwrap_err().contains("expiry"));
    let unpaid = cap.admit_spend_job(note_asset(0), note_asset(ASSET), ladder,
        solana2_prover::flow_admit::FLOW_ADMIT_MAX_LOTS, 75, &seed, &key.to_bytes(), &inner).unwrap();
    assert!(prove(&unpaid).unwrap_err().contains("clearing fee"));
    // Owner-bound `TradeNow` binding passes binding check and reaches the clearing-fee check cleanly.
    j.spending.binding = flow_order_binding_with(&j.spending.scope, &cap.venue_id, 75, &ct.to_bytes(), FlowOrderCrowd::TradeNow);
    let tn_inner = j.to_bytes().unwrap();
    let tn_unpaid = cap.admit_spend_job(note_asset(0), note_asset(ASSET), ladder,
        solana2_prover::flow_admit::FLOW_ADMIT_MAX_LOTS, 75, &seed, &key.to_bytes(), &tn_inner).unwrap();
    assert!(prove(&tn_unpaid).unwrap_err().contains("clearing fee"));
}

#[test]
fn flow_admit_and_self_settle_jobs_prove_and_verify() {
    use dsig_slab::slab_circuit::SlabCircuitProof;
    use solana2_prover::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS, FlowAdmissionProof, verify_flow_admission};
    use solana2_prover::flow_curve::{FlowKeyDeal, FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
    use solana2_prover::flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap};
    use solana2_prover::flow_settle::{SelfTerms, check_self_settle};
    use solana2_prover::shielded_note::{flow_order_binding, flow_self_settle_binding};

    let unframe = |mut b: &[u8]| {
        let mut out = Vec::new();
        while !b.is_empty() {
            let (n, rest) = b.split_first_chunk::<4>().unwrap();
            let len = u32::from_le_bytes(*n) as usize;
            out.push(rest[..len].to_vec());
            b = &rest[len..];
        }
        out
    };

    let mut j = job(BinZkProfile::Everyday80);
    let ladder = FlowLadder { base: 10, step: 1, size: 7 };
    let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 2, limit_tick: 60 };
    let collateral_per_lot = ladder.collateral(spec.side, spec.limit_tick).unwrap();
    let cap = KeeperFillCap {
        venue_id: [0x10; 32],
        spec,
        collateral_per_lot,
        amount: spec.lot_qty * collateral_per_lot + 50,
        owner: [0x31; 32],
        salt: [0x32; 24],
        to: FlowPayee { money_owner: [0x33; 32], goods_owner: [0x34; 32], salt: [0x35; 24] },
    };
    let (money, goods) = (note_asset(0), note_asset(ASSET));
    let key = FlowKeyDeal::deal_seeded([0x11; 32], 4, 3, 0, 16).unwrap().epoch_key.clone();
    let seed = [0x39; 32];
    let escrow = cap.escrow(&money, &goods);
    let (ct, _) = encrypt_flow_limit_order(&key, cap.venue_id, cap.spec, cap.collateral_per_lot, escrow, cap.to, &seed).unwrap();
    j.spending.made[0] = escrow;
    j.spending.made[2] = cap.fee_note(&escrow).unwrap();
    j.spending.made[1].amount = j.spending.owned.note.amount - escrow.amount - j.spending.made[2].amount;
    j.spending.binding = flow_order_binding(&j.spending.scope, &cap.venue_id, 75, &ct.to_bytes());
    let inner = j.to_bytes().unwrap();

    // 1. FlowOrderAdmission + Pool5Spend job (`SSQFLOW2`).
    let admit_frame = cap.admit_spend_job(money, goods, ladder, FLOW_ADMIT_MAX_LOTS, 75, &seed, &key.to_bytes(), &inner).unwrap();
    let answer = prove(&admit_frame).unwrap();
    replay_case("flow", &admit_frame, &answer);
    let parts = unframe(&answer);
    assert_eq!(parts.len(), 2);
    let sp = Spend::from_bytes(&parts[0]).unwrap();
    assert_eq!(sp.made[0], ct.escrow_note_cm);
    sp.check(&j.spending.scope, 0, &j.spending.binding, j.profile).unwrap();
    let admit = FlowAdmissionProof::from_bytes(&parts[1]).unwrap();
    assert_eq!(sp.made[2], admit.fee_cm);
    let st = AdmitStatement { venue: cap.venue_id, money, goods, ladder, most: FLOW_ADMIT_MAX_LOTS };
    verify_flow_admission(&st, &ct.escrow_note_cm, &key, &ct, &admit, j.profile).unwrap();
    let binary = parts[0].len() + ct.to_bytes().len() + parts[1].len();
    println!("Everyday80 spend {}, ciphertext {}, admission {}, binary {binary}", parts[0].len(), ct.to_bytes().len(), parts[1].len());
    assert!(binary < 512 << 10, "the three fields alone exceed the relay bucket");
    let mut other = key.clone();
    other.matrix_seed[0] ^= 1;
    assert!(verify_flow_admission(&st, &ct.escrow_note_cm, &other, &ct, &admit, j.profile).is_err());
    let mut bad = parts[1].clone();
    *bad.last_mut().unwrap() ^= 1;
    if let Some(changed) = FlowAdmissionProof::from_bytes(&bad) {
        assert!(verify_flow_admission(&st, &ct.escrow_note_cm, &key, &ct, &changed, j.profile).is_err());
    }

    // 2. Keeperless FlowSelfSettle job (`SSQSELF1`).
    let clear = FlowClear::new(&ladder, 60, 128, GRAINS).unwrap();
    let self_frame = cap.self_settle_job(0, &[0x44; 32], &j.spending.scope, &money, &goods, &clear);
    let self_parts = unframe(&prove(&self_frame).unwrap());
    assert_eq!(self_parts.len(), 6);
    let settled: [[u8; 32]; 3] = [
        self_parts[0].as_slice().try_into().unwrap(),
        self_parts[1].as_slice().try_into().unwrap(),
        self_parts[2].as_slice().try_into().unwrap(),
    ];
    let proof = SlabCircuitProof::from_bytes(&self_parts[5]).unwrap();
    let paid = cap.mint(&clear, &money, &goods).unwrap();
    assert_eq!(settled, [ct.escrow_note_cm, paid.money.commitment(), paid.goods.commitment()]);
    let self_terms = SelfTerms { venue: cap.venue_id, money, goods, clear };
    check_self_settle(&self_terms, &settled, &flow_self_settle_binding(&j.spending.scope), j.profile, &proof).unwrap();

    // Same order, same two notes and sealed memos, but Solana checks the
    // proof. An account expecting the original proof must reject this one.
    let mut leg_job = cap.self_settle_job(0x80, &[0x45; 32], &j.spending.scope, &money, &goods, &clear);
    let sent = unframe(&prove(&leg_job).unwrap());
    assert_eq!(sent.len(), 6);
    assert_eq!(&sent[..5], &self_parts[..5]);
    let slab = solana2_prover::shielded_spend::Proven::from_bytes(&sent[5]).unwrap();
    let binding = flow_self_settle_binding(&j.spending.scope);
    self_terms.check_for(&settled, &binding, j.profile, &slab, true).unwrap();
    assert!(self_terms.check_for(&settled, &binding, j.profile, &slab, false).is_err());
    leg_job[8] = 0xff;
    assert!(prove(&leg_job).is_err());
}

#[test]
fn flow_payout_memos_open_only_the_committed_amount() {
    use solana2_prover::shielded_note::seal_flow_amount;
    let sk = [0x41; 32];
    let wallet = Wallet::from_seed(&[0x31; 32], &pool5_pk_prf(&sk));
    let to = wallet.address(&wallet.index(b"payout01"));
    let (original, mut record) = pay_to(&to, ASSET, 900, &[0x29; 32]).unwrap();
    for (a, amount) in [(0, 175), (ASSET, 388)] {
        let note = DrgPool5Note::standard(note_asset(a), amount, original.owner_root, original.salt);
        record.cm = note.commitment();
        let mut memo = seal_flow_amount(&note).unwrap();
        let opened = record.open_payout(&wallet, &sk, &memo, [0, ASSET]);
        assert_eq!(opened.len(), 1);
        assert_eq!(opened[0].note, note);
        memo[0] ^= 1;
        assert!(record.open_payout(&wallet, &sk, &memo, [0, ASSET]).is_empty());
    }
}

#[test]
fn two_input_job_and_consolidate_job_prove_and_verify() {
    let key = [7; 32];
    let wallet = Wallet::from_seed(&[8; 32], &pool5_pk_prf(&key));
    let addr = |n: u8| {
        let d = wallet.index(&[n; 8]);
        (wallet.address(&d), wallet.guardian_root(&d))
    };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let mut owned = Vec::new();
    let mut ats = Vec::new();
    for (i, amt) in [300_000u64, 300_000, 150_000].into_iter().enumerate() {
        let (a, _) = addr(i as u8 + 1);
        let (note, rec) = pay_to(&a, 0, amt, &[0x20 + i as u8; 32]).unwrap();
        let (at, _) = tree.insert(note.commitment()).unwrap();
        owned.push(receive(&wallet, &key, &[rec])[0].1);
        ats.push(at);
    }

    // 1. Real 2-input Pool5Spend (`SSQSPND2`): 300k + 300k -> 500k exit + 100k change.
    let (change_a, _) = addr(10);
    let made = exit_notes_from_total(note_asset(0), 600_000, 500_000, (change_a.owner_root(), [5; 24])).unwrap();
    let spending = Spending::new([1; 32], [2; 32], &owned[0], ats[0], &tree, made, 500_000)
        .unwrap()
        .with_second(&owned[1], ats[1], &tree)
        .unwrap();
    let job2 = Job { profile: BinZkProfile::Everyday80, seed: [6; 32], circuit: *spend_circuit().digest50(), spending };
    let b2 = job2.to_bytes().unwrap();
    assert!(b2.starts_with(b"SSQSPND2") && b2.len() <= 4096);
    let s2 = Spend::from_bytes(&prove(&b2).unwrap()).unwrap();
    assert_eq!(s2.nullifiers[0], job2.spending.nullifier());
    assert_eq!(s2.nullifiers[1], job2.spending.second_nullifier().unwrap());
    s2.check(&[1; 32], 500_000, &[2; 32], BinZkProfile::Everyday80).unwrap();

    let m2 = [b"SSQZKU12".as_slice(), &b2[9..]].concat();
    let recursive = Spend::from_bytes(&prove(&m2).unwrap()).unwrap();
    assert_eq!(recursive.nullifiers, s2.nullifiers);
    recursive.check_machine(&[1; 32], (&note_asset(0), 500_000), &[2; 32]).unwrap();
    assert!(s2.check_machine(&[1; 32], (&note_asset(0), 500_000), &[2; 32]).is_err());

    // 2. Four-slot Pool5Consolidate (`SSQCONS1`): merge 3 diversified notes -> 1 fresh diversified note.
    let (_, out_guard) = addr(11);
    let binding = consolidate_binding(&[1; 32]);
    let inputs: Vec<_> = owned.iter().zip(ats.iter().copied()).collect();
    let cons = Consolidating::new([1; 32], binding, &inputs, &tree, out_guard, [9; 24]).unwrap();
    let cjob = ConsolidateJob {
        profile: BinZkProfile::Everyday80,
        seed: [7; 32],
        circuit: CONSOLIDATE_FOUR_CIRCUIT,
        consolidating: cons,
    };
    let wrong_key = ConsolidateJob { circuit: CONSOLIDATE_TWO_CIRCUIT, ..cjob.clone() };
    assert!(prove(&wrong_key.to_bytes().unwrap()).is_err());
    let cb = cjob.to_bytes().unwrap();
    let proved = Consolidation::from_bytes(&prove(&cb).unwrap()).unwrap();
    assert_eq!(proved.width, ConsolidateWidth::Four);
    let mut wrong_width = proved.to_bytes();
    assert_eq!(wrong_width.remove(Consolidation::HEAD_BYTES), 4);
    let untagged = Consolidation::from_bytes(&wrong_width).unwrap();
    assert_eq!(untagged.width, ConsolidateWidth::Eight);
    assert!(untagged.check(&[1; 32], &binding, BinZkProfile::Everyday80).is_err());
    assert_eq!(proved.active_nullifiers(), cjob.consolidating.nullifiers());
    assert_eq!(proved.out_cm, cjob.consolidating.out_note().unwrap().commitment());
    proved.check(&[1; 32], &binding, BinZkProfile::Everyday80).unwrap();
    assert!(proved.check(&[9; 32], &binding, BinZkProfile::Everyday80).is_err());

    // Queued jobs from the previous wallet use the original key. Their
    // proofs keep the old wire tag immediately after the statement header.
    let queued = ConsolidateJob { circuit: CONSOLIDATE_CIRCUIT, ..cjob.clone() };
    let bytes = prove(&queued.to_bytes().unwrap()).unwrap();
    assert!(bytes[Consolidation::HEAD_BYTES..].starts_with(b"SLP1"));
    let old = Consolidation::from_bytes(&bytes).unwrap();
    assert_eq!(old.width, ConsolidateWidth::Eight);
    assert_eq!(old.words(&[1; 32], &binding), proved.words(&[1; 32], &binding));
    old.check(&[1; 32], &binding, queued.profile).unwrap();

    let mut pair = cjob;
    pair.consolidating.inputs.truncate(2);
    pair.circuit = CONSOLIDATE_TWO_CIRCUIT;
    let bytes = prove(&pair.to_bytes().unwrap()).unwrap();
    assert_eq!(bytes[Consolidation::HEAD_BYTES], 2);
    let two = Consolidation::from_bytes(&bytes).unwrap();
    assert_eq!(two.width, ConsolidateWidth::Two);
    assert_eq!(two.out_cm, pair.consolidating.out_note().unwrap().commitment());
    two.check(&[1; 32], &binding, pair.profile).unwrap();
}

#[test]
fn l1_window_ticket_sealing_job_matches_committee_opener() {
    use solana2_prover::encode_l1_window_ticket_job;
    use solana2_prover::slot_encrypt::{
        GgmTicketMaster, GgmTicketVerdict, L1WindowEpoch, L1WindowKeys, L1WindowSeatTree, Setup,
        l1_entry_header, l1_window_of_slot, l1_window_slab_ticket, open_l1_window_ticket,
    };

    let vault = [0x42; 32];
    let epoch_num = 3u64;
    let k: u8 = 8; // 256-slot windows (distinct from K = 6 default)
    let slot = 512_042u64;
    let window = l1_window_of_slot(slot, k);
    let tickets_log2 = 2u8;
    let first_slab = (window >> tickets_log2) as u32;
    let seed = [0x51; 32];
    let setup = Setup::new_single_use(seed, 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, epoch_num, [0x10 + i as u8; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, tickets_log2, first_slab, 1).unwrap()).collect();
    let keys = L1WindowKeys {
        seed,
        epoch: epoch_num,
        threshold: 3,
        tickets_log2,
        slabs_log2: 1,
        first_slab,
        roots: trees.iter().map(|t| t.root()).collect(),
    };
    let w_epoch = L1WindowEpoch::new(keys.clone()).unwrap();
    let cols: Vec<_> = (0..4).map(|i| trees[i].column(&setup, &masters[i], window).unwrap()).collect();
    let header = l1_entry_header(&[0; 32], 0, &[0xA1; 32], &[0xB2; 32], 3, 0);
    let plaintext = br#"{"kind":"create_account","note":"timed-forced-k8"}"#;

    let job = encode_l1_window_ticket_job(&vault, &header, window, &[0x77; 32], &keys, &cols, plaintext);
    let payload = prove(&job).unwrap();
    assert_eq!(&payload[..8], &window.to_le_bytes());
    assert_eq!(&payload[8..16], &epoch_num.to_le_bytes());

    // Zero seed must be rejected.
    let bad_seed = encode_l1_window_ticket_job(&vault, &header, window, &[0; 32], &keys, &cols, plaintext);
    assert!(prove(&bad_seed).is_err());

    // Committee opens with 3-of-4 releases and recovers exact plaintext.
    let (slab_id, ticket_j) = l1_window_slab_ticket(window, tickets_log2).unwrap();
    let mut ticket = w_epoch.ticket(window, &cols).unwrap();
    for m in &mut masters[..3] {
        ticket.admit_release(&m.release_and_puncture(&setup, slab_id, ticket_j).unwrap().into_release()).unwrap();
    }
    match open_l1_window_ticket(&ticket, &vault, &header, &payload).unwrap() {
        GgmTicketVerdict::Valid { plaintext: opened, .. } => assert_eq!(opened, plaintext),
        GgmTicketVerdict::Void => panic!("expected Valid opening"),
    }
    // Wrong entry header yields Void.
    let wrong_header = l1_entry_header(&[0; 32], 1, &[0xA1; 32], &[0xB2; 32], 3, 0);
    assert_eq!(open_l1_window_ticket(&ticket, &vault, &wrong_header, &payload).unwrap(), GgmTicketVerdict::Void);
}

#[test]
fn offline_lattice_tibe_sealer_job_matches_master_pk_and_rejects_wrong_pin() {
    use solana2_prover::lattice_tibe::{
        C1Params, Ciphertext, Mpk, PoolSampler, RingCtx, ShamirCtx, TibeBatchId, TibeSealJob,
        TibeSetup, order_aad, public_epoch_seeds, reopen_with_seed, run_epoch_dkg,
    };
    let params = C1Params::P_R4096_N4;
    let setup = TibeSetup::try_new(params, 4, 1).unwrap();
    let ring = RingCtx::new(params);
    let shamir = ShamirCtx::new(params.q, setup.n);
    let sampler = PoolSampler::new(&params);
    let (rho_a, rho_t) = public_epoch_seeds(&[0x31; 32], 0, &[0x32; 32]);
    let dealers: Vec<_> = (0..4).map(|i| (i, [0x40 + i as u8; 32])).collect();
    let dkg = run_epoch_dkg(&setup, &ring, &shamir, &sampler, rho_a, rho_t, &dealers).unwrap();
    let mpk = Mpk::new(&ring, dkg.mpk.clone());
    let id = TibeBatchId {
        instance: [0x31; 32],
        epoch: 0,
        seq: 1024,
        batch_id: [0x55; 32],
    }
    .to_identity_bytes();
    let payer = [0x88; 32];
    let aad = order_aad(7, &payer);
    let seed = [0xcd; 32];
    let pt = b"offline sealed basket order for batch 1024 with zero GetSlotColumns";

    let job = TibeSealJob {
        mpk_bytes: dkg.mpk.to_bytes(),
        expected_mpk_digest: mpk.digest,
        id_bytes: id.to_vec(),
        aad: aad.to_vec(),
        seed,
        plaintext: pt.to_vec(),
    };
    let ct_bytes = prove(&job.to_bytes()).unwrap();
    assert_eq!(ct_bytes.len(), params.ciphertext_overhead() + pt.len());
    let ct = Ciphertext::from_bytes(&params, &ct_bytes).unwrap();
    assert_eq!(reopen_with_seed(&ring, &mpk, &id, &ct, &aad, &seed).unwrap(), pt);

    // Wrong pinned mpk digest is refused before sealing.
    let mut bad_pin = job.clone();
    bad_pin.expected_mpk_digest[0] ^= 1;
    assert!(prove(&bad_pin.to_bytes()).is_err());

    // Zero seed is refused.
    let mut zero_seed = job;
    zero_seed.seed = [0; 32];
    assert!(prove(&zero_seed.to_bytes()).is_err());
}

#[test]
fn hiding_machine_spend_job() {
    let j = job(BinZkProfile::Everyday80);
    let raw = [b"SSQZKU11".as_slice(), &j.to_bytes().unwrap()[9..]].concat();
    assert!(prove(&[b"SSQZKU11".as_slice(), &j.to_bytes().unwrap()[8..]].concat()).is_err());
    let mut invalid = raw.clone();
    invalid[8..40].fill(0);
    assert!(prove(&invalid).is_err());
    invalid = raw.clone();
    invalid[40] ^= 1;
    assert!(prove(&invalid).is_err());
    invalid = raw.clone();
    invalid.resize(4097, 0);
    assert!(prove(&invalid).is_err());
    let bytes = prove(&raw).unwrap();
    replay_case("common", &raw, &bytes);
    let spend = Spend::from_bytes(&bytes).unwrap();
    assert_eq!(spend.to_bytes(), bytes);
    assert_eq!(spend.nullifiers[0], j.spending.nullifier());
    spend.check_machine(&[1; 32], (&[0; 32], 0), &[2; 32]).unwrap();
    assert!(spend.check_machine(&[1; 32], (&[0; 32], 1), &[2; 32]).is_err());
    assert!(spend.check(&[1; 32], 0, &[2; 32], BinZkProfile::Everyday80).is_err());
}

/// An explicit single-stage transport. The ordinary wallet and recursive
/// jobs continue to use full fibers. Both runs use the same test coins.
#[test]
fn everyday_spend_reduced_fibers_preserve_every_other_field() {
    use dreggference_wire::pool_spend::QuadStep;
    use dreggference_wire::pool5::{Pool5InputWitness, Pool5SpendWitness};
    use dreggference_wire::pool5_banked::{BankedCircuit, bank_map};
    use dsig_binfield::{BinExt, BinExt192, Destination, GF2_64, pcs::FiberWire};
    use dsig_field::rng::XofRng;
    use dsig_slab::slab_circuit::{SlabCircuitProof, prove_slab_circuit_at, prove_slab_circuit_encoded, verify_slab_circuit_encoded};
    use dsig_slab::zk::ZkSlabOpening;

    let j = job(BinZkProfile::Everyday80);
    let s = &j.spending;
    let (key, guard, dummy) = s.second_input(j.seed);
    let w = Pool5SpendWitness {
        depth: POOL5_QUAD_DEPTH,
        pool_root: s.root,
        pool_scope: s.scope,
        tx_asset_id: s.owned.note.asset_id,
        in_notes: [
            Pool5InputWitness {
                note: s.owned.note, is_dummy: false, leaf_idx: s.at.into(), sk_spend: s.owned.key,
                guardian_policy_root: s.owned.guard, path: s.path.clone(),
            },
            Pool5InputWitness {
                note: dummy, is_dummy: true, leaf_idx: 0, sk_spend: key, guardian_policy_root: guard,
                path: vec![QuadStep { position: 0, siblings: [[0; 32]; 3] }; POOL5_QUAD_DEPTH],
            },
        ],
        out_notes: s.made, pub_out: s.out, binding: s.binding,
    };
    let (st, flat) = w.build_statement_and_trace().unwrap();
    let words = st.public_words();
    let trace = bank_map(BankedCircuit::Spend, POOL5_QUAD_DEPTH).unwrap().bank(&flat).unwrap();
    fn compare<E: dsig_slab::intmul::MulField>(j: &Job, words: &[u64], trace: &[u64]) {
        let binding = &j.spending.binding;
        let wire = FiberWire::Reduced;
        let mut rng = XofRng::from_seed(j.seed);
        let mut same = XofRng::from_seed(j.seed);
        let start = std::time::Instant::now();
        let full = prove_slab_circuit_at::<E>(
            spend_circuit(), words, trace, binding, j.profile, Destination::Offchain, &mut rng,
        ).unwrap();
        let bytes = full.to_bytes();
        println!("Pool5Spend {} full slab {} B in {:?}", E::BITS, bytes.len(), start.elapsed());
        let start = std::time::Instant::now();
        let encoded = prove_slab_circuit_encoded::<E>(
            spend_circuit(), words, trace, binding, j.profile, Destination::Offchain, &mut same, wire,
        ).unwrap().to_bytes();
        println!("Pool5Spend {} reduced slab {} B in {:?}", E::BITS, encoded.len(), start.elapsed());
        assert_eq!(rng.next_u64(), same.next_u64());
        let mut short = SlabCircuitProof::<E>::decode(&encoded).unwrap();
        let check = |proof: &SlabCircuitProof<E>, mode| verify_slab_circuit_encoded(
            spend_circuit(), words, binding, j.profile, Destination::Offchain, proof, mode,
        );
        check(&full, FiberWire::Full).unwrap();
        check(&short, wire).unwrap();
        assert!(check(&short, FiberWire::Full).is_err());
        assert!(check(&full, wire).is_err());

        let ZkSlabOpening::Uniform(a) = &full.opening;
        let ZkSlabOpening::Uniform(b) = &short.opening;
        assert_eq!(a.pcs.openings.len(), 1);
        let full_words = &a.pcs.openings[0].base_fibers;
        let short_words = &b.pcs.openings[0].base_fibers;
        let width = 1usize << a.pcs.fold_terms.len();
        let queries = full_words.len() / width;
        assert!(queries > 0);
        assert_eq!(full_words.len() - short_words.len(), E::WORDS * queries);
        assert_eq!(bytes.len() - encoded.len(), E::BYTES * queries);
        let ZkSlabOpening::Uniform(b) = &mut short.opening;
        b.pcs.openings[0].base_fibers[0] = b.pcs.openings[0].base_fibers[0] ^ GF2_64::ONE;
        assert!(check(&short, wire).is_err());
        let ZkSlabOpening::Uniform(b) = &mut short.opening;
        b.pcs.openings[0].base_fibers.pop();
        assert!(check(&short, wire).is_err());
        let ZkSlabOpening::Uniform(b) = &mut short.opening;
        b.pcs.openings[0].base_fibers.clone_from(full_words);
        assert!(bytes == short.to_bytes());
    }
    compare::<BinExt>(&j, &words, &trace);
    compare::<BinExt192>(&j, &words, &trace);
}
