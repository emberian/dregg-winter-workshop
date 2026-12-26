// SPDX-License-Identifier: AGPL-3.0-or-later
//! A job as the wallet makes it, proved, and checked from its bytes as a receiver has them.

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Wallet;
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use solana2_prover::prove;
use solana2_prover::shielded_consolidate::{Consolidation, consolidate_circuit};
use solana2_prover::shielded_note::{
    CIRCUITS, CONSOLIDATE_CIRCUIT, ConsolidateJob, Consolidating, Job, Offer, Spending,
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

#[test]
fn the_wallet_knows_the_circuits() {
    let clearing = include_bytes!("../../../../../panzk/crates/panzk-zkvm/artifacts/private_defi/swap_clear_16.slbc");
    let clearing = LoadedSlabCircuit::from_slbc_bytes(clearing).unwrap();
    assert_eq!(CIRCUITS, [*spend_circuit().digest50(), *clearing.digest50()]);
    // And the digest that the slab verifier on Solana seals the spend circuit's key under, which a key's way out names.
    let sealed = dreggference_wire::pool5_banked::banked_sbf_vk(dreggference_wire::pool5_banked::BankedCircuit::Spend, POOL5_QUAD_DEPTH).unwrap().1;
    assert_eq!(solana2_prover::shielded_note::SPEND_KEY_SBF, sealed);
    assert_eq!(CONSOLIDATE_CIRCUIT, *consolidate_circuit().digest50());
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

    // 2. 8-to-1 Pool5Consolidate (`SSQCONS1`): merge 3 diversified notes -> 1 fresh diversified note.
    let (_, out_guard) = addr(11);
    let binding = consolidate_binding(&[1; 32]);
    let inputs: Vec<_> = owned.iter().zip(ats.iter().copied()).collect();
    let cons = Consolidating::new([1; 32], binding, &inputs, &tree, out_guard, [9; 24]).unwrap();
    let cjob = ConsolidateJob {
        profile: BinZkProfile::Everyday80,
        seed: [7; 32],
        circuit: *consolidate_circuit().digest50(),
        consolidating: cons,
    };
    let cb = cjob.to_bytes().unwrap();
    let proved = Consolidation::from_bytes(&prove(&cb).unwrap()).unwrap();
    assert_eq!(proved.active_nullifiers(), cjob.consolidating.nullifiers());
    assert_eq!(proved.out_cm, cjob.consolidating.out_note().unwrap().commitment());
    proved.check(&[1; 32], &binding, BinZkProfile::Everyday80).unwrap();
    assert!(proved.check(&[9; 32], &binding, BinZkProfile::Everyday80).is_err());
}
