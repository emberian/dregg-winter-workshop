// SPDX-License-Identifier: AGPL-3.0-or-later
//! The installed rebalancer in a LiteSVM proof vault.
//! The fixture begins with two funded asset vaults. A single signed crank
//! commits the native due and both asset debits. Only the keeper's native
//! reward crosses to L1 in this batch.

use std::sync::Arc;

use panzk_zkvm::solana_squared::agent::brain_book::{self, HidingBrain};
use panzk_zkvm::solana_squared::agent::{Agent, AgentLeg, AssetCap, AssetVault, Beacon, BeaconTree, Brain, Host, Letter, Mind, Move, Opening, Terms, book};
use panzk_zkvm::solana_squared::step::wide;
use panzk_zkvm::solana_squared::step::closing::{self, Place, ProvenKey, Shown, closing_book};
use panzk_zkvm::solana_squared::step::fold::{self, FoldBook, Keys as TreeKeys};
use panzk_zkvm::sem_vm::SemTileCounts;

use super::*;

const BRAIN_AGENT: Address = [0xB6; 32];

fn brain_test_terms(beacon: Beacon) -> Terms {
    Terms {
        least: 5_000,
        reserve: 1_000_000,
        epoch_cap: 500_000,
        epoch_slots: 100,
        bounty: 10_000,
        room: 8,
        words: 8,
        lapse: 50,
        delay: 20,
        asset_caps: vec![
            AssetCap { asset: 7, reserve: 100, epoch_cap: 500 },
            AssetCap { asset: 8, reserve: 200, epoch_cap: 600 },
        ],
        soon_vks: vec![],
        asks: None,
        beacon,
    }
}

/// Verify the child, close the bound leg, settle its root and claim the reward.
#[test]
fn agent_mind_vk_rebalancer_settles_on_litesvm_l1_proof_vault() {
    let artifacts = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts"));
    let sem_vm = artifacts.join("sem_vm");
    let ver_dir = sem_vm.join("verifier");
    let keys = TreeKeys::read(&ver_dir).unwrap();
    let root = FoldBook::read_root(&sem_vm, &keys).unwrap();
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));

    let brain_book_desc = closing::descriptor(&ver_dir, brain_book::SHAPE)
        .expect("verifier/agent-brain/verifier.desc emitted");
    let brain = Arc::new(Brain::of(HidingBrain::load_rebalancer(artifacts).expect("rebalancer brain + descriptor")));
    let alt_brain = Arc::new(Brain::of(HidingBrain::load_rebalancer_alt(artifacts).expect("rebalancer_alt brain + descriptor")));
    assert_ne!(brain.digest(), alt_brain.digest());

    let trees = vec![BeaconTree::new([1, 2, 3, 4], 6, 0), BeaconTree::new([5, 6, 7, 8], 6, 1)];
    let beacon = Beacon { depth: 6, roots: trees.iter().map(BeaconTree::root).collect() };
    let terms = brain_test_terms(beacon);
    let agent_key: ProvenKey = book::key(&terms, brain_book_desc.digest());

    let me = root_of(&BRAIN_AGENT);
    let keeper = root_of(&A);
    let alice = root_of(&B);

    // The cut at slot 3 will include Alice's observation and both vaults.
    let mut before = Agent {
        mind: Mind::Vk(brain.digest()),
        memory: vec![0, 0],
        treasury: 2_000_000,
        asset_vaults: vec![
            AssetVault { asset: 7, treasury: 1_000, spent: 0 },
            AssetVault { asset: 8, treasury: 1_200, spent: 0 },
        ],
        ..Agent::default()
    };
    let host = Host { brains: [(brain.digest(), brain.clone())].into(), ..Host::default() };
    before = before
        .step(&terms, &wide(&me), 2, &host, &Move::Mail(Letter { sender: wide(&alice), words: vec![1, 187_420_000, 100_000], fee: 5_000 }))
        .unwrap()
        .0;
    before = before.step(&terms, &wide(&me), 3, &host, &Move::Cut).unwrap().0;

    // The keeper's proof of the thought, for the draw of slot 4.
    let opening = Opening(trees.iter().map(|t| t.open(4).unwrap()).collect());
    let t_brain = Instant::now();
    let shown = before.prove(&terms, &wide(&me), 5, &opening, &host).unwrap();
    let brain_time = t_brain.elapsed();
    let brain_proof_bytes = shown.as_ref().unwrap().proof.len();
    let crank_leg = AgentLeg { terms: terms.clone(), before: before.clone(), action: Move::Crank { keeper: wide(&keeper), opening, shown }, number: 0, receiver: None };
    let (after, gain) = before.step(&terms, &wide(&me), 5, &host, &crank_leg.action).unwrap();
    assert_eq!(gain, -5_000);
    assert_eq!((after.treasury, after.spent, after.episode), (1_900_000, 100_000, 1));
    assert_eq!(after.memory, vec![1, 187_420_000]);
    assert_eq!(after.dues.len(), 1);
    assert_eq!((after.dues[0].to, after.dues[0].lamports), (wide(&alice), 100_000));
    assert_eq!(after.asset_vaults, vec![
        AssetVault { asset: 7, treasury: 750, spent: 250 },
        AssetVault { asset: 8, treasury: 800, spent: 400 },
    ]);
    assert_eq!(after.asset_dues.len(), 2);
    assert_eq!(after.asset_dues[0].deltas, vec![(7, 250)]);
    assert_eq!(after.asset_dues[1].deltas, vec![(8, 400)]);
    assert!(after.asset_dues.iter().all(|d| d.to == wide(&alice)));

    // Build the ledger at slot 5 with keeper account + keyless Mind::Vk agent account under `agent_key.bound_vk()`.
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let keeper_start = [1, 0, 0, 0];
    let accounts = vec![
        (keeper, step::account(&c.keys[0].vk(), &keeper_start)),
        (me, step::account(&agent_key.bound_vk(), &before.root())),
    ];
    c.ledger = StepLedger::genesis(accounts, &[]).unwrap();
    c.ledger.slot = 5;
    let (genesis, inst) = (c.ledger.commitment(), c.chain.instance());

    let mut b = c.batch();
    b.deposit(me, 2_005_000).unwrap();
    b.deposit(keeper, 5_000_000).unwrap();

    // The agent uses its bound key. The keeper signs for the 5,000 lamport credit.
    let salt = crank_leg.action.asks(&wide(&me), &before, crank_leg.number).unwrap().salt;
    let tx = tx_of(&salt, &[], [me, keeper].into_iter());
    let keeper_sig = c.keys[0].sign(0, &b.leg_digest(&tx, &keeper, &keeper_start, &Moves::lamports(-gain as i64)).unwrap()).unwrap();
    b.transaction(&Transaction {
        salt,
        legs: vec![
            StepLeg {
                key: me,
                commitment: after.root(),
                moves: Moves::lamports(gain as i64),
                auth: Auth::Claimed,
            },
            StepLeg {
                key: keeper,
                commitment: keeper_start,
                moves: Moves::lamports(-gain as i64),
                auth: Auth::Signed(keeper_sig),
            },
        ],
        ..Transaction::default()
    })
    .unwrap();

    // The keeper signs the withdrawal of the reward to Bob.
    let withdraw = c.transaction(&b, &[(0, -5_000)], vec![Crossing::value(root_of(&bob), 5_000)]);
    b.transaction(&withdraw).unwrap();
    assert_eq!(b.claims().len(), 1);
    let claim = b.claims()[0].clone();
    let place = Place::of(&inst, &claim).unwrap();

    // A verifier for another policy cannot stand in for the installed one.
    assert!(crank_leg.run_shown(&place, Some(&alt_brain)).is_err());

    // Prove the agent leg.
    let t_leg = Instant::now();
    let leg_exec = crank_leg.run_shown(&place, Some(&brain)).unwrap();
    let leg_counts = SemTileCounts::of(&leg_exec);
    let proved = crank_leg.prove_shown(&inst, &claim, brain_book_desc.clone(), Some(&brain), [63; 32]).unwrap();
    let leg_time = t_leg.elapsed();
    proved.proof.verify().unwrap();

    // Two separate deposits exceed the one-deposit small room.
    let (child, after_ledger) = b.prove_child("open", [64; 32]).unwrap();
    assert_eq!(child.claims.len(), 1);

    // Wrong transaction and changed leg statements must both fail at closing.
    let mut bad_tx_claim = claim.clone();
    if let step::claims::Claim::Leg { tx, .. } = &mut bad_tx_claim {
        tx[0] ^= 1;
    }
    assert!(
        closing_book().run(&inst, &keys, &child, &[Shown::Bound(&bad_tx_claim, &proved)]).is_err(),
        "ClosingBook lane 18 must reject wrong tx"
    );
    let mut bad_proved = proved.clone();
    bad_proved.proof.statement.outs[1] ^= 1;
    assert!(
        closing_book().run(&inst, &keys, &child, &[Shown::Bound(&claim, &bad_proved)]).is_err(),
        "ClosingBook lane 18 must reject mutated ProvenLeg"
    );

    // Close the bound leg on lane 18 and fold it into an L1 proof.
    let t_close = Instant::now();
    let closed = closing_book()
        .prove_child(&inst, &keys, &child, &[Shown::Bound(&claim, &proved)], [65; 32])
        .unwrap();
    let close_time = t_close.elapsed();

    let t_root = Instant::now();
    let proof = root.prove_l1(&inst, &keys, &closed, Opening1::EVERYDAY, [66; 32]).unwrap();
    let root_time = t_root.elapsed();
    let unclosed = root.prove_l1(&inst, &keys, &child, Opening1::EVERYDAY, [67; 32]).unwrap();

    println!(
        "H6 L1 METRICS: brain_zku1={} B ({:.2?}), brain_book_tiles={:?}, brain_book_leg={} B ({:.2?}), closing ({:.2?}), l1_root={} B ({:.2?})",
        brain_proof_bytes,
        brain_time,
        leg_counts.activations,
        proved.proof.proof.to_bytes().len(),
        leg_time,
        close_time,
        proof.words().unwrap().len() * 8,
        root_time,
    );

    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis, step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(2_005_000, BRAIN_AGENT);
    l.deposit(5_000_000, A);
    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest);
    let above = [Exit::pay(bob, 5_000)];

    // A valid proof of the batch alone leaves its agent claim open.
    let unclosed_words = unclosed.words().unwrap();
    let (unclosed_check, _) = l.upload(&key, &unclosed_words, 91);
    l.check(&key, unclosed_check, &unclosed_words).unwrap();
    assert_eq!(
        l.tell(unclosed_check, &child.deposits, &child.exits, &[digest]).unwrap_err(),
        no(Unchecked::Claims),
        "L1 vault must refuse unclosed Mind::Vk claim"
    );

    // A changed root proof must fail verification.
    let words = proof.words().unwrap();
    let bad_words = changed(&key.words, &programs.book, &words, words.len() - 2);
    let (mutated_check, _) = l.upload(&key, &bad_words, 93);
    assert!(
        refused_by(l.check(&key, mutated_check, &bad_words), Unchecked::Root),
        "L1 verifier must reject mutated root proof"
    );

    // Settlement needs the checked proof alongside the signed header.
    let (check, opened) = l.upload(&key, &words, 92);
    let (checked, [program_cu, weight_cu, openings_cu]) = l.check(&key, check, &words).unwrap();
    assert!(checked.most <= CRANK_LIMIT as u64);
    let told = l.tell(check, &child.deposits, &child.exits, &[digest]).unwrap();
    let good = header_of(&l, &genesis, after_ledger.commitment(), &above);
    let mut settled = Spent::default();
    assert!(l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[]).is_err(), "a certificate without the checked proof cannot settle");
    settled.add(l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check])).unwrap();
    // The keeper reward is below the minimum balance for a new system account.
    let recipient = Pubkey::new_from_array(bob);
    let rent = l.svm.minimum_balance_for_rent_exemption(0);
    l.svm.airdrop(&recipient, rent).unwrap();
    let prior = l.svm.get_balance(&recipient).unwrap();
    l.claim(&good, &above, 0, 5_000).unwrap();
    assert_eq!(
        l.svm.get_balance(&recipient),
        Some(prior + 5_000),
        "Bob must receive keeper reward from L1-settled Mind::Vk episode"
    );
    println!(
        "H6 L1 VAULT CU: total={} ({} txs: {} write, {} program, {} weight, {} openings, max {}, {} tell, {} settle)",
        opened.units + checked.units + told.units + settled.units,
        opened.calls + checked.calls + told.calls + 1,
        opened.units,
        program_cu,
        weight_cu,
        openings_cu,
        checked.most,
        told.units,
        settled.units,
    );
}
