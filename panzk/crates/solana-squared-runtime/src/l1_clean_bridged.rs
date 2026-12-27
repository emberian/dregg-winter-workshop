// SPDX-License-Identifier: AGPL-3.0-or-later
//! A dollar of a Solana mint, there and back: deposited in the vault's reserve, in the balance of an account here, in a note, in somebody else's note, and paid out by the reserve to whom that one
//! names. On the emitted vault program and the token program. What the verifier leaves is laid here, so the statement is the batch's and no settlement proof is made; the spends of the notes are proved
//! and checked.
//!
//! A custody vault settles by a proof that leaves no claim, and the book of that proof has no lane that checks a spend of private notes. So such a network refuses them, which the test asks first.
//! What follows is of the ledger's accounts and the reserve as they will be once there is a lane: the rule is lifted for it in this test alone.

use super::token_entries::holding;
use super::*;
use crate::book::{Assembled, DeskState, Env, PublicItem, PublicPart, a_record, assemble, flows_of};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::config::BridgedMint;
use crate::explorer::items::{Item, steps};
use crate::vault_program;
use crate::wire::{MempoolAction, PaidNote, decode_claim_proof, encode_claim_proof};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{Crossing, token_kind};
use panzk_zkvm::solana_squared::net;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Owned};
use panzk_zkvm::solana_squared::shielded_note::renew_notes;
use dreggference_wire::pool5::DrgPool5Note;
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::{Keys, Moves, Root, home_of, l1_asset, tx_of, wide};

/// The mint has six decimals.
const USDC: Address = [0x5C; 32];
const DECIMALS: u8 = 6;
const PLAIN: Root = [1, 0, 0, 0];

#[test]
fn a_bridged_token_goes_through_an_account_and_notes_and_out_of_the_reserve() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        bridged_mints: vec![BridgedMint::of(&USDC, DECIMALS)],
        pool_of_bridged: true,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("claims:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 8,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    let p = p.clone();
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let tokens = |at: Address| u64_at(&l.account(&at.into()).unwrap().unwrap().data, 64).unwrap();
    let mut mint = vec![0; 82];
    mint[36..44].copy_from_slice(&1_000_000u64.to_le_bytes());
    (mint[44], mint[45]) = (DECIMALS, 1);
    l.rpc.put(&USDC, &TOKEN.to_bytes(), mint).unwrap();
    let at = |owner: &Address| l.token(&USDC).unwrap().ata(owner).to_bytes();
    let reserve = l.token(&USDC).unwrap().reserve.to_bytes();
    l.rpc.put(&at(&payer), &TOKEN.to_bytes(), holding(&USDC, &payer, 1_000_000)).unwrap();

    let mut env = Env::new(m, None, &made.keys_dir).unwrap();
    let mut state = DeskState::genesis(&env, m).unwrap();
    let (usdc, notes) = (l1_asset(&dg(&USDC), DECIMALS), env.pool.clone().unwrap().notes);
    assert_eq!((env.pool.as_ref().unwrap().shielded.asset, m.bridged_mints[0].asset().unwrap()), (usdc, usdc));

    // A batch of all that waits on L1 and these actions, every one of which is done; L1 settles it.
    let mut batch = |env: &mut Env, state: &mut DeskState, items: Vec<MempoolAction>| -> Assembled {
        let s = l.observe_vault().unwrap();
        let entries = s.pending_deposits.iter().map(|d| d.to_entry().unwrap().to_bytes().into()).collect();
        let items = items.into_iter().map(|action| PublicItem { action, seed_hex: None, paid_hex: None }).collect();
        let public = PublicPart { slot: state.ledger.slot + 1, inbox: s.inbox, deposits: entries, items, prices: [1, 1, 1_000], ..PublicPart::default() };
        let a = assemble(env, state, &public, &[], false).unwrap();
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        // The ledger's program takes it, every proof is of its claim, and each is read back as it was written.
        a.provable(env, &public).unwrap();
        for p in &a.proofs {
            let b = encode_claim_proof(p).unwrap();
            assert_eq!(encode_claim_proof(&decode_claim_proof(&b).unwrap()).unwrap(), b);
        }
        let frame = a.root_public_frame(&l, None).unwrap();
        let receipt = [0x80 ^ s.seq as u8; 32];
        l.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        l.settle_receipt(receipt, &frame).unwrap();
        // Whoever has the batch's data alone reads the same of what came and what left.
        assert_eq!(flows_of(&a.data).unwrap(), (a.tape.deposits.clone(), a.exits.clone()));
        *state = a.after.clone();
        a
    };
    let has = |s: &DeskState, k: &Root| net(&s.ledger.get(k).unwrap().as_vk().unwrap().port, usdc);
    // What the accounts here have is what the reserve has, but for what left and was not claimed yet.
    let held = |s: &DeskState| s.ledger.accounts().map(|(_, a)| net(&a.holds(), usdc)).sum::<i128>();

    // Alice's account, with lamports, and then 700,000 of the mint. Of a mint that nobody registered she has nothing, and of this one with no account to take it neither.
    let keys = Keys::new([7; 32]);
    let alice = home_of(&keys.vk(), None, &PLAIN, 0);
    batch(&mut env, &mut state, vec![MempoolAction::CreateAccount { vk: keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }]);
    let to = |k: &Root| -> Address { wide(k)[..32].try_into().unwrap() };
    l.enqueue(Kind::Deposit, to(&alice), 50_000_000, None, &[], None).unwrap();
    l.enqueue(Kind::Deposit, to(&alice), 700_000, None, &[], Some((USDC, at(&payer)))).unwrap();
    l.enqueue(Kind::Deposit, [0xEE; 32], 1_000, None, &[], Some((USDC, at(&payer)))).unwrap();
    let a = batch(&mut env, &mut state, vec![]);
    assert_eq!((has(&state, &alice), held(&state), tokens(reserve)), (700_000, 700_000, 701_000));
    assert_eq!(a.exits, [Exit::of(&Crossing::token_back(dg(&payer), 1_000, DECIMALS, dg(&USDC)))]);
    let read: Vec<_> = steps(&a.data).unwrap().into_iter().flat_map(|s| s.items).filter(|i| matches!(i, Item::Brought { .. })).collect();
    assert_eq!(read, [Item::Brought { to: hex::encode(to(&alice)), mint: hex::encode(USDC), amount: "700000".into(), decimals: DECIMALS }]);
    l.execute_action(&L1Action::ClaimExit { first: a.header.seq, exits: a.exits.clone(), index: 0 }).unwrap();
    assert_eq!(tokens(reserve), 700_000);

    // What is signed is for the ledger's next slot.
    let signed = |s: &DeskState, env: &Env, tx: Root, moves: Moves| {
        let nonce = s.ledger.get(&alice).unwrap().as_vk().unwrap().nonce;
        let leg = Claim::Leg { tx, key: alice, commitment: PLAIN, moves, before: PLAIN, vk: keys.vk(), nonce, slot: s.ledger.slot + 1 };
        hex::encode(keys.sign(nonce, &leg.digest(&env.inst).unwrap()).unwrap().to_bytes())
    };

    // She sends 100,000 straight up again, signed for whom they are for.
    let (carol, salt, fee) = ([0xCA; 32], [9, 0, 0, 0], 5_000);
    l.rpc.put(&at(&carol), &TOKEN.to_bytes(), holding(&USDC, &carol, 0)).unwrap();
    let up = Crossing::token_back(dg(&carol), 100_000, DECIMALS, dg(&USDC));
    let moves = Moves { lamports: -(fee as i64), asset: usdc, amount: -100_000 };
    let out = MempoolAction::TokensOut {
        salt, from: alice, from_new_commitment: PLAIN, mint_hex: hex::encode(USDC), decimals: DECIMALS, amount: 100_000, to_hex: hex::encode(carol), fee,
        auth_hex: signed(&state, &env, tx_of(&salt, &[up], std::iter::once(alice)), moves), signer_pubkey_hex: None,
    };
    let a = batch(&mut env, &mut state, vec![out]);
    assert_eq!((a.exits.clone(), a.header.exits_total), (vec![Exit::of(&up)], 0));
    // L1 pays that leaf and none like it, and once.
    let bent = [Exit { amount: 100_001, ..Exit::of(&up) }, Exit { kind: token_kind(9), ..Exit::of(&up) }, Exit { recipient: payer, ..Exit::of(&up) }];
    for x in bent {
        assert!(l.execute_action(&L1Action::ClaimExit { first: a.header.seq, exits: vec![x], index: 0 }).is_err());
    }
    let claim = L1Action::ClaimExit { first: a.header.seq, exits: a.exits.clone(), index: 0 };
    l.execute_action(&claim).unwrap();
    assert!(l.execute_action(&claim).is_err());
    assert_eq!((tokens(at(&carol)), tokens(reserve), held(&state)), (100_000, 600_000, 600_000));

    // 400,000 go into a note of hers. The payment is public.
    let own = |i: u8, n: u64| {
        let (key, guard) = ([i; 32], [i ^ 0xFF; 32]);
        Owned { note: DrgPool5Note::standard(amm::note_asset(usdc), n, amm::owner_of(&key, &guard), [i; 24]), key, guard }
    };
    let mine = own(1, 400_000);
    let nonce = state.ledger.get(&alice).unwrap().as_vk().unwrap().nonce;
    let tx = tx_of(&amm::shield_salt(&[mine.note], nonce), &[], [alice, notes].into_iter());
    let shield = MempoolAction::Shield {
        from: alice, from_new_commitment: PLAIN, fee, signer_pubkey_hex: None, records: vec![],
        notes: vec![PaidNote { asset: usdc, amount: 400_000, owner_hex: hex::encode(mine.note.owner_root), salt_hex: hex::encode(mine.note.salt) }],
        auth_hex: signed(&state, &env, tx, Moves { lamports: -(fee as i64), asset: usdc, amount: -400_000 }),
    };
    // No proof of this network's could settle it, so the node takes it into no batch.
    let public = PublicPart { slot: state.ledger.slot + 1, inbox: state.ledger.inbox, items: vec![PublicItem { action: shield.clone(), seed_hex: None, paid_hex: None }], prices: [1, 1, 1_000], ..PublicPart::default() };
    let refused = assemble(&mut env, &state, &public, &[], false).unwrap().results;
    assert!(matches!(&refused[..], [Err(e)] if e.starts_with("L1 cannot be shown it")), "{refused:?}");
    env.claimless = false;
    batch(&mut env, &mut state, vec![shield]);
    assert_eq!((has(&state, &alice), has(&state, &notes), held(&state)), (200_000, 400_000, 600_000));

    // She gives Bob 250,000 of it. Nothing in the batch says who or how much: the ledger's balances are as they were.
    let bob = own(2, 250_000);
    let given = state.notes.as_ref().unwrap();
    let made = given.renew(&mine, 250_000, (bob.note.owner_root, bob.note.salt), (mine.note.owner_root, [0x40; 24]), [0; 4], state.ledger.slot + 1, env.profile(), [3; 32]).unwrap();
    let amm::Op::Renew { spend, .. } = made.leg.op else { panic!("a renewal") };
    assert_eq!(spend.made[0], bob.note.commitment());
    assert_eq!(renew_notes(&mine, 250_000, (bob.note.owner_root, bob.note.salt), (mine.note.owner_root, [0x40; 24])).unwrap()[0], bob.note);
    let give = MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: a_record(&spend.made[0]), rest: a_record(&spend.made[1]), admission_hex: None };
    let a = batch(&mut env, &mut state, vec![give]);
    assert_eq!((has(&state, &notes), a.exits.len()), (400_000, 0));

    // Bob has 150,000 of his paid out on Solana, and keeps the rest in a note. What the spend is for is in its proof: with another recipient, amount or mint it is no spend.
    let dave = [0xDA; 32];
    l.rpc.put(&at(&dave), &TOKEN.to_bytes(), holding(&USDC, &dave, 0)).unwrap();
    let up = Crossing::token_back(dg(&dave), 150_000, DECIMALS, dg(&USDC));
    let salt = [77, 0, 0, 0];
    let tx = tx_of(&salt, &[up], std::iter::once(notes));
    let spend = state.notes.as_ref().unwrap().pay_right(&bob, 150_000, &tx, [0x60; 24], env.profile(), [4; 32]).unwrap();
    let leaves = |to: Address, amount: u64, mint: Address| MempoolAction::ShieldedTokensOut {
        salt, mint_hex: hex::encode(mint), decimals: DECIMALS, amount, to_hex: hex::encode(to), spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(a_record(&spend.made[0])), admission_hex: None,
    };
    for x in [leaves(payer, 150_000, USDC), leaves(dave, 150_001, USDC), leaves(dave, 150_000, [0x5D; 32])] {
        let public = PublicPart { slot: state.ledger.slot + 1, inbox: state.ledger.inbox, items: vec![PublicItem { action: x, seed_hex: None, paid_hex: None }], prices: [1, 1, 1_000], ..PublicPart::default() };
        assert!(assemble(&mut env, &state, &public, &[], false).unwrap().results[0].is_err());
    }
    let a = batch(&mut env, &mut state, vec![leaves(dave, 150_000, USDC)]);
    assert_eq!((a.exits.clone(), a.header.exits_total), (vec![Exit::of(&up)], 0));
    l.execute_action(&L1Action::ClaimExit { first: a.header.seq, exits: a.exits.clone(), index: 0 }).unwrap();

    // The reserve has what the accounts here have, to the unit, and the lamports were never touched by any of it.
    assert_eq!((tokens(at(&dave)), tokens(reserve), held(&state)), (150_000, 450_000, 450_000));
    assert_eq!((has(&state, &alice), has(&state, &notes)), (200_000, 250_000));
    assert_eq!(tokens(at(&payer)) + tokens(at(&carol)) + tokens(at(&dave)) + tokens(reserve), 1_000_000);
    assert_eq!(l.head().unwrap().reserve, state.ledger.vault);
}
