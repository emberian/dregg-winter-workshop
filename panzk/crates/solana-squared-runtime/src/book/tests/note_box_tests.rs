// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof-settled `NoteBox` landing on ClosingBook's paired lane (`Shown::Paired`) and L1 `claim_run::shielded`.

use super::*;
use crate::core::{Inside, inside, taken_in};
use crate::l1_shown::Shown as OnL1;
use crate::wire::{decode_claim_proof, encode_claim_proof};
use panzk_zkvm::solana_squared::note_box::NoteBox;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Opening};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, Moves, StepLeg, Transaction};

const FEE: u64 = 5_000;

#[test]
fn a_note_box_closes_on_paired_lane_and_settles_on_l1() {
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap().manifest;
    let mut t = Two::proof(&m, dir.path());
    assert!(t.member.claimless && t.member.proved && t.member.code_below().is_ok());

    let mut recipient = Trader::new(11);
    let mut attacker = Trader::new(12);
    let (note, record) = amm::pay_to(&recipient.payee(), NATIVE, SOL, &[0x55; 32]).unwrap();
    let (atk_note, atk_record) = amm::pay_to(&attacker.payee(), NATIVE, SOL, &[0x66; 32]).unwrap();
    let memo = panzk_zkvm::solana_squared::evm_onboarding::memo_digest(&record.kem[..], &record.body);
    let atk_memo = panzk_zkvm::solana_squared::evm_onboarding::memo_digest(&atk_record.kem[..], &atk_record.body);
    let notes_acct = t.member.pool.as_ref().unwrap().notes;
    let b = NoteBox { notes: notes_acct, note: note.commitment(), lamports: SOL, fee: FEE, memo };
    let atk_box = NoteBox { notes: notes_acct, note: atk_note.commitment(), lamports: SOL, fee: FEE, memo: atk_memo };
    let mut deposits: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    deposits.push((address_of(&b.address()), SOL + b.fee));
    deposits.push((address_of(&atk_box.address()), SOL + atk_box.fee));
    t.batch(&deposits, vec![], &[]);

    // Give the attacker a real shielded note in `t.state.notes` for the B1 Body::Pay attack check below.
    let fund_atk = MempoolAction::LandNote {
        salt: amm::shield_salt(&[atk_note], 0),
        memo: atk_memo,
        fee: atk_box.fee,
        record: Some(wired(&atk_record)),
        note: PaidNote { asset: NATIVE, amount: SOL, owner_hex: hex::encode(atk_note.owner_root), salt_hex: hex::encode(atk_note.salt) },
    };
    assert!(t.batch(&[], vec![fund_atk], &[]).results[0].is_ok());
    let atk_owned = attacker.notes(&t, NATIVE).remove(0);

    // Distinguishing attack test BEFORE landing the victim's box:
    // Dishonest batch maker pairs victim's funded NoteBox (-(SOL + FEE)) with attacker's real Body::Pay
    // on `notes` using `salt = shield_salt(&[note], 0)` and `keys = [b.address(), notes_acct]` moving -1 lamport
    // (fee = SOL + FEE + 1), draining the box into ledger fees with NO note made!
    {
        let mut atk_batch = Batch::new(t.member.inst, &t.state.ledger);
        atk_batch.create(b.vk(), None, b.commitment(), 0).unwrap();
        let salt = amm::shield_salt(&[note], 0);
        let keys = vec![b.address(), notes_acct];
        let atk_tx_digest = step::tx_of(&salt, &[], keys.iter().copied());
        let notes_state = t.state.notes.as_ref().unwrap();
        let spend = notes_state.pay_out(&atk_owned, 1, &atk_tx_digest, [0x77; 24], t.member.of.profile, [0x88; 32]).unwrap();
        let made = notes_state.paid(spend, 1, salt, Opening { exits: vec![], keys }, atk_batch.ledger().slot).unwrap();
        let atk_tx = Transaction {
            salt,
            fee: SOL + b.fee + 1,
            legs: vec![
                StepLeg { key: b.address(), commitment: b.commitment(), moves: Moves { lamports: -b.takes().unwrap(), asset: NATIVE, amount: 0 }, auth: Auth::Claimed },
                StepLeg { key: notes_acct, commitment: made.after.commitment(), moves: Moves { lamports: -1, asset: NATIVE, amount: 0 }, auth: Auth::Claimed },
            ],
            ..Transaction::default()
        };
        atk_batch.transaction(&atk_tx).unwrap();
        let atk_claims = atk_batch.claims().to_vec();
        let atk_tape = atk_batch.proving_tape();
        let atk_proofs = vec![Proof::NoteBox(b), Proof::Shielded(Box::new(made.leg))];
        // First confirm the attacker's Body::Pay claim (Claim 1) IS a valid L1 shielded claim by itself!
        let pay_only = OnL1::of(&t.member, &atk_claims[1..2], &atk_proofs[1..2]).unwrap().unwrap();
        pay_only.whole(&t.member.instance).unwrap();
        // Now confirm the paired NoteBox + Body::Pay attack is REFUSED by both OnL1::of and prove_span!
        assert!(OnL1::of(&t.member, &atk_claims, &atk_proofs).is_err(), "paired Body::Pay attack must be refused by OnL1::of");
        let atk_within: Vec<(usize, &Proof)> = taken_in(&atk_proofs).collect();
        assert!(crate::core::prove_span(&atk_tape, crate::core::SPAN_ROOM, &atk_within, false).is_err(), "paired Body::Pay attack must be refused by prove_span");
    }

    // Keep the exact same pre-state for a second, independently valid shield.
    let before = t.state.notes.clone().unwrap();
    let (other, _) = amm::pay_to(&attacker.payee(), NATIVE, SOL, &[0x67; 32]).unwrap();
    assert_ne!(other.commitment(), b.note);
    assert!(recipient.notes(&t, NATIVE).is_empty());
    let land = MempoolAction::LandNote {
        salt: amm::shield_salt(&[note], 0),
        memo,
        fee: b.fee,
        record: Some(wired(&record)),
        note: PaidNote { asset: NATIVE, amount: SOL, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) },
    };
    let a = t.batch(&[], vec![land], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    let claims = a.batch.claims();
    assert_eq!(claims.len(), 2);

    // Wire roundtrip of Proof::NoteBox and Proof::Shielded.
    let proofs: Vec<Proof> = a.proofs.iter().map(|p| decode_claim_proof(&encode_claim_proof(p).unwrap()).unwrap()).collect();
    assert!(matches!(proofs[0], Proof::NoteBox(_)));
    assert!(matches!(proofs[1], Proof::Shielded(_)));
    let within: Vec<(usize, &Proof)> = taken_in(&proofs).collect();
    assert!(matches!(&inside(&within).unwrap()[..], [Inside::NoteBox(0, _)]));

    // Negative: mutated NoteBox fields and mutated claim fields (both Claim 0 and Claim 1!) are refused.
    for mutate in [
        Box::new(|nb: &mut NoteBox| nb.note[0] ^= 1) as Box<dyn Fn(&mut NoteBox)>,
        Box::new(|nb: &mut NoteBox| nb.memo[0] ^= 1),
        Box::new(|nb: &mut NoteBox| nb.fee += 1),
        Box::new(|nb: &mut NoteBox| nb.lamports -= 1),
    ] {
        let mut bad = proofs.clone();
        if let Proof::NoteBox(ref mut nb) = bad[0] { mutate(nb); }
        assert!(OnL1::of(&t.member, claims, &bad).is_err());
        let bad_within: Vec<(usize, &Proof)> = taken_in(&bad).collect();
        assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &bad_within, false).is_err());
    }
    let mut wrong_tx = a.tape.clone();
    if let Claim::Leg { ref mut tx, .. } = wrong_tx.claims[0] { tx[0] ^= 1; }
    assert!(crate::core::prove_span(&wrong_tx, crate::core::SPAN_ROOM, &within, false).is_err());
    let mut wrong_lamports = a.tape.clone();
    if let Claim::Leg { ref mut moves, .. } = wrong_lamports.claims[0] { moves.lamports += 1; }
    assert!(crate::core::prove_span(&wrong_lamports, crate::core::SPAN_ROOM, &within, false).is_err());
    let mut wrong_peer_lamports = a.tape.clone();
    if let Claim::Leg { ref mut moves, .. } = wrong_peer_lamports.claims[1] { moves.lamports -= 1; }
    assert!(crate::core::prove_span(&wrong_peer_lamports, crate::core::SPAN_ROOM, &within, false).is_err());

    // Replace only the destination, keeping the shield's amount, note salt, account,
    // slot, nonce and funding keys. A valid shield for the other owner must fail
    // against this root even when supplied directly to L1, bypassing admission.
    let other = dreggference_wire::pool5::DrgPool5Note { salt: note.salt, ..other };
    assert_ne!(other.owner_root, note.owner_root);
    let mut foreign = claims[1].clone();
    let Claim::Leg { ref mut tx, ref mut commitment, slot, .. } = foreign else { unreachable!() };
    let keys = vec![b.address(), notes_acct];
    *tx = step::tx_of(&amm::shield_salt(&[other], 0), &[], keys.iter().copied());
    let diverted = before.shield(vec![other], 0, Opening { exits: vec![], keys }, slot).unwrap();
    *commitment = diverted.after.commitment();
    let mut substituted = proofs.clone();
    substituted[1] = Proof::Shielded(Box::new(diverted.leg));
    assert!(OnL1::of(&t.member, claims, &substituted).is_err());
    let foreign_shown = OnL1::of(&t.member, &[foreign.clone()], &substituted[1..]).unwrap().unwrap();
    let shown = OnL1::of(&t.member, claims, &proofs).unwrap().unwrap();
    use dsig_solana_wire::{claim_run, semvm::machine};
    for (script, claim) in [(&foreign_shown, &foreign), (&shown, &claims[1])] {
        let memory = script.whole(&t.member.instance).unwrap();
        let head = claim_run::head(machine::bytes(&memory)).unwrap();
        let digest = step::chain(&[claim.digest(&a.tape.inst).unwrap()]);
        assert_eq!(head.count, 1);
        assert!(claim_run::shows(head, &claim_run::dg(&t.member.instance), &a.tape.inst, &digest));
    }

    let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &within, false).unwrap();
    let rest = [claims[1].digest(&a.tape.inst).unwrap()];
    let proof = crate::core::check_root_claims(&a.tape, &span, &rest);
    use crate::l1_proof::{Claimed, Takes, Words, check};
    let takes = Takes::of(&m).unwrap();
    let [key, book] = crate::core::root_key().unwrap();
    let words = Words { key: &key, book: &book, proof: &proof };
    let settle = |script| check(&takes, words, &Claimed {
        header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox,
        deposits: &a.tape.deposits, exits: &a.tape.exits, shown: script,
    });
    assert!(settle(None).is_err(), "missing shield");
    assert!(settle(Some(&foreign_shown)).is_err(), "shield for another recipient");
    settle(Some(&shown)).expect("the vault accepts the proof with its own shield");

    // The same batch by one proof, as the prover of its child's job makes it when the vault has a key of closings: no root, and the vault asks for the same shield.
    let L1ExecutionKind::L1ZkProof { closing: Some(closing), .. } = &m.execution else { panic!("a new network names the key of closings") };
    let job = |closing_key: String| crate::wire::ProverJob::Child {
        job_id: 9,
        seq: a.header.seq,
        room_name: crate::core::SPAN_ROOM.into(),
        tape_wire_hex: hex::encode(crate::wire::encode_proving_tape(&a.tape)),
        inside: within.iter().map(|(at, p)| (*at as u32, hex::encode(encode_claim_proof(p).unwrap()))).collect(),
        closing_key: Some(closing_key),
    };
    assert!(crate::core::execute_prover_job(&job(hex::encode([7; 32])), m.bin_profile(), 0, false).is_err(), "another vault's key of closings");
    let made = crate::core::execute_prover_job(&job(closing.clone()), m.bin_profile(), 0, false).unwrap();
    let crate::wire::ProverOutput::L1TransparentSpan { first_seq, last_seq, key_hex, proof_words, post_root, .. } = made else { panic!("a batch and a note box fit one closing for L1") };
    assert_eq!((first_seq, last_seq, &key_hex, post_root), (a.header.seq, a.header.seq, closing, a.tape.post));
    let [closing_key, closing_book] = crate::core::closing_key().unwrap();
    let of = |key, book, proof, script| check(&takes, Words { key, book, proof }, &Claimed {
        header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox,
        deposits: &a.tape.deposits, exits: &a.tape.exits, shown: script,
    });
    assert!(of(&closing_key, &closing_book, &proof_words, None).is_err(), "missing shield");
    assert!(of(&closing_key, &closing_book, &proof_words, Some(&foreign_shown)).is_err(), "shield for another recipient");
    assert!(of(&key, &book, &proof_words, Some(&shown)).is_err(), "a closing under the key of roots");
    assert!(of(&closing_key, &closing_book, &proof, Some(&shown)).is_err(), "a root under the key of closings");
    let mut damaged = proof_words.clone();
    damaged[proof_words.len() / 2] ^= 1;
    assert!(of(&closing_key, &closing_book, &damaged, Some(&shown)).is_err());
    of(&closing_key, &closing_book, &proof_words, Some(&shown)).expect("the vault accepts the closing with its own shield");
    let mine = recipient.notes(&t, NATIVE);
    assert_eq!(mine.len(), 1);
    assert_eq!(mine[0].note, note);
    assert_eq!(attacker.notes(&t, NATIVE).len(), 1);
    assert!(t.state.notes.as_ref().unwrap().find(&other.commitment()).is_none());
}
