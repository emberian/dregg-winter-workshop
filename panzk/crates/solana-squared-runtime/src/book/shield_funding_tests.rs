// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::cli::{KeygenOptions, generate_cluster_configs};
use crate::config::load_ed25519_signing_key;
use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::step::closed::{Closed, Opening as Names};

// The B2 rehearsal pin. There is no new registration for the two claims.
const PIN: &str = "bee83a163bc153e9e9c87fb33743453a32bb4f0709e3c4b7fa1c0ba325d97491";

#[test]
fn two_private_notes_from_the_signed_faucet_item() {
    let dir = tempfile::tempdir().unwrap();
    let net = generate_cluster_configs(&KeygenOptions {
        custody: true, pool: true, max_seqs: 8, max_rounds: 1, tickets: 0, ticket_bits: 0, relays: Some(0),
        batch_circuit: Some(decode_hex_exact("batch", PIN).unwrap()),
        execution: L1ExecutionKind::in_room(format!("custody:{PIN}")),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &net.manifest;
    let mut producer = Env::new(m, None, &dir.path().join("producer")).unwrap();
    let mut receiver = Env::new(m, None, &dir.path().join("receiver")).unwrap();
    producer.faucet = Some(load_ed25519_signing_key(net.keys_dir.join("faucet.key")).unwrap());
    assert!(receiver.faucet.is_none());
    let pool = receiver.pool.clone().unwrap();
    let genesis = DeskState::genesis(&producer, m).unwrap();
    let deposits = m.genesis_pool.as_ref().unwrap().deposits().unwrap().into_iter()
        .map(|(key, amount)| Entry { of: Deposit::value(amount, key), brings: vec![] }.to_bytes().into())
        .collect();
    let bootstrap = PublicPart { slot: 1, deposits, prices: [1, 1, 1000], ..PublicPart::default() };
    let pre = assemble(&mut producer, &genesis, &bootstrap, &[], true).unwrap().after;
    let restored = DeskState::from_bytes(&receiver, &pre.to_bytes()).unwrap();
    let owner = Wallet::from_seed(&[29; 32], &pool5_pk_prf(&[33; 32]));
    let address = owner.address(&owner.index(&[5; 8]));
    let action = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(address.0) };
    let mut draft = Draft::new(&mut producer, &pre, &[]).unwrap();
    let item = draft.item(&producer, action, Some(hex::encode([3; 32]))).unwrap();
    let signed: PublicItem = serde_json::from_slice(&serde_json::to_vec(&item).unwrap()).unwrap();
    let made = Funding::prepare(&mut producer, &pre, &item).unwrap();
    let read = Funding::prepare(&mut receiver, &restored, &signed).unwrap();
    assert_eq!(made.batch.claims(), read.batch.claims());
    assert_eq!(made.heap, read.heap);
    assert_eq!(made.outs, read.outs);
    assert_eq!(made.before, restored.notes.as_ref().unwrap().commitment());
    assert_ne!(made.before, made.after);
    assert_eq!(read.vk, vk_of(&VkDesc::Shielded(pool.shielded)));
    for (i, asset) in [NATIVE, pool.shielded.asset].into_iter().enumerate() {
        let row = &read.records()[i];
        let record = amm::NoteRecord {
            kem: Box::new(decode_hex_exact("kem", &row.ciphertext_hex).unwrap()),
            body: decode_hex_exact("body", &row.body_hex).unwrap(),
            cm: decode_hex_exact("commitment", &row.commitment_hex).unwrap(),
        };
        let opened = record.open(&owner, &[33; 32]).unwrap();
        assert_eq!((opened.note.asset_id, opened.note.amount), (amm::note_asset(asset), pool.pays[i]));
        assert!(record.open(&owner, &[34; 32]).is_none());
        for (key, sign) in [(key_of(&pool.faucet), -1), (pool.notes, 1)] {
            let balance = |l: &Ledger| net_amount(l, &key, asset);
            assert_eq!(balance(made.batch.ledger()) - balance(&pre.ledger), sign * i128::from(pool.pays[i]));
        }
    }
    // Even a valid pair of native claims cannot be given to today's closed
    // custody caller. Exercise the refusal through both public entry points.
    assert_eq!(draft.offer(&mut producer, item.clone()), Err(CUSTODY_CLAIM.into()));
    assert!(draft.w.batch.claims().is_empty());
    assert!(draft.w.state.records.pool.is_empty());
    let names = Names::of(&receiver.of).unwrap();
    assert_eq!(names.instance(), receiver.inst);
    assert_eq!(Closed::new(read.batch.clone(), names, &[]).err().as_deref(), Some("0 shown of 2 claims"));
    let public = PublicPart { slot: pre.tip.slot + 1, inbox: pre.ledger.inbox,
        items: vec![signed.clone()], prices: [1, 1, 1000], ..PublicPart::default() };
    let refused = assemble(&mut receiver, &restored, &public, &[], false).unwrap();
    assert_eq!(refused.results, [Err(CUSTODY_CLAIM.into())]);
    assert!(refused.batch.claims().is_empty());
    assert_eq!(refused.after.notes.as_ref().unwrap().commitment(), made.before);

    let mut wrong = signed.clone();
    wrong.seed_hex = Some(hex::encode([4; 32]));
    assert!(Funding::prepare(&mut receiver, &restored, &wrong).is_err());
    let mut wrong = signed.clone();
    let other_key = SigningKey::from_bytes(&[17; 32]);
    let digest = wide(&read.batch.claims()[0].digest(&receiver.inst).unwrap());
    wrong.paid_hex = Some(hex::encode(other_key.sign(&digest).to_bytes()));
    assert!(Funding::prepare(&mut receiver, &restored, &wrong).is_err());

    let mut redirected = signed.clone();
    redirected.action = MempoolAction::ShieldedFaucet {
        payment_address_hex: hex::encode(owner.address(&owner.index(&[6; 8])).0),
    };
    assert!(Funding::prepare(&mut receiver, &restored, &redirected).is_err());
    let mut changed_amount = pool.clone();
    changed_amount.pays[1] += 1;
    receiver.pool = Some(changed_amount);
    assert!(Funding::prepare(&mut receiver, &restored, &signed).is_err());
    let mut changed_account = pool.clone();
    changed_account.notes = pool.pool;
    receiver.pool = Some(changed_account);
    assert!(Funding::prepare(&mut receiver, &restored, &signed).is_err());
    let mut changed_key = pool.clone();
    changed_key.shielded.floor += 1;
    receiver.pool = Some(changed_key);
    assert!(Funding::prepare(&mut receiver, &restored, &signed).is_err());
    receiver.pool = Some(pool);

    assert!(made.execute(panzk_zkvm::solana_squared::step::step_book()).is_err());
    let book = Funding::test_book().unwrap();
    let second = Funding::test_book().unwrap();
    let run = made.execute(&book).unwrap();
    let other = read.execute(&second).unwrap();
    assert_eq!(other.statement, run.statement);
    println!("shield run {} outs, fuel {}, counts {:?}", run.statement.outs.len(), run.statement.fuel_limit - run.statement.fuel_out, SemTileCounts::of(&run));
    let mut made = made;
    // Transaction, notes account, payer nonce, asset, raw keys, roots,
    // both frontiers, anchors, amounts, owners, dispatch and key terms.
    for w in [0, 4, 14, 15, 16, 20, 32, 36, 40, 48, 68, 332, 584, 1616, 1618, 1621, 1632, 1634, 1644, 1670, 1672] {
        made.heap[w] ^= 1;
        assert!(made.execute(&book).is_err(), "accepted mutation in word {w}");
        made.heap[w] ^= 1;
    }
    for i in 0..16 { made.heap.swap(1612 + i, 1628 + i); }
    assert!(made.execute(&book).is_err(), "accepted swapped notes");
    for i in 0..16 { made.heap.swap(1612 + i, 1628 + i); }
    let original = made.heap[1616];
    for amount in [0, 1u64 << 62] {
        made.heap[1616] = amount;
        assert!(made.execute(&book).is_err(), "accepted invalid amount");
    }
    made.heap[1616] = original;
    println!("shield refused other amount, account, key, root, nonce, frontier and note bodies");
    let proof = made.prove(&producer, &book, [90; 32]).unwrap();
    let bytes = proof.shield.to_bytes();
    println!("shield proof {} bytes, step proof {} bytes", bytes.len(), proof.step.proof.byte_len());
    let mut w = BinWriter::new();
    crate::wire::write_batch_zk(&mut w, &proof.step);
    let b = w.finish();
    let mut r = BinReader::new(&b);
    let pair = FundingProof { shield: SemVmZkProof::from_bytes(&bytes).unwrap(), step: read_batch_zk(&mut r).unwrap() };
    assert!(r.is_empty());
    let local = read.verified_after(&receiver, &restored, &second, &pair).unwrap();
    assert_eq!(local.seq, restored.seq + 1);
    assert_eq!(local.tip.slot, restored.tip.slot + 1);
    assert_eq!(local.ledger.slot, restored.ledger.slot + 1);
    assert_eq!(local.leaves.len(), restored.leaves.len() + 2);
    assert_eq!(local.ledger.root(), pair.step.post);
    assert_eq!(local.notes.as_ref().unwrap().commitment(), read.after);
    assert!(read.verified_after(&receiver, &local, &second, &pair).is_err());
    let new_item = Draft::new(&mut producer, &local, &[]).unwrap()
        .item(&producer, item.action.clone(), Some(hex::encode([19; 32]))).unwrap();
    let next = Funding::prepare(&mut receiver, &local, &new_item).unwrap();
    assert_eq!(next.before, read.after);
    assert_eq!(next.records()[0].leaf_index, read.records()[1].leaf_index + 1);
    next.execute(&second).unwrap();
    let policy = SemHidingPolicy::new(receiver.profile(), Destination::Offchain);
    for field in 0..5 {
        let mut wrong = other.statement.clone();
        match field {
            0 => wrong.outs[1] += 1,
            1 => wrong.outs[2] += 1,
            2 => wrong.outs[9] ^= 1,
            3 => wrong.args[0] ^= 1,
            _ => wrong.settled_root[0] ^= 1,
        }
        assert!(second.verify(&wrong, &pair.shield, &policy).is_err());
    }
    println!("verified paired proofs independently; 5 changed shield statements rejected");
    let step = pair.step;
    read.verify_step(&receiver, &restored, &step).unwrap();
    assert_eq!(step.acts, 2);
    assert!(read.verify_step(&receiver, &genesis, &step).is_err());
    let mut reordered = step.clone();
    reordered.claims.reverse();
    assert!(read.verify_step(&receiver, &restored, &reordered).is_err());
    assert!(receiver.of.verify(&receiver.world, &wide(&restored.ledger.root()), &wide(&step.post),
        &[], &[], &reordered, &read.bundle).is_err());
    for change in 0..5 {
        let mut wrong = step.clone();
        let Claim::Leg { moves, key, vk, nonce, .. } = &mut wrong.claims[1] else { unreachable!() };
        match change {
            0 => moves.amount += 1,
            1 => moves.lamports += 1,
            2 => key[0] ^= 1,
            3 => vk[0] ^= 1,
            _ => *nonce += 1,
        }
        assert!(read.verify_step(&receiver, &restored, &wrong).is_err());
        assert!(receiver.of.verify(&receiver.world, &wide(&restored.ledger.root()), &wide(&step.post),
            &[], &[], &wrong, &read.bundle).is_err());
    }
}

fn net_amount(ledger: &Ledger, key: &Root, asset: u64) -> i128 {
    net(&ledger.get(key).unwrap().holds(), asset)
}
