// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

impl BoundFunding {
    /// Reuse the actual private joint test's LastWire proof for every
    /// refusal. No extra one-time signatures or proof generation.
    pub(crate) fn check_bound_controls(&self, book: &ShieldBook, leg: &ProvenLeg) {
        assert_eq!(leg.key.terms, vk_of(&VkDesc::Shielded(self.after.key)));
        assert!(matches!(self.shown(book, leg).unwrap(), ClosingShown::Bound(..)));
        self.check_claim(leg, |k, inst, claim| book.verify(k, inst, claim, leg));
    }

    pub(crate) fn check_wrapped_controls(&self, book: &WrappedShieldBook, leg: &ProvenLeg) {
        use panzk_zkvm::solana_squared::step::{
            closing::{ProvenKey, pool5_shield::SHAPE_NAME},
            span::recursive::mosaic::portfolio_kv::sdk::hash::wrap_terms,
        };
        let k = &self.after.key;
        let raw = vk_of(&VkDesc::Shielded(*k));
        let direct = ProvenKey { shapes: vec![SHAPE_NAME], terms: raw, asset: k.asset };
        assert_eq!(leg.key.terms, wrap_terms(SHAPE_NAME, raw));
        assert_eq!(leg.key, book.key(k).unwrap());
        assert!(matches!(self.shown_wrapped(book, leg).unwrap(), ClosingShown::Bound(..)));
        for alternate in [raw, direct.bound_vk()] {
            let mut wrong = self.claim().unwrap().clone();
            let Claim::Leg { vk, .. } = &mut wrong else { unreachable!() };
            *vk = alternate;
            assert!(book.verify(k, *self.batch.instance(), &wrong, leg).is_err());
        }
        self.check_claim(leg, |k, inst, claim| book.verify(k, inst, claim, leg));
    }

    fn check_claim(&self, leg: &ProvenLeg, verify: impl Fn(&ShieldedKey, Root, &Claim) -> Result<(), StepError>) {
        let (key, inst) = (&self.after.key, *self.batch.instance());
        let claim = self.claim().unwrap();
        let [pay, credit] = &self.transaction.legs[..] else { panic!("two legs") };
        let Claim::Leg { tx, key: account, commitment, moves, vk, slot, .. } = claim else { panic!("leg") };
        assert!(matches!(pay.auth, Auth::Signed(_)));
        assert!(matches!(credit.auth, Auth::Claimed));
        assert_eq!(*tx, self.transaction.digest());
        assert_eq!(*slot, self.batch.ledger().slot);
        assert_eq!(*account, credit.key);
        assert_eq!(*commitment, self.after.commitment());
        assert_eq!(*moves, credit.moves);
        assert_eq!(self.after.scope(), amm::scope(&inst, account));
        assert_eq!(leg.key.shapes, [leg.shape.digest()]);
        assert_eq!(*vk, leg.key.bound_vk());
        assert_ne!(*vk, leg.key.terms);
        assert_ne!(*vk, leg.key.vk());

        let mut other = inst;
        other[0] ^= 1;
        assert!(verify(key, other, claim).is_err());
        let mut reversed = self.transaction.clone();
        reversed.legs.reverse();
        for i in 0..11 {
            let mut wrong = claim.clone();
            let Claim::Leg { tx, key: account, commitment, moves, before, vk, nonce, slot } = &mut wrong else { unreachable!() };
            match i {
                0 => moves.lamports += 1,
                1 => moves.amount += 1,
                2 => moves.asset ^= 1,
                3 => account[0] ^= 1,
                4 => *vk = leg.key.terms,
                5 => *vk = leg.key.vk(),
                6 => *tx = reversed.digest(),
                7 => *nonce += 1,
                8 => *slot += 1,
                9 => before[0] ^= 1,
                _ => commitment[0] ^= 1,
            }
            assert!(verify(key, inst, &wrong).is_err(), "accepted changed claim field {i}");
        }
        let mut unrelated = *key;
        unrelated.slack[0] ^= 1;
        assert!(verify(&unrelated, inst, claim).is_err());
        println!("Bound Shield refused changed amounts, asset, route, keys, scope, nonce, slot and roots");
    }
}

#[test]
fn signed_step_and_bound_two_note_receiver() {
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use panzk_zkvm::solana_squared::step::{account, closing::pool5_shield::{SHAPE, SHAPE_NAME}};

    let dir = crate::core::sem_vm_dir().unwrap();
    let book = ShieldBook::load(
        &std::fs::read(dir.join(format!("{SHAPE}.semstate"))).unwrap(),
        &std::fs::read(dir.join("verifier").join(SHAPE).join("verifier.desc")).unwrap(),
    ).unwrap();
    let inst = [91; 4];
    let (payer, to) = ([92; 4], [93; 4]);
    let signer = Keys::new([94; 32]);
    let k = ShieldedKey {
        asset: 7, pool: wide(&[95; 4]), slack: [2, 3], floor: 1, epoch_slots: 80,
        out: Some(amm::WayOut::by([0x64; 32], 1)),
    };
    let before = Shielded::new(k, inst, to, 0);
    let registration = book.key(&k).unwrap();
    assert_eq!(registration.shapes, [SHAPE_NAME]);
    let raw = vk_of(&VkDesc::Shielded(k));
    assert_eq!(registration.terms, raw);
    let bound = registration.bound_vk();
    assert_ne!(bound, raw);
    let com = [96; 4];
    let funded = |payer_vk, receiver_vk| {
        let Account::Vk(mut v) = account(&payer_vk, &com) else { unreachable!() };
        v.port = vec![(NATIVE, 0), (k.asset, 11_000)];
        // Different nonces catch using the receiver nonce in the salt or
        // the payer nonce in the receiver's public frame.
        v.nonce = 3;
        let genesis = Ledger::genesis(vec![
            (payer, Account::Vk(v)), (to, account(&receiver_vk, &before.commitment())),
        ], &[]).unwrap();
        let mut deposit = Batch::new(inst, &genesis);
        deposit.tick();
        deposit.deposit(payer, 2_000_000).unwrap();
        deposit.run().unwrap();
        deposit.ledger().clone()
    };
    let owner = Wallet::from_seed(&[97; 32], &pool5_pk_prf(&[98; 32]));
    let address = hex::encode(owner.address(&owner.index(&[5; 8])).0);
    let pays = [1_000_000, 5_000];
    let prepare = |pre: &Ledger, state: &Shielded, amounts, seed| {
        BoundFunding::prepare(&book, inst, pre, payer, &signer, to, state, amounts, &address, seed)
    };
    let seed = [99; 32];
    let pre = funded(signer.vk(), bound);
    let raw_payer = SigningKey::from_bytes(&[1; 32]).verifying_key().to_bytes();
    assert!(prepare(&funded(vk_of(&VkDesc::Signer(raw_payer)), bound), &before, pays, seed).is_err());
    for wrong in [raw, registration.vk()] {
        assert!(prepare(&funded(signer.vk(), wrong), &before, pays, seed).is_err());
    }
    assert!(prepare(&pre, &Shielded::new(k, inst, payer, 0), pays, seed).is_err());
    for wrong in [[0, 5_000], [1, 0], [2_000_001, 1], [1, 11_001]] {
        assert!(prepare(&pre, &before, wrong, seed).is_err());
    }

    let made = prepare(&pre, &before, pays, seed).unwrap();
    let [claim] = made.batch.claims() else { panic!("expected only the Shield claim") };
    // Recover both notes with the recipient alone. Rebuild the opening,
    // roots, signed digest and whole Step batch from the restored ledger.
    let restored = Ledger::from_snapshot_bytes(&pre.to_snapshot_bytes()).unwrap();
    let mut notes = Vec::new();
    for (i, row) in made.records.iter().enumerate() {
        let record = amm::NoteRecord {
            kem: Box::new(decode_hex_exact("kem", &row.ciphertext_hex).unwrap()),
            body: decode_hex_exact("body", &row.body_hex).unwrap(),
            cm: decode_hex_exact("commitment", &row.commitment_hex).unwrap(),
        };
        assert_eq!(row.leaf_index, i as u64);
        assert!(record.open(&owner, &[0; 32]).is_none());
        let note = record.open(&owner, &[98; 32]).unwrap().note;
        assert_eq!(note.commitment(), record.cm);
        assert_eq!((note.asset_id, note.amount), (amm::note_asset([NATIVE, k.asset][i]), pays[i]));
        notes.push(note);
    }
    let salt = amm::shield_salt(&notes, 3);
    let tx = tx_of(&salt, &[], [payer, to].into_iter());
    let replay = before.shield(notes, 3, Opening { keys: vec![payer, to], exits: vec![] }, 2).unwrap();
    assert_eq!(made.after.shown(), replay.after.shown());
    let gain = Moves { lamports: 1_000_000, asset: 7, amount: 5_000 };
    assert_eq!(claim, &Claim::Leg {
        tx, key: to, commitment: replay.after.commitment(), moves: gain, before: before.commitment(),
        vk: bound, nonce: 0, slot: 2,
    });
    let mut peer = Batch::new(inst, &restored);
    peer.tick();
    let debit = Moves { lamports: -1_000_000, asset: 7, amount: -5_000 };
    let sig = made.transaction.legs[0].auth.signature().unwrap();
    let msg = peer.leg_digest(&tx, &payer, &com, &debit).unwrap();
    assert!(sig_ok(&signer.vk(), 3, &msg, sig));
    let wrong = Moves { amount: -5_001, ..debit };
    assert!(!sig_ok(&signer.vk(), 3, &peer.leg_digest(&tx, &payer, &com, &wrong).unwrap(), sig));
    let mut transfer = Transaction { salt, legs: vec![
        StepLeg { key: payer, commitment: com, moves: debit, auth: Auth::Signed(sig.clone()) },
        StepLeg { key: to, commitment: replay.after.commitment(), moves: gain, auth: Auth::Claimed },
    ], ..Transaction::default() };
    peer.transaction(&transfer).unwrap();
    assert_eq!(peer.claims(), made.batch.claims());
    assert_eq!(peer.run().unwrap().statement, made.batch.run().unwrap().statement);
    assert_eq!(peer.ledger().root(), made.batch.ledger().root());
    assert_eq!(vk_account(peer.ledger(), &payer).unwrap().nonce, 4);
    assert_eq!(vk_account(peer.ledger(), &to).unwrap().nonce, 1);
    assert!(peer.transaction(&transfer).is_err());
    transfer.legs[0].moves.amount -= 1;
    transfer.legs[1].moves.amount += 1;
    let mut altered = Batch::new(inst, &restored);
    altered.tick();
    altered.transaction(&transfer).unwrap();
    assert!(altered.run().is_err());

    // Exact public frame, plus a second real payment across a nonempty
    // frontier. No LastWire proof is repeated in this assembly test.
    let run = book.execute(&k, inst, claim, made.heap.clone()).unwrap();
    assert_eq!(run.statement.args, raw);
    assert_eq!(&run.statement.outs[..3], &[3, pays[0], pays[1]]);
    assert_eq!(&run.statement.outs[3..], &LegPlace::of(&inst, claim).unwrap().outs());
    for i in [0, 4, 12, 14, 16, 20, 32, 68, 332, 584, 1616, 1632, 1670] {
        let mut heap = made.heap.clone();
        heap[i] ^= 1;
        assert!(book.execute(&k, inst, claim, heap).is_err(), "accepted word {i}");
    }
    assert!(prepare(peer.ledger(), &before, pays, seed).is_err());
    let second = prepare(peer.ledger(), &made.after, pays, [100; 32]).unwrap();
    assert_eq!(second.after.notes(), 4);
    assert_eq!(second.records[0].leaf_index, 2);
    assert_eq!(second.records[1].leaf_index, 3);
    println!("signed Step and Bound Shield both ran, receiver counts {:?}", SemTileCounts::of(&run));
}
