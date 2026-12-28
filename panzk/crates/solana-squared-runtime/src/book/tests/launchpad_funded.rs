// SPDX-License-Identifier: AGPL-3.0-or-later
use super::launchpad::{Act, Ask, First, Operation, Request, registry};
use super::*;
use panzk_zkvm::solana_squared::{
    shielded_note::{Owned as OwnedNote, note_asset, owner_of, words},
    step::{chain, h},
    step::closing::launchpad::{Action, Pocket, Position, Transition, fair_curve},
};

// Two::batch round trips the public script through a separate member,
// compares the header and full checkpoint, then runs the recorded decisions.
#[test]
fn a_launch_is_funded_traded_and_left_across_a_restart() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        producers: vec![30, 25, 20, 15, 10],
        max_seqs: 16,
        max_rounds: 1,
        ticket_bits: 0,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let empty = state.to_bytes();
    assert_eq!(
        DeskState::from_bytes(&member, &empty).unwrap().to_bytes(),
        empty
    );
    // Empty directories omit the u32::MAX - 4 tag in DeskState::to_bytes; a
    // tagged block with count 0 must be rejected so encoding stays canonical.
    assert!(launchpad::Directory::read(&mut BinReader::new(&[0])).is_none());
    let mut t = Two::new(sequencer, member, state);
    assert!(
        t.member.proved && t.member.claimless,
        "default network settles by L1 proof"
    );
    let payer = SigningKey::from_bytes(&[0x31; 32]);
    let payer_pk = payer.verifying_key().to_bytes();
    let payer_vk = vk_of(&VkDesc::Signer(payer_pk));
    let payer_acc = home_of(&payer_vk, None, &PLAIN, 0);

    // The account that signs the pocket's trades, as a wallet makes it for one launch.
    let keys = Keys::new([0x77; 32]);
    let trader = home_of(&keys.vk(), None, &PLAIN, 0);
    let create_trader = MempoolAction::CreateAccount { vk: keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
    let create_payer = MempoolAction::CreateAccount {
        vk: payer_vk,
        commitment: PLAIN,
        number: 0,
        signer_pubkey_hex: Some(hex::encode(payer_pk)),
    };

    let reg = registry(&t.member).unwrap();
    let home = reg.home(0);
    let item = |nonce, index, operation| MempoolAction::Launchpad {
        request: Box::new(Request {
            number: 0,
            home,
            nonce,
            index,
            operation,
        }),
    };
    let reserved_vk = reg.key().bound_vk();
    let direct_create = MempoolAction::CreateAccount {
        vk: reserved_vk,
        commitment: [0; 4],
        number: 0,
        signer_pubkey_hex: None,
    };
    let squat_salt = [0x44; 4];
    let squat_to = home_of(&reserved_vk, None, &PLAIN, 0);
    let squat_tx = tx_of(&squat_salt, &[], [payer_acc, squat_to].into_iter());
    let squat_leg = Claim::Leg {
        tx: squat_tx,
        key: payer_acc,
        commitment: PLAIN,
        moves: Moves::lamports(-10),
        before: PLAIN,
        vk: payer_vk,
        nonce: 0,
        slot: t.state.tip.slot + 1,
    };
    let squat_sig = payer
        .sign(&wide(&squat_leg.digest(&t.member.inst).unwrap()))
        .to_bytes();
    let squat_transfer = MempoolAction::TransferOrExit {
        salt: squat_salt,
        from: payer_acc,
        from_new_commitment: PLAIN,
        to: Some(squat_to),
        to_new_commitment: Some(PLAIN),
        to_new_vk: Some(reserved_vk),
        exit_recipient_hex: None,
        lamports: 10,
        asset: NATIVE,
        token_amount: 0,
        fee: 0,
        auth_hex: hex::encode(squat_sig),
        signer_pubkey_hex: Some(hex::encode(payer_pk)),
    };
    let b1 = t.batch(
        &[(address_of(&payer_acc), 1_020_000)],
        vec![create_payer, direct_create, squat_transfer, create_trader],
        &[],
    );
    assert_eq!(
        b1.results.iter().map(Result::is_ok).collect::<Vec<_>>(),
        vec![true, false, false, true],
        "{:?}",
        b1.results
    );
    assert_eq!(
        b1.results[1].as_ref().unwrap_err(),
        "create a launch account through the launchpad"
    );
    assert_eq!(
        b1.results[2].as_ref().unwrap_err(),
        "create a launch account through the launchpad"
    );
    let pool_notes_key = t.member.pool.as_ref().unwrap().notes;

    // Batch 2: shield a 1_001_000-lamport DRGPOOL5 note from payer.
    let sk = [0x51; 32];
    let scanner = dsig_realcrypto::mlkem_diversified::Wallet::from_seed(
        &[0x62; 32],
        &dreggference_wire::pool5::pool5_pk_prf(&sk),
    );
    let div = scanner.index(&[22; 8]);
    let guard = scanner.guardian_root(&div);
    let recipient = scanner.address(&div);
    let note_salt = [0x09; 24];
    let note = DrgPool5Note::standard(note_asset(NATIVE), 1_001_000, owner_of(&sk, &guard), note_salt);
    let owned = OwnedNote {
        note,
        key: sk,
        guard,
    };
    let shield_salt = amm::shield_salt(&[note], 0);
    let shield_tx = tx_of(&shield_salt, &[], [payer_acc, pool_notes_key].into_iter());
    let shield_leg = Claim::Leg {
        tx: shield_tx,
        key: payer_acc,
        commitment: PLAIN,
        moves: Moves::lamports(-1_001_000),
        before: PLAIN,
        vk: payer_vk,
        nonce: 0,
        slot: t.state.tip.slot + 1,
    };
    let shield_sig = payer
        .sign(&wide(&shield_leg.digest(&t.member.inst).unwrap()))
        .to_bytes();
    let shield_act = MempoolAction::Shield {
        from: payer_acc,
        from_new_commitment: PLAIN,
        notes: vec![PaidNote {
            asset: NATIVE,
            amount: 1_001_000,
            owner_hex: hex::encode(owner_of(&sk, &guard)),
            salt_hex: hex::encode(note_salt),
        }],
        records: vec![a_record(&note.commitment())],
        fee: 0,
        auth_hex: hex::encode(shield_sig),
        signer_pubkey_hex: Some(hex::encode(payer_pk)),
    };
    let b2 = t.batch(&[], vec![shield_act], &[]);
    assert!(b2.results[0].is_ok(), "{:?}", b2.results);

    let secret = [91; 32];
    let public_key = dsig_slab::turboshake_block::hash(b"DRGKEY01", &words(&secret));
    let make = |amount| {
        [[97; 32], [98; 32]].map(|m| {
            panzk_zkvm::solana_squared::shielded_note::pay_to(&recipient, NATIVE, amount, &m)
                .unwrap()
        })
    };
    // KEM-derived salts are fixed at funding, amounts only at exit.
    let ticket = make(0).map(|(n, _)| n.salt);
    let exit_key = Pocket::exit_key(ticket, public_key);
    let signer = trader;
    let view = [1, 0, 0, 0];
    let owner = words(&owner_of(&sk, &guard));
    let salt = [98; 4];
    let inst = t.member.inst;
    let at = |nonce, slot| Position {
        home,
        inst,
        nonce,
        slot,
    };
    // One request makes the launch and the creator's pocket, and one note pays for both.
    let (terms, slot, fee) = ([1_000, 1_000, 100], t.state.tip.slot + 1, 1_000_000);
    let mut symbol = [0; 32];
    symbol[..3].copy_from_slice(b"SKY");
    let made = Transition::prepare(reg, at(0, slot), None, 0, Action::Create {
        symbol: words(&symbol),
        config: fair_curve(terms[0], terms[1]).unwrap(),
        grant: terms[2],
        creator: signer,
    })
    .unwrap();
    let start = Transition::prepare(reg, at(1, slot), Some(&made.after), 0, Action::Open {
        public_key,
        owner,
        signer,
        exit_key,
        view,
        salt,
        amount: 530,
    })
    .unwrap();
    let Claim::Leg { tx, .. } = start.claim else { panic!() };
    let spend = t.state.notes.as_ref().unwrap().pay_out(&owned, 530 + fee, &tx, [0x34; 24], t.member.profile(), [0x88; 32]).unwrap();
    let pays = NotePays { spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(a_record(&spend.made[0])) };
    let create = |goal, amount| {
        item(0, 0, Operation::Create {
            symbol: "SKY".into(),
            supply: terms[0],
            goal,
            grant: terms[2],
            creator: signer,
            first: First { public_key, salt, owner, exit_key, amount },
            pays: pays.clone(),
        })
    };
    let root = t.state.launchpad.launchpad_root().unwrap();
    // Other terms, a pocket that is too small, the fee taken for the pocket's money. Each in a batch of its own: a member's first pass takes every proof for good.
    let refused = [create(2_000, 530), create(1_000, 7), create(1_000, 530 + fee)].map(|bad| {
        let b = t.batch(&[], vec![bad], &[]);
        assert!(b.results[0].is_err());
        b
    });
    assert!(t.state.launchpad.is_empty());
    // The launch, and the launch again.
    let funded = t.batch(&[], vec![create(1_000, 530), create(1_000, 530)], &[]);
    assert_eq!(funded.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false], "{:?}", funded.results);
    assert_ne!(root, t.state.launchpad.launchpad_root().unwrap());
    let checkpoint = t.state.to_bytes();
    let mut changed = checkpoint.clone();
    let marker = panzk_zkvm::solana_squared::shielded_note::bytes(&exit_key);
    let offset = changed.windows(32).rposition(|w| w == marker).unwrap();
    changed[offset] ^= 1;
    assert!(DeskState::from_bytes(&t.member, &changed).is_err());
    use crate::wal::{ReplayState, Wal, WalRecord};
    let wal_dir = dir.path().join("wal");
    {
        let (mut wal, records) = Wal::open(&wal_dir).unwrap();
        assert!(records.is_empty());
        for batch in [&b1, &b2].into_iter().chain(&refused).chain([&funded]) {
            wal.append(&WalRecord::LedgerStep {
                seq: batch.header.seq,
                header_bytes: batch.header.to_bytes(),
                script: batch.script.to_bytes(),
                beside: vec![],
            })
            .unwrap();
        }
    }
    let mut restarted = env(3);
    let mut restored = DeskState::from_bytes(&restarted, &empty).unwrap();
    let (_wal, records) = Wal::open(&wal_dir).unwrap();
    let replay = ReplayState::from_records(&records);
    assert_eq!(replay.steps.len(), 6);
    for step in replay.steps.values() {
        restored = again(
            &mut restarted,
            &restored,
            &Script::from_bytes(&step.script).unwrap(),
            &Header::from_bytes(&step.header),
        )
        .unwrap();
    }
    assert_eq!(restored.to_bytes(), checkpoint);
    t.state = restored;
    t.member = restarted;
    assert_eq!(t.state.launchpad.venue(&home), Some(&start.after));
    // Sign what the node says the state would be, as a wallet does.
    let sign = |t: &mut Two, tokens: i64, salt: u64| -> Result<_, String> {
        let slot = t.state.tip.slot + 1;
        let next_salt = [salt; 4];
        let ask = Ask { home, index: 0, slot, act: Act::Trade(tokens), next_salt };
        let told = t.state.launchpad.prepare(&t.member, &t.state.ledger, &ask)?;
        let root = |v: &Value| words(&decode_hex_exact::<32>("a root", v.as_str().unwrap()).unwrap());
        let number = |v: &Value| v.as_str().unwrap().parse::<u64>().unwrap();
        // The commitment of the parts, with the pocket's own leaf put in from outside.
        let p = t.state.launchpad.venue(&home).unwrap().session_pockets[&0];
        let balance = [number(&told["now"][0]), number(&told["now"][1]), number(&told["now"][2]), 0];
        let next = Pocket { balance, salt: next_salt, ..p };
        let mut node = chain(&[next.session_cm(), p.owner, p.signer, p.exit_key, p.view, root(&told["tape"]), [0, slot, 0, 0]]);
        for s in told["path"].as_array().unwrap() {
            let s = root(s);
            node = h(node, s);
        }
        let mut parts: Vec<_> = told["state"].as_array().unwrap().iter().map(root).collect();
        parts.insert(6, node);
        let nonce = number(&told["nonce"]);
        let salt = chain(&[inst, home, root(&told["before"]), chain(&parts), [nonce, 2, 0, 0]]);
        let companion = Claim::Leg {
            tx: tx_of(&salt, &[], [home, trader].into_iter()),
            key: trader,
            commitment: PLAIN,
            moves: Moves::lamports(0),
            before: PLAIN,
            vk: keys.vk(),
            nonce: number(&told["signerNonce"]),
            slot,
        };
        let signature = keys.sign(number(&told["signerNonce"]), &companion.digest(&inst).unwrap()).unwrap().to_bytes();
        let act = move |tokens| {
            item(nonce, 0, Operation::Trade {
                tokens,
                next_salt,
                auth_hex: hex::encode(&signature),
            })
        };
        Ok((act, balance))
    };
    // 334 lamports against 67 + 900 tokens: 300 of them cost 151 at least.
    let (buy, balance) = sign(&mut t, 300, 99).unwrap();
    assert_eq!(balance, [530 - 151, 300, 1, 0]);
    // Other tokens under the same signature, the trade, and the trade again.
    let b = t.batch(&[], vec![buy(301), buy(-1), buy(300), buy(300)], &[]);
    assert_eq!(b.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, true, false], "{:?}", b.results);
    assert_eq!(t.state.launchpad.venue(&home).unwrap().session_pockets[&0].balance, balance);
    // The launch buys the tokens back, so nobody leaves them in a place.
    let p = t.state.launchpad.venue(&home).unwrap().session_pockets[&0];
    let blank = || a_record(&[1; 32]);
    let b = t.batch(&[], vec![item(3, 0, Operation::Close { session_cm: p.session_cm(), ticket, records: Box::new([blank(), blank()]) })], &[]);
    assert_eq!(b.results[0].as_ref().unwrap_err(), "sell the pocket's tokens first: the launch buys them back");
    // What was signed for a slot that is over buys nothing, and holds nothing.
    let (late, _) = sign(&mut t, 100, 98).unwrap();
    let _ = t.batch(&[], vec![], &[]);
    let b = t.batch(&[], vec![late(100)], &[]);
    assert!(b.results[0].is_err());
    assert_eq!(t.state.launchpad.venue(&home).unwrap().session_pockets[&0].balance, balance);
    assert!(sign(&mut t, 800, 97).is_err(), "more than the curve or the pocket has");
    assert!(sign(&mut t, -301, 97).is_err(), "more than the pocket has");
    let (sell, balance) = sign(&mut t, -300, 97).unwrap();
    let b = t.batch(&[], vec![sell(-300)], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    assert!((529..=530).contains(&balance[0]) && balance[1] == 0);
    let bytes = t.state.to_bytes();
    t.state = DeskState::from_bytes(&t.member, &bytes).unwrap();
    let cash = balance[0];
    let venue_nonce = vk_account(&t.state.ledger, &home).unwrap().nonce;
    let session_cm = t.state.launchpad.venue(&home).unwrap().session_pockets[&0].session_cm();
    let end = Transition::prepare(
        reg,
        at(venue_nonce, t.state.tip.slot + 1),
        t.state.launchpad.venue(&home),
        0,
        Action::Close { ticket },
    )
    .unwrap();
    let notes = end.outputs.unwrap();
    let paid = [(97, cash - cash / 2), (98, cash / 2)].map(|(m, n)| {
        panzk_zkvm::solana_squared::shielded_note::pay_to(&recipient, NATIVE, n, &[m; 32]).unwrap()
    });
    let records = paid.each_ref().map(|(n, r)| ShieldedRecordWire {
        commitment_hex: hex::encode(n.commitment()),
        leaf_index: 0,
        ciphertext_hex: hex::encode(&r.kem[..]),
        body_hex: hex::encode(r.body),
        sealed_hex: None,
    });
    let close = |ticket| {
        item(
            venue_nonce,
            0,
            Operation::Close {
                session_cm,
                ticket,
                records: Box::new(records.clone()),
            },
        )
    };
    let b = t.batch(
        &[],
        vec![close([[0; 24]; 2]), close(ticket), close(ticket)],
        &[],
    );
    assert_eq!(
        b.results.iter().map(Result::is_ok).collect::<Vec<_>>(),
        vec![false, true, false],
        "{:?}",
        b.results
    );
    assert_eq!(t.state.launchpad.venue(&home), Some(&end.after));
    let recovered = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(notes[0].amount + notes[1].amount, cash);
    for (note, (_, record)) in notes.into_iter().zip(paid) {
        let found = record
            .open(&scanner, &sk)
            .expect("the wallet can discover this note");
        assert_eq!(found.note, note);
        recovered
            .notes
            .as_ref()
            .unwrap()
            .pay_out(
                &found,
                100,
                &[54; 4],
                [0x41; 24],
                t.member.profile(),
                [0x47; 32],
            )
            .expect("wallet can spend each new leaf");
    }
}

/// Every action of anybody asks whether an address is the launchpad's, and more than once. Its descriptor is 900 KB. Whoever hashes it for each of them
/// brings a network of fifty people almost to a stand: 6 batches in the time in which 129 go. So a thousand questions cost less than ten hashes.
#[test]
fn an_ordinary_action_does_not_pay_for_the_launchpad() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 16, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let env = Env::new(&made.manifest, None, &dir.path().join("1")).unwrap();
    let vk = vk_of(&VkDesc::Signer([7; 32]));
    assert!(launchpad::Directory::reserved(&env, &registry(&env).unwrap().key().bound_vk()) && !launchpad::Directory::reserved(&env, &vk));
    let took = |f: &dyn Fn()| {
        let t = std::time::Instant::now();
        f();
        t.elapsed()
    };
    let shape = crate::core::installed(panzk_zkvm::solana_squared::step::closing::launchpad::NAME).unwrap();
    let hash = (0..3).map(|_| took(&|| drop(std::hint::black_box(shape.digest())))).min().unwrap();
    let asked = took(&|| (0..1000).for_each(|_| assert!(!launchpad::Directory::reserved(&env, std::hint::black_box(&vk)))));
    println!("one hash {hash:?}, a thousand questions {asked:?}");
    assert!(asked < hash * 10, "a thousand questions took {asked:?}, and one hash of the descriptor {hash:?}");
}
