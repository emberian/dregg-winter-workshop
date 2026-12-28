// SPDX-License-Identifier: AGPL-3.0-or-later
//! End-to-end LiteSVM L1 proof-vault test for public-request uncooperative HTTPS `Move::Fulfil`
//! on `ClosingBook` lane 18 (`AgentFulfilBook` as `shapes[1]` alongside `SovereignBook` `shapes[0]`).
//!
//! This test covers the following cases.
//! 1. A redacted request template cannot enter the public fulfilment path.
//! 2. A synthetic public-request 2-of-3 `pqtlsn` ML-DSA-87 quorum fulfilment without `CATS_0`
//!    closes on `ClosingBook` lane 18 (`Shown::Bound`), folds into an L1 root proof, and settles
//!    on the LiteSVM L1 proof vault (crediting the keeper's lamports on L1).
//! 3. Negative controls: omitting the proof fails LiteSVM (`Unchecked::Claims`), mutating the
//!    `ProvenLeg` or changing the transaction, slot or gain fails `ClosingBook` lane 18, and mutating the L1 root proof
//!    words fails LiteSVM `l.check`.

use panzk_zktls::pqtlsn_receipt::{
    self as tls,
    pqtlsn_wire::template::{Template, encode_list},
};
use panzk_zkvm::solana_squared::agent::call::Notary;
use panzk_zkvm::solana_squared::agent::fulfil::{
    self, AgentFulfilLeg, PublicCall, PublicFulfilWitness, synthetic_public_witness,
};
use panzk_zkvm::solana_squared::agent::{self, Agent, Ask, Due, Mind, Terms, Way};
use panzk_zkvm::solana_squared::step::closing::{
    self, Shown, closing_book,
};
use panzk_zkvm::solana_squared::step::fold::{self, FoldBook, Keys as TreeKeys};
use panzk_zkvm::witnessed_response::PathSeg;

use super::*;

const AGENT: Address = [0xA7; 32];

fn test_terms() -> Terms {
    Terms {
        least: 5_000,
        reserve: 1_000_000,
        epoch_cap: 500_000,
        epoch_slots: 100,
        bounty: 10_000,
        room: 8,
        words: 16,
        lapse: 100,
        delay: 20,
        asset_caps: vec![],
        soon_vks: vec![],
        asks: None,
        beacon: agent::Beacon { depth: 8, roots: vec![agent::BeaconTree::new([71; 4], 8, 0).root()] },
    }
}

/// Transparent lane 18 must explicitly refuse private-header / `CATS_0` requests.
#[test]
fn agent_fulfil_lane18_explicitly_refuses_private_cats_requests() {
    let bytes = include_bytes!("../../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pqtlsn");
    let pins: Vec<[u8; 32]> = include_str!("../../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pins.hex")
        .lines()
        .map(|s| core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()))
        .collect();
    let v = tls::verify_receipt(bytes, &pins).unwrap();
    assert!(
        v.requests.iter().any(|r| !r.private.is_empty()),
        "oracle-quote fixture must contain redacted private request ranges"
    );
    let notary = Notary {
        pins: pins.clone(),
        threshold: v.statement.threshold,
        server_id: v.statement.core.server_id,
        group: v.statement.core.group,
        template: v.statement.core.template,
    };
    let path = vec![PathSeg::Key(b"quote".to_vec()), PathSeg::Key(b"price_e6".to_vec())];

    let root_der = include_bytes!("../../../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.root.der").to_vec();

    // 1. Real private-request `zktls-oracle-quote.pqtlsn` template is refused by `PublicCall::new`.
    let err = PublicCall::new(notary.clone(), &v.receipt.request_template, path.clone()).unwrap_err();
    assert!(err.contains("CATS_0") || err.contains("private"), "unexpected error: {err}");

    // 2. Synthetic redacted `Authorization` header template is refused by `PublicCall::new`.
    let request = b"GET /quote HTTP/1.1\r\nAuthorization: Bearer secret123\r\n\r\n";
    let start = b"GET /quote HTTP/1.1\r\nAuthorization: ".len();
    let private = vec![start..start + b"Bearer secret123".len()];
    let private_req = Template {
        text: tls::pqtlsn_wire::template::redact(request, &private),
        private,
    };
    let private_list = encode_list(&[private_req]);
    let mut priv_notary = notary.clone();
    priv_notary.template =
        tls::pqtlsn_wire::template::list_digest(&tls::PqtlsnKeccak, &private_list).unwrap();
    let err = PublicCall::new(priv_notary, &private_list, path.clone()).unwrap_err();
    assert!(err.contains("CATS_0") || err.contains("private"), "unexpected error: {err}");

    // 3. Even a valid public `PublicCall` paired with the real private-request receipt is refused
    //    inside `PublicFulfilWitness::from_receipt` (never leaks `CATS_0` into transparent lane 18).
    let public_req = Template {
        text: b"GET /quote HTTP/1.1\r\nHost: example.com\r\n\r\n".to_vec(),
        private: vec![],
    };
    let public_list = encode_list(&[public_req]);
    let mut pub_notary = notary;
    pub_notary.template =
        tls::pqtlsn_wire::template::list_digest(&tls::PqtlsnKeccak, &public_list).unwrap();
    let pub_call = PublicCall::new(pub_notary, &public_list, path).unwrap();
    let err = PublicFulfilWitness::from_receipt(
        pub_call,
        &root_of(&AGENT),
        Ask { episode: 0, place: 0 },
        root_of(&A),
        bytes,
        &[root_der],
    )
    .unwrap_err();
    assert!(err.contains("CATS_0") || err.contains("private"), "unexpected error: {err}");
}

/// Public-request uncooperative HTTPS `Move::Fulfil` (2-of-3 `pqtlsn` ML-DSA-87 quorum, ZERO `CATS_0`)
/// closes on `ClosingBook` lane 18 (`Shown::Bound`) and settles on the LiteSVM L1 proof vault.
#[test]
fn agent_fulfil_lane18_settles_on_litesvm_l1_proof_vault() {
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let dir = sem_vm.join("verifier");
    let keys = TreeKeys::read(&dir).unwrap();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let (vault, bob) = (L1::vault_address(), addr(&users().bob));

    let fulfil_desc = closing::descriptor(&dir, fulfil::SHAPE)
        .expect("verifier/agent-fulfil/verifier.desc (scripts/emit-all panzk/verifier-agent-fulfil)");
    let shape0 = closing::descriptor(&dir, agent::book::SHAPE).expect("SovereignBook descriptor");
    let terms = test_terms();
    let agent_key = agent::book::key_with_shapes(&terms, vec![shape0.digest(), fulfil_desc.digest()]);

    let me = root_of(&AGENT);
    let keeper = root_of(&A);
    let ask = Ask { episode: 0, place: 0 };
    let body = br#"{"solana":{"usd":187.42}}"#;
    let http = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
        body.len(),
        std::str::from_utf8(body).unwrap()
    );
    let path = vec![PathSeg::Key(b"solana".to_vec()), PathSeg::Key(b"usd".to_vec())];
    let (witness, _) =
        synthetic_public_witness(&me, keeper, ask, http.as_bytes(), path, &[48, 64]).unwrap();
    let req_digest = witness.call.digest().unwrap();

    // Agent starts on L1ZkProof genesis with an open `Way::Call` Ask due (50_000 lamports reserved).
    let due_lamports: u64 = 50_000;
    let mut before = Agent::new(Mind::Reflex(vec![]));
    // The call is pending from a completed episode (Good.made).
    before.episode = ask.episode + 1;
    before.treasury = 2_000_000;
    before.dues.push(Due {
        to: req_digest,
        lamports: due_lamports,
        way: Way::Call(ask),
        last: 200,
    });
    let salt = [701, 702, 703, 704];
    let fulfil_leg = AgentFulfilLeg::new(terms.clone(), before.clone(), witness, salt);
    let mut c = step_ledger(solana_key(&vault.to_bytes()));
    let keeper_start = [1, 0, 0, 0];
    let accounts = vec![
        (keeper, step::account(&c.keys[0].vk(), &keeper_start)),
        (me, step::account(&agent_key.bound_vk(), &before.root())),
    ];
    c.ledger = StepLedger::genesis(accounts, &[]).unwrap();
    let (genesis, inst) = (c.ledger.commitment(), c.chain.instance());

    let mut b = c.batch();
    b.deposit(me, 2_050_000).unwrap();
    // The keeper can withdraw only what the agent pays in this batch.

    // Transaction 1: agent fulfils the Ask (claimed leg under `agent_key.bound_vk()`), keeper signs for +45_000 payout.
    let tx = tx_of(&salt, &[], [me, keeper].into_iter());
    // Run against the pending account before admitting a claimed transaction.
    // The reference verifier can be too small even for a short path.
    let place = closing::Place {
        tx,
        nonce: b.ledger().get(&me).unwrap().as_vk().unwrap().nonce,
        slot: b.ledger().slot,
        key: me,
        inst,
    };
    let (preview, after, gain, extracted) = fulfil_leg.run(&place).unwrap();
    assert_eq!(extracted, b"187.42");
    assert_eq!(gain, -45_000);
    let mut expected = before.clone();
    expected.dues.clear();
    expected.inbox.push(agent::Letter {
        sender: req_digest,
        words: vec![6, u64::from_le_bytes(*b"187.42\0\0")],
        fee: 5_000,
    });
    assert_eq!(after, expected);
    let counts = panzk_zkvm::sem_vm::SemTileCounts::of(&preview);
    drop(preview);
    assert!(counts.fits(fulfil::room()), "fulfilment exceeds the emitted verifier room: {counts:?}");
    let mut short = counts.clone();
    short.arena_words -= 1;
    assert!(!counts.fits(&short));
    let keeper_sig = c.keys[0]
        .sign(0, &b.leg_digest(&tx, &keeper, &keeper_start, &Moves::lamports(-gain as i64)).unwrap())
        .unwrap();
    let tx_fulfil = Transaction {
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
    };
    b.transaction(&tx_fulfil).unwrap();

    // Transaction 2: keeper withdraws its 45_000 lamport fee payout to Bob on L1.
    let withdraw = c.transaction(&b, &[(0, -45_000)], vec![Crossing::value(root_of(&bob), 45_000)]);
    b.transaction(&withdraw).unwrap();
    assert_eq!(b.claims().len(), 1);
    let claim = b.claims()[0].clone();

    // A well-formed witness for this agent cannot be used to prove a different post-state.
    let mut wrong_post = claim.clone();
    let step::claims::Claim::Leg { commitment, .. } = &mut wrong_post else {
        panic!("expected the agent leg");
    };
    commitment[0] ^= 1;
    let refused = fulfil_leg.prove_with_key(
        &inst, &wrong_post, agent_key.clone(), fulfil_desc.clone(), fulfil::room(), [40; 32],
    );
    assert!(matches!(refused, Err(reason) if reason.contains("post-state and payout")));

    let batch_counts = panzk_zkvm::sem_vm::SemTileCounts::of(&b.run().unwrap());
    let batch_room = fold::room("small").unwrap().counts().unwrap();
    assert!(batch_counts.fits(&batch_room), "batch {batch_counts:?} exceeds {batch_room:?}");

    // Prove the `AgentFulfilBook` leg under `shapes[1]`.
    let t0 = Instant::now();
    let proved = fulfil_leg
        .prove_with_key(&inst, &claim, agent_key.clone(), fulfil_desc.clone(), fulfil::room(), [41; 32])
        .unwrap();
    let fulfil_t = t0.elapsed();
    proved.proof.verify().unwrap();

    // One deposit, two transactions and one exit fit the small batch room.
    let (child, after_ledger) = b.prove_child("small", [42; 32]).unwrap();
    assert_eq!(child.claims.len(), 1);

    // Negative control A: mutating a claim field (tx / slot) must fail ClosingBook lane 18.
    let mut wrong_tx_claim = claim.clone();
    if let step::claims::Claim::Leg { tx, .. } = &mut wrong_tx_claim {
        tx[0] ^= 1;
    }
    assert!(
        closing_book()
            .run(&inst, &keys, &child, &[Shown::Bound(&wrong_tx_claim, &proved)])
            .is_err(),
        "ClosingBook lane 18 must reject a ProvenLeg bound to a different tx"
    );

    let mut wrong_slot = claim.clone();
    if let step::claims::Claim::Leg { slot, .. } = &mut wrong_slot {
        *slot ^= 1;
    }
    assert!(closing_book().run(&inst, &keys, &child, &[Shown::Bound(&wrong_slot, &proved)]).is_err());

    let mut wrong_gain = claim.clone();
    let step::claims::Claim::Leg { moves, .. } = &mut wrong_gain else {
        panic!("expected the agent leg");
    };
    moves.lamports += 1;
    assert!(
        closing_book().run(&inst, &keys, &child, &[Shown::Bound(&wrong_gain, &proved)]).is_err(),
        "ClosingBook lane 18 must reject a one-lamport change to the claimed gain"
    );

    // Negative control B: mutating the proved gain must fail ClosingBook lane 18.
    let mut bad_proved = proved.clone();
    bad_proved.proof.statement.outs[1] ^= 1;
    assert!(
        closing_book()
            .run(&inst, &keys, &child, &[Shown::Bound(&claim, &bad_proved)])
            .is_err(),
        "ClosingBook lane 18 must reject a mutated ProvenLeg"
    );

    // Close the claim on ClosingBook lane 18 (`Shown::Bound`) and fold into L1 root proof!
    let t1 = Instant::now();
    let closed = closing_book()
        .prove_child(&inst, &keys, &child, &[Shown::Bound(&claim, &proved)], [43; 32])
        .unwrap();
    let close_t = t1.elapsed();
    assert!(closed.claims.is_empty());
    let t2 = Instant::now();
    let proof = root.prove_l1(&inst, &keys, &closed, Opening1::EVERYDAY, [44; 32]).unwrap();
    let root_t = t2.elapsed();
    let left = root.prove_l1(&inst, &keys, &child, Opening1::EVERYDAY, [45; 32]).unwrap();

    let programs = room_programs(fold::ROOT);
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis, step_name(&c, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.deposit(2_050_000, AGENT);
    let key = l.seal(&proof, &programs);
    assert_eq!(key.digest, digest);
    let above = [Exit::pay(bob, 45_000)];

    // Negative control C: omitting the lane-18 proof leaves an open claim -> LiteSVM refuses with `Unchecked::Claims`!
    let left_words = left.words().unwrap();
    let (left_chk, _) = l.upload(&key, &left_words, 81);
    l.check(&key, left_chk, &left_words).unwrap();
    assert_eq!(
        l.tell(left_chk, &child.deposits, &child.exits, &[digest]).unwrap_err(),
        no(Unchecked::Claims)
    );

    // Negative control D: mutating the L1 root proof words fails LiteSVM verification!
    let words = proof.words().unwrap();
    let bad_words = changed(&key.words, &programs.book, &words, words.len() - 2);
    let (bad_chk, _) = l.upload(&key, &bad_words, 82);
    assert!(refused_by(l.check(&key, bad_chk, &bad_words), Unchecked::Root));

    // Positive path: valid lane-18 proof settles on LiteSVM L1 proof vault and pays keeper exit!
    let (check, opened) = l.upload(&key, &words, 83);
    let (checked, [program, weight, openings]) = l.check(&key, check, &words).unwrap();
    assert!(checked.most <= CRANK_LIMIT as u64);
    let told = l.tell(check, &child.deposits, &child.exits, &[digest]).unwrap();
    let good = header_of(&l, &genesis, after_ledger.commitment(), &above);
    let mut settled = Spent::default();
    settled
        .add(l.settle_with(&good, &l.certificate(&good, &[0, 1, 2]), true, &[check]))
        .unwrap();
    // The payout alone is below the rent deposit for a new system account.
    let recipient = Pubkey::new_from_array(bob);
    let rent = l.svm.minimum_balance_for_rent_exemption(0);
    l.svm.airdrop(&recipient, rent).unwrap();
    let prior = l.svm.get_balance(&recipient).unwrap();
    l.claim(&good, &above, 0, 45_000).unwrap();
    assert_eq!(l.svm.get_balance(&recipient), Some(prior + 45_000));
    println!(
        "agent_fulfil_lane18 L1 settlement: fulfil={fulfil_t:.1?}, close={close_t:.1?}, root={root_t:.1?}, \
         {} bytes, {} CU ({} upload, {program} prog, {weight} weight, {openings} open, max {}/tx, {} tell, {} settle)",
        8 * words.len(),
        opened.units + checked.units + told.units + settled.units,
        opened.units,
        checked.most,
        told.units,
        settled.units,
    );
}
