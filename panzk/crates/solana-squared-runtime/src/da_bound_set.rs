// SPDX-License-Identifier: AGPL-3.0-or-later
//! A signed Shield followed by an exit, owner collection, or both under
//! the same account key. The cleared sell, when present, is a genesis
//! input backed by the account's token balance.

#[path = "da_bound_payout.rs"]
mod payout;

use super::*;
use crate::book::{assemble_coded, private_notes::funding::BoundFunding};
use crate::config::decode_hex_exact;
use crate::l1::CustodySpanProver;
use crate::quorum_seat::{Part, SeatKeys, joined, joint, settlement, settlement_at};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::kept::{Accounts, Kept};
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::verifier_machine::Descriptor;
use panzk_zkvm::solana_squared::{
    net, batch::Place as At, evidence::Exit,
    flow_curve::{FlowOrderSpec, FlowSide},
    flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap},
    flow_settle::SelfTerms,
    shielded_amm::{NoteRecord, FlowSelfSettle, ShieldedKey, WayOut, flow_clear::OrderKey, flow_venue, note_asset},
    shielded_note::{Owned, flow_self_settle_binding, scope},
    step::{
        Auth, Batch, Moves, Root, StepLeg, Transaction, account, h, short, tx_of,
        closed::{Opening, custody_span::joint as witness},
        closing::{Place, ProgramCall, ProvenKey, Shown, descriptor,
            flow_collect::{CollectBook, FlowCollectCandidate},
            pool5_shield::{ShieldBook, SHAPE, SHAPE_NAME}},
        last_wire::LastWireProof, settle::header_of,
        span::recursive::mosaic::portfolio_kv::{BoundSet, RvCfgWrapper},
    },
};

// Independent verifier names from the native BoundSet registrations.
// Never take an approved name from the proof being received.
const TRIPLE_OUTER: Root = [1623732572720656717, 11819630865599173984, 1054677997466191304, 11025951442297371482];
const COLLECT: Root = [16235664789604334473, 15857538988209667473, 7043850919534879514, 432364519320780303];
const OUTER: Root = [5712425096910792314, 14577079002278310971, 9978522039144663851, 5430263191781581474];

fn recorded(dir: &Path, name: &str, proof: &LastWireProof, expected: Root) -> Descriptor {
    let out = dir.join(name);
    std::fs::create_dir(&out).unwrap();
    for (path, bytes) in proof.files().unwrap() {
        std::fs::write(out.join(path), bytes).unwrap();
    }
    let emit = std::env::var_os("SSQ_PROGRAM_EMITTER").map(std::path::PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/.lake/build/bin/panzk-verifier-emit"));
    assert!(std::process::Command::new(emit).arg("--descriptor").arg(&out).status().unwrap().success());
    let desc = descriptor(dir, name).unwrap();
    assert_eq!(desc.digest(), expected);
    desc
}

fn pending(pool: &mut Shielded, inst: Root, id: Root) -> (FlowSelfSettle, u64) {
    let key = &pool.key;
    let ladder = FlowLadder { base: 10, step: 1, size: 7 };
    let clear = FlowClear::new(&ladder, 60, 128, GRAINS).unwrap();
    let collateral_per_lot = ladder.collateral(FlowSide::Sell, 70).unwrap();
    let cap = KeeperFillCap {
        venue_id: flow_venue(key),
        spec: FlowOrderSpec { side: FlowSide::Sell, lot_qty: 2, limit_tick: 70 },
        collateral_per_lot, amount: 2 * collateral_per_lot + 5, owner: [0x11; 32], salt: [0x22; 24],
        to: FlowPayee { money_owner: [0x41; 32], goods_owner: [0x42; 32], salt: [0x43; 24] },
    };
    let terms = SelfTerms { venue: flow_venue(key), money: note_asset(NATIVE), goods: note_asset(key.asset), clear };
    let minted = cap.mint(&clear, &terms.money, &terms.goods).unwrap();
    assert_eq!((minted.money.amount, minted.goods.amount), (0, cap.amount));
    let binding = flow_self_settle_binding(&scope(&inst, &id));
    let (cm, amounts, proof) = terms.prove_machine(&cap, &binding, [0x81; 32]).unwrap();
    assert_eq!(cm, [cap.escrow(&terms.money, &terms.goods).commitment(), minted.money.commitment(), minted.goods.commitment()]);
    pool.restore_pending([(cm[0], clear)].into());
    let salt = [1, u64::from_le_bytes(*b"ssq-self"), 0, 0];
    (FlowSelfSettle { escrow_cm: cm[0], notes: [cm[1], cm[2]], amounts, proof, salt }, cap.amount)
}

#[test]
#[ignore = "two registered programs, two closings, one folded custody proof in LiteSVM"]
fn credit_and_collection_settle_together() {
    run(Case::Collect);
}

#[test]
#[ignore = "signed Shield, D12 exit, owner collection and one folded V3 settlement in LiteSVM"]
fn credit_exit_and_collection_settle_together() {
    run(Case::ExitThenCollect);
}

#[derive(Clone, Copy)]
enum Case {
    Collect,
    Payout,
    ExitThenCollect,
}

impl Case {
    // The programs following Shield, in registration and execution order.
    fn pins(self) -> (&'static [Root], Root) {
        match self {
            Self::Collect => (&[COLLECT], OUTER),
            Self::Payout => (&[payout::SPEND], payout::OUTER),
            Self::ExitThenCollect => (&[payout::SPEND, COLLECT], TRIPLE_OUTER),
        }
    }
}

// Independently assemble BoundSet.terms from the receiver's expected
// names, entries, account and circuit terms, including unused slots.
fn expected_key(key: &ShieldedKey, order: &OrderKey, names: &[Root], outer: Root) -> ProvenKey {
    let mut slots = [[[0; 4]; 3]; 8];
    slots[0] = [SHAPE_NAME, short(&key.digest()), [0; 4]];
    for (i, &name) in names.iter().enumerate() {
        slots[i + 1] = [name, order.terms(), [9, 0, 0, 0]];
    }
    let start = [u64::from_be_bytes(*b"SSQBSET1"), 1 + names.len() as u64, 0, 0];
    let terms = slots.into_iter().flatten().fold(start, h);
    ProvenKey { shapes: vec![outer], terms, asset: key.asset }
}

fn open(row: &crate::wire::ShieldedRecordWire, wallet: &Wallet, sk: &[u8; 32]) -> Owned {
    let record = NoteRecord {
        kem: Box::new(decode_hex_exact("kem", &row.ciphertext_hex).unwrap()),
        body: decode_hex_exact("body", &row.body_hex).unwrap(),
        cm: decode_hex_exact("commitment", &row.commitment_hex).unwrap(),
    };
    let opened = record.open(wallet, sk).unwrap();
    assert_eq!(opened.note.commitment(), record.cm);
    opened
}

enum Action {
    Collect(FlowSelfSettle),
    Exit(panzk_zkvm::solana_squared::shielded_amm::Spend),
}

struct Follow {
    place: Place,
    inner: LastWireProof,
    action: Action,
}

fn run(case: Case) {
    let (names, outer_pin) = case.pins();
    let nheaders = 2 + names.len();
    let dir = tempfile::tempdir().unwrap();
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let sem = here.join("../panzk-zkvm/artifacts/sem_vm");
    let last = here.join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let name = std::fs::read_to_string(last.join("last_proof_span.name")).unwrap();
    let made = span_network(dir.path(), decode_hex_exact("span", name.trim()).unwrap());
    let mut m = made.manifest;
    let chain = m.step_chain().unwrap();
    let inst = chain.instance();
    let pin = std::fs::read_to_string(sem.join("ssq_joint_candidate.digest")).unwrap();
    let joint_book = witness::JointBook::load(
        &std::fs::read(sem.join("ssq_joint_candidate.semstate")).unwrap(),
        &decode_hex_exact("joint book", pin.trim()).unwrap(),
    ).unwrap();

    let (payer_address, notes_address) = ([0x31; 32], [0x32; 32]);
    let (payer, recipient) = (dg(&payer_address), dg(&notes_address));
    let signer = Keys::new([0x33; 32]);
    let (key, mints): (_, &[Root]) = match case {
        Case::Collect => (ShieldedKey {
            asset: 7, pool: wide(&[0x34; 4]), slack: [2, 3], floor: 1, epoch_slots: 80,
            out: Some(WayOut::by([0x64; 32], 1)),
        }, &[]),
        Case::Payout | Case::ExitThenCollect => (payout::key(), &[payout::MINT]),
    };
    let sk = [0x36; 32];
    let wallet = Wallet::from_seed(&[0x37; 32], &dreggference_wire::pool5::pool5_pk_prf(&sk));
    let to = wallet.address(&wallet.index(&[1; 8]));
    let pays = [1_000_000, 5_000];

    let mut before = Shielded::new(key, inst, recipient, 0);
    let (settle, locked) = match case {
        Case::Collect | Case::ExitThenCollect => {
            let (settle, locked) = pending(&mut before, inst, recipient);
            (Some(settle), locked)
        }
        Case::Payout => (None, 0),
    };
    let address = hex::encode(to.0);
    let seed = [0x38; 32];
    let v = sem.join("verifier");
    let small = descriptor(&v, "pool5").unwrap();
    let self_settle = descriptor(&v, "flow_self_settle").unwrap();
    let order = OrderKey::new(&key, &small, &self_settle).unwrap();
    let shield_desc = descriptor(&v, SHAPE).unwrap();
    let shield = ShieldBook::load(
        &std::fs::read(sem.join(format!("{SHAPE}.semstate"))).unwrap(),
        &std::fs::read(v.join(SHAPE).join("verifier.desc")).unwrap(),
    ).unwrap();

    // The recorder needs a real proof to emit the descriptor. Derive
    // the same frontier before installing a key or signing anything.
    let (preview, records, _, _) = BoundFunding::payment(&before, payer, recipient, 0, 2, pays, &address, seed).unwrap();
    let mut follow = Vec::new();
    let mut from = preview.after.clone();
    if matches!(case, Case::Payout | Case::ExitThenCollect) {
        let owned = open(&records[0], &wallet, &sk);
        let (place, inner, spend, after) = payout::prove(&from, &owned, inst, recipient, &v, &small, &self_settle);
        follow.push(Follow { place, inner, action: Action::Exit(spend) });
        from = after;
    }
    if let Some(mut settle) = settle {
        let nonce = 1 + follow.len() as u64;
        let at = |salt| Place {
            inst, key: recipient, nonce, slot: 2 + nonce,
            tx: tx_of(&salt, &[], std::iter::once(recipient)),
        };
        assert_eq!(from.pending().len(), 1);
        assert!(from.pending().contains_key(&settle.escrow_cm));
        if nonce == 2 {
            // The old salt fails even with a matching transaction digest.
            assert_eq!((from.notes(), settle.salt[0]), (5, 1));
            assert!(FlowCollectCandidate::prepare(from.view(), &key, at(settle.salt), &settle, &small, &self_settle, 0).is_err());
            settle.salt[0] = nonce;
        }
        let place = at(settle.salt);
        let collect = CollectBook::load(&std::fs::read(sem.join("pool5_flow_collect_leg.semstate")).unwrap()).unwrap();
        let candidate = FlowCollectCandidate::prepare(from.view(), &key, place, &settle, &small, &self_settle, 0).unwrap();
        let counts = SemTileCounts::of(&candidate.execute(collect).unwrap());
        let inner = candidate.prove(collect, &counts, [0x82; 32]).unwrap();
        follow.push(Follow { place, inner, action: Action::Collect(settle) });
    }
    assert_eq!(follow.len(), names.len());
    let descriptors: Vec<_> = follow.iter().zip(names).enumerate()
        .map(|(i, (leg, &name))| recorded(dir.path(), &format!("member-{i}"), &leg.inner, name)).collect();
    let members: Vec<_> = descriptors.iter().zip(names.iter().copied()).collect();
    let bytes = std::fs::read(sem.join("bound_set.semstate")).unwrap();
    let set = BoundSet::pool5(&bytes, &key, (&shield_desc, SHAPE_NAME), &order, &members).unwrap();
    let expected = expected_key(&key, &order, names, outer_pin);
    assert_eq!(set.terms(), expected.terms);
    for (i, leg) in follow.iter().enumerate() {
        assert!(set.execute(0, &leg.inner).is_err());
        if names.len() == 2 {
            assert!(set.execute(2 - i, &leg.inner).is_err());
        }
    }
    let mode = RvCfgWrapper::default_opening();
    let outer = set.prove(1, &follow[0].inner, mode, [0x83; 32]).unwrap();
    let desc = recorded(dir.path(), "outer", &outer, outer_pin);
    let reg = set.register(desc, outer_pin, mode).unwrap();
    assert_eq!(reg.key(), &expected);
    assert_eq!(reg.vk(), expected.bound_vk());
    match case {
        Case::Payout => assert_eq!(reg.vk(), payout::KEY),
        Case::ExitThenCollect => {
            // Independent native --triple recording for these exact D12 terms.
            assert_eq!(expected.terms, [0x3fe7d2428bb68b1d, 0x6ada9ec609aa5363, 0xa30fc5f8fda6e169, 0x873566ec6cb453c0]);
            assert_ne!(reg.vk(), expected_key(&key, &order, &[COLLECT, payout::SPEND], outer_pin).bound_vk());
            assert_ne!(reg.vk(), payout::KEY);
        }
        Case::Collect => {}
    }
    assert_eq!(shield.set_key(&key, &reg).unwrap().bound_vk(), reg.vk());
    assert_ne!(shield.key(&key).unwrap().bound_vk(), reg.vk());
    assert!(shield.set_key(&ShieldedKey { pool: [0x77; 50], ..key }, &reg).is_err());
    eprintln!("Registered {} ordered programs under one key", 1 + names.len());

    let Account::Vk(mut paying) = account(&signer.vk(), &[0x35; 4]) else { unreachable!() };
    paying.port = vec![(NATIVE, 0), (key.asset, 11_000)];
    let genesis = m.genesis_ledger().unwrap();
    let mut accounts = genesis.accounts().map(|(k, a)| (*k, a.clone())).collect::<Vec<_>>();
    accounts.push((payer, Account::Vk(paying)));
    let Account::Vk(mut receiving) = account(&reg.vk(), &before.commitment()) else { unreachable!() };
    receiving.port = vec![(NATIVE, 0), (key.asset, i128::from(locked))];
    accounts.push((recipient, Account::Vk(receiving)));
    let pre = Ledger::genesis_with(accounts, &[note_box_vk()], mints).unwrap();
    m.genesis_ledger_hex = hex::encode(pre.to_snapshot_bytes());
    let prover = CustodySpanProver::read(&sem, &last, m.custody.as_ref().unwrap().decider).unwrap();
    let verifier = vault_program::last_proof_of(Some(&last.join("last_proof_span.so"))).unwrap().unwrap();
    let l = bootstrap_l1_with_verifier(&m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let mut env = Env::new(&m, None, &made.keys_dir).unwrap();
    let state = DeskState::genesis(&env, &m).unwrap();
    let context = joint::Context {
        vault: l.vault_address, step: inst, headers: m.shares(), custody: m.vault_shares(),
        flow: joint::Flow::Unavailable,
    };
    let mut history = joint::History::begin(context, joint::Cut::default(), &pre);
    let quorum = m.step_quorum().unwrap().unwrap();
    let prev = l.head().unwrap().tip;
    l.warp_slots(nheaders as u64).unwrap();
    l.enqueue(clean::Kind::Deposit, payer_address, 2_000_000, None, &[], None).unwrap();
    let bank = l.observe_vault().unwrap();
    let prior = vault::VaultV3::from_bytes(&l.vault_data().unwrap()).unwrap();
    assert_eq!(prior.state_root, ledger_run::bytes(&pre.root()));
    let [deposit] = bank.pending_deposits.as_slice() else { panic!("one credit to the Step payer") };
    let pending = [deposit.custody_record().unwrap()];
    let first = PublicPart {
        slot: 1, deposits: vec![deposit.to_entry().unwrap().to_bytes().into()],
        prices: [1, 1, 1000], ..Default::default()
    };
    let (a, _) = assemble_coded(&mut env, &state, &first, &[], false).unwrap();
    assert!(a.batch.claims().is_empty());
    history.push(&a).unwrap();
    let s0 = settlement(&quorum, &context.custody, &inst, &a, &bank).unwrap().unwrap();

    let credit = BoundFunding::prepare_set(&shield, &reg, inst, &a.after.ledger, payer, &signer, recipient, &before,
        pays, &address, seed).unwrap();
    assert_eq!(credit.after.commitment(), preview.after.commitment());
    assert_eq!(credit.after.notes(), 2);
    assert_eq!(credit.after.pending(), before.pending());
    assert_eq!(credit.after.pending().len(), usize::from(!matches!(case, Case::Payout)));
    assert_eq!(credit.records, records);
    let post = credit.batch.ledger();
    for (i, asset) in [NATIVE, key.asset].into_iter().enumerate() {
        let balance = |l: &Ledger, k| net(&l.get(&k).unwrap().holds(), asset);
        let amount = i128::from(pays[i]);
        assert_eq!(balance(&a.after.ledger, payer) - balance(post, payer), amount);
        assert_eq!(balance(post, recipient) - balance(&a.after.ledger, recipient), amount);
        let row = &credit.records[i];
        let opened = open(row, &wallet, &sk);
        assert_eq!((opened.note.asset_id, opened.note.amount), (note_asset(asset), pays[i]));
        assert_eq!(credit.after.find_pos(&opened.note.commitment()), Some(row.leaf_index));
    }

    let [paid] = credit.batch.claims() else { panic!("single Shield call") };
    let first_place = Place::of(&inst, paid).unwrap();
    assert_eq!((first_place.key, first_place.nonce, first_place.slot), (recipient, 0, 2));
    let wire_call = |leg: panzk_zkvm::solana_squared::step::closing::ProvenLeg|
        ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    let mut calls = vec![wire_call(credit.prove_set(&shield, &reg, [0x84; 32]).unwrap())];
    let mut parts = vec![Part::of(s0, &a).unwrap()];
    let mut batches = vec![a.batch, credit.batch.clone()];
    let mut notes = credit.after;
    let mut recorded_outer = Some(outer);

    // Independently replay each action on the signed credit. Each proof
    // must begin at the exact commitment left by its predecessor.
    for Follow { place, inner, action } in follow {
        let nonce = calls.len() as u64;
        assert_eq!((place.nonce, place.slot), (nonce, 2 + nonce));
        let start = batches.last().unwrap().ledger();
        let account = start.get(&recipient).unwrap().as_vk().unwrap();
        assert_eq!((account.nonce, account.vk, account.commitment), (nonce, wide(&reg.vk()), wide(&notes.commitment())));
        assert_eq!(notes.commitment(), inner.statement.pre_root);
        let (tx, taken) = match action {
            Action::Collect(settle) => {
                let taken = notes.self_settled(settle.clone(), place.slot).unwrap().after;
                assert!(taken.pending().is_empty());
                assert_eq!(taken.notes(), if nonce == 2 { 7 } else { 4 });
                assert_eq!(taken.nullifiers().commitment(), notes.nullifiers().commitment());
                for (i, cm) in settle.notes.iter().enumerate() {
                    assert_eq!(taken.find_pos(cm), Some(notes.notes() + i as u64));
                }
                assert!(FlowCollectCandidate::prepare(taken.view(), &key, place, &settle, &small, &self_settle, 0).is_err());
                let tx = Transaction {
                    salt: settle.salt, legs: vec![StepLeg {
                        key: recipient, commitment: taken.commitment(),
                        moves: Moves { asset: key.asset, ..Moves::lamports(0) }, auth: Auth::Claimed,
                    }], ..Transaction::default()
                };
                (tx, taken)
            }
            Action::Exit(spend) => payout::transaction(&notes, recipient, spend),
        };
        assert_eq!(tx.legs[0].commitment, inner.statement.settled_root);
        let mut batch = Batch::new(inst, start);
        batch.tick();
        batch.transaction(&tx).unwrap();
        assert_eq!(batch.exits(), tx.exits);
        let end = batch.ledger();
        let account = end.get(&recipient).unwrap().as_vk().unwrap();
        assert_eq!((account.nonce, account.vk, account.commitment), (nonce + 1, wide(&reg.vk()), wide(&taken.commitment())));
        let cash = if matches!(case, Case::Collect) { i128::from(pays[0]) } else { 0 };
        assert_eq!(account.port, [(NATIVE, cash), (key.asset, i128::from(locked + pays[1]))]);
        assert_eq!(post.get(&payer), end.get(&payer));
        let [claim] = batch.claims() else { panic!("single program call") };
        assert_eq!(Place::of(&inst, claim), Some(place));
        let leg = match recorded_outer.take() {
            Some(proof) => reg.leg(&inst, claim, proof).unwrap(),
            None => reg.wrap_leg(&inst, claim, calls.len(), &inner, [0x8b; 32]).unwrap(),
        };
        let call = wire_call(leg);
        if tx.exits.is_empty() {
            assert_eq!((end.vault, end.fees), (start.vault, start.fees));
            assert_eq!(start.get(&recipient).unwrap().as_vk().unwrap().port, account.port);
        } else {
            payout::check_exit(inst, start, &batch, &tx, |other| reg.check(&inst, other, &call).is_err());
        }
        calls.push(call);
        batches.push(batch);
        notes = taken;
    }
    assert!(notes.pending().is_empty());
    assert_eq!(batches.len(), nheaders);
    let end = batches.last().unwrap().ledger();
    let claims: Vec<_> = batches[1..].iter().map(|batch| &batch.claims()[0]).collect();
    for (i, claim) in claims.iter().enumerate() {
        for (j, call) in calls.iter().enumerate() {
            assert_eq!(reg.check(&inst, claim, call).is_ok(), i == j);
        }
    }
    eprintln!("{} transmitted calls matched only their own claim, {} notes", calls.len(), notes.notes());

    let mut headers = vec![a.header];
    let mut bodies = vec![a.data];
    let mut tapes = vec![a.tape];
    for (seq, batch) in batches.iter().enumerate().skip(1) {
        let prev = headers.last().unwrap();
        let tape = batch.proving_tape();
        assert!(tape.deposits.is_empty());
        assert_eq!(tape.exits, batch.exits());
        if seq != 2 || matches!(case, Case::Collect) {
            assert!(tape.exits.is_empty());
        } else {
            assert_eq!(tape.exits.len(), 1);
        }
        let exits = tape.exits.iter().map(Exit::of).collect::<Vec<_>>();
        let body = tape.published();
        let slot = seq as u64 + 1;
        let public = PublicPart { slot, inbox: prev.inbox, ..Default::default() };
        let at = if seq == 1 {
            a.after.place(&env, slot).unwrap()
        } else {
            At {
                instance: l.vault_address, epoch: context.headers.epoch_of(prev.seq + 1), seq: prev.seq + 1,
                inbox_chain: prev.inbox_chain, tip: prev.tip.block(slot).unwrap(), trail: prev.leaves(&HostKeccak256),
            }
        };
        let h = header_of(&at, prev.inbox, &prev.post_state, &batch.ledger().commitment(),
            &[], &exits, publish(&body).unwrap().0).unwrap();
        assert_eq!(h.seq, seq as u64);
        history.push_step(&h, batch).unwrap();
        let part = settlement_at(&quorum, &context.custody, &inst, &h, prev.inbox, &exits, &bank, &public).unwrap().unwrap();
        parts.push(Part { seq: h.seq, settlement: part, exits: clean::leaves(&exits).unwrap() });
        headers.push(h);
        bodies.push(body);
        tapes.push(tape);
    }
    let settlement = joined(&context.custody, &inst, &parts).unwrap();
    let opening = history.finish(&prior, &settlement).unwrap();
    assert_eq!(opening.end().next, nheaders as u64);
    let wire = dsig_solana_wire::kept::joint::Opening::read(opening.input()).unwrap();
    let public = wire.public_words(&HostKeccak256);
    let signed = (0..4u32).map(|i| {
        let mut seat = SeatKeys::open(&made.keys_dir.join(format!("committee-{i}.step.key")), &inst).unwrap();
        (i, seat.sign(settlement.nonce, &settlement.word).unwrap())
    }).collect();
    let approval = quorum.approval(&signed, settlement.nonce).unwrap();
    approval.check(&prior.committee_root, &settlement.word).unwrap();
    let table = Kept::read(&[&snapshot(&Kept {
        accounts: Accounts::first(pre.all_entries().unwrap().into_iter().map(|e| e.record).collect()).unwrap(),
        blocks: pre.beside(),
    })], &prior.state_root).unwrap();
    let archive: Vec<_> = headers.iter().zip(&bodies).zip(&tapes).map(|((header, body), tape)| {
        witness::Archived { header, body, tape }
    }).collect();
    let schedule = |s: crate::terms::Shares| witness::Schedule { first: s.first, each: s.each };
    let request = witness::Request {
        prior: witness::Predecessor {
            vault: l.vault_address, head: &prior, installed: Opening::of(&chain).unwrap(),
            first: 0, trail: [0; 32], link: [0; 32], record_link: prev,
            headers: schedule(context.headers), custody: schedule(context.custody),
            windows: None, flow: witness::Flow::Unavailable,
        },
        pre: &pre, archive: &archive, batches: &batches, pending: &pending, approval: Some(&approval),
        input: opening.input(), public: &public,
    };
    let keys = &prover.keys;

    let shown: Vec<_> = claims.iter().zip(&calls).map(|(&claim, call)| [Shown::Transmitted(claim, call)]).collect();
    let groups: Vec<_> = shown.iter().enumerate().map(|(i, call)| {
        let seed = [0x85, 0x87, 0x8c][i];
        witness::Group {
            batches: if i == 0 { 2 } else { 1 }, room: "open", shown: call,
            entropy: [[seed; 32], [seed + 1; 32]],
        }
    }).collect();
    let refusal = |bad: &[witness::Group<'_>]| {
        joint_book.run_grouped(keys, &request, table.clone(), bad, 0x89).err()
    };
    for i in 1..groups.len() {
        let mut swapped = groups.clone();
        swapped[i - 1].shown = &shown[i];
        swapped[i].shown = &shown[i - 1];
        assert_eq!(refusal(&swapped).as_deref(), Some("shown claim differs from the ordered physical claims"));
    }
    let mut wrong_split = groups.clone();
    wrong_split[0].batches = 1;
    wrong_split[1].batches = 2;
    assert_eq!(refusal(&wrong_split).as_deref(), Some("no joint claims to close"));
    if let Case::ExitThenCollect = case {
        // Propose the same aggregate exit list one header later, or
        // append a second copy. Neither change agrees with the signed tapes.
        payout::check_placement(&archive, |altered| {
            let bad = witness::Request { archive: altered, ..request };
            joint_book.run_grouped(keys, &bad, table.clone(), &groups, 0x89).err()
        });
    }
    let run = joint_book.run_grouped(keys, &request, table, &groups, 0x89).unwrap();
    assert_eq!(run.groups.len(), claims.len());
    for (i, (g, claim)) in run.groups.iter().zip(&claims).enumerate() {
        let start = if i == 0 { &pre } else { batches[i].ledger() };
        let finish = batches[i + 1].ledger();
        assert_eq!(g.step_key, 5);
        assert_eq!((g.step.pre_root, g.step.settled_root), (start.root(), finish.root()));
        assert_eq!((g.closed.pre_root, g.closed.settled_root), (start.root(), finish.root()));
        let digest = panzk_zkvm::solana_squared::step::chain(&[claim.digest(&inst).unwrap()]);
        assert_eq!(g.step.outs[1..5], digest);
        assert_eq!(g.closed.outs[0], g.step.outs[0]);
        assert_eq!(g.closed.outs[5..], g.step.outs[5..]);
        assert_eq!(g.closed.outs[1..5], [0; 4]);
    }
    assert_eq!(run.plan.after.root(), end.root());
    let st = &run.exec.statement;
    assert_eq!(st.entry_region, 24);
    assert!(wire.matches_run(&HostKeccak256, &st.args, &st.pre_root, &st.settled_root, &st.outs));
    let span = run.span;
    assert_eq!(span.child().key, 0);
    assert_eq!(span.child().statement().outs[0], run.groups.iter().map(|g| g.step.outs[0]).sum::<u64>());
    assert!(span.child().claims.is_empty());
    assert_eq!(span.child().exits, batches[2].exits());
    assert_eq!(span.statement(), settlement.statement);
    assert_eq!(settlement.statement.pre_root, prior.state_root);
    assert_eq!(settlement.statement.post_root, ledger_run::bytes(&end.root()));
    let staged = snapshot(&run.plan.after);
    drop(run.exec);
    eprintln!("{nheaders} headers, {} closed groups, one claimless fold through entry 24", groups.len());

    let frame = clean::Frame { batch: prior.batch_seq, statement: settlement.statement, rotation: None };
    let proof = l.prove_custody_span(&frame, &span, prover.book, keys, &prover.last, [0x8a; 32]).unwrap();
    l.settle_custody_span(&frame, &proof).unwrap();
    let head = l.head().unwrap();
    assert_eq!((head.batch, head.consumed, head.state), (1, 1, ledger_run::bytes(&end.root())));
    let recovered = panzk_zkvm::solana_squared::step::on_solana::Recovered::read(&[&staged], end.root()).unwrap();
    for id in [payer, recipient] {
        assert_eq!(recovered.open(&id).unwrap(), end.open(&id));
    }
    let settled = l.vault_data().unwrap();
    assert!(l.settle_custody_span(&frame, &proof).unwrap_err().contains("not current"));
    assert_eq!(l.vault_data().unwrap(), settled);
    match case {
        Case::Collect => eprintln!("V3 settled once, one inbox deposit, four notes, no pending collection"),
        Case::Payout | Case::ExitThenCollect => {
            let cold = fee_payer(&m, &l);
            payout::claim(&cold, &archive, &frame);
        }
    }
}
