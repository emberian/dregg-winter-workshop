// SPDX-License-Identifier: AGPL-3.0-or-later
//! A signed Shield and one more program on the same account, settled together.
//! Collection starts with a cleared sell backed by the account's token balance.
//! Payout starts empty and spends the first of the two notes just credited.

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
        Auth, Batch, Moves, Root, StepLeg, Transaction, account, tx_of,
        closed::{Opening, custody_span::joint as witness},
        closing::{Place, ProgramCall, Shown, descriptor,
            flow_collect::{CollectBook, FlowCollectCandidate},
            pool5_shield::{ShieldBook, SHAPE, SHAPE_NAME}},
        last_wire::LastWireProof, settle::header_of,
        span::recursive::mosaic::portfolio_kv::{BoundSet, RvCfgWrapper},
    },
};

// Same two programs and rooms as the native BoundSet registration test.
// Never take either verifier name from the proof being received.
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
    run_pair(Case::Collect);
}

#[derive(Clone, Copy)]
enum Case {
    Collect,
    Payout,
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

fn run_pair(case: Case) {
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
        Case::Payout => (payout::key(), &[payout::MINT]),
    };
    let sk = [0x36; 32];
    let wallet = Wallet::from_seed(&[0x37; 32], &dreggference_wire::pool5::pool5_pk_prf(&sk));
    let to = wallet.address(&wallet.index(&[1; 8]));
    let pays = [1_000_000, 5_000];

    let mut before = Shielded::new(key, inst, recipient, 0);
    let (settle, locked) = match case {
        Case::Collect => {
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
    let (place, inner, action, member_pin, outer_pin) = if let Some(settle) = settle {
        let place = Place {
            inst, key: recipient, nonce: 1, slot: 3,
            tx: tx_of(&settle.salt, &[], std::iter::once(recipient)),
        };
        let collect = CollectBook::load(&std::fs::read(sem.join("pool5_flow_collect_leg.semstate")).unwrap()).unwrap();
        let candidate = FlowCollectCandidate::prepare(preview.after.view(), &key, place, &settle, &small, &self_settle, 0).unwrap();
        let counts = SemTileCounts::of(&candidate.execute(collect).unwrap());
        let collection = candidate.prove(collect, &counts, [0x82; 32]).unwrap();
        (place, collection, Action::Collect(settle), COLLECT, OUTER)
    } else {
        let owned = open(&records[0], &wallet, &sk);
        let (place, proof, spend) = payout::prove(&preview.after, &owned, inst, recipient, &v, &small, &self_settle);
        (place, proof, Action::Exit(spend), payout::SPEND, payout::OUTER)
    };
    let member = recorded(dir.path(), "member", &inner, member_pin);
    let bytes = std::fs::read(sem.join("bound_set.semstate")).unwrap();
    let set = BoundSet::pool5(&bytes, &key, (&shield_desc, SHAPE_NAME), &order, &[(&member, member_pin)]).unwrap();
    assert!(set.execute(0, &inner).is_err());
    let mode = RvCfgWrapper::default_opening();
    let outer = set.prove(1, &inner, mode, [0x83; 32]).unwrap();
    let desc = recorded(dir.path(), "outer", &outer, outer_pin);
    let reg = set.register(desc, outer_pin, mode).unwrap();
    if let Case::Payout = case {
        assert_eq!(reg.vk(), payout::KEY);
    }
    assert_eq!(shield.set_key(&key, &reg).unwrap().bound_vk(), reg.vk());
    assert_ne!(shield.key(&key).unwrap().bound_vk(), reg.vk());
    assert!(shield.set_key(&ShieldedKey { pool: [0x77; 50], ..key }, &reg).is_err());
    eprintln!("Registered both programs under the same key");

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
    l.warp_slots(3).unwrap();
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
    assert_eq!(credit.after.commitment(), inner.statement.pre_root);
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

    // Reconstruct the transition independently on the actual signed credit.
    let tx = match action {
        Action::Collect(settle) => {
            let taken = credit.after.self_settled(settle.clone(), 3).unwrap().after;
            assert!(taken.pending().is_empty());
            assert_eq!(taken.notes(), 4);
            for (i, cm) in settle.notes.iter().enumerate() {
                assert_eq!(taken.find_pos(cm), Some(2 + i as u64));
            }
            assert!(FlowCollectCandidate::prepare(taken.view(), &key, place, &settle, &small, &self_settle, 0).is_err());
            Transaction {
                salt: settle.salt, legs: vec![StepLeg {
                    key: recipient, commitment: taken.commitment(),
                    moves: Moves { asset: key.asset, ..Moves::lamports(0) }, auth: Auth::Claimed,
                }], ..Transaction::default()
            }
        }
        Action::Exit(spend) => payout::transaction(&credit.after, recipient, spend),
    };
    assert_eq!(tx.legs[0].commitment, inner.statement.settled_root);
    let mut last_batch = Batch::new(inst, post);
    last_batch.tick();
    last_batch.transaction(&tx).unwrap();
    let end = last_batch.ledger();
    let account = end.get(&recipient).unwrap().as_vk().unwrap();
    assert_eq!((account.nonce, account.vk, account.commitment), (2, wide(&reg.vk()), wide(&inner.statement.settled_root)));
    let cash = match case {
        Case::Collect => i128::from(pays[0]),
        Case::Payout => 0,
    };
    assert_eq!(account.port, [(NATIVE, cash), (key.asset, i128::from(locked + pays[1]))]);
    assert_eq!(post.get(&payer), end.get(&payer));
    let [paid] = credit.batch.claims() else { panic!("single Shield call") };
    let [second_claim] = last_batch.claims() else { panic!("single second call") };
    assert_eq!(Place::of(&inst, second_claim), Some(place));
    let wire_call = |leg: panzk_zkvm::solana_squared::step::closing::ProvenLeg|
        ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    let c2 = wire_call(reg.leg(&inst, second_claim, outer).unwrap());
    let c1 = wire_call(credit.prove_set(&shield, &reg, [0x84; 32]).unwrap());
    reg.check(&inst, paid, &c1).unwrap();
    reg.check(&inst, second_claim, &c2).unwrap();
    assert!(reg.check(&inst, paid, &c2).is_err());
    assert!(reg.check(&inst, second_claim, &c1).is_err());
    if let Case::Payout = case {
        payout::check_exit(inst, post, &last_batch, &tx, |other| reg.check(&inst, other, &c2).is_err());
    }
    eprintln!("Both transmitted calls matched only their own claim");

    let tape = credit.batch.proving_tape();
    let body = tape.published();
    let second = PublicPart { slot: 2, inbox: a.header.inbox, ..Default::default() };
    let place = a.after.place(&env, second.slot).unwrap();
    assert!(tape.exits.is_empty() && tape.deposits.is_empty());
    let h = header_of(&place, second.inbox, &a.after.ledger.commitment(), &post.commitment(),
        &[], &[], publish(&body).unwrap().0).unwrap();
    let s1 = settlement_at(&quorum, &context.custody, &inst, &h, second.inbox, &[], &bank, &second).unwrap().unwrap();
    history.push_step(&h, &credit.batch).unwrap();
    let t2 = last_batch.proving_tape();
    assert!(t2.deposits.is_empty());
    assert_eq!(t2.exits, tx.exits);
    if let Case::Collect = case {
        assert!(t2.exits.is_empty());
    }
    let exits = t2.exits.iter().map(Exit::of).collect::<Vec<_>>();
    let body2 = t2.published();
    let third = PublicPart { slot: 3, inbox: h.inbox, ..Default::default() };
    let at = At {
        instance: l.vault_address, epoch: context.headers.epoch_of(h.seq + 1), seq: h.seq + 1,
        inbox_chain: h.inbox_chain, tip: h.tip.block(3).unwrap(), trail: h.leaves(&HostKeccak256),
    };
    let h2 = header_of(&at, third.inbox, &post.commitment(), &end.commitment(), &[], &exits, publish(&body2).unwrap().0).unwrap();
    history.push_step(&h2, &last_batch).unwrap();
    let s2 = settlement_at(&quorum, &context.custody, &inst, &h2, third.inbox, &exits, &bank, &third).unwrap().unwrap();
    let settlement = joined(&context.custody, &inst, &[
        Part::of(s0, &a).unwrap(), Part { seq: h.seq, settlement: s1, exits: vec![] },
        Part { seq: h2.seq, settlement: s2, exits: clean::leaves(&exits).unwrap() },
    ]).unwrap();
    let opening = history.finish(&prior, &settlement).unwrap();
    assert_eq!(opening.end().next, 3);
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
    let archive = [
        witness::Archived { header: &a.header, body: &a.data, tape: &a.tape },
        witness::Archived { header: &h, body: &body, tape: &tape },
        witness::Archived { header: &h2, body: &body2, tape: &t2 },
    ];
    let batches = [a.batch, credit.batch.clone(), last_batch.clone()];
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

    let first_call = [Shown::Transmitted(paid, &c1)];
    let last_call = [Shown::Transmitted(second_claim, &c2)];
    let groups = [
        witness::Group { batches: 2, room: "open", shown: &first_call, entropy: [[0x85; 32], [0x86; 32]] },
        witness::Group { batches: 1, room: "open", shown: &last_call, entropy: [[0x87; 32], [0x88; 32]] },
    ];
    let refusal = |bad: &[witness::Group<'_>]| {
        joint_book.run_grouped(keys, &request, table.clone(), bad, 0x89).err()
    };
    let swapped = [witness::Group { shown: &last_call, ..groups[0] }, witness::Group { shown: &first_call, ..groups[1] }];
    assert_eq!(refusal(&swapped).as_deref(), Some("shown claim differs from the ordered physical claims"));
    let wrong_split = [witness::Group { batches: 1, ..groups[0] }, witness::Group { batches: 2, ..groups[1] }];
    assert_eq!(refusal(&wrong_split).as_deref(), Some("no joint claims to close"));
    let run = joint_book.run_grouped(keys, &request, table, &groups, 0x89).unwrap();
    let [left, right] = run.groups.as_slice() else { panic!("two closed groups") };
    for (g, start, finish, claim) in [(left, &pre, post, paid), (right, post, end, second_claim)] {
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
    assert_eq!(span.child().statement().outs[0], left.step.outs[0] + right.step.outs[0]);
    assert!(span.child().claims.is_empty());
    assert_eq!(span.child().exits, tx.exits);
    assert_eq!(span.statement(), settlement.statement);
    assert_eq!(settlement.statement.pre_root, prior.state_root);
    assert_eq!(settlement.statement.post_root, ledger_run::bytes(&end.root()));
    let staged = snapshot(&run.plan.after);
    drop(run.exec);
    eprintln!("Three headers, two closed groups, one claimless fold through entry 24");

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
        Case::Payout => {
            let cold = fee_payer(&m, &l);
            payout::claim(&cold, [a.header, h, h2], exits, &frame);
        }
    }
}
