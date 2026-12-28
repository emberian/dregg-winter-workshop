// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Step signer pays a registered two-note receiver. Replay both
//! publications with entry 24 and use the same closed child for V3.
//! V3 authenticates the settlement. The joint history digest is checked
//! separately. With SSQ_SHIELD_PUBLIC=1 and --nocapture the test emits
//! one SHIELD_PUBLIC JSON line for the Lean replay. It appears before
//! settlement, so also check that the Rust test ran to completion.

use super::*;

use crate::book::{assemble_coded, private_notes::funding::BoundFunding};
use crate::config::decode_hex_exact;
use crate::l1::CustodySpanProver;
use crate::quorum_seat::{Part, SeatKeys, joined, joint, settlement, settlement_at};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::kept::{self, Accounts, Kept};
use panzk_zkvm::solana_squared::{
    net,
    shielded_amm::{NoteRecord, ShieldedKey, WayOut, note_asset},
    step::{
        account, claims::Claim,
        closed::{Opening, custody_span::joint as witness},
        closing::{Shown, pool5_shield::{SHAPE, WrappedShieldBook}},
        on_solana, settle::header_of,
    },
};

#[test]
#[ignore = "proves a signed credit, closes its receiver, and settles the span in LiteSVM"]
fn registered_shield_settles_the_same_closed_child() {
    let dir = tempfile::tempdir().unwrap();
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let sem = here.join("../panzk-zkvm/artifacts/sem_vm");
    let last = here.join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let name = std::fs::read_to_string(last.join("last_proof_span.name")).unwrap();
    let made = span_network(dir.path(), decode_hex_exact("span", name.trim()).unwrap());
    let mut m = made.manifest;
    let chain = m.step_chain().unwrap();
    let inst = chain.instance();
    let shield = WrappedShieldBook::load(
        &std::fs::read(sem.join(format!("{SHAPE}.semstate"))).unwrap(),
        &std::fs::read(sem.join("verifier").join(SHAPE).join("verifier.desc")).unwrap(),
        &std::fs::read(sem.join("rvcfg_wrap.semstate")).unwrap(),
        &std::fs::read(sem.join("verifier/pool5_shield_wrap/verifier.desc")).unwrap(),
    ).unwrap();
    let pin = std::fs::read_to_string(sem.join("ssq_joint_candidate.digest")).unwrap();
    let joint_book = witness::JointBook::load(
        &std::fs::read(sem.join("ssq_joint_candidate.semstate")).unwrap(),
        &decode_hex_exact("joint book", pin.trim()).unwrap(),
    ).unwrap();

    // Only this private genesis has these two keys. The ordinary faucet
    // remains under its existing signing key and cannot use this path.
    let (payer_address, notes_address) = ([0x31; 32], [0x32; 32]);
    let (payer, recipient) = (dg(&payer_address), dg(&notes_address));
    let signer = Keys::new([0x33; 32]);
    let key = ShieldedKey {
        asset: 7, pool: wide(&[0x34; 4]), slack: [2, 3], floor: 1, epoch_slots: 80,
        out: Some(WayOut::by([0x64; 32], 1)),
    };
    let registration = shield.key(&key).unwrap();
    let before = Shielded::new(key, inst, recipient, 0);
    let Account::Vk(mut paying) = account(&signer.vk(), &[0x35; 4]) else { unreachable!() };
    paying.port = vec![(NATIVE, 0), (key.asset, 11_000)];
    let genesis = m.genesis_ledger().unwrap();
    let mut accounts = genesis.accounts().map(|(k, a)| (*k, a.clone())).collect::<Vec<_>>();
    accounts.push((payer, Account::Vk(paying)));
    accounts.push((recipient, account(&registration.bound_vk(), &before.commitment())));
    let pre = Ledger::genesis(accounts, &[note_box_vk()]).unwrap();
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
    l.warp_slots(2).unwrap();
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

    let sk = [0x36; 32];
    let wallet = Wallet::from_seed(&[0x37; 32], &dreggference_wire::pool5::pool5_pk_prf(&sk));
    let to = wallet.address(&wallet.index(&[1; 8]));
    let pays = [1_000_000, 5_000];
    let credit = BoundFunding::prepare_wrapped(
        &shield, inst, &a.after.ledger, payer, &signer, recipient, &before,
        pays, &hex::encode(to.0), [0x38; 32],
    ).unwrap();
    let post = credit.batch.ledger();
    for (i, asset) in [NATIVE, key.asset].into_iter().enumerate() {
        let balance = |l: &Ledger, k| net(&l.get(&k).unwrap().holds(), asset);
        let amount = i128::from(pays[i]);
        assert_eq!(balance(&a.after.ledger, payer) - balance(post, payer), amount);
        assert_eq!(balance(post, recipient) - balance(&a.after.ledger, recipient), amount);
        let row = &credit.records[i];
        let record = NoteRecord {
            kem: Box::new(decode_hex_exact("kem", &row.ciphertext_hex).unwrap()),
            body: decode_hex_exact("body", &row.body_hex).unwrap(),
            cm: decode_hex_exact("commitment", &row.commitment_hex).unwrap(),
        };
        let opened = record.open(&wallet, &sk).unwrap();
        assert_eq!((opened.note.asset_id, opened.note.amount), (note_asset(asset), pays[i]));
        assert_eq!(credit.after.find(&record.cm).map(u64::from), Some(row.leaf_index));
    }
    let tape = credit.batch.proving_tape();
    let body = tape.published();
    let second = PublicPart { slot: 2, inbox: a.header.inbox, ..Default::default() };
    let place = a.after.place(&env, second.slot).unwrap();
    assert!(tape.exits.is_empty() && tape.deposits.is_empty());
    let h = header_of(&place, second.inbox, &a.after.ledger.commitment(), &post.commitment(),
        &[], &[], publish(&body).unwrap().0).unwrap();
    let s1 = settlement_at(&quorum, &context.custody, &inst, &h, second.inbox, &[], &bank, &second).unwrap().unwrap();
    history.push_step(&h, &credit.batch).unwrap();
    let settlement = joined(&context.custody, &inst, &[
        Part::of(s0, &a).unwrap(), Part { seq: h.seq, settlement: s1, exits: vec![] },
    ]).unwrap();
    let opening = history.finish(&prior, &settlement).unwrap();
    assert_eq!(opening.end().next, 2);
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
    ];
    let batches = [a.batch, credit.batch.clone()];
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
    let unclosed = joint_book.run(keys, &request, table.clone(), "open", [0; 32]);
    assert_eq!(unclosed.err().as_deref(), Some("unclosed joint batch"));
    let mut stale = approval.clone();
    stale.nonce += 1;
    let changed = witness::Request { approval: Some(&stale), ..request };
    let rejected = joint_book.run_claimed(keys, &changed, table.clone(), "open", &[], [[0; 32]; 2]);
    assert_eq!(rejected.err().as_deref(), Some("wrong approval number for the custody interval"));
    let leg = credit.prove_wrapped(&shield, [0x39; 32]).unwrap();
    credit.check_wrapped_controls(&shield, &leg);
    let [claim] = credit.batch.claims() else { panic!("only the receiver remains") };
    let run = |shown: &[Shown<'_>]| joint_book.run_claimed(
        keys, &request, table.clone(), "open", shown, [[0x3a; 32], [0x3b; 32]],
    );
    assert_eq!(run(&[]).err().as_deref(), Some("missing joint claim evidence"));
    let mut broken = leg.clone();
    broken.proof.proof.opening.commitment.root[0] ^= 1;
    assert!(shield.verify(&key, inst, claim, &broken).is_err());
    drop(broken);
    for change_key in [false, true] {
        let mut wrong = claim.clone();
        let Claim::Leg { nonce, vk, .. } = &mut wrong else { unreachable!() };
        if change_key { vk[0] ^= 1; } else { *nonce += 1; }
        let rejected = run(&[Shown::Bound(&wrong, &leg)]);
        assert_eq!(rejected.err().as_deref(), Some("shown claim differs from the ordered physical claims"));
    }
    let witness::ClaimedRun { step_key, step, span, exec, plan } = run(&[Shown::Bound(claim, &leg)]).unwrap();
    let st = &exec.statement;
    assert_eq!(st.entry_region, 24);
    assert!(wire.matches_run(&HostKeccak256, &st.args, &st.pre_root, &st.settled_root, &st.outs));
    // The joint digest covers the record payload. Staging appends a
    // four-byte hint per write. Resolve both cells from the starting
    // table and replay the two overwrites independently of plan.after.
    let changes = post.net_since(&pre).unwrap();
    assert_eq!(changes.len(), 2);
    let payload = history.record_bytes().unwrap();
    assert_eq!(payload, on_solana::kept_bytes(&post.beside(), &changes));
    assert_eq!(&HostKeccak256.keccak256(&payload), wire.records_digest());
    let (data, hints) = plan.section.split_at(payload.len());
    assert_eq!(data, payload);
    assert_eq!(hints.len(), 4 * changes.len());
    assert_eq!(plan.shards.len(), 1);
    assert_eq!(plan.shards[0].number, 0);
    let mut initial = table.clone();
    initial.blocks = post.beside();
    let mut staged = snapshot(&initial);
    for (entry, hint) in changes.iter().zip(hints.chunks_exact(4)) {
        assert!(!entry.new && [payer, recipient].contains(entry.key()));
        let pos = table.accounts.records().iter().position(|r| &r[0] == entry.key()).unwrap();
        let (shard, at) = kept::cell_at(u32::try_from(pos).unwrap());
        assert_eq!(shard, 0);
        let [lo, hi] = u16::try_from(pos).unwrap().to_le_bytes();
        assert_eq!(hint, [lo, hi, 0, 0]);
        assert!(at + kept::RECORD <= plan.shards[0].required);
        staged[at..at + kept::RECORD].copy_from_slice(&kept::record_bytes(&entry.record));
    }
    assert_eq!(Kept::read(&[&staged], &ledger_run::bytes(&post.root())).unwrap(), plan.after);
    assert_eq!(plan.after.root(), post.root());
    assert!(span.child().claims.is_empty());
    assert_eq!(span.statement(), settlement.statement);
    assert_eq!(vault::VaultV3::from_bytes(&l.vault_data().unwrap()).unwrap(), prior);
    eprintln!("Entry 24 checked both physical headers and the closed credit");
    assert_eq!(step_key, 5); // The open room, after the four reserved keys and small.
    assert_eq!(span.child().key, 1); // Closing
    // Compare both actual proof statements with Lean on request.
    // Only public inputs from this synthetic fixture leave the test.
    if std::env::var("SSQ_SHIELD_PUBLIC").as_deref() == Ok("1") {
        let closed = span.child().statement();
        let Claim::Leg { tx, key: addr, commitment, moves, before: old, vk, nonce, slot } = claim else { unreachable!() };
        let blocks = [*tx, *addr, *commitment, moves.words(), *old, *vk, inst, [1, *nonce, *slot, 0]];
        assert_eq!(claim.digest(&inst), Some(panzk_zkvm::solana_squared::step::chain(&blocks)));
        let crossing = span.child().deposits.iter().map(|c| c.blocks(1)).collect::<Vec<_>>();
        let exported = serde_json::json!({
            "inst": inst, "fixed": keys.digest(), "raw": vk_of(&VkDesc::Shielded(key)),
            "credit": {"blocks": blocks, "digest": claim.digest(&inst).unwrap(),
                "pre": tape.pre, "post": tape.post, "acts": tape.acts},
            "step": {"key": step_key, "pre": step.pre_root, "post": step.settled_root, "args": step.args, "outs": step.outs},
            "closed": {"key": span.child().key, "pre": closed.pre_root, "post": closed.settled_root,
                "args": closed.args, "outs": closed.outs},
            "part0": {"pre": a.tape.pre, "post": a.tape.post, "acts": a.tape.acts},
            "deposits": crossing, "joint608": hex::encode(opening.input()), "public": public.to_vec(),
            "receiver": {"args": leg.proof.statement.args, "outs": leg.proof.statement.outs}
        });
        eprintln!("SHIELD_PUBLIC={exported}");
    }
    drop(exec);

    let frame = clean::Frame { batch: prior.batch_seq, statement: settlement.statement, rotation: None };
    let proof = l.prove_custody_span(&frame, &span, prover.book, keys, &prover.last, [0x3c; 32]).unwrap();
    let mut bad = proof.clone();
    bad.circuit[0] ^= 1;
    let err = l.settle_custody_span(&frame, &bad).unwrap_err();
    assert!(err.contains("unapproved batch verifier"), "{err}");
    let mut corrupted = proof.clone();
    corrupted.bytes[312] ^= 1;
    let err = l.settle_custody_span(&frame, &corrupted).unwrap_err();
    assert!(err.contains("verifier phase"), "{err}");
    assert_eq!(vault::VaultV3::from_bytes(&l.vault_data().unwrap()).unwrap(), prior);
    l.settle_custody_span(&frame, &proof).unwrap();
    let head = l.head().unwrap();
    assert_eq!((head.batch, head.consumed), (1, 1));
    assert_eq!(head.state, ledger_run::bytes(&post.root()));
    let retained = on_solana::Recovered::read(&[&staged], post.root()).unwrap();
    for k in [payer, recipient] {
        assert_eq!(retained.get(&k).as_ref(), post.get(&k));
        assert_eq!(retained.open(&k).unwrap(), post.open(&k));
    }
    let err = l.settle_custody_span(&frame, &proof).unwrap_err();
    assert!(err.contains("not current"), "{err}");
    assert_eq!(l.head().unwrap().state, head.state);
    eprintln!("Two notes credited, one deposit consumed, vault at batch {}, replay refused", head.batch);
}
