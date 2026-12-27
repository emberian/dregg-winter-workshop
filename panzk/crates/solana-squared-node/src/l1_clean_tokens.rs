// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tokens in the queue of a vault that settles by proofs, from the deposit to the claim, on the emitted program and the token programs. The mints here are not registered: whoever sends one
//! has it back in the batch that comes to the entry, and the entries behind it are taken in.
//! What the verifier leaves is laid here, so the statement is the batch's and no proof is made.

use super::*;
use crate::book::{Assembled, DeskState, Env, PublicPart, assemble, flows_of};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::explorer::items::{Item, steps};
use crate::vault_program;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::Crossing;

const WHO: Address = [0xA1; 32];
/// Another address that differs only in its last byte.
const NEIGHBOUR: Address = {
    let mut a = WHO;
    a[31] = 0xB2;
    a
};

pub(super) fn holding(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut d = [&mint[..], owner, &amount.to_le_bytes(), &[0; 93]].concat();
    d[108] = 1;
    d
}

/// The batch after `pre` that takes in all that waits.
fn next(env: &mut Env, l: &InMemoryLiteSvmL1, pre: &DeskState, slot: u64, bend: impl Fn(&mut crate::book::Entry)) -> Assembled {
    let s = l.observe_vault().unwrap();
    let mut entries: Vec<_> = s.pending_deposits.iter().map(|d| d.to_entry().unwrap()).collect();
    entries.iter_mut().for_each(bend);
    let public = PublicPart { slot, inbox: s.inbox, deposits: entries.iter().map(|e| hex::encode(e.to_bytes())).collect(), prices: [1, 1, 1_000], ..PublicPart::default() };
    assemble(env, pre, &public, &[], false).unwrap()
}

/// A vault beside a verifier, with nothing in its queue.
fn opened() -> (tempfile::TempDir, crate::cli::GeneratedCluster, InMemoryLiteSvmL1) {
    opened_with(Vec::new())
}

fn opened_with(keys: Vec<vault::SettleKeyV3>) -> (tempfile::TempDir, crate::cli::GeneratedCluster, InMemoryLiteSvmL1) {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        // The room is the ledger's, so a batch here is one that a proof takes. Its key is not asked.
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    p.batch_verifiers = keys;
    // Nothing here calls the verifier, whose account has only to be a program's.
    let l = bootstrap_l1_with_verifier(&made.manifest, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
    (dir, made, l)
}

/// What a node says of the vault's clocks is what the program goes by: to the last slot of the wind time it gives nothing back, and in the next the first entry that goes back freezes it. The
/// lease, which other vaults count before the wind time, is no part of it.
#[test]
fn past_the_wind_time_the_first_entry_that_goes_back_freezes_the_vault() {
    let (_dir, made, l) = opened();
    let (m, payer) = (&made.manifest, l.payer().unwrap().pubkey().to_bytes());
    let force = m.custody.as_ref().unwrap().force_window;
    let s = l.observe_vault().unwrap();
    assert!(m.lease_slots > 0 && force > 0);
    assert_eq!((s.freezes_after(), s.forced_after(), s.gives_back()), (Some(s.last_settled_slot + m.wind_slots), None, false));

    l.enqueue(Kind::Deposit, WHO, 12_000_000, None, &[], None).unwrap();
    let s = l.observe_vault().unwrap();
    assert_eq!(s.forced_after(), Some(s.last_inbox_progress_slot + force));
    let says = |s: &L1VaultSnapshot| {
        let v = crate::core::vault_json(s, s.slot, None);
        (v["force_slots_left"].as_u64(), v["wind_slots_left"].as_u64(), v["deposits_waiting"].as_u64())
    };
    let of = |at: u64| Some(at - s.slot);
    assert_eq!(says(&s), (of(s.forced_after().unwrap()), of(s.freezes_after().unwrap()), Some(1)));

    // The program itself is asked, and not only what this node thinks of it.
    let give = || {
        let accounts = vault::reclaim_unconsumed_sol_v3_accounts(l.vault_address, l.record(INBOX, 0).to_bytes(), payer);
        l.send(&[l.ix(metas(accounts), vault::encode_reclaim_unconsumed_inbox_v3().to_vec())], &[l.payer().unwrap()], HEAVY_UNITS)
    };
    l.warp_slots(s.freezes_after().unwrap() - s.slot).unwrap();
    let last = l.observe_vault().unwrap();
    assert_eq!((says(&last), last.gives_back()), ((Some(0), Some(0), Some(1)), false));
    assert!(give().is_err() && l.execute_action(&L1Action::WindOut).unwrap_err().contains("nobody may freeze"));
    l.warp_slots(1).unwrap();
    let late = l.observe_vault().unwrap();
    assert!(late.gives_back() && !late.frozen);
    l.execute_action(&L1Action::WindOut).unwrap();
    let end = l.observe_vault().unwrap();
    assert!(end.frozen && end.gives_back() && end.pending_deposits.is_empty());
    assert_eq!((says(&end), l.head().unwrap().reserve), ((None, None, Some(0)), 0));
    assert_eq!(l.execute_action(&L1Action::WindOut), Ok(0), "it is frozen");

    // With nothing in the queue there is nothing to freeze it by but an account that leaves.
    let (_dir, made, l) = opened();
    l.warp_slots(made.manifest.wind_slots + 1).unwrap();
    assert!(l.execute_action(&L1Action::WindOut).unwrap_err().contains("the first account that leaves"));
}

#[test]
fn tokens_in_the_queue_go_back_and_the_queue_goes_on() {
    let (_dir, made, l) = opened();
    let m = &made.manifest;
    let p = m.custody.clone().unwrap();
    let v = l.vault_address;
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let tokens = |at: Address| u64_at(&l.account(&at.into()).unwrap().unwrap().data, 64).unwrap();

    // One mint of each token program, of six decimals and of nine.
    let (old, new) = (m.dregg_mint().unwrap(), [0x4e; 32]);
    l.rpc.give_dregg(m, &payer, 5_000).unwrap();
    let mut mint = vec![0; 82];
    mint[36..44].copy_from_slice(&900u64.to_le_bytes());
    (mint[44], mint[45]) = (9, 1);
    l.rpc.put(&new, &TOKEN_2022.to_bytes(), mint).unwrap();
    let at = |mint: &Address| l.token(mint).unwrap().ata(&payer).to_bytes();
    let reserve = |mint: &Address| l.token(mint).unwrap().reserve.to_bytes();
    l.rpc.put(&at(&new), &TOKEN_2022.to_bytes(), holding(&new, &payer, 900)).unwrap();

    // Token entries return to their payer. The two lamport deposits credit distinct accounts even though
    // both recipients have the same first 31 bytes.
    let send = |kind, to, n, payload: &[u8], mint: Option<Address>| l.enqueue(kind, to, n, None, payload, mint.map(|m| (m, at(&m)))).unwrap();
    send(Kind::Deposit, NEIGHBOUR, 2_000, &[], Some(old));
    send(Kind::Deposit, WHO, 12_000_000, &[], None);
    send(Kind::Deposit, WHO, 900, &[], Some(new));
    send(Kind::Public, WHO, 1, b"a message", Some(old));
    send(Kind::Deposit, NEIGHBOUR, 3_000_000, &[], None);
    assert_eq!((tokens(at(&old)), tokens(at(&new)), tokens(reserve(&old)), tokens(reserve(&new))), (2_999, 0, 2_001, 900));

    // The batch takes in all five. Only the three token entries leave.
    let mut env = Env::new(m, None, &made.keys_dir).unwrap();
    let genesis = DeskState::genesis(&env, m).unwrap();
    let a = next(&mut env, &l, &genesis, 1, |_| ());
    assert_eq!((a.deposits.len(), a.after.ledger.inbox, a.after.ledger.vault), (5, 5, 15_000_000));
    for (who, balance) in [(WHO, 12_000_000), (NEIGHBOUR, 3_000_000)] {
        let held = a.after.ledger.get(&dg(&who)).unwrap().holds();
        assert_eq!(panzk_zkvm::solana_squared::net(&held, NATIVE), balance);
    }
    let back = dg(&payer);
    let gone = [
        Crossing::token_back(back, 2_000, 6, dg(&old)),
        Crossing::token_back(back, 900, 9, dg(&new)),
        Crossing::token_back(back, 1, 6, dg(&old)),
    ];
    assert_eq!(a.exits, gone.map(|x| Exit::of(&x)));
    assert!(a.batch.claims().is_empty(), "nobody has to show anything for them");
    assert_eq!(a.header.exits_total, 0);
    // Whoever reads the batch's data has the same of it.
    assert_eq!(flows_of(&a.data).unwrap(), (a.tape.deposits.clone(), a.exits.clone()));
    let read: Vec<_> = steps(&a.data).unwrap().into_iter().flat_map(|s| s.items).filter(|i| matches!(i, Item::Tokens { .. })).collect();
    assert_eq!(read[1], Item::Tokens { to: hex::encode(WHO), back: hex::encode(payer), mint: hex::encode(new), amount: "900".into(), decimals: 9 });
    assert_eq!(read.len(), 3);

    let frame = a.root_public_frame(&l, None).unwrap();
    assert_eq!((frame.statement.consumed_to, frame.statement.exits_count, frame.statement.exits_sol_total), (5, 3, 0));
    // One that says that the tokens were lamports is a batch, and not of this queue.
    let lie = next(&mut env, &l, &genesis, 1, |e| {
        if ledger_run::is_token(e.of.kind) {
            (e.of.asset, e.of.kind, e.of.what) = (NATIVE, ledger_run::VALUE, [0; 4]);
            e.brings.clear();
        }
    });
    assert_eq!(lie.deposits.len(), 5);
    assert!(lie.root_public_frame(&l, None).unwrap_err().contains("entry 0 differs"));

    let receipt = [0x81; 32];
    l.rpc.put(&receipt, &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
    l.settle_receipt(receipt, &frame).unwrap();
    assert_eq!((l.head().unwrap().batch, l.head().unwrap().consumed), (1, 5));

    // L1 pays the leaf that was settled and none like it: not with other decimals, more of it, for somebody else, or of the other mint, whose reserve has less.
    let exits = leaves(&a.exits).unwrap();
    assert_eq!(exits[0], ExitLeaf { mint: old, amount: 2_000, decimals: 6, recipient: payer, call_hash: [0; 32] });
    let theirs = l.token(&old).unwrap().ata(&WHO).to_bytes();
    l.rpc.put(&theirs, &TOKEN.to_bytes(), holding(&old, &WHO, 0)).unwrap();
    let (_, path) = vault::exit_v3_proof(&HostKeccak256, &v, &exits, 0);
    let claim = |x: ExitLeaf, to: Address| {
        let t = l.token(&x.mint).unwrap();
        let accounts = vault::claim_exit_spl_v3_accounts(v, l.record(OUTBOX, 0).to_bytes(), to, payer, t.reserve.to_bytes(), x.mint, t.program.to_bytes());
        l.send(&[l.ix(metas(accounts), vault::encode_claim_exit_v3(0, 0, &x, &path).to_vec())], &[l.payer().unwrap()], HEAVY_UNITS)
    };
    for (x, to) in [
        (ExitLeaf { decimals: 5, ..exits[0] }, at(&old)),
        (ExitLeaf { amount: 2_001, ..exits[0] }, at(&old)),
        (ExitLeaf { recipient: WHO, ..exits[0] }, theirs),
        (ExitLeaf { mint: new, decimals: 9, amount: 900, ..exits[0] }, at(&new)),
        (exits[0], theirs),
    ] {
        assert!(claim(x, to).is_err(), "{x:?}");
    }
    assert_eq!((tokens(reserve(&old)), tokens(reserve(&new)), tokens(theirs)), (2_001, 900, 0));

    // Each is claimed as whoever pays a batch's exits does it, and everybody has what they had.
    for index in 0..3 {
        l.execute_action(&L1Action::ClaimExit { first: 0, exits: a.exits.clone(), index }).unwrap();
        assert!(l.execute_action(&L1Action::ClaimExit { first: 0, exits: a.exits.clone(), index }).is_err(), "once");
    }
    assert_eq!((tokens(at(&old)), tokens(at(&new)), tokens(reserve(&old)), tokens(reserve(&new))), (5_000, 900, 0, 0));
    assert_eq!(l.head().unwrap().reserve, 15_000_000);

    // The queue goes on behind them.
    send(Kind::Deposit, WHO, 1_000_000, &[], None);
    let b = next(&mut env, &l, &a.after, 2, |_| ());
    assert_eq!((b.deposits.len(), b.after.ledger.vault, b.root_public_frame(&l, None).unwrap().batch), (1, 16_000_000, 1));
}

/// Who may replace a program is read of its data as Solana's loader writes it. What is not read is never "nobody".
#[test]
fn who_may_replace_a_program_is_said_or_is_not_known() {
    let of = |tail: &[u8]| [&3u32.to_le_bytes()[..], &7u64.to_le_bytes(), tail].concat();
    let up = super::super::UPGRADEABLE.to_bytes();
    let asks = |loader: &Address, held: Option<&[u8]>| super::super::authority_of(loader, held);
    assert_eq!(asks(&up, Some(&of(&[&[1][..], &WHO, &[0x7f; 9]].concat()))), Ok(Some(WHO.into())));
    assert_eq!(asks(&up, Some(&of(&[0; 40]))), Ok(None));
    assert_eq!(asks(&super::super::FINAL[1].to_bytes(), None), Ok(None));
    for held in [None, Some(&of(&[1; 5])[..]), Some(&of(&[2; 40])[..]), Some(&[0; 60][..])] {
        assert!(asks(&up, held).is_err(), "{held:?}");
    }
    assert!(asks(&WHO, Some(&of(&[0; 40]))).is_err(), "a loader that nobody here knows");

    // The five of a network, asked on the L1 inside this process, whose loader has them as it likes: each has an answer that is one of the three.
    let (_dir, made, l) = opened();
    for b in crate::vault_program::beside(&made.manifest).unwrap() {
        l.replaced_by(&b.id.into()).unwrap_or_else(|e| panic!("{}: {e}", b.so));
    }
    assert!(l.replaced_by(&WHO.into()).unwrap_err().contains("no program"));
}

/// Place receipts directly so refusals here are those of the emitted custody program.
#[test]
fn settlement_requires_an_approved_pair_and_its_path() {
    let keys: Vec<_> = (1..8).map(|i| ([40 + i; 32], [60 + i; 32])).collect();
    let (_dir, made, l) = opened_with(keys.clone());
    let p = made.manifest.custody.as_ref().unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    for (i, (owner, name)) in p.batch_keys().enumerate() {
        let receipt = [0x90 + i as u8; 32];
        let rotation = (i == 7).then_some(Rotation { committee: [99; 32], epoch_key_hash: [77; 32] });
        let frame = l.frame_to_sign(&l.head().unwrap(), [0x40 + i as u8; 32], &[], 0, rotation).unwrap();
        let place = |receipt: Address, program: Address, circuit: Address| {
            l.rpc.put(&receipt, &program, frame.statement.to_verified_receipt(&circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        };
        place(receipt, owner, name);
        let ix = l.settlement_ix(receipt, &frame).unwrap();
        let at = if rotation.is_some() { 65 } else { 1 };
        assert_eq!(ix.data.len(), at + 104);
        assert_eq!(ix.data[at..at + 8], (i as u64).to_le_bytes());
        if i == 1 || i == 7 {
            for (offset, mask, code) in [(0, 8, 339), (0, 1, 309), (8, 1, 309), (40, 1, 309), (103, 1, 309)] {
                let mut bad = ix.clone();
                bad.data[at + offset] ^= mask;
                super::qax_tests::refused(&l, bad, code);
            }
            let mut short = ix.clone();
            short.data.pop();
            super::qax_tests::refused(&l, short, 301);
            for (j, (program, circuit)) in [(owner, p.batch_circuit), (p.decider, name), (p.verifier(true), p.escape_circuit)].into_iter().enumerate() {
                // Distinct accounts keep each refusal a fresh signed transaction.
                let wrong = [0xb0 + (i * 3 + j) as u8; 32];
                place(wrong, program, circuit);
                assert!(l.settlement_ix(wrong, &frame).is_err());
                let mut bad = ix.clone();
                bad.accounts[2].pubkey = wrong.into();
                super::qax_tests::refused(&l, bad, 309);
            }
        }
        let units = l.settle_receipt(receipt, &frame).unwrap();
        assert!(units < 1_400_000);
        assert_eq!(l.head().unwrap().batch, i as u64 + 1);
        eprintln!("approved pair {i}, {} bytes, {units} CU", ix.data.len());
    }
    assert_eq!(l.head().unwrap().committee, [99; 32]);
}

/// A sample circuit exercises verifier ownership and routing. The custody benchmark
/// checks a real custody proof separately.
#[test]
fn secondary_verifier_stages_settles_and_refunds() {
    use dsig_lastproof::{circuit::sample, prover::Plan, wired};
    use panzk_zkvm::solana_squared::solana_key;
    let base = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let plan = std::fs::read_to_string(base.join("wired-9.plan")).unwrap();
    let size = plan.lines().nth(2).unwrap().split_whitespace().nth(3).unwrap().parse().unwrap();
    let (circuit, mut streams) = sample(9, 400);
    let key = wired::Key::new(Plan::read(&plan).unwrap(), circuit).unwrap();
    let program = [0xb5; 32];
    let pair = (program, key.name);
    let (_dir, made, l) = opened_with(vec![pair]);
    l.rpc.add_program(&program, &std::fs::read(base.join("wired-9.so")).unwrap()).unwrap();
    let head = l.head().unwrap();
    let frame = l.settlement_frame([0x51; 32], &[], head.consumed, None).unwrap();
    let mut words = [0u64; 39];
    words[..32].copy_from_slice(&frame.statement.to_words());
    for (&at, word) in key.circuit.statement.iter().zip(words) {
        streams[0][at as usize] = word;
    }
    let (table, statement) = key.circuit.fill(&streams).unwrap();
    assert_eq!(statement, words);
    let bytes = [wired::statement_bytes(&statement), wired::prove(&key, &table, &statement)].concat();
    let primary = made.manifest.custody.unwrap();
    let bad = l.verify_batch_with(&bytes, size, (primary.decider, key.name)).unwrap_err();
    assert!(bad.contains("unapproved"), "{bad}");
    let receipt = l.verify_batch_with(&bytes, size, pair).unwrap();
    let checked = l.account(&receipt.into()).unwrap().unwrap();
    assert_eq!(checked.owner, program);
    assert_eq!(&checked.data[8..40], &key.name);
    let header = Header {
        instance: l.vault_address, seq: head.batch, epoch: head.epoch,
        prev_state: solana_key(&head.state), post_state: solana_key(&frame.statement.post_root),
        inbox: head.consumed, inbox_chain: head.tip,
        exits_root: panzk_zkvm::solana_squared::batch::exit_tree(&l.vault_address, head.batch, &[]).0,
        exits_total: 0, zoda: [0; 144], tip: Tip::GENESIS, trail: [0; 32],
    };
    #[cfg(feature = "last-proof")]
    {
        let proof = LastProof { program, circuit: key.name, state: size, bytes };
        let work = Work::Last(settling::LastCheck { proof: &proof, flows: [&[], &[]] });
        l.settle(&header, &Warrant::Stake { block: [0; 32] }, work, false).unwrap();
    }
    #[cfg(not(feature = "last-proof"))]
    l.settle_clean_header(&header, &[], Some((&bytes, size, pair))).unwrap();
    assert_eq!(l.head().unwrap().state, frame.statement.post_root);
    assert!(l.account(&receipt.into()).unwrap().is_none());
}
