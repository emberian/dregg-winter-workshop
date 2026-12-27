// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::custody::{Approval, crossing_of, opening};
use super::super::super::fold::{Keys as FoldKeys, ORDERS_KEY, fold_book};
use super::super::super::{Auth, Batch, Keys as Signers, Ledger, Moves, Root, StepLeg, Transaction, ZERO, account, l1_asset, tx_of};
use super::*;
use dsig_solana_wire::bridge_vault::{self as vault, ExitV3, InboxRecordV3};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{self as wire, carried};
use std::path::Path;

const VAULT: [u8; 32] = [0x5a; 32];
const CHAIN: Digest = *b"the digest of a configuration of fifty bytes .....";
const ONE: Root = [404, 4, 4, 4];
const OUT: Root = [909, 9, 9, 9];
const MINT: [u8; 32] = [0x3c; 32];
const DECIMALS: u8 = 6;
const DATA: [u8; 32] = [13; 32];

fn names() -> Opening {
    opening(&VAULT, CHAIN)
}

fn sem_vm_dir() -> std::path::PathBuf {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm")).to_path_buf()
}

fn span_book_and_keys() -> (&'static CustodySpanBook, FoldKeys) {
    let dir = sem_vm_dir();
    let keys = FoldKeys::read(&dir.join("verifier")).expect("scripts/emit-all panzk/verifier");
    let book = CustodySpanBook::read(&dir, &keys).expect("scripts/emit-all panzk/solana-squared-custody-span");
    (book, keys)
}

fn link(prev: [u8; 32], mut r: InboxRecordV3) -> InboxRecordV3 {
    r.chain = vault::inbox_chain_link_v3(
        &HostKeccak256,
        &prev,
        r.seq,
        r.posted_slot,
        &r.mint,
        r.amount,
        &r.refund_to,
        &r.l2_recipient,
        r.kind,
        r.decimals,
        &r.payload_hash,
    );
    r
}

fn record(prev: [u8; 32], seq: u64, to: &Root, amount: u64) -> InboxRecordV3 {
    link(
        prev,
        InboxRecordV3 {
            seq,
            posted_slot: 40 + seq,
            mint: [0; 32],
            amount,
            refund_to: [0xb0 + seq as u8; 32],
            l2_recipient: bytes(to),
            kind: 0,
            decimals: 0,
            payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[seq as u8; 3]),
            chain: [0; 32],
        },
    )
}

fn token_record(prev: [u8; 32], seq: u64, to: &Root, amount: u64) -> InboxRecordV3 {
    link(
        prev,
        InboxRecordV3 {
            seq,
            posted_slot: 40 + seq,
            mint: MINT,
            amount,
            refund_to: [0xc0 + seq as u8; 32],
            l2_recipient: bytes(to),
            kind: 0,
            decimals: DECIMALS,
            payload_hash: [0; 32],
            chain: [0; 32],
        },
    )
}

/// Unified `span_crossing_of` semantics and direct execution of emitted region `18`
/// (`ssq_span_returned`): native `kind == 1` enters as a forced call carrying
/// `carried(refund_to, payload_hash)`, minted records keep their bridged token kind even if
/// `kind == 1`, and `ssq_span_returned` returns `1` iff the exit tape contains a `wire::BACK`
/// refund matching `seq`.
#[test]
fn span_crossing_matches_unified_record_rules() {
    let native_dep = record([0; 32], 0, &ONE, 1_000);
    assert_eq!(span_crossing_of(&native_dep), crossing_of(&native_dep));
    assert_eq!(span_crossing_of(&native_dep).kind, wire::VALUE);

    let mut native_call = record(native_dep.chain, 1, &ONE, 2_000);
    native_call.kind = wire::CALL as u32;
    let call_x = span_crossing_of(&native_call);
    assert_eq!(call_x.kind, wire::CALL);
    assert_eq!(call_x.to, ONE);
    assert_eq!(call_x.n, 2_000);
    assert_eq!(call_x.data, carried(&key(&native_call.refund_to), &key(&native_call.payload_hash)));
    assert_ne!(call_x, crossing_of(&native_call));

    let mut minted_kind1 = token_record(native_call.chain, 2, &ONE, 3_000);
    minted_kind1.kind = wire::CALL as u32;
    let tok_x = span_crossing_of(&minted_kind1);
    assert_eq!(tok_x, crossing_of(&minted_kind1));
    assert!(tok_x.is_token());

    // Direct execution of emitted region `18` (`ssq_span_returned`) on `solana_squared_custody_span.semstate`.
    let (book, _) = span_book_and_keys();
    let run_scan = |exits: &[Crossing], seq: u64| -> u64 {
        let mut arena = Vec::with_capacity(exits.len() * 10);
        for x in exits {
            append_exit(&mut arena, x);
        }
        let (outcome, found, _) = book.program()
            .test_region(18, [0, exits.len() as u64], &[seq], FUEL, arena).unwrap();
        assert_eq!(outcome, SemOutcome::Ok);
        found
    };
    let refund_7 = Crossing { to: ONE, data: [7, 0, 0, 0], n: 500, kind: wire::BACK };
    let val_7 = Crossing { to: ONE, data: [7, 0, 0, 0], n: 500, kind: wire::VALUE };
    let refund_9 = Crossing { to: ONE, data: [9, 0, 0, 0], n: 500, kind: wire::BACK };
    assert_eq!(run_scan(&[], 7), 0, "empty exit tape has no refund");
    assert_eq!(run_scan(&[val_7], 7), 0, "VALUE crossing with data=[7,0,0,0] is not a BACK refund");
    assert_eq!(run_scan(&[refund_9], 7), 0, "BACK refund for seq 9 does not match seq 7");
    assert_eq!(run_scan(&[val_7, refund_9, refund_7], 7), 1, "matching BACK refund for seq 7 is found");

    // Invoke the record region as the entry does. The force-window equation
    // is acts = nrec + calls. A one-action bounce needs a matching BACK.
    // A real bounced child still owes a Stuck proof and must not settle.
    let r = link(native_dep.chain, native_call);
    let calls = |exits: &[Crossing]| {
        let mut arena = vec![0; 64];
        arena[19] = 10; // names
        arena[41] = exits.len() as u64;
        arena[44] = 42; // xtape follows the ten-cell record at cell 32
        append_record(&mut arena, &r);
        for x in exits {
            append_exit(&mut arena, x);
        }
        let target = wire::chain_from(ZERO, &call_x.blocks(1));
        let carry = [ZERO, target, key(&native_dep.chain), [r.seq, r.posted_slot, 0, 0]].concat();
        let (outcome, mut ptr, result) = book.program().test_region(11, [32, 1], &carry, FUEL, arena).unwrap();
        assert_eq!(outcome, SemOutcome::Ok);
        for w in key(&r.chain) {
            assert_eq!(result[2 * ptr as usize], w);
            ptr = result[2 * ptr as usize + 1];
        }
        result[2 * ptr as usize]
    };
    let refund = Crossing::given_back(key(&r.refund_to), r.amount, r.seq);
    assert_eq!(calls(&[val_7, refund]), 0);
    assert_eq!(calls(&[refund_7]), 1);
    assert_eq!(calls(&[]), 1);
    let mut before = Ledger::default();
    before.inbox = r.seq;
    let mut bounced = Batch::new(names().instance(), &before);
    bounced.bounce(ONE, r.amount, key(&r.refund_to), key(&r.payload_hash)).unwrap();
    let (child, _) = bounced.prove_child("open", [42; 32]).unwrap();
    assert_eq!(child.exits, [refund]);
    assert!(!child.claims.is_empty());
    assert!(CustodySpan::new(child, VAULT, names(), &before, vec![r], native_dep.chain, 60).is_err());
    assert_eq!(custody_span_room().activations[18], 256);
}

/// Force-window deposit-only span runs without a committee; a 2-batch folded span carrying both
/// SOL and bridged SPL deposits and exits matches all 32 words of `SettleStatementV3`, fits
/// `custody_span_room`, and rejects ordersKey, nonzero claims, out-of-order records, late slots,
/// unapproved non-deposit spans, altered data roots, and insufficient signers.
#[test]
fn custody_span_checks_force_window_approval_and_refusals() {
    let (book, keys) = span_book_and_keys();
    let one = Signers::new([14; 32]);
    let pre = Ledger::genesis(vec![(ONE, account(&one.vk(), &ZERO))], &[]).unwrap();

    // 1. Deposit-only batch settles through force window (`com == 0`, `acts == nrec`).
    let rec0 = record([0; 32], 0, &ONE, 1_000_000);
    let mut b0 = Batch::new(names().instance(), &pre);
    b0.deposit_back(ONE, rec0.amount, key(&rec0.refund_to)).unwrap();
    let (child0, ledger1) = b0.prove_child("small", [1; 32]).unwrap();
    let force_span = CustodySpan::new(child0.clone(), VAULT, names(), &pre, vec![rec0.clone()], [0; 32], 50).unwrap();
    let s0 = force_span.statement();
    assert_eq!((s0.consumed_to, s0.exits_count, s0.proved_committee_root), (1, 0, [0; 32]));
    let exec0 = book.run(&keys, &force_span).unwrap();
    let got0: Vec<u64> = exec0
        .statement
        .args
        .iter()
        .chain(&exec0.statement.pre_root)
        .chain(&exec0.statement.settled_root)
        .chain(&exec0.statement.outs)
        .copied()
        .collect();
    assert_eq!(got0, s0.to_words());

    // Orders key, nonzero claims, out-of-order seq, bad prev/chain, > MAX_RECORDS, and posted_slot > l1_ref_slot must be rejected.
    for key in [ORDERS_KEY, RIGHTS_KEY, super::super::super::sbpf_closing::FIRST] {
        let mut bad = child0.clone();
        bad.key = key;
        assert!(CustodySpan::new(bad, VAULT, names(), &pre, vec![rec0.clone()], [0; 32], 50).is_err());
    }

    let mut bad_claims = child0.clone();
    bad_claims.claims.push([1, 2, 3, 4]);
    assert!(CustodySpan::new(bad_claims, VAULT, names(), &pre, vec![rec0.clone()], [0; 32], 50).is_err());

    let mut bad_digest = child0.clone();
    bad_digest.proof.statement.outs[1] ^= 1;
    assert!(CustodySpan::new(bad_digest, VAULT, names(), &pre, vec![rec0.clone()], [0; 32], 50).is_err());
    let mut bad_seq = rec0.clone();
    bad_seq.seq = 1;
    assert!(CustodySpan::new(child0.clone(), VAULT, names(), &pre, vec![bad_seq], [0; 32], 50).is_err());
    assert!(CustodySpan::new(child0.clone(), VAULT, names(), &pre, vec![rec0.clone()], [0; 32], 39).is_err());
    assert!(CustodySpan::new(child0.clone(), VAULT, names(), &pre, vec![rec0.clone()], [0x77; 32], 50).is_err());
    let mut bad_chain = rec0.clone();
    bad_chain.chain[0] ^= 1;
    assert!(CustodySpan::new(child0.clone(), VAULT, names(), &pre, vec![bad_chain], [0; 32], 50).is_err());
    assert!(matches!(CustodySpan::new(child0.clone(), VAULT, names(), &pre,
        vec![rec0.clone(); MAX_RECORDS + 1], [0; 32], 50), Err(e) if e.contains("MAX_RECORDS")));

    // `fold_children` edge cases: 0 and 65 rejected; 1 returns child directly; 3 exercises unpaired-child carry.
    assert!(fold_children(&names().instance(), &keys, vec![], 0).is_err());
    assert!(fold_children(&names().instance(), &keys, vec![child0.clone(); MAX_BATCHES + 1], 0).is_err());
    let single = fold_children(&names().instance(), &keys, vec![child0.clone()], 0).unwrap();
    assert_eq!(single.statement().settled_root, child0.statement().settled_root);

    // 2. Two-batch folded span with SOL + bridged SPL deposits and SOL + bridged SPL exits:
    //    refused without committee, accepted with 2-of-3 quorum, all 32 words equal SettleStatementV3.
    let mint_root = key(&MINT);
    let token_asset = l1_asset(&mint_root, DECIMALS);
    let rec1 = record(rec0.chain, 1, &ONE, 500_000);
    let rec2 = token_record(rec1.chain, 2, &ONE, 4_000);
    let mut b1 = Batch::new(names().instance(), &ledger1);
    b1.register_bridge(mint_root, DECIMALS).unwrap();
    b1.deposit_back(ONE, rec1.amount, key(&rec1.refund_to)).unwrap();
    assert!(b1.tokens(ONE, rec2.amount, key(&rec2.refund_to), mint_root, DECIMALS).unwrap());
    let exit_sol = Crossing::value(OUT, 300);
    let exit_tok = Crossing::token_back(OUT, 1_250, DECIMALS, mint_root);
    let tx = tx_of(&[70, 0, 0, 0], &[exit_sol, exit_tok], [ONE].into_iter());
    let mv = Moves { lamports: -305, asset: token_asset, amount: -1_250 };
    let sig = one.sign(0, &b1.leg_digest(&tx, &ONE, &[1, 0, 0, 0], &mv).unwrap()).unwrap();
    b1.transaction(&Transaction {
        salt: [70, 0, 0, 0],
        legs: vec![StepLeg { key: ONE, commitment: [1, 0, 0, 0], moves: mv, auth: Auth::Signed(sig) }],
        exits: vec![exit_sol, exit_tok],
        fee: 5,
        ..Transaction::default()
    })
    .unwrap();
    let (child1, ledger2) = b1.prove_child("open", [2; 32]).unwrap();
    let folded = fold_book().prove_child(&names().instance(), &keys, &[&child0, &child1], [3; 32]).unwrap();
    // Odd-count fold (3 children) exercises the unpaired-child carry branch of `fold_children`.
    let rec3 = record(rec2.chain, 3, &ONE, 10_000);
    let mut b2 = Batch::new(names().instance(), &ledger2);
    b2.deposit_back(ONE, rec3.amount, key(&rec3.refund_to)).unwrap();
    let (child2, ledger3) = b2.prove_child("small", [4; 32]).unwrap();
    let folded3 = fold_children(&names().instance(), &keys, vec![child0.clone(), child1.clone(), child2], 5).unwrap();
    assert_eq!(folded3.statement().settled_root, ledger3.root());
    assert_eq!(folded3.deposits.len(), 4);
    let span2 = CustodySpan::new(folded, VAULT, names(), &pre, vec![rec0, rec1, rec2], [0; 32], 50).unwrap();
    assert!(matches!(book.run(&keys, &span2), Err(StepError::Refused)));

    let members = [21, 22, 23].map(|s| Signers::new([s; 32]));
    let nonce = 4;
    let msg = span2.signs([0; 32], &DATA, nonce);
    let signed = |who: [bool; 3]| Approval {
        threshold: 2,
        members: members
            .iter()
            .zip(who)
            .map(|(k, ok)| (k.vk(), ok.then(|| k.sign(nonce, &msg).unwrap())))
            .collect(),
        nonce,
    };
    let mut large = signed([true, false, true]);
    large.members.resize(9, (members[0].vk(), None));
    assert!(span2.clone().approved([0; 32], DATA, large).is_err());
    let ok = span2.clone().approved([0; 32], DATA, signed([true, false, true])).unwrap();
    let s2 = ok.statement();
    assert_eq!((s2.consumed_to, s2.exits_count, s2.exits_sol_total), (3, 2, 300));
    assert_eq!(
        s2.exits_merkle_root,
        vault::exit_v3_root(
            &HostKeccak256,
            &VAULT,
            &[
                ExitV3 { mint: [0; 32], amount: 300, decimals: 0, recipient: bytes(&OUT), call_hash: [0; 32] },
                ExitV3 { mint: MINT, amount: 1_250, decimals: u64::from(DECIMALS), recipient: bytes(&OUT), call_hash: [0; 32] },
            ],
        )
    );
    let exec = book.run(&keys, &ok).unwrap();
    let got2: Vec<u64> = exec
        .statement
        .args
        .iter()
        .chain(&exec.statement.pre_root)
        .chain(&exec.statement.settled_root)
        .chain(&exec.statement.outs)
        .copied()
        .collect();
    assert_eq!(got2, s2.to_words(), "all 32 public words must match SettleStatementV3");
    let counts = SemTileCounts::of(&exec);
    assert!(counts.fits(&custody_span_room()), "2-batch span counts {:?} must fit custody_span_room", counts.activations);

    // Altered data root or insufficient signers must be refused.
    assert!(book.run(&keys, &span2.clone().approved([0; 32], [99; 32], signed([true, false, true])).unwrap()).is_err());
    assert!(book.run(&keys, &span2.approved([0; 32], DATA, signed([false, false, true])).unwrap()).is_err());
}

/// A forced message that no run answers is a call that goes back: its lamports leave as an exit that names the record, and
/// what is left to show is that it could not run.
#[test]
fn a_message_that_cannot_run_goes_back_and_leaves_a_claim() {
    let record = InboxRecordV3 {
        seq: 0,
        posted_slot: 7,
        mint: [0; 32],
        amount: 9,
        refund_to: [11; 32],
        l2_recipient: [3; 32],
        kind: vault::INBOX_KIND_FORCED_PUBLIC_TX,
        decimals: 0,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[7]),
        chain: [0; 32],
    };
    let mut batch = Batch::new([12; 4], &Ledger::default());
    let salt = dg(&record.payload_hash);
    batch.bounce(dg(&record.l2_recipient), record.amount, dg(&record.refund_to), salt).unwrap();
    assert_eq!(batch.deposits, [span_crossing_of(&record)]);
    assert_eq!(batch.exits, [Crossing::given_back(dg(&record.refund_to), 9, 0)]);
    assert!(matches!(batch.claims(), [crate::solana_squared::step::claims::Claim::Stuck { what, .. }] if *what == salt));
}
