// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tokens in the queue of a vault that settles by proofs, from the deposit to the claim, on the emitted program and the token programs. The ledger bridges lamports alone: whoever sends it a
//! mint has it back in the batch that comes to the entry, and the entries behind it are taken in.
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

fn holding(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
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

#[test]
fn tokens_in_the_queue_go_back_and_the_queue_goes_on() {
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
    let m = &mut made.manifest;
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    let p = p.clone();
    // Nothing here calls the verifier, whose account has only to be a program's.
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();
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
