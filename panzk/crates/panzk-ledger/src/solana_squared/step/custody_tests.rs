// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::super::{account, l1_asset};
use super::*;

const VAULT: [u8; 32] = [0x5a; 32];
const CHAIN: Digest = *b"the digest of a configuration of fifty bytes .....";
/// The account of a key of one, and where its exit goes.
const ONE: Root = [404, 4, 4, 4];
const OUT: Root = [909, 9, 9, 9];
/// The root of what a batch publishes.
const DATA: [u8; 32] = [13; 32];

fn names() -> Opening {
    opening(&VAULT, CHAIN)
}

fn record(seq: u64, to: &Root, amount: u64, kind: u32, mint: [u8; 32], decimals: u8) -> InboxRecordV3 {
    InboxRecordV3 {
        seq,
        posted_slot: 40 + seq,
        mint,
        amount,
        refund_to: [0xb0 + seq as u8; 32],
        l2_recipient: bytes(to),
        kind,
        decimals,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[seq as u8; 3]),
        chain: [0; 32],
    }
}

/// A batch that takes in `records` and, where `pays` is not zero, pays that many lamports out of the account of the key `one`.
fn batch(one: &Keys, records: &[InboxRecordV3], pays: u64) -> Closed {
    let ledger = Ledger::genesis(vec![(ONE, account(&one.vk(), &ZERO))], &[]).unwrap();
    let mut b = Batch::new(names().instance(), &ledger);
    for r in records {
        let x = crossing_of(r);
        if x.is_token() {
            b.tokens(x.to, x.n, key(&r.refund_to), key(&r.mint), r.decimals).unwrap();
        } else {
            b.deposit_back(x.to, x.n, key(&r.refund_to)).unwrap();
        }
    }
    if pays != 0 {
        let (salt, fee) = ([70, 0, 0, 0], 5);
        let exits = vec![Crossing::value(OUT, pays)];
        let tx = tx_of(&salt, &exits, [ONE].into_iter());
        let moves = Moves::lamports(-((pays + fee) as i64));
        let sig = one.sign(0, &b.leg_digest(&tx, &ONE, &[1, 0, 0, 0], &moves).unwrap()).unwrap();
        let legs = vec![StepLeg { key: ONE, commitment: [1, 0, 0, 0], moves, auth: Auth::Signed(sig) }];
        b.transaction(&Transaction { salt, legs, exits, fee, ..Transaction::default() }).unwrap();
    }
    Closed::of(b, names(), &[]).unwrap()
}

/// The words Lean has for the vault's tags and the settler's name are those bytes.
#[test]
fn the_tags_are_the_vaults() {
    let le = |b: &[u8; 8]| u64::from_le_bytes(*b);
    assert_eq!(le(vault::INBOX_LINK_TAG_V3), 0x314b4e4c49515353);
    assert_eq!(le(vault::EXIT_LEAF_TAG_V3), 0x3354495845515353);
    assert_eq!(le(vault::EXIT_NODE_TAG_V3), 0x33444f4e45515353);
    assert_eq!(settler(), [0x7469786520515353, 0x656f6877206f7420, 0x7474657320726576, 0x736968742064656c]);
}

#[test]
fn linked_custody_input_checks() {
    let mut r = record(0, &ONE, 123, 3, [0; 32], 255);
    assert_eq!(crossing_of(&r).kind, wire::VALUE);
    for byte in 0..32 {
        r.mint = [0; 32];
        r.mint[byte] = 0x80;
        let x = crossing_of(&r);
        assert_eq!(x.kind, wire::token_kind(255));
        assert_eq!(x.data, carried(&key(&r.refund_to), &key(&r.mint)));
    }
    let one = Keys::new([14; 32]);
    let mut ledger = Ledger::genesis(vec![(ONE, account(&one.vk(), &ZERO))], &[]).unwrap();
    ledger.inbox = 7;
    let mut b = Batch::new(names().instance(), &ledger);
    let mut rs = [record(7, &ONE, 1_000, 0, [0; 32], 0), record(8, &ONE, 2_000, 0, [0; 32], 0)];
    for entry in &mut rs {
        entry.posted_slot = 50;
        b.deposit_back(ONE, entry.amount, key(&entry.refund_to)).unwrap();
    }
    let closed = Closed::of(b, names(), &[]).unwrap();
    assert!(Custody::new(closed.clone(), VAULT, rs.to_vec(), [0; 32], 50).is_ok());
    assert!(Custody::new(closed.clone(), VAULT, rs.to_vec(), [0; 32], 49).is_err());
    rs[1].seq = 7;
    assert!(Custody::new(closed, VAULT, rs.to_vec(), [0; 32], u64::MAX).is_err());
}

/// Entries alone, through the force window: the run's words are the statement that the vault's functions make, with its chain over the records and no tree.
#[test]
fn entries_alone_are_the_vaults_statement() {
    let one = Keys::new([14; 32]);
    let records = [record(0, &ONE, 1_000_000, 0, [0; 32], 0), record(1, &ONE, 7, 3, [0; 32], 0), record(2, &[5; 4], 9, 1, [0; 32], 0)];
    let c = Custody::new(batch(&one, &records, 0), VAULT, records.to_vec(), [0; 32], 50).unwrap();
    let s = c.statement();
    assert_eq!((s.consumed_to, s.exits_count, s.exits_merkle_root, s.proved_committee_root), (3, 0, [0; 32], [0; 32]));
    assert_ne!(s.consumed_inbox_chain, [0; 32]);
    c.run().unwrap();
    // A record posted after the slot, another's number, another chain before: no statement, or another one.
    assert!(Custody::new(batch(&one, &records, 0), VAULT, records.to_vec(), [0; 32], 41).is_err());
    let other = Custody::new(batch(&one, &records, 0), VAULT, records.to_vec(), [1; 32], 50).unwrap();
    assert_ne!(other.statement().consumed_inbox_chain, s.consumed_inbox_chain);
    other.run().unwrap();
}

/// A batch with an action that is no entry does not settle through the force window, and does with its committee's word.
#[test]
fn an_exit_needs_the_committee() {
    let one = Keys::new([14; 32]);
    let records = [record(0, &ONE, 1_000_000, 0, [0; 32], 0)];
    let c = Custody::new(batch(&one, &records, 300), VAULT, records.to_vec(), [0; 32], 50).unwrap();
    assert!(matches!(c.run(), Err(StepError::Refused)));
    let members = [21, 22, 23].map(|n| Keys::new([n; 32]));
    let (rotation, nonce) = ([0; 32], 4);
    let m = c.signs(rotation, &DATA, nonce);
    let signed = |who: [bool; 3]| Approval {
        threshold: 2,
        members: members.iter().zip(who).map(|(k, signs)| (k.vk(), signs.then(|| k.sign(nonce, &m).unwrap()))).collect(),
        nonce,
    };
    let ok = c.clone().approved(rotation, DATA, signed([true, false, true])).unwrap();
    let s = ok.statement();
    assert_eq!((s.exits_count, s.exits_sol_total, s.consumed_to), (1, 300, 1));
    assert_eq!(s.exits_merkle_root, vault::exit_v3_root(&HostKeccak256, &VAULT, &[leaf_of(&Crossing::value(OUT, 300))]));
    assert_ne!(s.proved_committee_root, [0; 32]);
    ok.run().unwrap();
    // One member is not two, and what they signed is of this successor and of this data.
    assert!(c.clone().approved(rotation, [14; 32], signed([true, true, true])).unwrap().run().is_err());
    assert!(c.clone().approved(rotation, DATA, signed([false, false, true])).unwrap().run().is_err());
    assert!(c.clone().approved([7; 32], DATA, signed([true, true, true])).unwrap().run().is_err());
}

/// Tokens of a registered mint stay with the account, so their record has no leaf. What a transaction sends up has one, with the mint and the decimals, and as many.
#[test]
fn tokens_of_a_registered_mint_stay_and_leave_by_a_leaf_with_their_mint() {
    let one = Keys::new([14; 32]);
    let (mint, records) = ([0xcc; 32], [record(0, &ONE, 1_000, 0, [0; 32], 0), record(1, &ONE, 55, 0, [0xcc; 32], 6)]);
    let ledger = Ledger::genesis_of(vec![(ONE, account(&one.vk(), &ZERO))], &[], &[], &[(key(&mint), 6)]).unwrap();
    let sends = |n: u64| {
        let mut b = Batch::new(names().instance(), &ledger);
        b.deposit_back(ONE, 1_000, key(&records[0].refund_to)).unwrap();
        assert!(b.tokens(ONE, 55, key(&records[1].refund_to), key(&mint), 6).unwrap());
        if n != 0 {
            let (salt, exits) = ([71, 0, 0, 0], vec![Crossing::token_back(OUT, n, 6, key(&mint))]);
            let moves = Moves { lamports: 0, asset: l1_asset(&key(&mint), 6), amount: -(n as i64) };
            let sig = one.sign(0, &b.leg_digest(&tx_of(&salt, &exits, [ONE].into_iter()), &ONE, &[1, 0, 0, 0], &moves).unwrap()).unwrap();
            let legs = vec![StepLeg { key: ONE, commitment: [1, 0, 0, 0], moves, auth: Auth::Signed(sig) }];
            b.transaction(&Transaction { salt, legs, exits, ..Transaction::default() }).unwrap();
        }
        Custody::new(Closed::of(b, names(), &[]).unwrap(), VAULT, records.to_vec(), [9; 32], 50).unwrap()
    };
    let stays = sends(0);
    assert_eq!((stays.statement().consumed_to, stays.statement().exits_count, stays.statement().exits_merkle_root), (2, 0, [0; 32]));
    stays.run().unwrap();

    let c = sends(30);
    let member = Keys::new([21; 32]);
    let m = c.signs([0; 32], &DATA, 4);
    let ok = c.approved([0; 32], DATA, Approval { threshold: 1, members: vec![(member.vk(), Some(member.sign(4, &m).unwrap()))], nonce: 4 }).unwrap();
    let s = ok.statement();
    let leaf = ExitV3 { mint, amount: 30, decimals: 6, recipient: bytes(&OUT), call_hash: [0; 32] };
    assert_eq!((s.exits_count, s.exits_sol_total, s.exits_merkle_root), (1, 0, vault::exit_v3_root(&HostKeccak256, &VAULT, &[leaf])));
    ok.run().unwrap();
}

/// Tokens go back: the entry is a record with a mint, and its leaf has the mint and the decimals.
#[test]
fn tokens_go_back_by_a_leaf_with_their_mint() {
    let one = Keys::new([14; 32]);
    let records = [record(0, &ONE, 55, 0, [0xcc; 32], 6)];
    let c = Custody::new(batch(&one, &records, 0), VAULT, records.to_vec(), [9; 32], 50).unwrap();
    let s = c.statement();
    assert_eq!((s.exits_count, s.exits_sol_total), (1, 0));
    let leaf = ExitV3 { mint: [0xcc; 32], amount: 55, decimals: 6, recipient: records[0].refund_to, call_hash: [0; 32] };
    assert_eq!(s.exits_merkle_root, vault::exit_v3_root(&HostKeccak256, &VAULT, &[leaf]));
    c.run().unwrap();
}
