// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::solana_squared::{
    Account,
    flow_admit::FLOW_ADMIT_MAX_LOTS,
    flow_curve::{FlowKeyDeal, FlowOrderSpec, sum_flow_batch},
    flow_keeper::FlowLadder,
    step::{account, closing::descriptor},
};

const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const SLOT: u64 = 19;
const SEQ: u64 = 42;
const EPOCH: u64 = 7;
const ASSET: u64 = 7;
const CASH: Root = [8; 4];
const VENUE: Root = [9; 4];
const INST: Root = [12; 4];

fn note(asset: u64, n: u8) -> Owned {
    let (key, guard) = ([n; 32], [n + 1; 32]);
    let note = DrgPool5Note::standard(note_asset(asset), 60_000, owner_of(&key, &guard), [n; 24]);
    Owned { note, key, guard }
}

fn ledger(notes: &Shielded, amm: &PoolKey, pool: &Pool) -> Ledger {
    let funded = |vk: Digest, com: Root, tokens: u64| {
        let Account::Vk(mut a) = account(&short(&vk), &com) else { unreachable!() };
        a.port = vec![(NATIVE, 0), (ASSET, i128::from(tokens))];
        Account::Vk(a)
    };
    let genesis = Ledger::genesis(vec![
        (CASH, funded(notes.key.digest(), notes.commitment(), 60_000)),
        (VENUE, funded(amm.digest(), pool.commitment(), pool.tokens)),
    ], &[]).unwrap();
    let mut b = Batch::new(INST, &genesis);
    b.deposit(CASH, 60_000).unwrap();
    b.deposit(VENUE, pool.lamports).unwrap();
    let mut l = b.ledger().clone();
    l.slot = SLOT;
    l
}

fn collect(
    w: &Witness, key: &OrderKey, notes: &Shielded, old: &Ledger, ledger: &Ledger, cap: &KeeperFillCap, clear: FlowClear,
) {
    let mut step = Batch::new(INST, ledger);
    step.tick();
    let ledger = step.ledger();
    let account = ledger.get(&CASH).unwrap().as_vk().unwrap();
    assert_eq!(account.commitment, wide(&w.after));
    assert_eq!(account.vk, wide(&w.prior.vk));
    assert_eq!(account.nonce, w.prior.place.nonce + 1);
    let terms = SelfTerms { money: note_asset(NATIVE), goods: note_asset(ASSET), venue: flow_venue(&notes.key), clear };
    let binding = flow_self_settle_binding(&notes.scope());
    let ([escrow_cm, money, goods], amounts, proof) = terms.prove(cap, &binding, PROFILE, [85; 32]).unwrap();
    let salt = [account.nonce, u64::from_le_bytes(*b"ssq-self"), 0, 0];
    let (settled, _, machine) = terms.prove_machine(cap, &binding, [92; 32]).unwrap();
    assert_eq!(settled, [escrow_cm, money, goods]);
    terms.check_machine(&settled, &binding, &machine).unwrap();
    assert!(terms.check_machine(&[escrow_cm, goods, money], &binding, &machine).is_err());
    let payment = FlowSelfSettle { escrow_cm, notes: [money, goods], amounts, proof: Proven::Here(proof), salt };
    assert!(w.collection(key, notes, old, payment.clone(), PROFILE).is_err());
    // An unchanged nonce and slot with a different committed predecessor.
    let mut stale = account.clone();
    stale.commitment = wide(&w.before);
    let cash = stale.port[0].1 as u64;
    stale.port[0].1 = 0;
    let stale_ledger = Ledger::genesis(vec![(CASH, Account::Vk(stale))], &[]).unwrap();
    let mut deposited = Batch::new(INST, &stale_ledger);
    deposited.deposit(CASH, cash).unwrap();
    let mut prior = deposited.ledger().clone();
    prior.slot = ledger.slot;
    assert!(w.collection(key, notes, &prior, payment.clone(), PROFILE).is_err());
    let mut recursive = payment.clone();
    recursive.proof = machine;
    assert!(w.collection(key, notes, ledger, recursive, PROFILE).is_err());
    let (tx, made) = w.collection(key, notes, ledger, payment.clone(), PROFILE).unwrap();
    let st = notes.statement(ledger, &tx.digest(), &made.after.commitment(), [0, 0]).unwrap();
    let apply = |leg: &ShieldedLeg| notes.verify_and_follow(leg, &st, &Book::default(), PROFILE);
    let taken = apply(&made.leg).unwrap();
    assert_eq!(taken.notes(), notes.notes() + 2);
    assert!(taken.find(&money).is_some() && taken.find(&goods).is_some());
    assert_eq!(taken.pending().len(), notes.pending().len() - 1);
    assert!(!taken.pending().contains_key(&escrow_cm));
    assert!(taken.self_settled(payment, SLOT + 2).is_err());
    let mut changed = made.leg;
    let Op::FlowSelfSettle(s) = &mut changed.op else { unreachable!() };
    s.notes.swap(0, 1);
    assert!(apply(&changed).is_err());
    step.transaction(&tx).unwrap();
    step.run().unwrap();
    assert_eq!(step.ledger().get(&CASH).unwrap().as_vk().unwrap().commitment, wide(&taken.commitment()));
}

#[test]
fn orders_clear_and_collect() {
    // Three buy lots against two sell lots at tick zero. The two grains
    // left by the lower candidate cross at the public pool (as in Lean's
    // FlowClear.Controls). Both owners explicitly consent to a pair.
    let key = ShieldedKey { asset: ASSET, pool: wide(&VENUE), slack: [0; 2], floor: 1, epoch_slots: 10, out: None };
    let rate = fission::Rate { parts: 0, cap: 0 };
    let amm = PoolKey { terms: fission::Terms { fee: rate, transfer: rate }, asset: ASSET };
    let pool = Pool { lamports: 1_000_000, tokens: 2_000_000, fees: 0, withheld: 0 };
    let terms = AdmitStatement {
        venue: flow_venue(&key), money: note_asset(NATIVE), goods: note_asset(ASSET),
        ladder: FlowLadder { base: 20, step: 1, size: 100 }, most: FLOW_ADMIT_MAX_LOTS,
    };
    let (buyer, seller) = (note(NATIVE, 25), note(ASSET, 33));
    let notes = Shielded::new(key, INST, CASH, 0)
        .shield(vec![buyer.note, seller.note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let l = ledger(&notes, &amm, &pool);
    let deal = FlowKeyDeal::deal_seeded([8; 32], 4, 3, SEQ - 1, 2).unwrap();
    let checks = FlowShareKeys::deal(&deal, SEQ - 1, 2).unwrap();
    let make = |owned, side, lot_qty, seed| fixture::order(&notes, owned, &deal.epoch_key, terms,
        FlowOrderSpec { side, lot_qty, limit_tick: 0 }, FlowOrderCrowd::TradeNow, SLOT, seed);
    let (buy, a, cap) = make(&buyer, FlowSide::Buy, 3, 12);
    let (sell, b, _) = make(&seller, FlowSide::Sell, 2, 17);
    let sum = sum_flow_batch(&[a.0.clone(), b.0.clone()]);
    let orders = [a, b];
    let (shares, proofs): (Vec<_>, Vec<_>) = [0usize, 2, 3].into_iter().map(|i| {
        let seat = &deal.seat_secrets[i];
        let prover = seat.share_prover(checks.first, checks.slots).unwrap();
        let share = seat.partial_decrypt_in_slot(&prover, &sum, SEQ).unwrap();
        let proof = seat.prove_share(&prover, &sum, &share).unwrap();
        (share, proof)
    }).unzip();
    let installed = checks.epoch_ref(EPOCH, &deal.epoch_key);
    let input = OpeningInputs {
        seq: SEQ, epoch: EPOCH, installed, key: &deal.epoch_key, checks: &checks,
        terms, profile: PROFILE, orders: &orders, shares: &shares, proofs: &proofs,
    };
    let demand = reconstruct_excess_demand(input.key, &sum, SEQ, &shares).unwrap();
    let clear = FlowClear::clearings(&terms.ladder, &demand)[0];
    assert_eq!((clear.tick, clear.k_buy, clear.k_sell), (0, 170, 256));
    let ask = flow_ask(&clear, clear.bought(&demand), clear.sold(&demand)).unwrap().unwrap();
    let (pool_out, _) = fission::run(&amm, &pool, &[ask]).unwrap();
    assert_eq!(pool_out.paid, [99]);
    let paid = FlowPaid::waiting(clear, &demand, Some(99), vec![buy.spend.made[0], sell.spend.made[0]]).unwrap();
    let batch = FlowBatch { orders: vec![], waiting: vec![buy, sell], paid };
    let prepared = prepare(&notes, batch.clone(), SLOT, input).unwrap();
    let made = prepared.made();
    assert_eq!(made.moved, [-14901, -200]);
    assert_eq!(made.after.reserve(), [59, 0]);
    assert_eq!(made.after.notes(), notes.notes() + 2);
    assert_eq!(made.after.pending().len(), 2);
    assert!(notes.pending().is_empty());
    // Use the real successor as the next prior. Check the complete packed
    // table (byte ordering, both clearings, zero padding and the D50 root).
    let at = ORDERS + 2 * ORDER;
    let mut table = vec![0; 2 * (at + 2 * PENDING)];
    put_pending(&mut table, at, made.after.view());
    assert_eq!(table[63], 2);
    let leaves = made.after.view().pending_leaves();
    assert_eq!(table[64..71], digest50_to_words(&pending_root(&leaves).unwrap()));
    assert_eq!(table[71], 0);
    let mut escrows = [batch.waiting[0].spend.made[0], batch.waiting[1].spend.made[0]];
    escrows.sort();
    for (i, escrow) in escrows.iter().enumerate() {
        let p = 2 * (at + i * PENDING);
        assert_eq!(table[p..p+4], words(escrow));
        assert_eq!(table[p+4..p+10], [0, 20, 100, 170, 256, 0]);
    }
    assert_eq!(notes.follow(&made.leg.op, &made.leg.routed, SLOT).unwrap().view().to_bytes(), made.after.view().to_bytes());
    for o in &batch.waiting {
        let [escrow, change, fee] = o.spend.made;
        assert_eq!(made.after.shown_pending(&escrow).unwrap().0, clear);
        assert!(made.after.find(&change).is_some());
        assert!(made.after.find(&fee).is_none() && made.after.find(&escrow).is_none());
    }

    let leg = |key, commitment, [lamports, amount]: [i64; 2]| StepLeg {
        key, commitment, moves: Moves { lamports, asset: ASSET, amount }, auth: Auth::Claimed,
    };
    let tx = Transaction {
        salt: [SEQ, u64::from_le_bytes(*b"ssq-flow"), 0, 0], fee: 15_000,
        legs: vec![leg(CASH, made.after.commitment(), made.moved), leg(VENUE, pool_out.after.commitment(), pool_out.gained)],
        ..Transaction::default()
    };
    let mut step = Batch::new(INST, &l);
    step.transaction(&tx).unwrap();
    let execution = step.run().unwrap();
    assert_eq!(step.claims().len(), 2);
    assert_ne!(execution.statement.outs[1..5], ZERO);
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm"));
    let small = descriptor(&dir.join("verifier"), "pool5").unwrap();
    let settlement = descriptor(&dir.join("verifier"), "flow_self_settle").unwrap();
    let mut w = prepared.witness(&l, &tx, &amm, &pool, &small, &settlement).unwrap();
    assert!(std::ptr::eq(prepared.public_evidence(), w.public_evidence()));
    public::check_retained(w.public_evidence(), notes.scope(), input);
    assert_eq!(w.after, made.after.commitment());
    w.prior.check_accounts(l.root(), l.inbox, w.pool_data).unwrap();
    assert_eq!(w.prior.place.key, CASH);
    assert_eq!(w.prior.venue, VENUE);
    assert_eq!(w.prior.pool_before, pool.commitment());
    assert_eq!(w.prior.pool_vk, short(&amm.digest()));
    assert_eq!(w.prior.rates, [0; 4]);
    assert_eq!(w.prior.seq, SEQ);
    assert_eq!(w.prior.epoch_ref, words(&installed));
    // Layout and binding only. No approval or span proof is assumed.
    let mut joint = [0u8; dsig_solana_wire::kept::joint::INPUT];
    joint[..8].copy_from_slice(b"SSQJNT01");
    joint[8..40].fill(1);
    joint[40..72].copy_from_slice(&bytes(&l.root()));
    joint[72..104].copy_from_slice(&bytes(&step.ledger().root()));
    joint[272..280].copy_from_slice(&SEQ.to_le_bytes());
    joint[280..288].copy_from_slice(&(SEQ + 1).to_le_bytes());
    joint[424..456].copy_from_slice(&bytes(&INST));
    joint[456..464].copy_from_slice(&EPOCH.to_le_bytes());
    joint[536] = 2;
    joint[544..576].copy_from_slice(&installed);
    joint[576..].fill(4);
    let public = dsig_solana_wire::kept::joint::Opening::read(&joint).unwrap().public_words(&HostKeccak256);
    let fields = w.prior.joint(&joint, &public).unwrap();
    assert_eq!(fields.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>(), joint[264..]);
    for i in [272, 280, 424, 456, 536, 544, 576] {
        let mut bad = joint;
        bad[i] ^= 1;
        assert!(w.prior.joint(&bad, &public).is_err());
    }
    for field in [1, 2, 20, 24, 35] {
        let mut wrong = w.prior.clone();
        match field {
            1 => wrong.seq -= 1,
            2 => wrong.seq += 1,
            20 => wrong.place.inst[0] ^= 1,
            24 => wrong.epoch ^= 1,
            _ => wrong.epoch_ref[0] ^= 1,
        }
        assert!(wrong.joint(&joint, &public).is_err());
    }
    let mut prior = w.prior.clone();
    prior.rates[0] ^= 1;
    assert!(prior.check_accounts(l.root(), l.inbox, w.pool_data).is_err());
    let mut prior = w.prior.clone();
    prior.account_opening[8] ^= 1;
    assert!(prior.check_accounts(l.root(), l.inbox, w.pool_data).is_err());
    let mut prior = w.prior.clone();
    prior.pool_opening[140] ^= 1;
    assert!(prior.check_accounts(l.root(), l.inbox, w.pool_data).is_err());
    assert_eq!(w.outs[0..3], [4, (-14901i64) as u64, (-200i64) as u64]);
    assert_eq!(w.outs[3..7], tx.digest());
    assert_eq!(w.outs[7..9], [0, SLOT]);
    assert_eq!(w.outs[9..13], CASH);
    assert_eq!(w.outs[13..17], INST);
    assert_eq!(w.outs[17..], words(&installed));
    assert_eq!(w.digest, chain(&batch.waiting.iter().flat_map(|o|
        [words(&o.spend.made[0]), words(&o.ciphertext), words(&o.spend.made[2])]).collect::<Vec<_>>()));
    assert_eq!(w.arena[48..52], [0, 0, EPOCH, SEQ]);
    assert_eq!(w.arena[60..64], [0, 1, 99, 0]);
    let mut raw = std::fs::read(dir.join("pool5_flow_orders.semstate")).unwrap();
    use sha2::{Digest as _, Sha256};
    const SHA: Hash = [
        0x28, 0x09, 0x37, 0xd1, 0x96, 0xd2, 0x39, 0xaa, 0x18, 0xe1, 0x27, 0x54, 0x23, 0x30, 0x94, 0x3f,
        0xaa, 0x5b, 0x0a, 0x7c, 0x80, 0x44, 0xc4, 0x85, 0x02, 0x3c, 0x32, 0xff, 0xc1, 0x41, 0x7c, 0x7f,
    ];
    assert_eq!(Sha256::digest(&raw)[..], SHA);
    let book = OrderBook::load(&raw).unwrap();
    assert_eq!(book.0.book_digest(), &OrderBook::DIGEST);
    raw[408] ^= 1;
    assert!(OrderBook::load(&raw).is_err());
    let order_key = OrderKey::new(&key, &small, &settlement).unwrap();
    assert_eq!(small.digest(), [3731735714965713502, 13889156757731158735, 11430337069045416060, 3457310022116655125]);
    assert_eq!(settlement.digest(), [12459678442559242833, 15532659270536301502, 11461026867431774582, 12738480707096362311]);
    assert!(OrderKey::new(&key, &small, &small).is_err());
    assert_eq!(w.terms, order_key.terms());
    let start = std::time::Instant::now();
    // Independently fixed room for this deterministic pair, never a
    // registration for arbitrary batches.
    let counts = SemTileCounts {
        activations: vec![2, 36120, 314, 1962, 4, 13790, 271534, 958, 6, 2, 1, 2],
        arena_words: 2_901_678, hash_ops: 12,
    };
    assert_eq!(SemTileCounts::of(&w.execute_orders(book).unwrap()), counts);
    eprintln!("two verified Flow orders in {:?}: {counts:?}", start.elapsed());
    let mut short_room = counts.clone();
    short_room.activations[9] -= 1;
    assert!(w.prove_orders(book, &short_room, [62; 32]).is_err());
    let start = std::time::Instant::now();
    w.terms[0] ^= 1;
    assert!(w.execute_orders(book).is_err());
    w.terms[0] ^= 1;
    eprintln!("changed terms refused in {:?}", start.elapsed());
    let start = std::time::Instant::now();
    w.before[0] ^= 1;
    assert!(w.execute_orders(book).is_err());
    w.before[0] ^= 1;
    eprintln!("changed predecessor refused in {:?}", start.elapsed());
    w.arena[2 * (ORDERS + 2)] ^= 1;
    assert!(w.execute_orders(book).is_err());

    w.arena[2 * (ORDERS + 2)] ^= 1;

    let mut other = tx.clone();
    other.legs[1].moves.lamports += 1;
    assert!(prepared.witness(&l, &other, &amm, &pool, &small, &settlement).is_err());
    other = tx.clone();
    other.salt[0] += 1;
    assert!(prepared.witness(&l, &other, &amm, &pool, &small, &settlement).is_err());
    other = tx.clone();
    other.legs.pop();
    assert!(prepared.witness(&l, &other, &amm, &pool, &small, &settlement).is_err());
    assert!(prepared.witness(step.ledger(), &tx, &amm, &pool, &small, &settlement).is_err());
    let mut wrong = installed;
    wrong[8] ^= 1;
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { installed: wrong, ..input }).is_err());
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { epoch: EPOCH + 1, ..input }).is_err());
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { seq: SEQ - 1, ..input }).is_err());
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { proofs: &[], ..input }).is_err());
    let mut reversed = proofs.clone();
    reversed.swap(1, 2);
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { proofs: &reversed, ..input }).is_err());
    let mut changed = shares.clone();
    changed[0].signature[0] ^= 1;
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { shares: &changed, ..input }).is_err());
    let mut changed = orders.clone();
    changed.swap(0, 1);
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { orders: &changed, ..input }).is_err());
    changed.swap(0, 1);
    changed[0].1 = FlowOrderCrowd::Private;
    assert!(prepare(&notes, batch.clone(), SLOT, OpeningInputs { orders: &changed, ..input }).is_err());
    changed[0].1 = FlowOrderCrowd::TradeNow;
    changed[0].2.digest[0] ^= 1;
    assert!(checked::deferring(|| prepare(&notes, batch.clone(), SLOT, OpeningInputs { orders: &changed, ..input })).unwrap().is_err());
    let mut changed = batch.clone();
    changed.waiting[0].spend.made[2][0] ^= 1;
    assert!(prepare(&notes, changed, SLOT, input).is_err());
    assert!(prepare(&made.after, batch.clone(), SLOT, input).is_err());
    // The legacy receiver must still refuse Machine even with the real opening.
    assert!(batch.check(&key, &notes.scope(), PROFILE, Some(prepared.opened())).is_err());
    collect(&w, &order_key, &made.after, &l, step.ledger(), &cap, clear);

    let pins = ParentInputs {
        notes: &notes, ledger: &l, tx: &tx, amm: &amm, pool: &pool, small: &small, settlement: &settlement,
        opening: input, joint: &joint, public: &public,
    };
    let mut shifted = public;
    shifted[7] ^= 1;
    assert!(prepared.parent_inputs(ParentInputs { public: &shifted, ..pins }).is_err());
    assert!(prepared.parent_inputs(ParentInputs { notes: &made.after, ..pins }).is_err());
    let mut reversed = orders.clone();
    reversed.swap(0, 1);
    let different = OpeningInputs { orders: &reversed, ..input };
    assert!(prepared.parent_inputs(ParentInputs { opening: different, ..pins }).is_err());
    let mut wrong = shares.clone();
    wrong[0].signature[0] ^= 1;
    let different = OpeningInputs { shares: &wrong, ..input };
    assert!(prepared.parent_inputs(ParentInputs { opening: different, ..pins }).is_err());

    // Inspect the exact table of this one successful proof. The parent
    // replays the proposed transaction and both account paths separately.
    let start = std::time::Instant::now();
    let mut result = prepared.prove_parent(pins, book, [63; 32]).unwrap();
    eprintln!("verified Flow order parent in {:?}, {} proof bytes", start.elapsed(), result.proof().proof.to_bytes().len());
    assert!(std::ptr::eq(prepared.public_evidence(), result.public_evidence()));
    assert_eq!(result.prior().account_opening, w.prior.account_opening);
    assert_eq!(result.prior().pool_opening, w.prior.pool_opening);
    result.prior().check_accounts(l.root(), l.inbox, pool.words()).unwrap();
    assert_eq!(result.joint(), &fields);
    parent::check_projection(&mut result, &w);
    write_parent(&result, &counts);
    let mut proof = result.proof().clone();
    let verify = |pre, digest| order_key.verify(book, &counts, pre, digest, &proof);
    verify(notes.commitment(), prepared.digest()).unwrap();
    assert!(verify(w.after, prepared.digest()).is_err());
    assert!(verify(notes.commitment(), w.after).is_err());
    assert!(order_key.verify(book, &short_room, notes.commitment(), prepared.digest(), &proof).is_err());
    proof.proof.opening.commitment.root[0] ^= 1;
    assert!(order_key.verify(book, &counts, notes.commitment(), prepared.digest(), &proof).is_err());
}

// A private capture of this synthetic pair for the Lean parent reader.
// Never export the full table. Use fresh files to refuse stale captures.
fn write_parent(result: &OrderParent, counts: &SemTileCounts) {
    use std::io::{self, BufWriter, Write};
    let dir = std::env::var_os("FLOW_ORDER_PARENT_DIR").map(std::path::PathBuf::from);
    let stream = |name: &str| -> Box<dyn Write> {
        match &dir {
            None => Box::new(io::sink()),
            Some(d) => Box::new(BufWriter::new(std::fs::File::create_new(d.join(name)).unwrap())),
        }
    };
    let mut orders = stream("orders.bin");
    let mut table = stream("table.bin");
    let mut header = Vec::new();
    result.write_projection(&mut orders, &mut table, &mut header).unwrap();
    orders.flush().unwrap();
    table.flush().unwrap();
    assert_eq!(header.len(), 472);
    let fields: Vec<_> = header.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
    assert_eq!(&header[..48], &OrderBook::DIGEST);
    assert_eq!(fields[6..8], [31, 12]);
    assert_eq!(header[64..216], result.proof().statement.to_bytes());
    assert_eq!(fields[27..45], [12, 1, 16, 9, 11, 2, 14, 19, 10, 3, 1, 0, 1, 22, 4, u64::MAX, 0, 1]);
    assert!(fields[45..57].iter().copied().eq(counts.activations.iter().map(|&n| n as u64)));
    assert_eq!(fields[57..], [counts.arena_words as u64, counts.hash_ops as u64]);
    let mut statement = stream("statement.bin");
    statement.write_all(&header).unwrap();
    statement.flush().unwrap();
}
