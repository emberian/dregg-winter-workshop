// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders from another chain, filled and expired (Lean `SolanaLift.Vault.OrderFill`).
use super::*;
use dsig_solana_wire::vault_order::{EXPIRE, EXPIRED, FILL, FILLED, INVOICE, Invoice, MAGIC, Order, Outcome, TERMS, scope};

pub const GENESIS: [u8; 32] = [4; 32];
pub const AMOUNT: u64 = 5_000_000;
pub const EXPIRY: u64 = 1_000;
pub const PAYEE: [u8; 20] = [22; 20];

pub fn invoice(b: &Both) -> Invoice {
    let mut to = [0; 50];
    to[..32].fill(9);
    Invoice { scope: scope(&H, PROGRAM.as_array(), &GENESIS, b.vault.as_array()), amount: AMOUNT, to, back: [10; 32] }
}

pub fn terms(i: &Invoice) -> [u8; TERMS] {
    let mut t = [5; TERMS];
    t[32..64].copy_from_slice(&i.scope);
    t[96..128].fill(0);
    t[144..176].fill(0);
    t[176..192].copy_from_slice(&u128::from(i.amount).to_be_bytes());
    t[192..224].copy_from_slice(&i.pin(&H));
    t[256..288].copy_from_slice(&i.pin(&H));
    t[288..296].copy_from_slice(&EXPIRY.to_be_bytes());
    t
}

pub fn record(b: &Both, t: &[u8]) -> Address {
    at(&[MAGIC, &Order::parse(&H, t, &invoice(b).scope).unwrap().intent_id])
}

pub fn fill(b: &mut Both, t: &[u8; TERMS], i: &[u8; INVOICE], payee: &[u8]) -> Result<u64, Option<u64>> {
    let deposit = at(&[v::DEPOSIT_SEED, b.vault.as_ref(), &b.get(&b.vault).data[v::V_DEPOSITS..v::V_CHAIN]]);
    // A record for terms that are no order is at an address that nobody makes one at.
    let record = Order::parse(&H, t, &invoice(b).scope).map_or(Address::new_from_array([77; 32]), |o| at(&[MAGIC, &o.intent_id]));
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(deposit), ro(SYSTEM), rw(record)];
    b.send(&[], accounts, [&[FILL][..], &GENESIS, t, i, payee].concat(), &[])
}

fn expire(b: &mut Both, t: &[u8; TERMS]) -> Result<u64, Option<u64>> {
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), ro(SYSTEM), rw(record(b, t))];
    b.send(&[], accounts, [&[EXPIRE][..], &GENESIS, t].concat(), &[])
}

#[test]
fn a_fill_is_the_deposit_and_the_one_record() {
    let mut b = Both::new();
    let i = invoice(&b);
    let t = terms(&i);
    fill(&mut b, &t, &i.encode(), &PAYEE).unwrap();
    let order = Order::parse(&H, &t, &i.scope).unwrap();
    let out = Outcome::decode(&order, &b.get(&record(&b, &t)).data).unwrap();
    assert_eq!((out.kind, out.timestamp, out.payer, out.payee), (FILLED, 1_000, *b.payer.pubkey().as_array(), PAYEE));
    let vault = b.get(&b.vault);
    assert_eq!((word(&vault.data, v::V_DEPOSITS), word(&vault.data, v::V_DEPOSITED), vault.lamports), (1, AMOUNT, 50_000_000 + AMOUNT));
    let entry = b.get(&at(&[v::DEPOSIT_SEED, b.vault.as_ref(), &0u64.to_le_bytes()])).data;
    assert_eq!((&entry[v::D_TO..v::D_CHAIN], &entry[v::D_BACK..v::D_PAYER]), (&i.to[..], &i.back[..]));
    // A second solver, or the first again, and an expiry: the order has its record.
    assert_eq!(fill(&mut b, &t, &i.encode(), &[23; 20]), Err(Some(22)));
    b.clock(200, 1_001);
    assert_eq!(expire(&mut b, &t), Err(Some(22)));
    // Another order's deposit is the next entry.
    b.clock(200, 1_000);
    let mut other = t;
    other[340] ^= 1;
    fill(&mut b, &other, &i.encode(), &PAYEE).unwrap();
    assert_eq!(word(&b.get(&b.vault).data, v::V_DEPOSITS), 2);
}

#[test]
fn an_order_is_filled_in_time_or_expires_after_it() {
    let mut b = Both::new();
    let i = invoice(&b);
    let t = terms(&i);
    assert_eq!(expire(&mut b, &t), Err(Some(74)));
    b.clock(200, 1_001);
    assert_eq!(fill(&mut b, &t, &i.encode(), &PAYEE), Err(Some(74)));
    // A frozen vault takes no deposit, and the maker still has the order expire there.
    b.vault_put(v::V_FROZEN, &[1]);
    expire(&mut b, &t).unwrap();
    let out = Outcome::decode(&Order::parse(&H, &t, &i.scope).unwrap(), &b.get(&record(&b, &t)).data).unwrap();
    assert_eq!((out.kind, out.timestamp, out.payee), (EXPIRED, 1_001, [0; 20]));
    assert_eq!(expire(&mut b, &t), Err(Some(22)));

    let mut b = Both::new();
    b.vault_put(v::V_FROZEN, &[1]);
    assert_eq!(fill(&mut b, &t, &i.encode(), &PAYEE), Err(Some(13)));
}

#[test]
fn lamports_somebody_sent_the_record_do_not_stop_it() {
    for sent in [1, 10_000_000] {
        let mut b = Both::new();
        let i = invoice(&b);
        let t = terms(&i);
        b.put(record(&b, &t), SYSTEM, sent, vec![]);
        fill(&mut b, &t, &i.encode(), &PAYEE).unwrap();
    }
}

#[test]
fn only_the_deposit_that_the_terms_name() {
    let mut b = Both::new();
    let good = invoice(&b);
    let t = terms(&good);
    // Any byte of the invoice.
    for k in (0..INVOICE).step_by(7).chain([0, 8, 40, 98]) {
        let mut i = good.encode();
        i[k] ^= 1;
        assert!(fill(&mut b, &t, &i, &PAYEE).is_err(), "byte {k}");
    }
    // An invoice that its terms do name: of other lamports than theirs, for another vault, with nobody who has them back, of nothing.
    let named = |i: &Invoice| {
        let mut t = t;
        t[192..224].copy_from_slice(&i.pin(&H));
        t[256..288].copy_from_slice(&i.pin(&H));
        t
    };
    for (i, check) in [(Invoice { amount: 1, ..good }, 62), (Invoice { scope: [6; 32], ..good }, 61), (Invoice { back: [0; 32], ..good }, 63)] {
        assert_eq!(fill(&mut b, &named(&i), &i.encode(), &PAYEE), Err(Some(check)));
    }
    // The hash in one of the two fields alone.
    for (field, check) in [(192, 64), (256, 65)] {
        let mut t = t;
        t[field] ^= 1;
        assert_eq!(fill(&mut b, &t, &good.encode(), &PAYEE), Err(Some(check)));
    }
    assert_eq!(fill(&mut b, &t, &good.encode(), &[0; 20]), Err(Some(76)));
    assert_eq!(fill(&mut b, &t, &good.encode(), &[1; 19]), Err(Some(71)));
    assert_eq!(fill(&mut b, &t, &good.encode(), &[1; 21]), Err(Some(71)));
    fill(&mut b, &t, &good.encode(), &PAYEE).unwrap();
}

#[test]
fn terms_that_are_no_order_here() {
    let mut b = Both::new();
    let i = invoice(&b);
    let t = terms(&i);
    // What must not be there, and what must.
    for (k, check) in [(96, 44), (127, 44), (144, 46), (175, 46), (176, 47), (183, 47), (32, 42), (63, 42)] {
        let mut t = t;
        t[k] ^= 1;
        assert_eq!(fill(&mut b, &t, &i.encode(), &PAYEE), Err(Some(check)), "byte {k}");
    }
    for (zeros, check) in [(0..32, 40), (64..96, 43), (128..144, 45), (184..192, 48), (192..224, 49), (224..256, 50), (256..288, 51), (288..296, 52), (344..376, 53)] {
        let mut t = t;
        t[zeros.clone()].fill(0);
        assert_eq!(fill(&mut b, &t, &i.encode(), &PAYEE), Err(Some(check)), "{zeros:?}");
    }
    let mut same = t;
    same[..32].copy_from_slice(&i.scope);
    assert_eq!(fill(&mut b, &same, &i.encode(), &PAYEE), Err(Some(41)));
}

#[test]
fn only_its_accounts() {
    let mut b = Both::new();
    let i = invoice(&b);
    let t = terms(&i);
    let deposit = at(&[v::DEPOSIT_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);
    let (payer, vault, order) = (b.payer.pubkey(), b.vault, record(&b, &t));
    let data = [&[FILL][..], &GENESIS, &t, &i.encode(), &PAYEE].concat();
    let copy = Address::new_from_array([98; 32]);
    let a = b.get(&vault);
    b.put(copy, SYSTEM, a.lamports, a.data.clone());
    let twin = Address::new_from_array([99; 32]);
    b.put(twin, PROGRAM, a.lamports, a.data);
    let mallory = Keypair::new_from_array([3; 32]);
    b.put(mallory.pubkey(), SYSTEM, 1_000_000_000, vec![]);
    let all = |payer, vault, deposit, system, order| vec![payer, vault, rw(deposit), ro(system), rw(order)];
    for (what, accounts, check) in [
        ("a payer that does not sign", all(rw(mallory.pubkey()), rw(vault), deposit, SYSTEM, order), Some(20)),
        ("a vault of another program", all(by(payer), rw(copy), deposit, SYSTEM, order), Some(10)),
        ("another vault of this one", all(by(payer), rw(twin), deposit, SYSTEM, order), Some(42)),
        ("another record of the deposit", all(by(payer), rw(vault), copy, SYSTEM, order), Some(21)),
        ("another record of the order", all(by(payer), rw(vault), deposit, SYSTEM, copy), Some(21)),
        ("one account for both records", all(by(payer), rw(vault), order, SYSTEM, order), Some(77)),
        ("another program for the System's", all(by(payer), rw(vault), deposit, PROGRAM, order), Some(72)),
    ] {
        assert_eq!(b.send(&[], accounts, data.clone(), &[]), Err(check), "{what}");
    }
    let four = vec![by(payer), rw(vault), ro(SYSTEM), rw(order)];
    assert_eq!(b.send(&[], four, data.clone(), &[]), Err(Some(70)));
    b.send(&[], all(by(payer), rw(vault), deposit, SYSTEM, order), data, &[]).unwrap();
}
