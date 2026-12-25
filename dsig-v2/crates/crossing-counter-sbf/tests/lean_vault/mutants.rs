// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every handler on a transaction that it takes, with one or two things about it changed: a byte of the data, its length, an account in the place of another or given twice, a byte or the
//! length of an account, its owner, its lamports, who signs. `Both::send` has the two programs agree on each.
//!
//! One thing is left out, on which they do not: an account home from bytes in an account, where that is the lander's own purse. The Rust program holds the purse's data
//! while it has the System program take rent from it, which its library refuses. The Lean one takes it: lamports leave the purse and its data stays as it was read.
use super::*;
use dsig_solana_wire::crossing::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{Crossing, ZERO};
use dsig_solana_wire::sealed::{Outcome, RESOLVE, SEAL};
use dsig_solana_wire::vault_order::{EXPIRE, FILL, MAGIC, Order};
use std::panic::{AssertUnwindSafe, catch_unwind};

/// A transaction that both take, from accounts that are there.
pub struct Case {
    pub b: Both,
    pub before: Vec<Instruction>,
    pub accounts: Vec<AccountMeta>,
    pub data: Vec<u8>,
    pub signers: Vec<Keypair>,
    /// Which account has the bytes that land.
    pub from: Option<usize>,
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % n
    }
    fn byte(&mut self, was: u8) -> u8 {
        match self.below(4) {
            0 => was ^ (1 << self.below(8)),
            1 => 0,
            2 => 0xff,
            _ => self.below(256) as u8,
        }
    }
    /// Near the ends as often as anywhere: that is where the fields are.
    fn place(&mut self, n: usize) -> usize {
        match self.below(3) {
            0 => self.below(n.min(64)),
            1 => n - 1 - self.below(n.min(64)),
            _ => self.below(n),
        }
    }
}

pub fn mutants(name: &str, make: fn() -> Case, n: usize) {
    let mut c = make();
    c.b.quiet = true;
    let mut keys: Vec<Address> = c.accounts.iter().map(|a| a.pubkey).collect();
    keys.extend([c.b.payer.pubkey(), c.b.vault, PROGRAM, SYSTEM]);
    keys.sort();
    keys.dedup();
    // What the transaction may change is laid out afresh for each. The runtime's own accounts stay.
    let own: Vec<(Address, Account)> = keys.iter().filter(|k| ![PROGRAM, SYSTEM, sealed::INSTRUCTIONS, Address::new_from_array(dsig_solana_wire::claim_run::TOKEN)].contains(k)).map(|k| (*k, c.b.get(k))).collect();
    let mut rng = Rng(name.bytes().fold(7u64, |h, b| h.wrapping_mul(31).wrapping_add(b as u64)));
    let (mut taken, mut refused, mut differ) = (0, 0, 0);
    for i in 0..n {
        let (mut accounts, mut data, mut at) = (c.accounts.clone(), c.data.clone(), own.clone());
        c.b.changed.clear();
        // The first is as it was; the others have one change, and some two.
        for _ in 0..if i == 0 { 0 } else { 1 + rng.below(4) / 3 } {
            match rng.below(10) {
                0 | 1 => {
                    let k = rng.place(data.len());
                    data[k] = rng.byte(data[k]);
                    c.b.changed.push(format!("byte {k} of the data"));
                }
                2 => {
                    if rng.below(2) == 0 {
                        data.truncate(1 + rng.below(data.len()));
                    } else {
                        data.extend((0..1 + rng.below(40)).map(|_| 0));
                    }
                    c.b.changed.push(format!("the data has {} bytes", data.len()));
                }
                3 => {
                    let (x, y) = (rng.below(accounts.len()), rng.below(accounts.len()));
                    accounts[x].pubkey = accounts[y].pubkey;
                    // The runtime has one word on who signs and what is written, for an account given twice.
                    accounts[x].is_signer = accounts[y].is_signer;
                    c.b.changed.push(format!("account {y} for {x} too"));
                }
                4 => {
                    let (x, y) = (rng.below(accounts.len()), rng.below(accounts.len()));
                    accounts.swap(x, y);
                    c.b.changed.push(format!("accounts {x} and {y} for each other"));
                }
                5 => {
                    let x = rng.below(accounts.len());
                    if rng.below(2) == 0 { accounts[x].is_writable ^= true } else { drop(accounts.remove(x)) }
                    c.b.changed.push(format!("account {x} is gone, or to be written where it was not, or not where it was"));
                    if accounts.is_empty() {
                        accounts = c.accounts.clone();
                    }
                }
                6 | 7 => {
                    let (key, a) = &mut at[rng.below(own.len())];
                    if !a.data.is_empty() {
                        let k = rng.place(a.data.len());
                        a.data[k] = rng.byte(a.data[k]);
                        c.b.changed.push(format!("byte {k} of {key}"));
                    }
                }
                8 => {
                    let (key, a) = &mut at[rng.below(own.len())];
                    let len = a.data.len();
                    a.data.resize(match rng.below(3) { 0 => rng.below(len + 1), 1 => len + 1 + rng.below(40), _ => 0 }, 0);
                    c.b.changed.push(format!("{key} has {} bytes, not {len}", a.data.len()));
                }
                _ => {
                    let x = rng.below(own.len());
                    let (key, a) = &mut at[x];
                    match rng.below(3) {
                        0 => a.owner = [PROGRAM, SYSTEM, crossing::COUNTERS][rng.below(3)],
                        1 => a.lamports = [0, 1, 890_880, a.lamports / 2, a.lamports + 1, u64::MAX / 4][rng.below(6)],
                        _ => a.data.iter_mut().for_each(|b| *b = 0),
                    }
                    c.b.changed.push(format!("{key} is of {}, with {} lamports, and zero: {}", a.owner, a.lamports, a.data.iter().all(|b| *b == 0)));
                }
            }
        }
        if i != 0 && c.from.is_some_and(|f| accounts.get(f).is_some_and(|a| a.pubkey == accounts[0].pubkey)) {
            continue;
        }
        // Who signs with a key signs still.
        accounts.iter_mut().for_each(|a| a.is_signer &= a.pubkey == c.b.payer.pubkey() || c.signers.iter().any(|k| k.pubkey() == a.pubkey));
        let payer = c.b.payer.pubkey();
        for (k, mut a) in at {
            if k == payer {
                a = Account { lamports: a.lamports.clamp(1_000_000_000, 1 << 50), owner: SYSTEM, data: vec![], ..a };
            }
            c.b.put(k, a.owner, a.lamports, a.data);
        }
        let signers: Vec<Keypair> = c.signers.iter().filter(|k| accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).map(|k| k.insecure_clone()).collect();
        // Each on which they do not agree is told, and the next is tried: all are laid out afresh.
        let Ok(r) = catch_unwind(AssertUnwindSafe(|| c.b.send(&c.before, accounts, data, &signers.iter().collect::<Vec<_>>()))) else {
            differ += 1;
            continue;
        };
        assert!(i != 0 || r.is_ok(), "{name}: as it was: {r:?}");
        if r.is_ok() { taken += 1 } else { refused += 1 }
    }
    println!("{name}: {taken} taken by both, {refused} by neither");
    assert_eq!(differ, 0, "{name}: on so many they do not agree");
}

fn filling() -> Case {
    let b = Both::new();
    let i = orders::invoice(&b);
    let t = orders::terms(&i);
    let deposit = at(&[v::DEPOSIT_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(deposit), ro(SYSTEM), rw(orders::record(&b, &t))];
    Case { before: vec![], accounts, data: [&[FILL][..], &orders::GENESIS, &t, &i.encode(), &orders::PAYEE].concat(), signers: vec![], from: None, b }
}

fn expiring() -> Case {
    let mut b = Both::new();
    let i = orders::invoice(&b);
    let t = orders::terms(&i);
    b.clock(200, 1_001);
    let record = at(&[MAGIC, &Order::parse(&H, &t, &i.scope).unwrap().intent_id]);
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), ro(SYSTEM), rw(record)];
    Case { before: vec![], accounts, data: [&[EXPIRE][..], &orders::GENESIS, &t].concat(), signers: vec![], from: None, b }
}

fn posting() -> Case {
    let b = sealed::new();
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(sealed::entry(&b, 0)), ro(SYSTEM), AccountMeta::new_readonly(sealed::alice().pubkey(), true), by(b.payer.pubkey())];
    Case { before: vec![], accounts, data: [&[SEAL][..], &7u64.to_le_bytes(), &[4; 32], &[5; 32], &[6; 200]].concat(), signers: vec![sealed::alice()], from: None, b }
}

fn resolving() -> Case {
    let mut b = sealed::new();
    let (k, m) = ([7; 32], sealed::message(&sealed::alice().pubkey(), &[1; 40]));
    sealed::post(&mut b, &k, &m).unwrap();
    sealed::clear(&mut b, 100);
    sealed::post(&mut b, &k, &m).unwrap();
    let out = sealed::outcomes(&[Outcome::Opened { key: &k, message: &m }, Outcome::Clear, Outcome::None]);
    let w = dsig_solana_wire::sealed::word(&H, b.vault.as_array(), 0, &out);
    let [x, y, _] = sealed::holders();
    let accounts = [vec![rw(b.vault), ro(sealed::INSTRUCTIONS)], (0..3).map(|i| rw(sealed::entry(&b, i))).collect()].concat();
    let data = [&[RESOLVE, 1, 3][..], &sealed::keys(&sealed::holders()), &out].concat();
    Case { before: vec![sealed::signed(&[&x, &y], &w)], accounts, data, signers: vec![], from: None, b }
}

fn expired() -> Case {
    let mut b = sealed::new();
    sealed::post(&mut b, &[7; 32], &[1; 50]).unwrap();
    sealed::clear(&mut b, 100);
    b.clock(101 + sealed::KEYS, 2_000);
    let accounts = vec![rw(b.vault), ro(sealed::INSTRUCTIONS), rw(sealed::entry(&b, 0)), rw(sealed::entry(&b, 1))];
    Case { before: vec![], accounts, data: vec![RESOLVE, 0, 0, 3, 0], signers: vec![], from: None, b }
}

fn taking() -> Case {
    let mut b = crossing::new();
    let k = Keypair::new_from_array([9; 32]);
    b.put(k.pubkey(), SYSTEM, 5_000_000, vec![]);
    let shell = at(&[SHELL_SEED, k.pubkey().as_ref()]);
    let accounts = vec![by(k.pubkey()), AccountMeta::new_readonly(k.pubkey(), true), by(b.payer.pubkey()), rw(shell), rw(b.vault), rw(crossing::deposit(&b, 0)), ro(SYSTEM)];
    Case { before: vec![], accounts, data: vec![TAKE], signers: vec![k], from: None, b }
}

fn landing() -> Case {
    let mut b = crossing::gone();
    let nine = crossing::at_count(9);
    let x = crossing::exit(0, crossing::COUNTERS, &nine, crossing::LAMPORTS);
    let (batch, claim) = crossing::settled(&mut b, &x, 2, crossing::LAMPORTS);
    let accounts = crossing::landing(&b, batch, SYSTEM, &[]);
    Case { before: vec![], accounts, data: [&[LAND][..], &claim, &crossing::here(crossing::COUNTERS, &nine)].concat(), signers: vec![], from: Some(7), b }
}

fn giving_back() -> Case {
    let mut b = crossing::gone();
    crossing::land(&mut b, &crossing::exit(0, SYSTEM, &[1; 20], 9_000_000), &crossing::here(SYSTEM, &[1; 20])).unwrap();
    let payer = b.payer.pubkey();
    let accounts = vec![rw(crossing::COUNTER), ro(SYSTEM), rw(crossing::shell()), rw(payer), rw(payer)];
    Case { before: vec![], accounts, data: vec![BACK], signers: vec![], from: None, b }
}

fn escaping() -> Case {
    let mut b = crossing::gone();
    let twelve = crossing::at_count(12);
    let key = dsig_solana_wire::claim_run::dg(crossing::COUNTER.as_ref());
    let (state, opening) = crossing::state_of(1, &[[key, marked(0, crossing::COUNTERS.as_array(), &twelve), [1, crossing::LAMPORTS, 0, 0], ZERO, ZERO, ZERO]]);
    crossing::settled_at(&mut b, &state, crossing::LAMPORTS);
    b.vault_put(v::V_FROZEN, &[1]);
    let places = at(&[v::ESCAPE_SEED, b.vault.as_ref(), &(key[0] as u32 >> v::ESCAPE_BITS).to_le_bytes()]);
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(places), rw(crossing::COUNTER), rw(crossing::shell()), ro(SYSTEM), ro(SYSTEM)];
    Case { before: vec![], accounts, data: crossing::escaping(&[&[0][..], &opening[0]].concat(), None, &twelve), signers: vec![], from: Some(6), b }
}

/// Out of an instance further down, which was paid something and went on since the freeze.
fn escaping_from_below() -> Case {
    use dsig_solana_wire::claim_run::{bytes, dg};
    use dsig_solana_wire::wind_out::Went;
    let mut b = crossing::gone();
    let own = crossing::COUNTERS.as_array();
    let (key, twelve) = (dg(crossing::COUNTER.as_ref()), crossing::at_count(12));
    let child: [u8; 32] = core::array::from_fn(|i| if i == 0 { crossing::COUNTER.as_ref()[0] ^ 1 } else if i < 4 { crossing::COUNTER.as_ref()[i] } else { 1 });
    let (left, sol) = (marked(0, own, &crossing::at_count(3)), |x, n| [key, x, [1, n, 0, 0], ZERO, ZERO, ZERO]);
    let (below, there) = crossing::state_of(6, &[sol(marked(0, own, &twelve), crossing::LAMPORTS)]);
    let away = marked(0, &BELOW, &[&child[..], own, &bytes(&left)[..]].concat());
    let (state, opening) = crossing::state_of(1, &[sol(away, 7), [dg(&child), [7; 4], [5, 3, 0, 0], ZERO, [8; 4], [1, 2 * crossing::LAMPORTS, 0, 0]]]);
    crossing::settled_at(&mut b, &state, 3 * crossing::LAMPORTS);
    b.vault_put(v::V_FROZEN, &[1]);
    let record = at(&[v::WENT_SEED, b.vault.as_ref(), &(dg(&child)[0] as u32).to_le_bytes()]);
    let went = Went { paid: 9, legs: 1, commitment: dg(&below[..32]), shown: 0 };
    b.put(record, PROGRAM, 10_000_000, [&v::WENT_SEED[..], &went.bytes()].concat());
    let found = [&[1][..], &opening[0], &child[..], own, bytes(&left), &opening[1], &6u64.to_le_bytes(), &there[0]].concat();
    let whole = crossing::escaping(&found, None, &twelve);
    // A transaction has no room for it: it is in an account.
    let from = Address::new_from_array([0xBB; 32]);
    b.put(from, SYSTEM, 100_000_000, whole[2..].to_vec());
    let data = [&[ESCAPE, 1][..], &0u32.to_le_bytes(), &(whole.len() as u32 - 2).to_le_bytes()].concat();
    let places = at(&[v::ESCAPE_SEED, b.vault.as_ref(), &(key[0] as u32 >> v::ESCAPE_BITS).to_le_bytes()]);
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(places), rw(crossing::COUNTER), rw(crossing::shell()), ro(SYSTEM), ro(from), rw(record)];
    Case { before: vec![], accounts, data, signers: vec![], from: Some(6), b }
}

/// The places that are paid of those around the account's, which is not among them.
fn others_left(b: &mut Both, places: Address, key: u64) {
    let mut r = [&v::ESCAPE_SEED[..], &[0x5a; 256]].concat();
    let i = key as usize & ((1 << v::ESCAPE_BITS) - 1);
    r[8 + i / 8] &= !(1 << (i % 8));
    b.put(places, PROGRAM, 10_000_000, r);
}

fn escaping_after_others() -> Case {
    let mut c = escaping();
    others_left(&mut c.b, c.accounts[2].pubkey, dsig_solana_wire::claim_run::dg(crossing::COUNTER.as_ref())[0]);
    c
}

/// Out of the second instance further down, out of which something was paid before.
fn escaping_from_two_below() -> Case {
    let (mut b, found, _, records) = crossing::two_down([2 * crossing::LAMPORTS; 2], crossing::LAMPORTS);
    b.put(records[1], PROGRAM, 10_000_000, [&PORT_SEED[..], &9u64.to_le_bytes()].concat());
    let whole = crossing::escaping(&found, None, &crossing::at_count(12));
    let from = Address::new_from_array([0xBB; 32]);
    b.put(from, SYSTEM, 100_000_000, whole[2..].to_vec());
    let data = [&[ESCAPE, 1][..], &0u32.to_le_bytes(), &(whole.len() as u32 - 2).to_le_bytes()].concat();
    let places = at(&[v::ESCAPE_SEED, b.vault.as_ref(), &(dg(crossing::COUNTER.as_ref())[0] as u32 >> v::ESCAPE_BITS).to_le_bytes()]);
    let mut accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(places), rw(crossing::COUNTER), rw(crossing::shell()), ro(SYSTEM), ro(from)];
    accounts.extend(records.map(rw));
    Case { before: vec![], accounts, data, signers: vec![], from: Some(6), b }
}

fn reclaiming() -> Case {
    let mut b = crossing::gone();
    b.vault_put(v::V_FROZEN, &[1]);
    let accounts = vec![rw(b.vault), rw(crossing::deposit(&b, 0)), rw(b.payer.pubkey()), rw(crossing::COUNTER), rw(crossing::shell())];
    Case { before: vec![], accounts, data: vec![RECLAIM], signers: vec![], from: None, b }
}

fn plain(b: Both, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Case {
    Case { b, before: vec![], accounts, data, signers: vec![], from: None }
}

fn opening() -> Case {
    let b = life::unopened();
    let mut t = life::Terms::new();
    t.queue = v::Mempool { keys: 5, holders: [3; 32], n: 3, t: 2, entries: false };
    plain(b, vec![], t.data()).with(life::opening)
}

impl Case {
    fn with(mut self, accounts: fn(&Both) -> Vec<AccountMeta>) -> Case {
        self.accounts = accounts(&self.b);
        self
    }
}

fn depositing() -> Case {
    plain(life::opened(&life::Terms::new()), vec![], [&[v::DEPOSIT][..], &5_000_000u64.to_le_bytes(), &life::to(&life::who(1)), &[2; 32]].concat()).with(life::depositing)
}

fn calling() -> Case {
    let mut b = life::opened(&life::Terms::new());
    b.put(sealed::alice().pubkey(), SYSTEM, 1_000_000, vec![]);
    let (accounts, data) = life::calling(&b, &life::message(&b, &[7; 60]));
    Case { signers: vec![sealed::alice()], ..plain(b, accounts, data) }
}

fn claiming() -> Case {
    let mut b = Both::new();
    let x = Crossing::value(dg(life::who(7).as_ref()), 4_000_000);
    let (batch, claim) = crossing::settled(&mut b, &x, 5, 4_000_000);
    let accounts = life::claiming(&b, batch, life::who(7));
    plain(b, accounts, [&[v::CLAIM][..], &claim].concat())
}

fn paying_the_settler() -> Case {
    let mut b = Both::new();
    let (batch, claim) = crossing::settled(&mut b, &Crossing::value(dg(&v::SETTLER), 4_000_000), 1, 5_000_000);
    let mut r = b.get(&batch);
    r.data[v::B_SETTLER..v::B_PAYER].fill(7);
    b.put(batch, PROGRAM, r.lamports, r.data);
    let accounts = life::claiming(&b, batch, life::who(7));
    plain(b, accounts, [&[v::CLAIM][..], &claim].concat())
}

fn freezing() -> Case {
    let mut b = life::opened(&life::Terms::new());
    b.clock(601, 1_000);
    let accounts = vec![rw(b.vault)];
    plain(b, accounts, vec![v::WIND_OUT])
}

/// A vault with two entries, of which a batch took the first.
fn half_taken() -> Both {
    let mut b = life::opened(&life::Terms::new());
    (1..3).for_each(|i| drop(life::deposit(&mut b, 5_000_000, life::who(i), None).unwrap()));
    b.vault_put(v::V_INBOX, &1u64.to_le_bytes());
    b.vault_put(v::V_TAKEN, &5_000_000u64.to_le_bytes());
    b
}

fn giving_a_deposit_back() -> Case {
    let mut b = half_taken();
    b.vault_put(v::V_FROZEN, &[1]);
    let accounts = vec![rw(b.vault), rw(sealed::entry(&b, 1)), rw(life::who(2)), rw(b.payer.pubkey())];
    plain(b, accounts, vec![v::RECLAIM])
}

fn closing_a_record() -> Case {
    let b = half_taken();
    let accounts = vec![rw(b.vault), rw(sealed::entry(&b, 0)), rw(b.payer.pubkey())];
    plain(b, accounts, vec![v::DEPOSIT_CLOSE])
}

fn leaving() -> Case {
    let mut b = half_taken();
    b.vault_put(v::V_FROZEN, &[1]);
    let (accounts, data) = life::leaving(&mut b, life::who(1), 1, 4_000_000);
    plain(b, accounts, data)
}

fn leaving_after_others() -> Case {
    let mut c = leaving();
    others_left(&mut c.b, c.accounts[2].pubkey, dg(life::who(1).as_ref())[0]);
    c
}

fn handing_over() -> Case {
    let b = life::opened(&life::Terms::new());
    let [p, q, r, _] = life::members();
    let (signed, accounts, data) = life::handing(&b, &[&p, &q, &r], |_| {});
    Case { before: vec![signed], ..plain(b, accounts, data) }
}

fn a_last_proofs_word_taken() -> Case {
    let mut b = settle::vault(settle::Kind::Entries, &settle::CIRCUIT);
    let of = settle::paid_in(&mut b);
    settle::said(&mut b, &of);
    let accounts = vec![by(b.payer.pubkey()), ro(settle::SAID), rw(settle::CHECK)];
    plain(b, accounts, vec![dsig_solana_wire::semvm::last_proof::TAKE])
}

fn told(n: usize) -> (Both, settle::Batch) {
    let mut c = a_last_proofs_word_taken();
    settle::finished(&mut c.b);
    let mut b = c.b;
    let of = settle::Batch { pre: [0x5151; 4], post: [0x6161; 4], acts: 2, claims: ZERO, deposits: vec![settle::entry(5_000_000, life::who(1)), settle::entry(3_000_000, life::who(2))],
        exits: vec![Crossing::value(dg(life::who(1).as_ref()), 1_000_000), Crossing::value(dg(&v::SETTLER), 500_000)] };
    let a = settle::on_check(&b);
    for d in [settle::flat(1, &of.deposits), settle::flat(2, &of.exits)].into_iter().take(n) {
        b.send(&[], a.clone(), d, &[]).unwrap();
    }
    (b, of)
}

fn telling_deposits() -> Case {
    let (b, of) = told(0);
    plain(b, vec![], settle::flat(1, &of.deposits)).with(settle::on_check)
}

fn telling_exits() -> Case {
    let (b, of) = told(1);
    plain(b, vec![], settle::flat(2, &of.exits)).with(settle::on_check)
}

fn making_it_the_vaults() -> Case {
    plain(told(2).0, vec![], settle::keys(&settle::CIRCUIT)).with(settle::on_check)
}

fn closing_a_check() -> Case {
    let (b, _) = told(2);
    let accounts = vec![by(b.payer.pubkey()), rw(settle::CHECK)];
    plain(b, accounts, vec![v::CHECK_CLOSE])
}

fn settling(kind: settle::Kind) -> Case {
    let (mut b, of) = settle::checked(kind);
    let h = settle::header(&b, &of);
    let (before, accounts, data) = settle::settlement(&mut b, &h);
    Case { before, ..plain(b, accounts, data) }
}
fn settling_by_a_committee() -> Case {
    settling(settle::Kind::Committee)
}
fn settling_by_stakers() -> Case {
    settling(settle::Kind::Stakers)
}
fn settling_entries() -> Case {
    settling(settle::Kind::Entries)
}

fn settling_three_batches() -> Case {
    let (mut b, of) = settle::checked(settle::Kind::Committee);
    let (h, between) = settle::together(&b, &of, 3);
    let (before, accounts, data) = settle::settlement(&mut b, &h);
    Case { before, ..plain(b, accounts, [&data[..], between.as_flattened()].concat()) }
}

fn opening_a_check() -> Case {
    let (b, accounts, data) = crank::to_open();
    plain(b, accounts, data)
}
fn writing_a_proof() -> Case {
    let (b, accounts, data) = crank::to_write();
    plain(b, accounts, data)
}
fn beginning_a_check_again() -> Case {
    let (b, accounts, data) = crank::to_begin_again();
    plain(b, accounts, data)
}
fn going_on_with_a_check() -> Case {
    let (b, accounts, data) = crank::to_go_on();
    plain(b, accounts, data)
}

fn sending_tokens() -> Case {
    let b = tokens::new(dsig_solana_wire::claim_run::TOKEN);
    let accounts = tokens::sending(&b, dsig_solana_wire::claim_run::TOKEN);
    Case { signers: vec![crossing::alice()], ..plain(b, accounts, vec![SEND_TOKEN]) }
}
fn fetching_tokens() -> Case {
    let b = tokens::home();
    let accounts = tokens::fetching(&b, dsig_solana_wire::claim_run::TOKEN);
    plain(b, accounts, vec![FETCH_TOKEN])
}
fn reading_an_account() -> Case {
    let (b, data, _) = calls::an_account();
    let accounts = vec![ro(b.vault)];
    plain(b, accounts, data)
}
fn reading_what_ran() -> Case {
    let (b, data, _) = calls::done(3);
    let accounts = vec![ro(b.vault)];
    plain(b, accounts, data)
}
fn a_program_crossing() -> Case {
    let (b, accounts, data) = calls::moving();
    plain(b, accounts, data)
}
fn a_program_of_the_ledger_crossing() -> Case {
    let (b, accounts, data) = calls::moving_by_the_ledger();
    plain(b, accounts, data)
}

/// Stakers' calls.
fn staking(t: stakers::Stakers, c: stakers::Call) -> Case {
    Case { b: t.b, before: c.before, accounts: c.accounts, data: c.data, signers: c.signer.into_iter().collect(), from: None }
}
fn staking_first() -> Case {
    let t = stakers::Stakers::new();
    let c = t.bond(1, 300, 1);
    staking(t, c)
}
fn staking_more() -> Case {
    let t = stakers::staked();
    let c = t.bond(1, 300, 3);
    staking(t, c)
}
fn unstaking() -> Case {
    let t = stakers::staked();
    let c = t.unbond(1, 300);
    staking(t, c)
}
fn paying_a_stake_back() -> Case {
    let t = stakers::left();
    let c = t.release(1);
    staking(t, c)
}
fn convicting() -> Case {
    let (t, c) = stakers::twice();
    staking(t, c)
}
fn sharing() -> Case {
    let (mut t, c) = stakers::twice();
    assert!(t.send(c));
    let c = t.share(1, 0);
    staking(t, c)
}
fn certifying() -> Case {
    let (t, c) = stakers::certifying();
    staking(t, c)
}
fn a_later_table() -> Case {
    let t = stakers::staked();
    let c = t.anew_later();
    staking(c.0, c.1)
}

macro_rules! each {
    ($($f:ident $n:expr;)*) => { $(#[test] fn $f() { mutants(stringify!($f), super::$f, $n) })* };
}
mod each {
    use super::mutants;
    each! { filling 700; expiring 700; posting 700; resolving 700; expired 700; taking 700; landing 700; giving_back 700; escaping 250; escaping_after_others 500; escaping_from_below 250; escaping_from_two_below 250; reclaiming 700;
        opening 700; depositing 700; calling 700; claiming 700; paying_the_settler 700; freezing 700; giving_a_deposit_back 700; closing_a_record 700; leaving 400; leaving_after_others 700; handing_over 700;
        a_last_proofs_word_taken 700; telling_deposits 700; telling_exits 700; making_it_the_vaults 700; closing_a_check 700; settling_by_a_committee 700; settling_by_stakers 700; settling_entries 700;
        staking_first 500; staking_more 500; unstaking 500; paying_a_stake_back 500; convicting 500; sharing 500; certifying 500; a_later_table 500; settling_three_batches 700;
        opening_a_check 700; writing_a_proof 700; going_on_with_a_check 700; beginning_a_check_again 700;
        sending_tokens 700; fetching_tokens 700; reading_an_account 250; reading_what_ran 250; a_program_crossing 700; a_program_of_the_ledger_crossing 700; }
}
