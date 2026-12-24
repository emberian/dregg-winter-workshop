// SPDX-License-Identifier: AGPL-3.0-or-later
//! A leg of a child ledger's account, shown by a check of the child's own batch, to both programs (`SolanaLift.Shown.Child`, `dsig_solana_wire::claim_run::child`).
use super::claims::{CHECK, CLAIMS, mine, opened, plain};
use super::*;
use dsig_solana_wire::claim_run::child::{self, LANDING, MOST, finished, instance};
use dsig_solana_wire::claim_run::{self as run, dg, space};
use dsig_solana_wire::ledger_run::{Crossing, Dg, LIMIT, ZERO, chain_from};

/// Where the claims that the child's batch leaves are established.
const BELOW: Address = Address::new_from_array([76; 32]);
/// The digest of the step book in [`plain`].
const BOOK: [u8; 48] = [9; 48];
const KEY: [u8; 32] = [0xA1; 32];
/// The child's account in the ledger above.
const AT: Dg = [6, 6, 6, 6];

fn four(b: &Both, k: Address, word_: usize) -> Dg {
    dg(&b.get(&k).data[8 * word_..8 * word_ + 32])
}
fn flat(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|w| w.to_le_bytes()).collect()
}

#[derive(Clone)]
struct Batch {
    deposits: Vec<Crossing>,
    exits: Vec<Crossing>,
    touched: Vec<Dg>,
    claims: bool,
}

impl Batch {
    fn new(deposits: Vec<Crossing>, exits: Vec<Crossing>, with: &[Dg]) -> Self {
        Batch { deposits, exits, touched: [with, &[AT]].concat(), claims: false }
    }

    /// The account of claims as it was opened, with what is told in its memory, and a check of the batch. Then the instruction.
    fn lay(&self, b: &mut Both) -> (Vec<AccountMeta>, Vec<u8>) {
        let parent = four(b, CLAIMS, 9);
        let name = child::name(&parent, &AT);
        let mut claims = ZERO;
        if self.claims {
            b.put(BELOW, PROGRAM, 100_000_000, vec![0; space(4096, 1024, 0, 0)]);
            let accounts = vec![by(b.payer.pubkey()), ro(Address::new_from_array(*run::bytes(&name))), rw(BELOW)];
            b.send(&[], accounts, plain(false), &[]).unwrap();
            assert_eq!(four(b, BELOW, 9), instance(&name, &BOOK));
            b.send(&[], vec![by(b.payer.pubkey()), rw(BELOW)], [&[v::CLAIMS_FLOOR][..], &[4; 132]].concat(), &[]).unwrap();
            claims = four(b, BELOW, 13);
        }
        let digest = |kind, l: &[Crossing]| chain_from(ZERO, &l.iter().flat_map(|x| x.blocks(kind)).collect::<Vec<_>>());
        let mut st = [0; 32];
        for (at, x) in [(4, [1; 4]), (11, [2; 4]), (15, instance(&name, &BOOK)), (20, claims), (24, digest(1, &self.deposits)), (28, digest(2, &self.exits))] {
            st[at..at + 4].copy_from_slice(&x);
        }
        b.put(CHECK, PROGRAM, 10_000_000, flat(&finished(&KEY, &st)));
        let told = child::told(&AT, [3, 4, 5], &BOOK, &[[7; 32], KEY], &self.touched, &self.deposits, &self.exits);
        let writes = told.chunks(900).enumerate().map(|(i, c)| [&[v::CLAIMS_WRITE][..], &(900 * i as u32).to_le_bytes(), c].concat()).collect::<Vec<_>>();
        for w in writes {
            b.send(&[], mine(b), w, &[]).unwrap();
        }
        let mut accounts = [mine(b), vec![ro(CHECK)]].concat();
        accounts.extend(self.claims.then(|| ro(BELOW)));
        (accounts, [&[v::CLAIMS_CHILD][..], &(told.len() as u32).to_le_bytes()].concat())
    }
}

fn entry(n: u64) -> Crossing {
    Crossing { data: [n, 1, 2, 3], ..Crossing::value([8, 8, 8, n], n) }
}
fn home(to: Dg, n: u64) -> Crossing {
    Crossing { data: LANDING, ..Crossing::value(to, n) }
}
const BOB: Dg = [72, 1, 1, 1];

fn batches() -> Vec<Batch> {
    let some = |n: usize, x: u64| (0..n).map(|_| entry(x)).collect::<Vec<_>>();
    vec![
        Batch::new(vec![entry(900)], vec![], &[[71, 7, 7, 7]]),
        Batch::new(vec![], vec![], &[]),
        Batch::new(vec![entry(5), entry(6)], vec![Crossing::value([99; 4], 200), home(BOB, 300), Crossing::value([98; 4], 1)], &[BOB]),
        // As many as there may be, whose sums have more than 64 bits, and differ by the most that a leg may move, either way.
        Batch::new(some(MOST / 2, LIMIT - 1), [some(MOST / 2 - 1, LIMIT - 1), some(1, 0)].concat(), &[[71, 7, 7, 7]]),
        Batch::new([some(MOST / 2 - 1, LIMIT - 1), some(1, 0)].concat(), some(MOST / 2, LIMIT - 1), &[[71, 7, 7, 7]]),
        Batch { claims: true, ..Batch::new(vec![entry(900)], vec![], &[[71, 7, 7, 7], BOB]) },
    ]
}

#[test]
fn a_child_is_settled_by_its_own_check() {
    for of in batches() {
        let mut b = opened(false);
        let (accounts, data) = of.lay(&mut b);
        b.send(&[], accounts, data, &[]).unwrap();
        // What it moves, and that the claim is there: the digest is the Rust program's, which `send` compares.
        assert_ne!(four(&b, CLAIMS, 13), ZERO);
    }
}

#[test]
fn what_is_told_wrong_is_no_claim() {
    let one = |of: Batch| {
        let mut b = opened(false);
        let (accounts, data) = of.lay(&mut b);
        b.send(&[], accounts, data, &[])
    };
    // An amount that is none, more moved than a leg may, a landing beside no account of its own, beside a third, and for the child itself.
    assert!(one(Batch::new(vec![entry(LIMIT)], vec![], &[BOB])).is_err());
    assert!(one(Batch::new(vec![entry(LIMIT - 1), entry(1)], vec![], &[BOB])).is_err());
    assert!(one(Batch::new(vec![], vec![entry(LIMIT - 1), entry(1)], &[BOB])).is_err());
    assert!(one(Batch::new(vec![entry(LIMIT - 1); 8], vec![], &[BOB])).is_err());
    assert!(one(Batch::new(vec![], vec![home(BOB, 1)], &[[73, 1, 1, 1]])).is_err());
    assert!(one(Batch::new(vec![], vec![home(BOB, 1)], &[BOB, [73, 1, 1, 1]])).is_err());
    assert!(one(Batch::new(vec![], vec![home(AT, 1)], &[BOB])).is_err());
    // No account of the child, and claims that nobody shows.
    assert!(one(Batch { touched: vec![BOB], ..Batch::new(vec![entry(1)], vec![], &[]) }).is_err());
    let mut b = opened(false);
    let (accounts, data) = batches().pop().unwrap().lay(&mut b);
    assert!(b.send(&[], accounts[..3].to_vec(), data, &[]).is_err());
}

/// One bit of what is told, of the check, of either account of claims or of the data changed, or one account in the place of another.
#[test]
fn a_change_is_taken_by_both_or_by_neither() {
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut below = move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) as usize % n
    };
    let (mut taken, mut refused) = (0, 0);
    for of in batches() {
        let mut b = opened(false);
        let (accounts, data) = of.lay(&mut b);
        b.quiet = true;
        let told = run::HEAD..run::HEAD + u32::from_le_bytes(data[1..].try_into().unwrap()) as usize;
        let was: Vec<(Address, Account)> = accounts[1..].iter().map(|a| (a.pubkey, b.get(&a.pubkey))).collect();
        for n in 0..200 {
            for (k, a) in &was {
                b.put(*k, a.owner, a.lamports, a.data.clone());
            }
            let (mut accounts, mut data) = (accounts.clone(), data.clone());
            let which = if n == 0 { 9 } else { below(6) };
            if which < 4 {
                let (k, a) = &was[if which < 2 { 0 } else { below(was.len()) }];
                let mut d = a.data.clone();
                let at = if which < 2 { told.start + below(told.len()) } else { below(d.len().min(160)) };
                d[at] ^= 1 << below(8);
                b.put(*k, a.owner, a.lamports, d);
            } else if which == 4 {
                let k = below(data.len());
                data[k] ^= 1 << below(8);
            } else if which == 5 {
                let (x, y) = (below(accounts.len()), below(accounts.len()));
                accounts[x] = accounts[y].clone();
            }
            let r = b.send(&[], accounts, data, &[]);
            assert!(n != 0 || r.is_ok(), "as it was: {r:?}");
            if r.is_ok() { taken += 1 } else { refused += 1 }
        }
    }
    println!("{taken} taken by both, {refused} by neither");
    assert!(taken > 6 && refused > 0);
}
