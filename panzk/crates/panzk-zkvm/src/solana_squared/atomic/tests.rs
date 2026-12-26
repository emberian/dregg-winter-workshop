// SPDX-License-Identifier: AGPL-3.0-or-later
//! Steps between ledgers of the step program, whose batches it runs, whose claims are checked, and whose blocks stakers certify. What corrupt stakers sign is not checked.

use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::finality::{Final, certified_with};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::samasika::{EPOCH_SLOTS, Tip};
use ed25519_dalek::{Signer as _, SigningKey};

use super::audit::{AuditCase, Conviction, Fault, disagreement, judge};
use super::book::{Book, Entry, Outcome, Path, Place, Record, address, place_key, table_key};
use super::line::{Instance, Line, Rule, Said, Shown, Sight, Step, Turn, Walk};
use super::wire::Wire;
use super::*;
use crate::solana_squared::batch::Place as Of;
use crate::solana_squared::certified::{Certified, Named, Signature};
use crate::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use crate::solana_squared::operator;
use crate::solana_squared::step::claims::{ClaimBundle, discharge, vk_of};
use crate::solana_squared::step::settle::header_of;
use crate::solana_squared::step::{Auth, Batch, Ledger, Moves, StepLeg, Transaction, asset_of, mint_entry, tx_of};
use crate::solana_squared::{Account, NATIVE, VkAccount, solana_key};

mod panel;

const PLAIN: Root = [7, 0, 0, 0];
const FIRST: Place = Place::Prepare(0);

fn who(n: u8) -> SigningKey {
    SigningKey::from_bytes(&[n; 32])
}

fn addr(n: u8) -> Address {
    who(n).verifying_key().to_bytes()
}

fn mint(n: u64) -> Root {
    [n, 1, 0, 0]
}

fn at(n: u8) -> Root {
    [u64::from(n), 2, 0, 0]
}

const ALICE: u8 = 1;
const BO: u8 = 2;
/// Mints: a deed, of which there is one, and money.
const DEED: u64 = 101;
const MONEY: u64 = 102;

/// Stakers by their keys' seeds, and their stakes.
type Table = Vec<(u8, u64)>;

fn weights(t: &Table) -> Weights {
    Weights { total: t.iter().map(|s| s.1).sum(), of: t.iter().map(|s| (addr(s.0), s.1)).collect() }
}

/// An instance: what its stakers have.
#[derive(Clone)]
struct Net {
    chain: StepChain,
    vault: Address,
    tables: BTreeMap<u64, Table>,
    ledger: Ledger,
    book: Book,
    genesis: Final,
    /// The slot of the next block.
    slot: u64,
    line: Vec<Certified>,
    states: Vec<(Header, Ledger, Book)>,
    salt: u64,
}

impl Net {
    /// `has`: who has how much of which mint in it, all that there is. An account keeps lamports and one other asset.
    fn new(n: u8, has: Option<(u8, u64, u64)>, tables: &[(u64, Table)]) -> Self {
        let chain = StepChain { id: solana_key(&[n; 32]), profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let holder = |who: u8| {
            let port = has.filter(|h| h.0 == who).map_or(vec![], |(_, m, n)| vec![(NATIVE, 0), (asset_of(&mint(m)), i128::from(n))]);
            (at(who), Account::Vk(VkAccount { vk: wide(&vk_of(&VkDesc::Signer(addr(who)))), floor: None, commitment: wide(&PLAIN), port, nonce: 0 }))
        };
        let supply = has.map(|(_, m, supply)| (mint(m), Account::Mint { lamports: 0, asset: asset_of(&mint(m)), supply, data: wide(&PLAIN) }));
        let accounts = [holder(ALICE), holder(BO)].into_iter().chain(supply).collect();
        let registry: Vec<Root> = has.iter().map(|h| mint_entry(&mint(h.1))).collect();
        let ledger = Ledger::genesis(accounts, &registry).unwrap();
        let genesis = Final::genesis([n; 32], [n; 32]);
        let mut net = Net { chain, vault: [n; 32], tables: tables.iter().cloned().collect(), ledger, book: Book::default(), genesis, slot: 1, line: vec![], states: vec![], salt: 0 };
        net.batch(true, |_, b| {
            b.register(vk_of(&VkDesc::Book)).unwrap();
            assert_eq!(b.create(vk_of(&VkDesc::Book), None, super::book::empty(), 0), Ok(address()));
            vec![]
        })
        .unwrap();
        net
    }

    fn inst(&self) -> Root {
        self.chain.instance()
    }

    fn last(&self) -> Final {
        self.line.last().map_or(self.genesis, |c| c.named.statement)
    }

    fn number(&self) -> usize {
        self.line.len()
    }

    /// The next batch, its block, and the certificate of the stakers of its days: `f` does what is in it and shows its claims. Stakers on the rules sign what they checked.
    fn batch(&mut self, checked: bool, f: impl FnOnce(&mut Net, &mut Batch) -> Vec<Proof>) -> Result<(), String> {
        let (mut b, before) = (Batch::new(self.inst(), &self.ledger), self.clone());
        let proofs = f(self, &mut b);
        b.runs().map_err(|e| format!("{e:?}"))?;
        if checked {
            let world = World { tables: self.tables.iter().map(|(e, t)| (*e, weights(t))).collect(), ..World::default() };
            if let Err(e) = discharge(&world, &self.chain, b.claims(), &ClaimBundle { proofs, pq: None }) {
                *self = before;
                return Err(e);
            }
        }
        let place = Of { instance: self.vault, epoch: 0, seq: self.number() as u64, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32] };
        let header = header_of(&place, 0, &self.ledger.commitment(), &b.ledger().commitment(), &[], &[], [0; 144]).map_err(|e| format!("{e:?}"))?;
        self.ledger = b.ledger().clone();
        let by = self.tables[&certified_with(&self.last())].clone();
        let c = certificate(&self.last(), self.slot, &header, &by);
        self.line.push(c);
        self.states.push((header, self.ledger.clone(), self.book.clone()));
        self.slot += 5;
        Ok(())
    }

    /// One transaction of these legs: an account, its commitment after, what moves in, and what shows the leg.
    fn act(&mut self, b: &mut Batch, legs: Vec<(Root, Root, Moves, Shows)>) -> Vec<Proof> {
        self.salt += 1;
        let salt = [self.salt, 9, 9, 9];
        let tx = tx_of(&salt, &[], legs.iter().map(|l| l.0));
        let proofs: Vec<Proof> = legs.iter().map(|(k, com, m, p)| p(&wide(&b.leg_digest(&tx, k, com, m).unwrap()))).collect();
        // They go over the wire as they are, and nothing shorter or longer reads.
        for p in &proofs {
            match p {
                Proof::Lane(l) => goes_and_comes(&**l),
                Proof::Panel(l) => goes_and_comes(&**l),
                Proof::Book(l) => goes_and_comes(&**l),
                _ => {}
            }
        }
        let legs = legs.into_iter().map(|(key, commitment, moves, _)| StepLeg { key, commitment, moves, auth: Auth::Claimed }).collect();
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
        proofs
    }

    /// `by` adds `n` to the account at `key`, whose state is `is`.
    fn fund(&mut self, b: &mut Batch, key: Root, lane: LaneKey, is: LaneState, by: u8, asset: u64, n: u64) -> Vec<Proof> {
        let leg = LaneLeg { key: lane, before: is, reached: vec![], agreed: None, action: Move::Fund };
        self.act(b, vec![
            (at(by), PLAIN, moves(asset, -(n as i64)), signed(by)),
            (key, is.commitment(&[]), moves(asset, n as i64), shows(move |_| Proof::Lane(Box::new(leg.clone())))),
        ])
    }

    /// `payer` moves what it gives in `lane` into a new account under the step's key. Its address.
    fn lock(&mut self, t: &Terms, lane: LaneKey) -> Root {
        let (p, vk, mut made) = (t.parties[lane.party as usize], vk_of(&VkDesc::Lane(lane)), None);
        let payer = [ALICE, BO].into_iter().find(|n| addr(*n) == p.payer).unwrap();
        self.batch(true, |net, b| {
            b.register(vk).unwrap();
            let key = b.create(vk, None, LaneState::Locked.commitment(&[]), 0).unwrap();
            made = Some(key);
            net.fund(b, key, lane, LaneState::Locked, payer, p.asset, p.amount)
        })
        .unwrap();
        made.unwrap()
    }

    fn lane(&mut self, key: Root, from: LaneState, to: LaneState, leg: impl Fn(&Digest) -> LaneLeg + 'static) -> Result<(), String> {
        self.batch(true, |net, b| {
            assert_eq!(b.ledger().get(&key).unwrap().as_vk().unwrap().commitment, wide(&from.commitment(&[])));
            net.act(b, vec![(key, to.commitment(&[]), moves(0, 0), shows(move |d| Proof::Lane(Box::new(leg(d)))))])
        })
    }

    fn confirm(&mut self, key: Root, a: &Agreed, lane: LaneKey, shown: Vec<Shown>) -> Result<(), String> {
        let leg = LaneLeg { key: lane, before: LaneState::Locked, reached: vec![], agreed: Some(a.clone()), action: Move::Confirm { shown } };
        self.lane(key, LaneState::Locked, LaneState::Confirmed, move |_| leg.clone())
    }

    /// `by` takes `n` out of the account at `key` to its own.
    fn take(&mut self, key: Root, a: &Agreed, lane: LaneKey, outcome: Outcome, view: u32, words: Vec<Voice>, by: u8, n: u64) -> Result<(), String> {
        let (p, a) = (a.terms.parties[lane.party as usize], a.clone());
        let was = self.ledger.get(&key).unwrap().as_vk().unwrap().commitment;
        let before = [LaneState::Locked, LaneState::Confirmed, LaneState::Done].into_iter().find(|s| wide(&s.commitment(&[])) == was).unwrap();
        self.batch(true, |net, b| {
            let leg = move |d: &Digest| {
                let action = Move::Take { outcome, view, words: words.clone(), signature: who(by).sign(d).to_bytes() };
                Proof::Lane(Box::new(LaneLeg { key: lane, before, reached: vec![], agreed: Some(a.clone()), action }))
            };
            net.act(b, vec![(key, LaneState::Done.commitment(&[]), moves(p.asset, -(n as i64)), shows(leg)), (at(by), PLAIN, moves(p.asset, n as i64), signed(by))])
        })
    }

    /// An entry in the book, if the rules have it.
    fn write(&mut self, leg: BookLeg) -> Result<(), String> {
        let tables = self.tables.iter().map(|(e, t)| (*e, weights(t))).collect();
        let (key, value) = leg.entry(&self.inst(), &self.book.root(), self.ledger.slot, &tables)?;
        assert!(self.book.write(key, value), "the book has an entry there already");
        self.sets(true, move |_| Proof::Book(Box::new(leg.clone())))
    }

    fn table(&mut self, epoch: u64, table: &Table) -> Result<(), String> {
        self.write(BookLeg { path: self.book.path(&table_key(epoch)), action: BookMove::Table { epoch, table: weights(table) } })
    }

    /// What it does as an arbiter.
    fn acts(&mut self, a: &Agreed, act: Act) -> Result<(), String> {
        self.write(act.leg(a, &self.book, vec![]))
    }

    /// The account of the book gets the root of what `self.book` is.
    fn sets(&mut self, checked: bool, leg: impl Fn(&Digest) -> Proof + 'static) -> Result<(), String> {
        let kept = self.states.last().unwrap().2.clone();
        let to = self.book.root();
        self.batch(checked, |net, b| net.act(b, vec![(address(), to, moves(0, 0), shows(leg))])).inspect_err(|_| self.book = kept)
    }

    /// Corrupt stakers have `r` in their book as what this arbiter prepared in the first view of `step`, or nothing.
    fn forge(&mut self, step: &Root, r: Option<Record>) {
        let mut b = Book::default();
        for (e, t) in &self.tables {
            if self.book.get(&table_key(*e)).is_some() {
                b.write(table_key(*e), table_value(&weights(t)).to_vec());
            }
        }
        r.map(|r| b.write(place_key(step, FIRST), r.to_bytes().to_vec()));
        self.book = b;
        self.sets(false, |_| Proof::Signed { desc: VkDesc::Gate, signature: [0; 64] }).unwrap();
    }

    /// The ledger's clock goes on.
    fn ticks(&mut self, n: u64) {
        self.batch(true, |_, b| {
            (0..n).for_each(|_| b.tick());
            vec![]
        })
        .unwrap();
    }

    // --- What others are shown ---

    /// What everybody takes of it after statement `n`.
    fn instance(&self, n: usize) -> Instance {
        let last = n.checked_sub(1).map_or(self.genesis, |i| self.line[i].named.statement);
        Instance { vault: self.vault, ledger: self.inst(), last, table: weights(&self.tables[&certified_with(&last)]), rule: Rule::TWO_THIRDS }
    }

    fn sight(&self, i: usize, key: Root) -> Sight {
        let (header, ledger, _) = &self.states[i];
        Sight { header: *header, opening: ledger.open(&key), key, account: ledger.get(&key).unwrap().clone() }
    }

    /// The statements after number `n`, with the book after each, and the tables of the terms that begin on the way.
    fn follow(&self, n: usize) -> Line {
        let steps = (n..self.number()).map(|i| Step { certified: self.line[i].clone(), book: Some(self.sight(i, address())) }).collect();
        let mut turns: Vec<Turn> = vec![];
        for i in n..self.number() {
            let epoch = certified_with(&self.line[i].named.statement);
            if turns.iter().all(|t| t.epoch != epoch) && self.tables.contains_key(&epoch) {
                turns.push(Turn { epoch, path: self.states[i].2.path(&table_key(epoch)), table: weights(&self.tables[&epoch]) });
            }
        }
        Line { steps, turns }
    }

    fn show(&self, n: usize, key: Root) -> Shown {
        Shown { line: self.follow(n), sight: self.sight(self.number() - 1, key) }
    }

    fn paths(&self, n: usize, step: &Root) -> Vec<Path> {
        self.states[n..].iter().map(|s| s.2.path(&place_key(step, FIRST))).collect()
    }

    fn said(&self, n: usize, step: &Root, place: Place) -> Said {
        Said::of(self.follow(n), self.states[n..].iter().map(|s| &s.2), step, place).expect("a record")
    }

    fn holds(&self, who: u8, mint_of: u64) -> i128 {
        net(&self.ledger.get(&at(who)).unwrap().as_vk().unwrap().port, asset_of(&mint(mint_of)))
    }
}

fn goes_and_comes<T: Wire + PartialEq + std::fmt::Debug>(x: &T) {
    let b = x.to_bytes();
    assert!(T::from_bytes(&b).as_ref() == Some(x));
    assert!(T::from_bytes(&b[..b.len() - 1]).is_none() && T::from_bytes(&[&b[..], &[0]].concat()).is_none());
}

fn certificate(before: &Final, slot: u64, header: &Header, by: &Table) -> Certified {
    let named = Named::after(before, slot, [slot as u8; 32], header.digest(&HostKeccak256)).unwrap();
    let mut signatures: Vec<(Address, Signature)> = by.iter().map(|s| (addr(s.0), who(s.0).sign(&named.statement.to_bytes()).to_bytes())).collect();
    signatures.sort_unstable();
    Certified { named, signatures }
}

fn moves(asset: u64, n: i64) -> Moves {
    if asset == NATIVE { Moves::lamports(n) } else { Moves { lamports: 0, asset, amount: n } }
}

/// What shows a leg, by the digest that its signer signs.
type Shows = Box<dyn Fn(&Digest) -> Proof>;

fn shows(f: impl Fn(&Digest) -> Proof + 'static) -> Shows {
    Box::new(f)
}

fn signed(by: u8) -> Shows {
    shows(move |d| Proof::Signed { desc: VkDesc::Signer(addr(by)), signature: who(by).sign(d).to_bytes() })
}

/// Alice's deed is in one, Bo's money in another, and others decide. The stakes of the first arbiter are others' from epoch 1 on.
#[derive(Clone)]
struct Scene {
    deed: Net,
    money: Net,
    arbiters: Vec<Net>,
    agreed: Agreed,
    id: Root,
    /// The statement of each from which its word is taken.
    from: [usize; 2],
    since: Vec<usize>,
}

const DEADLINE: u64 = 10;
const PATIENCE: u64 = 20;
/// The slot of the parties' ledgers from which their accounts may be followed on.
const FOLLOWS: u64 = 3;
const PRICE: u64 = 600;

fn table(first: u8) -> Table {
    vec![(first, 40), (first + 1, 30), (first + 2, 20), (first + 3, 10)]
}

fn agree(terms: Terms) -> Agreed {
    let id = terms.id();
    let signatures = terms.parties.iter().map(|p| [ALICE, BO].into_iter().find(|n| addr(*n) == p.payer).map(|n| who(n).sign(&agreement(&id)).to_bytes()).unwrap()).collect();
    Agreed { terms, signatures }
}

/// `answers` of `m` arbiters decide.
fn scene(m: u8, answers: u32, passes_convicted: bool) -> Scene {
    let deed = Net::new(0x11, Some((ALICE, DEED, 1)), &[(0, table(20))]);
    let money = Net::new(0x12, Some((BO, MONEY, 1_000)), &[(0, table(30))]);
    let arbiters: Vec<Net> = (0..m).map(|i| Net::new(0x21 + i, None, &[(0, table(40 + 20 * i)), (1, table(50 + 20 * i))])).collect();
    let party = |net: &Net, payer, payee, m, amount| Party { vault: net.vault, payer: addr(payer), payee: addr(payee), asset: asset_of(&mint(m)), amount, follows: FOLLOWS, trees: None };
    let terms = Terms {
        parties: vec![party(&deed, ALICE, BO, DEED, 1), party(&money, BO, ALICE, MONEY, PRICE)],
        panel: Panel { arbiters: arbiters.iter().map(|n| Arbiter { vault: n.vault, deadline: DEADLINE, seals: [0; 4] }).collect(), answers, patience: PATIENCE },
        passes_convicted,
        instances: [&deed, &money].into_iter().chain(&arbiters).map(|n| n.instance(n.number())).collect(),
    };
    let from = [&deed, &money].map(Net::number);
    let since = arbiters.iter().map(Net::number).collect();
    let agreed = agree(terms);
    Scene { id: agreed.terms.id(), deed, money, arbiters, agreed, from, since }
}

impl Scene {
    fn lanes(&self) -> [LaneKey; 2] {
        [0, 1].map(|party| LaneKey { step: self.id, party })
    }

    /// Both lock and confirm. The accounts.
    fn confirmed(&mut self) -> [Root; 2] {
        let [d, m] = self.lanes();
        let keys = [self.deed.lock(&self.agreed.terms, d), self.money.lock(&self.agreed.terms, m)];
        let shown = self.shown(keys);
        self.deed.confirm(keys[0], &self.agreed, d, shown.clone()).unwrap();
        self.money.confirm(keys[1], &self.agreed, m, shown).unwrap();
        keys
    }

    fn shown(&self, keys: [Root; 2]) -> Vec<Shown> {
        vec![self.deed.show(self.from[0], keys[0]), self.money.show(self.from[1], keys[1])]
    }

    fn acts(&mut self, i: usize, act: Act) -> Result<(), String> {
        self.arbiters[i].acts(&self.agreed, act)
    }

    fn said(&self, i: usize, place: Place) -> Said {
        self.arbiters[i].said(self.since[i], &self.id, place)
    }

    /// The words of `who` at `place`.
    fn words(&self, who: &[usize], place: Place) -> Vec<Voice> {
        who.iter().map(|&i| Voice { arbiter: i as u32, word: Word::Said(Box::new(self.said(i, place))) }).collect()
    }

    /// The same without `me`, whose own book says it.
    fn others(&self, who: &[usize], me: usize, place: Place) -> Vec<Voice> {
        self.words(&who.iter().copied().filter(|i| *i != me).collect::<Vec<_>>(), place)
    }

    fn ticks(&mut self, who: &[usize], n: u64) {
        who.iter().for_each(|i| self.arbiters[*i].ticks(n));
    }

    /// Those of `who` prepare a commit in the first view.
    fn commits(&mut self, who: &[usize], keys: [Root; 2]) {
        for &i in who {
            self.acts(i, Act::Commit { shown: self.shown(keys) }).unwrap();
        }
    }

    fn accept(&mut self, who: &[usize], of: &[usize], view: u32, outcome: Outcome) {
        for &i in who {
            self.acts(i, Act::Accept { view, outcome, prepared: self.others(of, i, Place::Prepare(view)) }).unwrap();
        }
    }

    /// They come to `view` from the one before.
    fn enter(&mut self, who: &[usize], view: u32) {
        let before: Vec<Vec<Voice>> = who.iter().map(|&i| if view > 1 { self.others(who, i, Place::Enter(view - 1)) } else { vec![] }).collect();
        for (&i, words) in who.iter().zip(before) {
            self.acts(i, Act::Enter { view, words, behind: false }).unwrap();
        }
    }

    fn prepare(&self, i: usize, who: &[usize], view: u32, outcome: Outcome, lock: Option<(u32, &[usize])>) -> Act {
        let speaks = self.agreed.terms.panel.first(view) as usize;
        let first = (speaks != i).then(|| self.words(&[speaks], Place::Prepare(view)).remove(0).word);
        let lock = lock.map(|(v, by)| (v, self.others(by, i, Place::Prepare(v))));
        Act::Prepare { view, outcome, entered: self.others(who, i, Place::Enter(view)), lock, first }
    }

    /// The account of party `i` pays by these words.
    fn pays(&mut self, i: usize, key: Root, outcome: Outcome, view: u32, words: &[Voice]) -> Result<(), String> {
        let p = self.agreed.terms.parties[i];
        let to = [ALICE, BO].into_iter().find(|n| addr(*n) == if outcome == Outcome::Commit { p.payee } else { p.payer }).unwrap();
        let (lane, net) = (self.lanes()[i], if i == 0 { &mut self.deed } else { &mut self.money });
        net.take(key, &self.agreed, lane, outcome, view, words.to_vec(), to, p.amount)
    }

    fn has(&self) -> [i128; 4] {
        [self.deed.holds(ALICE, DEED), self.deed.holds(BO, DEED), self.money.holds(ALICE, MONEY), self.money.holds(BO, MONEY)]
    }
}

fn why<T>(r: Result<T, String>) -> String {
    r.err().expect("refused")
}

const DONE: [i128; 4] = [0, 1, PRICE as i128, 1_000 - PRICE as i128];
const BACK: [i128; 4] = [1, 0, 0, 1_000];

/// Lock, confirm, prepare, accept, take, with two arbiters who both have to answer. On the way the whole stake of the first goes to people who had none, and what it wrote is theirs to show.
#[test]
fn a_deed_for_money_across_instances_with_a_change_of_stakes_on_the_way() {
    use Outcome::*;
    let mut w = scene(2, 2, false);
    let [d, m] = w.lanes();
    let deed = w.deed.lock(&w.agreed.terms, d);
    // One side alone confirms nothing, and an account of nobody's making is not the other's.
    let alone = vec![w.deed.show(w.from[0], deed), w.money.show(w.from[1], at(BO))];
    assert!(why(w.deed.confirm(deed, &w.agreed, d, alone)).contains("party 1"));
    let money = w.money.lock(&w.agreed.terms, m);
    let keys = [deed, money];
    // Before all are confirmed nobody is for a commit.
    let shown = w.shown(keys);
    assert!(why(w.acts(0, Act::Commit { shown: shown.clone() })).contains("party 0"));
    w.deed.confirm(deed, &w.agreed, d, shown.clone()).unwrap();
    w.money.confirm(money, &w.agreed, m, shown).unwrap();

    // The next table is one that the stakers have from L1.
    assert!(why(w.arbiters[0].table(1, &table(70))).contains("from L1"));
    w.arbiters[0].table(1, &table(50)).unwrap();
    w.commits(&[0], keys);
    // One of two is not enough, and it does not count twice.
    assert!(why(w.acts(0, Act::Accept { view: 0, outcome: Commit, prepared: vec![] })).contains("1 arbiters of the 2"));
    let mine = w.words(&[0], FIRST);
    assert!(why(w.acts(0, Act::Accept { view: 0, outcome: Commit, prepared: mine.clone() })).contains("twice"));

    // The last block of the old table, and two of the new one.
    w.arbiters[0].slot = 2 * EPOCH_SLOTS + 1;
    w.ticks(&[0, 0, 0], 1);
    let (said, of) = (w.said(0, FIRST), w.agreed.terms.instances[2].clone());
    let walk = Walk::follow(&of, &said.line).unwrap();
    assert_eq!(walk.by.iter().map(|b| b.0).collect::<Vec<_>>(), [0, 0, 0, 1, 1]);
    // Without the table shown, or with the old stakers signing on, there is no word.
    let mut bare = said.clone();
    bare.line.turns.clear();
    assert!(why(bare.check(&of, &w.id, FIRST)).contains("not shown"));
    let mut stale = w.arbiters[0].clone();
    stale.tables.insert(1, table(40));
    stale.line.truncate(said.line.steps.len() + w.since[0] - 2);
    stale.states.truncate(stale.line.len());
    stale.ticks(1);
    stale.tables.insert(1, table(50));
    assert!(why(stale.said(w.since[0], &w.id, FIRST).check(&of, &w.id, FIRST)).contains("not enough of the stake"));

    w.commits(&[1], keys);
    assert!(why(w.acts(1, Act::Accept { view: 0, outcome: Fail, prepared: w.words(&[0], FIRST) })).contains("arbiter 0"));
    w.accept(&[0, 1], &[0, 1], 0, Commit);
    let both = w.words(&[0, 1], Place::Accept(0));
    assert!(why(w.pays(0, deed, Commit, 0, &both[..1])).contains("1 arbiters of the 2"));
    assert!(why(w.pays(0, deed, Commit, 0, &[both[0].clone(), both[0].clone()])).contains("twice"));
    assert!(why(w.pays(0, deed, Fail, 0, &both)).contains("arbiter 0"));
    // That they are for it does not do for that they accepted it.
    assert!(w.pays(0, deed, Commit, 0, &w.words(&[0, 1], FIRST)).is_err());
    assert!(why(w.deed.take(deed, &w.agreed, d, Commit, 0, both.clone(), ALICE, 1)).contains("signature"), "the deed is Bo's now");
    assert!(why(w.money.take(money, &w.agreed, m, Commit, 0, both.clone(), ALICE, PRICE - 1)).contains("pays"));
    w.pays(0, deed, Commit, 0, &both).unwrap();
    w.pays(1, money, Commit, 0, &both).unwrap();
    // The same words take nothing from it again, whatever comes there later.
    let mut more = w.money.clone();
    more.batch(true, |net, b| net.fund(b, money, m, LaneState::Done, ALICE, asset_of(&mint(MONEY)), PRICE)).unwrap();
    assert!(why(more.take(money, &w.agreed, m, Commit, 0, both, ALICE, PRICE)).contains("it has paid"));
    assert_eq!(w.has(), DONE);
}

/// Bo never locks. Before the deadline nobody can say that it failed; from it on anybody can have the arbiters end it, and Alice has her deed back.
#[test]
fn a_step_that_somebody_leaves_ends_after_the_deadline() {
    use Outcome::*;
    let mut w = scene(2, 2, false);
    let deed = w.deed.lock(&w.agreed.terms, w.lanes()[0]);
    assert!(why(w.acts(0, Act::Enter { view: 1, words: vec![], behind: false })).contains("before the deadline"));
    w.ticks(&[0, 1], DEADLINE);
    // Late, nobody is for a commit, also when all are there.
    let mut other = scene(2, 2, false);
    let keys = other.confirmed();
    other.ticks(&[0], DEADLINE);
    assert!(why(other.acts(0, Act::Commit { shown: other.shown(keys) })).contains("deadline"));

    w.enter(&[0, 1], 1);
    // Who speaks second says what the first said, and no view is left before its time.
    assert!(why(w.acts(1, Act::Prepare { view: 1, outcome: Fail, entered: w.words(&[0], Place::Enter(1)), lock: None, first: None })).contains("speaks first"));
    assert!(why(w.acts(0, Act::Enter { view: 2, words: w.words(&[1], Place::Enter(1)), behind: false })).contains("before the view is over"));
    assert!(why(w.acts(0, w.prepare(0, &[0, 1], 1, Commit, None))).contains("nobody accepted"));
    for i in [0, 1] {
        w.acts(i, w.prepare(i, &[0, 1], 1, Fail, None)).unwrap();
    }
    w.accept(&[0, 1], &[0, 1], 1, Fail);
    let both = w.words(&[0, 1], Place::Accept(1));
    assert_eq!(w.deed.holds(ALICE, DEED), 0);
    w.pays(0, deed, Fail, 1, &both).unwrap();
    // Whoever locks afterwards has it back by the same words.
    let money = w.money.lock(&w.agreed.terms, w.lanes()[1]);
    w.pays(1, money, Fail, 1, &both).unwrap();
    assert_eq!(w.has(), BACK);
}

/// Of four arbiters with three that decide, the first is gone before it does anything. A step ends by a commit without it. One that nobody confirmed ends by a fail, though the first view after the
/// deadline is the one in which it would speak first.
#[test]
fn an_arbiter_that_is_gone_holds_up_nobody() {
    use Outcome::*;
    let rest = [1, 2, 3];
    let mut w = scene(4, 3, false);
    assert_eq!(w.agreed.terms.panel.safe(), 3);
    let keys = w.confirmed();
    w.commits(&rest, keys);
    w.accept(&rest, &rest, 0, Commit);
    let words = w.words(&rest, Place::Accept(0));
    assert!(why(w.clone().pays(0, keys[0], Commit, 0, &words[1..])).contains("2 arbiters of the 3"));
    w.pays(0, keys[0], Commit, 0, &words).unwrap();
    w.pays(1, keys[1], Commit, 0, &words).unwrap();
    assert_eq!(w.has(), DONE);

    let mut w = scene(4, 3, false);
    let deed = w.deed.lock(&w.agreed.terms, w.lanes()[0]);
    w.ticks(&rest, DEADLINE);
    w.enter(&rest, 1);
    // Nobody speaks for the first.
    let act = Act::Prepare { view: 1, outcome: Fail, entered: w.others(&rest, 1, Place::Enter(1)), lock: None, first: None };
    assert!(why(w.acts(1, act)).contains("speaks first"));
    w.ticks(&rest, PATIENCE);
    // The third is slow, and catches up with the two that went on: that is one more than may be gone.
    let before: Vec<_> = [1, 2].map(|i| w.others(&rest, i, Place::Enter(1))).into();
    for (i, words) in [1, 2].into_iter().zip(before) {
        w.acts(i, Act::Enter { view: 2, words, behind: false }).unwrap();
    }
    assert!(why(w.acts(3, Act::Enter { view: 2, words: w.words(&[1], Place::Enter(2)), behind: true })).contains("1 arbiters of the 2"));
    w.acts(3, Act::Enter { view: 2, words: w.words(&[1, 2], Place::Enter(2)), behind: true }).unwrap();
    for i in rest {
        w.acts(i, w.prepare(i, &rest, 2, Fail, None)).unwrap();
    }
    // It has left the view before, and says nothing there any more.
    assert!(why(w.acts(1, Act::Accept { view: 1, outcome: Fail, prepared: vec![] })).contains("has left"));
    w.accept(&rest, &rest, 2, Fail);
    w.pays(0, deed, Fail, 2, &w.words(&rest, Place::Accept(2))).unwrap();
    assert_eq!(w.deed.holds(ALICE, DEED), 1);
}

/// Three accepted a commit and Bo has his deed. Whoever has the arbiters go on finds no way to a fail: every three of them have one that accepted, and come with its lock.
#[test]
fn what_was_decided_stays_in_every_later_view() {
    use Outcome::*;
    let mut w = scene(4, 3, false);
    let keys = w.confirmed();
    w.commits(&[0, 1, 2], keys);
    w.accept(&[0, 1, 2], &[0, 1, 2], 0, Commit);
    w.pays(0, keys[0], Commit, 0, &w.words(&[0, 1, 2], Place::Accept(0))).unwrap();
    let all = [0, 1, 2, 3];
    w.ticks(&all, DEADLINE);
    w.enter(&all, 1);
    assert_eq!(w.said(3, Place::Enter(1)).record.entry, Entry::Lock(None));
    assert_eq!(w.said(0, Place::Enter(1)).record.entry, Entry::Lock(Some((0, Commit))));
    for of in [[0, 1, 3], [0, 2, 3], [0, 1, 2]] {
        assert!(w.clone().acts(0, w.prepare(0, &of, 1, Fail, None)).is_err(), "{of:?}");
        // Nor with the lock and another outcome than it is of.
        assert!(w.clone().acts(0, w.prepare(0, &of, 1, Fail, Some((0, &[0, 1, 2])))).is_err(), "{of:?}");
    }
    let of = [0, 1, 3];
    for i in all {
        let of = if of.contains(&i) { &of[..] } else { &[0, 1, 2] };
        w.acts(i, w.prepare(i, of, 1, Commit, Some((0, &[0, 1, 2])))).unwrap();
    }
    w.accept(&[1, 2, 3], &all, 1, Commit);
    w.pays(1, keys[1], Commit, 1, &w.words(&[1, 2, 3], Place::Accept(1))).unwrap();
    assert_eq!(w.has(), DONE);
}

/// All of the first arbiter's stakers are for a commit to one, and leave the first view with nothing accepted to the other. With the second one safe no two accounts pay by different outcomes. The two lines convict the first
/// arbiter's stakers by two signatures each, and by that conviction the step goes on without it, though both of two have to answer.
#[test]
fn an_arbiter_that_says_two_things_splits_nothing_and_is_convicted() {
    use Outcome::*;
    for passes in [false, true] {
        let mut w = scene(2, 2, passes);
        let keys = w.confirmed();
        w.ticks(&[0], 1);
        let mut fork = w.arbiters[0].clone();
        w.commits(&[0, 1], keys);
        fork.ticks(DEADLINE);
        fork.acts(&w.agreed, Act::Enter { view: 1, words: vec![], behind: false }).unwrap();
        let of = &w.agreed.terms.instances[2].clone();
        let [x, y] = [w.arbiters[0].follow(w.since[0]), fork.follow(w.since[0])];

        let (c, v) = disagreement(of, &x, &y).unwrap();
        assert_eq!((v.case, v.epoch, v.stake, v.total, v.culprits.len(), c.line.steps.len()), (AuditCase::NonCollinearChains, 0, 100, 100, 4, 1));
        assert_eq!(v.pairs.len(), 4);
        for (staker, said) in &v.pairs {
            // What L1 takes a bond for.
            assert!(operator::judge(staker, &of.vault, |_| None, |_: &()| unreachable!(), &operator::Fault::TwoFinals(*said)));
        }
        assert!(disagreement(of, &x, &x).is_err());

        // It goes no further, and the second has not heard the first's word for a commit. The step ends by a fail with the conviction for every word of the first.
        let guilty = Voice { arbiter: 0, word: Word::Convicted(Box::new(c)) };
        w.ticks(&[1], DEADLINE);
        w.acts(1, Act::Enter { view: 1, words: vec![], behind: false }).unwrap();
        let first = Some(guilty.word.clone());
        let r = w.acts(1, Act::Prepare { view: 1, outcome: Fail, entered: vec![guilty.clone()], lock: None, first });
        if !passes {
            assert!(why(r).contains("did not agree"));
            continue;
        }
        r.unwrap();
        w.acts(1, Act::Accept { view: 1, outcome: Fail, prepared: vec![guilty.clone()] }).unwrap();
        let words = [guilty.clone(), w.words(&[1], Place::Accept(1)).remove(0)];
        // A commit pays nobody: the second accepted none.
        let mut twice = w.clone();
        assert!(twice.acts(1, Act::Accept { view: 0, outcome: Commit, prepared: vec![guilty.clone()] }).is_err());
        assert!(why(w.pays(0, keys[0], Commit, 1, &words)).contains("arbiter 1"));
        w.pays(0, keys[0], Fail, 1, &words).unwrap();
        w.pays(1, keys[1], Fail, 1, &words).unwrap();
        assert_eq!(w.has(), BACK);
    }
}

/// A line that is longer than anybody takes at once is shown in parts. A book has how far another instance was followed, and an account has it, from the slot in its terms on.
#[test]
fn what_an_arbiter_wrote_late_is_shown_in_parts() {
    use Outcome::*;
    let mut w = scene(2, 2, false);
    let keys = w.confirmed();
    w.commits(&[0], keys);
    w.ticks(&[0, 0], 1);
    // The second follows the first up to here, and on, and then takes its word from there alone.
    let (a, vault, n) = (Box::new(w.agreed.clone()), w.arbiters[0].vault, w.arbiters[0].number());
    let start = w.agreed.terms.instances[2].clone();
    let cut = |w: &Scene, from: usize, to: usize| {
        let mut l = w.arbiters[0].follow(from);
        l.steps.truncate(to - from);
        l
    };
    let mut before: Option<Reached> = None;
    for (from, to) in [(w.since[0], n - 1), (n - 1, n)] {
        let line = cut(&w, from, to);
        let instance = before.as_ref().map_or(&start, |r| &r.instance).after(&line).unwrap();
        let times = before.as_ref().map_or(0, |r| r.times + 1);
        let key = super::book::reached_key(&w.id, &vault, times);
        let leg = BookLeg { path: w.arbiters[1].book.path(&key), action: BookMove::Follow { agreed: a.clone(), vault, before: before.clone(), line } };
        // From where it was not followed to there is no going on.
        let mut skips = leg.clone();
        let BookMove::Follow { before: b, line, .. } = &mut skips.action else { unreachable!() };
        (*b, *line) = (None, cut(&w, n - 1, n));
        assert!(why(w.arbiters[1].clone().write(skips)).contains("does not go on"));
        w.arbiters[1].write(leg).unwrap();
        before = Some(Reached { times, instance, path: w.arbiters[1].book.path(&key) });
    }
    w.ticks(&[0], 1);
    w.commits(&[1], keys);
    let reached = |w: &Scene| {
        let r = before.clone().unwrap();
        vec![Reached { path: w.arbiters[1].book.path(&super::book::reached_key(&w.id, &vault, r.times)), ..r }]
    };
    let from_there = |w: &Scene, place| Voice { arbiter: 0, word: Word::Said(Box::new(w.arbiters[0].said(n, &w.id, place))) };
    let act = Act::Accept { view: 0, outcome: Commit, prepared: vec![from_there(&w, FIRST)] };
    assert!(why(w.acts(1, act.clone())).contains("does not go on"), "from the terms on that is no line");
    let mut bogus = reached(&w);
    bogus[0].instance.table = weights(&table(70));
    assert!(why(w.arbiters[1].clone().write(act.clone().leg(&w.agreed, &w.arbiters[1].book, bogus))).contains("followed so far"));
    let leg = act.leg(&w.agreed, &w.arbiters[1].book, reached(&w));
    w.arbiters[1].write(leg).unwrap();
    w.accept(&[0], &[0, 1], 0, Commit);

    // The deed's account does the same.
    let (d, line) = (w.lanes()[0], cut(&w, w.since[0], n));
    let there = start.after(&line).unwrap();
    let goes = |w: &mut Scene| {
        let leg = LaneLeg { key: d, before: LaneState::Confirmed, reached: vec![], agreed: Some(w.agreed.clone()), action: Move::Follow { vault, line: line.clone() } };
        let to = LaneState::Confirmed.commitment(std::slice::from_ref(&there));
        w.deed.batch(true, |net, b| net.act(b, vec![(keys[0], to, moves(0, 0), shows(move |_| Proof::Lane(Box::new(leg.clone()))))]))
    };
    assert!(w.deed.ledger.slot < FOLLOWS && why(goes(&mut w)).contains("before its time"));
    w.deed.ticks(FOLLOWS);
    goes(&mut w).unwrap();
    // Nobody takes it for confirmed from then on.
    assert!(why(w.clone().acts(1, Act::Commit { shown: w.shown(keys) })).contains("party 0"));
    let words = vec![from_there(&w, Place::Accept(0)), w.words(&[1], Place::Accept(0)).remove(0)];
    let agreed = w.agreed.clone();
    let took = |w: &mut Scene, reached: Vec<Instance>, words: &[Voice]| {
        let (agreed, words) = (agreed.clone(), words.to_vec());
        let to = LaneState::Done.commitment(&reached);
        w.deed.batch(true, |net, b| {
            let leg = move |s: &Digest| {
                let action = Move::Take { outcome: Commit, view: 0, words: words.clone(), signature: who(BO).sign(s).to_bytes() };
                Proof::Lane(Box::new(LaneLeg { key: d, before: LaneState::Confirmed, reached: reached.clone(), agreed: Some(agreed.clone()), action }))
            };
            net.act(b, vec![(keys[0], to, moves(asset_of(&mint(DEED)), -1), shows(leg)), (at(BO), PLAIN, moves(asset_of(&mint(DEED)), 1), signed(BO))])
        })
    };
    let mut other = there.clone();
    other.table = weights(&table(70));
    assert!(why(took(&mut w.clone(), vec![other], &words)).contains("states"));
    // What it takes from there it takes from the terms on as well, so that nobody spoils it by following an arbiter along the other of two lines.
    let whole = w.words(&[0, 1], Place::Accept(0));
    took(&mut w.clone(), vec![there.clone()], &whole).unwrap();
    took(&mut w, vec![there], &words).unwrap();
    assert_eq!(w.deed.holds(BO, DEED), 1);
}

/// Every way in which an instance breaks its word, with who is convicted; and beside each what looks like it and convicts nobody.
#[test]
fn nine_ways_to_break_ones_word() {
    use AuditCase::*;
    let w = scene(2, 2, true);
    let (of, id, n) = (&w.agreed.terms.instances[2], w.id, w.since[0]);
    let lane = Some((&id, DEADLINE));
    let base = {
        let mut r = w.arbiters[0].clone();
        r.table(1, &table(50)).unwrap();
        r
    };
    let turn = |net: &mut Net| {
        net.slot = 2 * EPOCH_SLOTS + 1;
        net.ticks(1);
    };
    let line = |net: &Net, upto: usize| {
        let mut l = net.follow(n);
        l.steps.truncate(upto);
        l
    };
    let old: Vec<Address> = table(40).iter().map(|s| addr(s.0)).collect();
    let new: Vec<Address> = table(50).iter().map(|s| addr(s.0)).collect();
    let judged = |c: &Conviction, case, who: &[Address]| {
        let v = judge(of, lane, c).unwrap();
        goes_and_comes(c);
        assert_eq!((v.case, v.culprits.iter().copied().collect::<std::collections::BTreeSet<_>>()), (case, who.iter().copied().collect()), "{case:?}");
        assert!(3 * u128::from(v.stake) > u128::from(v.total));
        v
    };

    // Two statements of the number after the line.
    let twice = |a: &Net, b: &Net, head| {
        let i = base.number();
        Conviction { line: line(a, i - n), fault: Fault::Twice { a: a.line[i].clone(), b: b.line[i].clone(), head } }
    };
    let [mut a, mut b, mut c, mut d] = [(); 4].map(|()| base.clone());
    a.ticks(1);
    b.ticks(2);
    turn(&mut c);
    d.slot = 2 * EPOCH_SLOTS + 9;
    d.ticks(3);
    judged(&twice(&a, &b, None), NonCollinearChains, &old);
    judged(&twice(&a, &c, None), PastHandover, &old);
    judged(&twice(&c, &d, None), TwoSuccessors, &old);
    // After another statement before it.
    let mut e = w.arbiters[0].clone();
    e.ticks(4);
    e.ticks(1);
    let head = e.line[e.number() - 2].named.statement;
    let v = judged(&twice(&a, &e, Some(head)), TwoHeads, &old);
    assert!(v.pairs.iter().all(|p| p.1[0].0.conflicts(&p.1[1].0)));
    // Nobody is convicted by one statement, by two of different numbers, by a statement whose history is not shown, or by a third of the stake and no more.
    assert!(judge(of, lane, &twice(&a, &a, None)).is_err() && judge(of, lane, &twice(&a, &e, None)).is_err());
    let mut later = a.clone();
    later.ticks(1);
    let i = base.number();
    let two_numbers = Conviction { line: line(&a, i - n), fault: Fault::Twice { a: b.line[i].clone(), b: later.line[i + 1].clone(), head: Some(a.line[i].named.statement) } };
    assert!(judge(of, lane, &two_numbers).is_err());
    let few = |c: &mut Conviction, keep: &[u8]| {
        let Fault::Twice { b, .. } = &mut c.fault else { unreachable!() };
        b.signatures.retain(|s| keep.iter().any(|k| addr(*k) == s.0));
    };
    let mut c70 = twice(&a, &b, None);
    few(&mut c70, &[40, 41]);
    assert_eq!(judge(of, lane, &c70).unwrap().culprits.len(), 2);
    few(&mut c70, &[40]);
    assert!(judge(of, lane, &c70).is_err());

    // One statement of a state that does not follow.
    let (commit, fail) = (Record { entry: Entry::Vote(Outcome::Commit), slot: 0 }, Record { entry: Entry::Vote(Outcome::Fail), slot: 0 });
    let mut wrote = base.clone();
    wrote.forge(&id, Some(commit));
    let altered = |net: &Net, now, gone: bool| {
        let (p, last) = (net.paths(n, &id), net.number() - 1 - n);
        let after = (!gone).then(|| p[last].clone());
        Conviction { line: net.follow(n), fault: Fault::Altered { step: id, place: FIRST, since: (base.number() - n) as u32, was: commit, now, paths: [p[base.number() - n].clone(), p[last - 1].clone()], after } }
    };
    for later in [false, true] {
        let mut net = wrote.clone();
        if later {
            turn(&mut net);
        }
        net.ticks(1);
        let who = if later { &new } else { &old };
        assert!(judge(of, lane, &altered(&net, Some(commit), false)).is_err(), "it is as it was");
        let mut over = net.clone();
        over.forge(&id, Some(fail));
        judged(&altered(&over, Some(fail), false), if later { StatementAgainstInheritedRecord } else { BothIncompatibleStatements }, who);
        // And its line says nothing to anybody.
        let mut said = over.said(n, &id, FIRST);
        assert!(why(said.check(of, &id, FIRST)).contains("another"));
        said.record = fail;
        assert!(said.check(of, &id, FIRST).is_err());
        let mut gone = net.clone();
        gone.forge(&id, None);
        judged(&altered(&gone, None, false), if later { RecordLostAcrossEpoch } else { MissingRecordAtStatementDigest }, who);
        assert!(judge(of, lane, &altered(&gone, Some(fail), false)).is_err());
        // The book itself under another key.
        let mut taken = net.clone();
        taken.batch(false, |_, b| {
            b.register([3, 3, 3, 3]).unwrap();
            b.upgrade(address(), [3, 3, 3, 3], Auth::Claimed).unwrap();
            vec![]
        })
        .unwrap();
        judged(&altered(&taken, None, true), if later { RecordLostAcrossEpoch } else { MissingRecordAtStatementDigest }, who);
        assert!(judge(of, lane, &altered(&net, None, true)).is_err(), "the book is there");
    }

    // An outcome out of its time, by the deadline of its own step alone.
    let late = |net: &Net, step: Root, record| {
        let p = net.paths(n, &step);
        Conviction { line: net.follow(n), fault: Fault::Late { step, place: FIRST, record, before: Some(p[p.len() - 2].clone()), after: p[p.len() - 1].clone() } }
    };
    // Out of the first view before the deadline.
    let mut early = base.clone();
    let out = Record { entry: Entry::Lock(None), slot: 0 };
    let key = place_key(&id, Place::Enter(1));
    early.book.write(key, out.to_bytes().to_vec());
    early.sets(false, |_| Proof::Signed { desc: VkDesc::Gate, signature: [0; 64] }).unwrap();
    let p: Vec<Path> = early.states[n..].iter().map(|s| s.2.path(&key)).collect();
    let leaves = |step| Conviction { line: early.follow(n), fault: Fault::Late { step, place: Place::Enter(1), record: out, before: Some(p[p.len() - 2].clone()), after: p[p.len() - 1].clone() } };
    judged(&leaves(id), WrongHeightAgainstDeadline, &old);
    assert!(judge(of, Some((&id, 0)), &leaves(id)).is_err(), "it is not before the deadline of 0");
    let mut slow = base.clone();
    slow.ticks(DEADLINE);
    let mut lies = slow.clone();
    let r = Record { entry: Entry::Vote(Outcome::Commit), slot: DEADLINE };
    slow.forge(&id, Some(r));
    judged(&late(&slow, id, r), WrongHeightAgainstDeadline, &old);
    // A slot before the deadline that its batch had not.
    let r = Record { entry: Entry::Vote(Outcome::Commit), slot: DEADLINE - 1 };
    lies.forge(&id, Some(r));
    judged(&late(&lies, id, r), WrongHeightAgainstDeadline, &old);
    assert!(lies.said(n, &id, FIRST).check(of, &id, FIRST).is_err());
    // A safe arbiter's commit of another step, whose deadline is later, is no fault in this one.
    let mut terms = w.agreed.terms.clone();
    terms.panel.arbiters[0].deadline = 100;
    let other = agree(terms).terms.id();
    let mut honest = base.clone();
    honest.ticks(DEADLINE);
    honest.forge(&other, Some(Record { entry: Entry::Vote(Outcome::Commit), slot: DEADLINE }));
    let framed = late(&honest, other, Record { entry: Entry::Vote(Outcome::Commit), slot: DEADLINE });
    assert!(why(judge(of, lane, &framed)).contains("another step"));
    assert!(judge(of, Some((&other, 100)), &framed).is_err() && judge(of, None, &framed).is_err());
    // In its time.
    let mut good = base.clone();
    good.forge(&id, Some(commit));
    assert!(judge(of, lane, &late(&good, id, commit)).is_err());
    // What an arbiter did to another step's record convicts it in this one as well, whatever its place in either.
    let mut elsewhere = base.clone();
    elsewhere.forge(&other, Some(commit));
    elsewhere.forge(&other, Some(fail));
    let p = elsewhere.paths(n, &other);
    let last = p.len() - 1;
    let fault = Fault::Altered { step: other, place: FIRST, since: last as u32 - 1, was: commit, now: Some(fail), paths: [p[last - 1].clone(), p[last - 1].clone()], after: Some(p[last].clone()) };
    let c = Conviction { line: elsewhere.follow(n), fault };
    assert_eq!(judge(of, None, &c).unwrap().case, BothIncompatibleStatements);
    judged(&c, BothIncompatibleStatements, &old);
}

/// The step's name is of everything in its terms, so nobody lowers what an instance's word takes after the payers signed; and terms that are none are refused.
#[test]
fn the_name_is_of_all_the_terms() {
    let w = scene(2, 2, false);
    let t = &w.agreed.terms;
    let with = |f: &dyn Fn(&mut Terms)| {
        let mut t = t.clone();
        f(&mut t);
        t
    };
    let other: [(bool, &dyn Fn(&mut Terms)); 18] = [
        (true, &|t| t.instances[2].rule = Rule { num: 3, den: 4 }),
        (true, &|t| t.passes_convicted = true),
        (true, &|t| t.panel.arbiters[1].deadline += 1),
        (true, &|t| t.panel.arbiters.swap(0, 1)),
        (true, &|t| t.panel.patience += 1),
        (true, &|t| t.parties[1].follows += 1),
        (false, &|t| t.panel.answers = 1),
        (false, &|t| t.panel.answers = 3),
        (true, &|t| t.parties[0].amount += 1),
        (true, &|t| t.instances[2].table.total += 1),
        (true, &|t| t.instances[3].last.slot += 1),
        (false, &|t| t.instances[2].rule = Rule { num: 1, den: 2 }),
        (false, &|t| t.panel.arbiters[1] = t.panel.arbiters[0]),
        (false, &|t| t.parties[1].vault = t.parties[0].vault),
        (false, &|t| drop(t.instances.pop())),
        (false, &|t| t.instances[2].table.total = 1),
        (false, &|t| t.instances[1].ledger = t.instances[0].ledger),
        (false, &|t| t.parties[0].amount = 0),
    ];
    let mut names = std::collections::BTreeSet::from([t.id()]);
    for (i, (sound, f)) in other.iter().enumerate() {
        let u = with(f);
        assert_eq!(u.sound(), *sound, "{i}");
        assert!(names.insert(u.id()), "{i}: the same name");
        assert!(Agreed { terms: u.clone(), signatures: w.agreed.signatures.clone() }.check().is_err(), "{i}: signatures of other terms");
        assert_eq!(agree(u).check().is_ok(), *sound, "{i}");
    }
    assert!(Rule::TWO_THIRDS.met(67, 100) && !Rule::TWO_THIRDS.met(66, 99) && !(Rule { num: 1, den: 1 }).sound());
}

/// The bound of Lean's `price`, and that every record reads back as itself alone.
#[test]
fn the_numbers_of_a_panel() {
    let panel = |m: u8, answers| Panel { arbiters: (0..m).map(|i| Arbiter { vault: [i; 32], deadline: 0, seals: [0; 4] }).collect(), answers, patience: 1 };
    for m in 1..=6u8 {
        for l in 0..=u32::from(m) + 1 {
            let p = panel(m, l);
            assert_eq!(p.sound(), l <= m.into() && 2 * l > m.into(), "{m} {l}");
            if p.sound() {
                // Two sets of `l` always share one that is safe, and with one safe fewer they need not.
                let sets = |k: u32| (0u32..1 << m).filter(move |s| s.count_ones() == k);
                let agree = |safe: u32| sets(l).all(|a| sets(l).all(|b| sets(safe).all(|s| a & b & s != 0)));
                assert!(agree(p.safe() as u32) && !agree(p.safe() as u32 - 1), "{m} {l}");
            }
        }
    }
    let p = panel(4, 3);
    assert_eq!((1..=5).map(|v| p.first(v)).collect::<Vec<_>>(), [0, 1, 2, 3, 0]);
    use Outcome::*;
    let entries = [Entry::Vote(Commit), Entry::Vote(Fail), Entry::Lock(None), Entry::Lock(Some((0, Commit))), Entry::Lock(Some((7, Fail)))];
    let bytes: std::collections::BTreeSet<_> = entries.iter().map(|e| Record { entry: *e, slot: 5 }.to_bytes()).collect();
    assert_eq!(bytes.len(), entries.len());
    assert!(entries.iter().all(|e| Record::from_bytes(&Record { entry: *e, slot: 5 }.to_bytes()) == Some(Record { entry: *e, slot: 5 })));
    assert!(Record::from_bytes(&[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).is_none(), "a vote has no view");
}

#[test]
fn one_value_a_key_and_none_is_written_over() {
    let mut b = Book::default();
    assert_eq!(b.root(), super::book::empty());
    let keys: Vec<Root> = (0..20u64).map(|n| [n % 4, n, 0, n << 60]).collect();
    for (n, k) in keys.iter().enumerate() {
        let (root, path, value) = (b.root(), b.path(k), vec![n as u8; n]);
        assert_eq!(path.root(k, None), Some(root));
        let next = path.write(&root, k, &value).unwrap();
        assert!(b.write(*k, value.clone()) && !b.write(*k, vec![]));
        assert_eq!(b.root(), next);
        assert!(b.path(k).write(&next, k, &value).is_none(), "it is written");
    }
    for (n, k) in keys.iter().enumerate() {
        let p = b.path(k);
        assert_eq!(p.root(k, Some(&vec![n as u8; n])), Some(b.root()));
        assert!([None, Some(&[1u8, 2][..])].iter().all(|v| p.root(k, *v) != Some(b.root())));
        let mut more = p.clone();
        more.beside.push([1; 4]);
        assert!(more.root(k, None).is_none());
        more.beside.truncate(1);
        assert!(p.beside.len() < 2 || more.root(k, None).is_none());
    }
}
