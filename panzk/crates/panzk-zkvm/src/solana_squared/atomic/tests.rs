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
use super::book::{Book, Outcome, Path, Record, address, outcome_key, table_key};
use super::line::{Instance, Line, Rule, Said, Shown, Sight, Step, Turn, Walk};
use super::wire::Wire;
use super::*;
use crate::solana_squared::batch::Place;
use crate::solana_squared::certified::{Certified, Named, Signature};
use crate::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use crate::solana_squared::operator;
use crate::solana_squared::step::claims::{ClaimBundle, discharge, vk_of};
use crate::solana_squared::step::settle::header_of;
use crate::solana_squared::step::{Auth, Batch, Ledger, Moves, StepLeg, Transaction, asset_of, mint_entry, tx_of};
use crate::solana_squared::{Account, NATIVE, VkAccount, solana_key};

const PLAIN: Root = [7, 0, 0, 0];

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
        let place = Place { instance: self.vault, epoch: 0, seq: self.number() as u64, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32] };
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
        let leg = LaneLeg { key: lane, before: is, agreed: None, action: Move::Fund };
        self.act(b, vec![
            (at(by), PLAIN, moves(asset, -(n as i64)), signed(by)),
            (key, is.commitment(), moves(asset, n as i64), shows(move |_| Proof::Lane(Box::new(leg.clone())))),
        ])
    }

    /// `payer` moves what it gives in `lane` into a new account under the step's key. Its address.
    fn lock(&mut self, t: &Terms, lane: LaneKey) -> Root {
        let (p, vk, mut made) = (t.parties[lane.party as usize], vk_of(&VkDesc::Lane(lane)), None);
        let payer = [ALICE, BO].into_iter().find(|n| addr(*n) == p.payer).unwrap();
        self.batch(true, |net, b| {
            b.register(vk).unwrap();
            let key = b.create(vk, None, LaneState::Locked.commitment(), 0).unwrap();
            made = Some(key);
            net.fund(b, key, lane, LaneState::Locked, payer, p.asset, p.amount)
        })
        .unwrap();
        made.unwrap()
    }

    fn lane(&mut self, key: Root, from: LaneState, to: LaneState, leg: impl Fn(&Digest) -> LaneLeg + 'static) -> Result<(), String> {
        self.batch(true, |net, b| {
            assert_eq!(b.ledger().get(&key).unwrap().as_vk().unwrap().commitment, wide(&from.commitment()));
            net.act(b, vec![(key, to.commitment(), moves(0, 0), shows(move |d| Proof::Lane(Box::new(leg(d)))))])
        })
    }

    fn confirm(&mut self, key: Root, a: &Agreed, lane: LaneKey, shown: Vec<Shown>) -> Result<(), String> {
        let leg = LaneLeg { key: lane, before: LaneState::Locked, agreed: Some(a.clone()), action: Move::Confirm { shown } };
        self.lane(key, LaneState::Locked, LaneState::Confirmed, move |_| leg.clone())
    }

    /// `by` takes `n` out of the account at `key` to its own.
    fn take(&mut self, key: Root, a: &Agreed, lane: LaneKey, outcome: Outcome, words: Vec<Word>, by: u8, n: u64) -> Result<(), String> {
        let (p, a) = (a.terms.parties[lane.party as usize], a.clone());
        let was = self.ledger.get(&key).unwrap().as_vk().unwrap().commitment;
        let before = [LaneState::Locked, LaneState::Confirmed, LaneState::Done].into_iter().find(|s| wide(&s.commitment()) == was).unwrap();
        self.batch(true, |net, b| {
            let leg = move |d: &Digest| {
                let action = Move::Take { outcome, words: words.clone(), signature: who(by).sign(d).to_bytes() };
                Proof::Lane(Box::new(LaneLeg { key: lane, before, agreed: Some(a.clone()), action }))
            };
            net.act(b, vec![(key, LaneState::Done.commitment(), moves(p.asset, -(n as i64)), shows(leg)), (at(by), PLAIN, moves(p.asset, n as i64), signed(by))])
        })
    }

    /// An entry in the book. Unchecked, whatever is said of it.
    fn write(&mut self, checked: bool, action: BookMove) -> Result<(), String> {
        let tables = self.tables.iter().map(|(e, t)| (*e, weights(t))).collect();
        let (inst, slot) = (self.inst(), self.ledger.slot);
        let (key, value) = match &action {
            BookMove::Decide { agreed, outcome, .. } => (outcome_key(&agreed.terms.id()), Record { outcome: *outcome, slot }.to_bytes().to_vec()),
            BookMove::Table { .. } => BookLeg { path: Path::default(), action: action.clone() }.entry(&inst, slot, &tables)?,
        };
        let path = self.book.path(&key);
        assert!(self.book.write(key, value));
        self.sets(checked, move |_| Proof::Book(Box::new(BookLeg { path: path.clone(), action: action.clone() })))
    }

    /// The account of the book gets the root of what `self.book` is.
    fn sets(&mut self, checked: bool, leg: impl Fn(&Digest) -> Proof + 'static) -> Result<(), String> {
        let kept = self.states.last().unwrap().2.clone();
        let to = self.book.root();
        self.batch(checked, |net, b| net.act(b, vec![(address(), to, moves(0, 0), shows(leg))])).inspect_err(|_| self.book = kept)
    }

    /// Corrupt stakers have `r` for `step` in their book, or nothing.
    fn forge(&mut self, step: &Root, r: Option<Record>) {
        let mut b = Book::default();
        for (e, t) in &self.tables {
            if self.book.get(&table_key(*e)).is_some() {
                b.write(table_key(*e), table_value(&weights(t)).to_vec());
            }
        }
        r.map(|r| b.write(outcome_key(step), r.to_bytes().to_vec()));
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
        self.states[n..].iter().map(|s| s.2.path(&outcome_key(step))).collect()
    }

    fn said(&self, n: usize, step: &Root) -> Said {
        let at = |i: usize| self.states[i].2.get(&outcome_key(step));
        let since = (n..self.number()).find(|i| at(*i).is_some()).expect("a record");
        let r = at(since).unwrap();
        let record = Record { outcome: if r[0] == 1 { Outcome::Commit } else { Outcome::Fail }, slot: u64::from_le_bytes(r[1..].try_into().unwrap()) };
        Said { line: self.follow(n), since: (since - n) as u32, record, paths: self.paths(n, step) }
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

/// Alice's deed is in the first, Bo's money in the second, and two others decide. The stakes of the first arbiter are others' from epoch 1 on.
struct World4 {
    deed: Net,
    money: Net,
    first: Net,
    second: Net,
    agreed: Agreed,
    id: Root,
    /// The statement of each from which its word is taken.
    from: [usize; 4],
}

const DEADLINE: u64 = 10;
const PRICE: u64 = 600;

fn table(first: u8) -> Table {
    vec![(first, 40), (first + 1, 30), (first + 2, 20), (first + 3, 10)]
}

fn agree(terms: Terms) -> Agreed {
    let id = terms.id();
    let signatures = terms.parties.iter().map(|p| [ALICE, BO].into_iter().find(|n| addr(*n) == p.payer).map(|n| who(n).sign(&agreement(&id)).to_bytes()).unwrap()).collect();
    Agreed { terms, signatures }
}

fn world(passes_convicted: bool) -> World4 {
    let deed = Net::new(0x11, Some((ALICE, DEED, 1)), &[(0, table(20))]);
    let money = Net::new(0x12, Some((BO, MONEY, 1_000)), &[(0, table(30))]);
    let first = Net::new(0x21, None, &[(0, table(40)), (1, table(50))]);
    let second = Net::new(0x22, None, &[(0, table(60))]);
    let party = |net: &Net, payer, payee, m, amount| Party { vault: net.vault, payer: addr(payer), payee: addr(payee), asset: asset_of(&mint(m)), amount };
    let terms = Terms {
        parties: vec![party(&deed, ALICE, BO, DEED, 1), party(&money, BO, ALICE, MONEY, PRICE)],
        arbiters: vec![first.vault, second.vault],
        deadline: DEADLINE,
        passes_convicted,
        instances: [&deed, &money, &first, &second].map(|n| n.instance(n.number())).into(),
    };
    let from = [&deed, &money, &first, &second].map(Net::number);
    let agreed = agree(terms);
    World4 { id: agreed.terms.id(), deed, money, first, second, agreed, from }
}

impl World4 {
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

    fn decide(&self, outcome: Outcome, shown: Vec<Shown>, words: Vec<Word>) -> BookMove {
        BookMove::Decide { agreed: Box::new(self.agreed.clone()), outcome, shown, words }
    }

    fn word(&self, of: &Net, i: usize) -> Word {
        Word::Said(Box::new(of.said(self.from[i], &self.id)))
    }

    /// The account of party `i` pays by these words.
    fn pays(&mut self, i: usize, key: Root, outcome: Outcome, words: &[Word]) -> Result<(), String> {
        let p = self.agreed.terms.parties[i];
        let to = [ALICE, BO].into_iter().find(|n| addr(*n) == if outcome == Outcome::Commit { p.payee } else { p.payer }).unwrap();
        let (lane, net) = (self.lanes()[i], if i == 0 { &mut self.deed } else { &mut self.money });
        net.take(key, &self.agreed, lane, outcome, words.to_vec(), to, p.amount)
    }
}

fn why<T>(r: Result<T, String>) -> String {
    r.err().expect("refused")
}

/// Lock, confirm, commit, endorse, take. On the way the whole stake of the first arbiter goes to people who had none, and its record is theirs to show.
#[test]
fn a_deed_for_money_across_instances_with_a_change_of_stakes_on_the_way() {
    let mut w = world(false);
    let [d, m] = w.lanes();
    let deed = w.deed.lock(&w.agreed.terms, d);
    // One side alone confirms nothing, and an account of nobody's making is not the other's.
    let alone = vec![w.deed.show(w.from[0], deed), w.money.show(w.from[1], at(BO))];
    assert!(why(w.deed.confirm(deed, &w.agreed, d, alone)).contains("party 1"));
    let money = w.money.lock(&w.agreed.terms, m);
    let keys = [deed, money];
    // Before all are confirmed nobody commits.
    let commit = w.decide(Outcome::Commit, w.shown(keys), vec![]);
    assert!(why(w.first.write(true, commit)).contains("party 0"));
    w.deed.confirm(deed, &w.agreed, d, w.shown(keys)).unwrap();
    w.money.confirm(money, &w.agreed, m, w.shown(keys)).unwrap();

    let commit = w.decide(Outcome::Commit, w.shown(keys), vec![]);
    let table = |net: &Net, epoch| BookMove::Table { epoch, table: weights(&net.tables[&epoch]) };
    // The next table is one that the stakers have from L1.
    let wrong = BookMove::Table { epoch: 1, table: weights(&self::table(70)) };
    assert!(why(w.first.write(true, wrong)).contains("from L1"));
    w.first.write(true, table(&w.first.clone(), 1)).unwrap();
    w.first.write(true, commit.clone()).unwrap();
    // Its book has one outcome of a step, whatever is shown.
    w.first.ticks(DEADLINE);
    let mut again = w.first.clone();
    again.book = Book::default();
    assert!(why(again.write(true, w.decide(Outcome::Fail, vec![], vec![]))).contains("entry there already"));

    // The last block of the old table, and two of the new one.
    w.first.slot = 2 * EPOCH_SLOTS + 1;
    w.first.ticks(1);
    w.first.ticks(1);
    w.first.ticks(1);
    let said = w.first.said(w.from[2], &w.id);
    let walk = Walk::follow(&w.agreed.terms.instances[2], &said.line).unwrap();
    assert_eq!(walk.by.iter().map(|b| b.0).collect::<Vec<_>>(), [0, 0, 0, 0, 1, 1]);
    // Without the table shown, or with the old stakers signing on, there is no word.
    let mut bare = said.clone();
    bare.line.turns.clear();
    assert!(why(bare.check(&w.agreed.terms.instances[2], &w.id)).contains("not shown"));
    let mut stale = w.first.clone();
    stale.tables.insert(1, self::table(40));
    stale.line.truncate(said.line.steps.len() + w.from[2] - 2);
    stale.states.truncate(stale.line.len());
    stale.ticks(1);
    stale.tables.insert(1, self::table(50));
    assert!(why(stale.said(w.from[2], &w.id).check(&w.agreed.terms.instances[2], &w.id)).contains("not enough of the stake"));

    // The second arbiter wants the first one's word, and the same one.
    assert!(why(w.second.write(true, w.decide(Outcome::Commit, w.shown(keys), vec![]))).contains("every arbiter before"));
    let words = vec![w.word(&w.first, 2)];
    assert!(why(w.second.write(true, w.decide(Outcome::Fail, vec![], words.clone()))).contains("arbiter 0"));
    w.second.write(true, w.decide(Outcome::Commit, w.shown(keys), words.clone())).unwrap();
    let both = [words[0].clone(), w.word(&w.second, 3)];
    assert!(why(w.pays(0, deed, Outcome::Commit, &both[..1])).contains("every arbiter"));
    assert!(why(w.pays(0, deed, Outcome::Fail, &both)).contains("arbiter 0"));
    assert!(why(w.deed.take(deed, &w.agreed, d, Outcome::Commit, both.to_vec(), ALICE, 1)).contains("signature"), "the deed is Bo's now");
    assert!(why(w.money.take(money, &w.agreed, m, Outcome::Commit, both.to_vec(), ALICE, PRICE - 1)).contains("pays"));
    w.pays(0, deed, Outcome::Commit, &both).unwrap();
    w.pays(1, money, Outcome::Commit, &both).unwrap();
    // The same words take nothing from it again, whatever comes there later.
    let mut more = w.money.clone();
    more.batch(true, |net, b| net.fund(b, money, m, LaneState::Done, ALICE, asset_of(&mint(MONEY)), PRICE)).unwrap();
    assert!(why(more.take(money, &w.agreed, m, Outcome::Commit, both.to_vec(), ALICE, PRICE)).contains("it has paid"));
    assert_eq!([w.deed.holds(ALICE, DEED), w.deed.holds(BO, DEED)], [0, 1]);
    assert_eq!([w.money.holds(ALICE, MONEY), w.money.holds(BO, MONEY)], [i128::from(PRICE), 1_000 - i128::from(PRICE)]);
}

/// Bo never locks. Before the deadline nobody can say that it failed; from it on anybody can, and Alice has her deed back.
#[test]
fn a_step_that_somebody_leaves_ends_at_the_deadline() {
    let mut w = world(false);
    let deed = w.deed.lock(&w.agreed.terms, w.lanes()[0]);
    assert!(why(w.first.write(true, w.decide(Outcome::Fail, vec![], vec![]))).contains("deadline"));
    w.first.ticks(DEADLINE);
    // Late, a commit is refused, also when all are there.
    let mut other = world(false);
    let keys = other.confirmed();
    other.first.ticks(DEADLINE);
    assert!(why(other.first.write(true, other.decide(Outcome::Commit, other.shown(keys), vec![]))).contains("deadline"));

    w.first.write(true, w.decide(Outcome::Fail, vec![], vec![])).unwrap();
    let words = vec![w.word(&w.first, 2)];
    w.second.write(true, w.decide(Outcome::Fail, vec![], words.clone())).unwrap();
    let both = [words[0].clone(), w.word(&w.second, 3)];
    assert_eq!(w.deed.holds(ALICE, DEED), 0);
    w.pays(0, deed, Outcome::Fail, &both).unwrap();
    assert_eq!(w.deed.holds(ALICE, DEED), 1);
    // Whoever locks afterwards has it back by the same words.
    let money = w.money.lock(&w.agreed.terms, w.lanes()[1]);
    w.pays(1, money, Outcome::Fail, &both).unwrap();
    assert_eq!(w.money.holds(BO, MONEY), 1_000);
}

/// All of the first arbiter's stakers say commit to one and fail to the other. With the second one safe no two accounts pay by different outcomes. The two words convict the first
/// arbiter's stakers by two signatures each, and by that conviction the step goes on without it.
#[test]
fn an_arbiter_that_says_two_things_splits_nothing_and_is_convicted() {
    for passes in [false, true] {
        let mut w = world(passes);
        let keys = w.confirmed();
        w.first.ticks(1);
        let mut fork = w.first.clone();
        w.first.write(true, w.decide(Outcome::Commit, w.shown(keys), vec![])).unwrap();
        fork.ticks(DEADLINE);
        fork.write(true, w.decide(Outcome::Fail, vec![], vec![])).unwrap();
        let of = &w.agreed.terms.instances[2].clone();
        let [commit, fail] = [&w.first, &fork].map(|n| n.said(w.from[2], &w.id));

        // Both words are good by themselves. The second arbiter takes one, once.
        w.second.write(true, w.decide(Outcome::Fail, vec![], vec![Word::Said(Box::new(fail.clone()))])).unwrap();
        let mut twice = w.second.clone();
        twice.book = Book::default();
        assert!(twice.write(true, w.decide(Outcome::Commit, w.shown(keys), vec![Word::Said(Box::new(commit.clone()))])).is_err());
        let second = w.word(&w.second, 3);
        assert!(why(w.pays(0, keys[0], Outcome::Commit, &[Word::Said(Box::new(commit.clone())), second.clone()])).contains("arbiter 1"));

        let (c, v) = disagreement(of, &w.id, &commit, &fail).unwrap();
        assert_eq!((v.case, v.epoch, v.stake, v.total, v.culprits.len(), c.line.steps.len()), (AuditCase::NonCollinearChains, 0, 100, 100, 4, 1));
        assert_eq!(v.pairs.len(), 4);
        for (staker, said) in &v.pairs {
            // What L1 takes a bond for.
            assert!(operator::judge(staker, &of.vault, |_| None, |_: &()| unreachable!(), &operator::Fault::TwoFinals(*said)));
        }
        assert!(disagreement(of, &w.id, &commit, &commit).is_err());

        // Without its word: Bo was shown the commit alone, and is not held up.
        let words = [Word::Convicted(Box::new(c)), second];
        let r = w.pays(1, keys[1], Outcome::Fail, &words);
        if passes {
            r.unwrap();
            assert_eq!(w.money.holds(BO, MONEY), 1_000);
            assert!(why(w.pays(0, keys[0], Outcome::Commit, &words)).contains("arbiter 1"));
            w.pays(0, keys[0], Outcome::Fail, &[Word::Said(Box::new(fail)), words[1].clone()]).unwrap();
        } else {
            assert!(why(r).contains("did not agree"));
        }
    }
}

/// Every way in which an instance breaks its word, with who is convicted; and beside each what looks like it and convicts nobody.
#[test]
fn nine_ways_to_break_ones_word() {
    use AuditCase::*;
    let w = world(true);
    let (of, id, n) = (&w.agreed.terms.instances[2], w.id, w.from[2]);
    let lane = Some((&id, DEADLINE));
    let base = {
        let mut r = w.first.clone();
        r.write(true, BookMove::Table { epoch: 1, table: weights(&r.tables[&1]) }).unwrap();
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
    let mut e = w.first.clone();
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
    let (commit, fail) = (Record { outcome: Outcome::Commit, slot: 0 }, Record { outcome: Outcome::Fail, slot: 0 });
    let mut wrote = base.clone();
    wrote.forge(&id, Some(commit));
    let altered = |net: &Net, now, gone: bool| {
        let (p, last) = (net.paths(n, &id), net.number() - 1 - n);
        let after = (!gone).then(|| p[last].clone());
        Conviction { line: net.follow(n), fault: Fault::Altered { step: id, since: (base.number() - n) as u32, was: commit, now, paths: [p[base.number() - n].clone(), p[last - 1].clone()], after } }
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
        let mut said = over.said(n, &id);
        assert!(why(said.check(of, &id)).contains("another"));
        said.record = fail;
        assert!(said.check(of, &id).is_err());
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
        Conviction { line: net.follow(n), fault: Fault::Late { step, record, before: Some(p[p.len() - 2].clone()), after: p[p.len() - 1].clone() } }
    };
    let mut early = base.clone();
    early.forge(&id, Some(fail));
    judged(&late(&early, id, fail), WrongHeightAgainstDeadline, &old);
    let mut slow = base.clone();
    slow.ticks(DEADLINE);
    let mut lies = slow.clone();
    let r = Record { outcome: Outcome::Commit, slot: DEADLINE };
    slow.forge(&id, Some(r));
    judged(&late(&slow, id, r), WrongHeightAgainstDeadline, &old);
    // A slot before the deadline that its batch had not.
    let r = Record { outcome: Outcome::Commit, slot: DEADLINE - 1 };
    lies.forge(&id, Some(r));
    judged(&late(&lies, id, r), WrongHeightAgainstDeadline, &old);
    assert!(lies.said(n, &id).check(of, &id).is_err());
    // A safe arbiter's commit of another step, whose deadline is later, is no fault in this one.
    let other = agree(Terms { deadline: 100, ..w.agreed.terms.clone() }).terms.id();
    let mut honest = base.clone();
    honest.ticks(DEADLINE);
    honest.forge(&other, Some(Record { outcome: Outcome::Commit, slot: DEADLINE }));
    let framed = late(&honest, other, Record { outcome: Outcome::Commit, slot: DEADLINE });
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
    let fault = Fault::Altered { step: other, since: last as u32 - 1, was: commit, now: Some(fail), paths: [p[last - 1].clone(), p[last - 1].clone()], after: Some(p[last].clone()) };
    let c = Conviction { line: elsewhere.follow(n), fault };
    assert_eq!(judge(of, None, &c).unwrap().case, BothIncompatibleStatements);
    judged(&c, BothIncompatibleStatements, &old);
}

/// The step's name is of everything in its terms, so nobody lowers what an instance's word takes after the payers signed; and terms that are none are refused.
#[test]
fn the_name_is_of_all_the_terms() {
    let w = world(false);
    let t = &w.agreed.terms;
    let with = |f: &dyn Fn(&mut Terms)| {
        let mut t = t.clone();
        f(&mut t);
        t
    };
    let other: [(bool, &dyn Fn(&mut Terms)); 14] = [
        (true, &|t| t.instances[2].rule = Rule { num: 3, den: 4 }),
        (true, &|t| t.passes_convicted = true),
        (true, &|t| t.deadline += 1),
        (true, &|t| t.arbiters.swap(0, 1)),
        (true, &|t| t.parties[0].amount += 1),
        (true, &|t| t.instances[2].table.total += 1),
        (true, &|t| t.instances[3].last.slot += 1),
        (false, &|t| t.instances[2].rule = Rule { num: 1, den: 2 }),
        (false, &|t| t.arbiters[1] = t.arbiters[0]),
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
