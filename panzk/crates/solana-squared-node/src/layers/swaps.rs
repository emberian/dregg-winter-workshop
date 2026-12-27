// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ticket in one network for coins in another, all of it or none ([`panzk_zkvm::solana_squared::atomic`], Lean `PanZk.Zkvm.CrossInstanceAtomicCommit`).
//!
//! Each visitor has two networks of their own here, small ones that live in this process: a ledger, four stakers with their keys, and nothing above. Neither knows of the
//! other. What runs is what a node runs: the ledger's program on every batch, the check of every leg by the rules of the step, a certificate of the stakers by their signatures, and what one network is
//! shown of the other is its certified statements and nothing else. The two are the arbiters, and both have to answer: each writes what it is for, and then that it accepts what both are for.

#[path = "proof_vaults.rs"]
pub(crate) mod proof_vaults;

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::finality::Final;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::samasika::Tip;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::atomic::audit::disagreement;
use panzk_zkvm::solana_squared::atomic::book::{self, Book, Outcome, Place as In};
use panzk_zkvm::solana_squared::atomic::line::{Instance, Line, Rule, Said, Shown, Sight, Step};
use panzk_zkvm::solana_squared::atomic::{Act, Agreed, Arbiter, LaneKey, LaneLeg, LaneState, Move, Panel, Party, Terms, Voice, Word, agreement};
use panzk_zkvm::solana_squared::batch::Place;
use panzk_zkvm::solana_squared::certified::{Certified, Named, Signature, Weights};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::step::claims::{ClaimBundle, discharge, vk_of};
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::step::{Auth, Batch, Ledger, Moves, Root, StepLeg, Transaction, asset_of, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, Digest, NATIVE, VkAccount, net, solana_key};
use serde_json::{Value, json};

use super::{Desk, MOST, fresh_name, hex32, lock};
use crate::book::{dec, why};

type Address = [u8; 32];

const PLAIN: Root = [7, 0, 0, 0];
/// The slot of each network's ledger from which it is for no commit.
const DEADLINE: u64 = 10;
/// How long the arbiters' first view after it lasts, in slots.
const PATIENCE: u64 = 10;
/// The slot from which a party's account may be followed further: after everything here.
const FOLLOWS: u64 = 1_000;
const TICKETS: u64 = 1;
const COINS: u64 = 600;
const STAKES: [u64; 4] = [40, 30, 20, 10];
const PEOPLE: [&str; 2] = ["Alice", "Bo"];

fn mint(n: u64) -> Root {
    [n, 1, 0, 0]
}

fn asset(i: usize) -> u64 {
    asset_of(&mint([101, 102][i]))
}

fn at(who: usize) -> Root {
    [who as u64 + 1, 2, 0, 0]
}

fn addr(k: &SigningKey) -> Address {
    k.verifying_key().to_bytes()
}

/// One of the two networks.
#[derive(Clone)]
struct Net {
    chain: StepChain,
    vault: Address,
    stakers: Vec<SigningKey>,
    ledger: Ledger,
    book: Book,
    genesis: Final,
    line: Vec<Certified>,
    states: Vec<(Header, Ledger, Book)>,
    salt: u64,
}

/// What shows a leg, by the digest that its signer signs.
type Shows = Box<dyn Fn(&Digest) -> Proof>;
type Leg = (Root, Root, Moves, Shows);

fn key(seed: &[u8], what: &[u8], i: u8) -> SigningKey {
    let d = dsig_field::keccak::digest50_framed(b"solana-squared.swap/v1", &[seed, what, &[i]]);
    SigningKey::from_bytes(&d[..32].try_into().expect("32 bytes"))
}

impl Net {
    fn new(seed: &[u8], n: u8, people: &[SigningKey; 2]) -> Result<Self, String> {
        let vault = addr(&key(seed, b"vault", n));
        let chain = StepChain { id: solana_key(&vault), profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let i = n as usize;
        let holder = |who: usize, port| Account::Vk(VkAccount { vk: wide(&vk_of(&VkDesc::Signer(addr(&people[who])))), floor: None, commitment: wide(&PLAIN), port, nonce: 0 });
        // Alice has the tickets, all in the first network, and Bo the coins, all in the second.
        let supply = [5u64, 10_000][i];
        // The step ledger has an account's lamports before its asset.
        let has = |who: usize| if who == i { vec![(NATIVE, 0), (asset(i), i128::from(supply))] } else { vec![] };
        let of = mint([101, 102][i]);
        let accounts = vec![(at(0), holder(0, has(0))), (at(1), holder(1, has(1))), (of, Account::Mint { lamports: 0, asset: asset(i), supply, data: wide(&PLAIN) })];
        let ledger = Ledger::genesis_with(accounts, &[], &[of]).map_err(why)?;
        let stakers = (0..4).map(|s| key(seed, &[b's', n], s)).collect();
        let mut net = Net { chain, vault, stakers, ledger, book: Book::default(), genesis: Final::genesis(vault, vault), line: vec![], states: vec![], salt: 0 };
        net.batch(true, |_, b| {
            b.register(vk_of(&VkDesc::Book)).map_err(why)?;
            b.create(vk_of(&VkDesc::Book), None, book::empty(), 0).map_err(why)?;
            Ok(vec![])
        })?;
        Ok(net)
    }

    fn weights(&self) -> Weights {
        Weights { total: STAKES.iter().sum(), of: self.stakers.iter().zip(STAKES).map(|(k, s)| (addr(k), s)).collect() }
    }

    fn last(&self) -> Final {
        self.line.last().map_or(self.genesis, |c| c.named.statement)
    }

    /// The next batch with its certificate. Stakers sign what they checked: that the ledger's program takes it, and each claim. Without `checked` they sign whatever it is.
    fn batch(&mut self, checked: bool, f: impl FnOnce(&mut Net, &mut Batch) -> Result<Vec<Proof>, String>) -> Result<(), String> {
        let mut next = self.clone();
        let mut b = Batch::new(self.chain.instance(), &self.ledger);
        let proofs = f(&mut next, &mut b)?;
        b.proving_tape().run().map_err(|e| format!("the ledger refuses it: {e:?}"))?;
        if checked {
            discharge(&World::default(), &self.chain, b.claims(), &ClaimBundle { proofs, pq: None })?;
        }
        self.certify(next, b.ledger(), &[])
    }

    fn certify(&mut self, mut next: Net, ledger: &Ledger, deposits: &[dsig_solana_wire::ledger_run::Crossing]) -> Result<(), String> {
        let place = Place { instance: self.vault, epoch: 0, seq: self.line.len() as u64, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32] };
        let header = header_of(&place, self.ledger.inbox, &self.ledger.commitment(), &ledger.commitment(), deposits, &[], [0; 144]).map_err(why)?;
        next.ledger = ledger.clone();
        let slot = self.last().slot + 5;
        let block = wide(&next.ledger.root())[..32].try_into().expect("32 bytes");
        let named = Named::after(&self.last(), slot, block, header.digest(&HostKeccak256)).ok_or("a statement after the last")?;
        let mut signatures: Vec<(Address, Signature)> = self.stakers.iter().map(|k| (addr(k), k.sign(&named.statement.to_bytes()).to_bytes())).collect();
        signatures.sort_unstable();
        next.line.push(Certified { named, signatures });
        next.states.push((header, next.ledger.clone(), next.book.clone()));
        *self = next;
        Ok(())
    }

    /// One transaction of these legs: an account, its commitment after, what moves in, and what shows the leg.
    fn act(&mut self, b: &mut Batch, legs: Vec<Leg>) -> Result<Vec<Proof>, String> {
        self.salt += 1;
        let salt = [self.salt, 9, 9, 9];
        let tx = tx_of(&salt, &[], legs.iter().map(|l| l.0));
        let shown = |(k, com, m, p): &Leg| Ok(p(&wide(&b.leg_digest(&tx, k, com, m).ok_or("a leg of no account")?)));
        let proofs = legs.iter().map(shown).collect::<Result<_, String>>()?;
        let legs = legs.into_iter().map(|(key, commitment, moves, _)| StepLeg { key, commitment, moves, auth: Auth::Claimed }).collect();
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).map_err(why)?;
        Ok(proofs)
    }

    fn holds(&self, who: usize, asset: u64) -> i128 {
        self.ledger.get(&at(who)).and_then(Account::as_vk).map_or(0, |v| net(&v.port, asset))
    }

    // --- What the other network is shown ---

    fn instance(&self) -> Instance {
        Instance { vault: self.vault, ledger: self.chain.instance(), last: self.last(), table: self.weights(), rule: Rule::TWO_THIRDS }
    }

    fn sight(&self, i: usize, key: Root) -> Result<Sight, String> {
        let (header, ledger, _) = &self.states[i];
        Ok(Sight { header: *header, opening: ledger.open(&key), key, account: ledger.get(&key).ok_or("no such account")?.clone() })
    }

    fn follow(&self, from: usize) -> Result<Line, String> {
        let one = |i: usize| Ok(Step { certified: self.line[i].clone(), book: Some(self.sight(i, book::address())?) });
        Ok(Line { steps: (from..self.line.len()).map(one).collect::<Result<_, String>>()?, turns: vec![] })
    }

    fn show(&self, from: usize, key: Root) -> Result<Shown, String> {
        Ok(Shown { line: self.follow(from)?, sight: self.sight(self.line.len() - 1, key)? })
    }

    /// What it has at `place` of `step`.
    fn said(&self, from: usize, step: &Root, place: In) -> Result<Said, String> {
        Said::of(self.follow(from)?, self.states[from..].iter().map(|s| &s.2), step, place).ok_or_else(|| "it has written nothing there".into())
    }

    /// What it does as an arbiter, if the rules have it.
    fn acts(&mut self, agreed: &Agreed, act: Act) -> Result<(), String> {
        let leg = act.leg(agreed, &self.book, vec![]);
        let (key, value) = leg.entry(&self.chain.instance(), &self.book.root(), self.ledger.slot, &BTreeMap::new())?;
        let mut next = self.clone();
        if !next.book.write(key, value) {
            return Err("it has written there already".into());
        }
        let to = next.book.root();
        next.batch(true, |net, b| net.act(b, vec![(book::address(), to, moves(0, 0), shows(move |_| Proof::Book(Box::new(leg.clone()))))]))?;
        *self = next;
        Ok(())
    }
}

fn shows(f: impl Fn(&Digest) -> Proof + 'static) -> Shows {
    Box::new(f)
}

fn signed(by: &SigningKey) -> Shows {
    let by = by.clone();
    shows(move |d| Proof::Signed { desc: VkDesc::Signer(addr(&by)), signature: by.sign(d).to_bytes() })
}

fn moves(asset: u64, n: i64) -> Moves {
    Moves { lamports: 0, asset, amount: n }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum How {
    /// Both do their part.
    Both,
    /// Bo never locks his coins.
    WalksAway,
    /// All stakers of the first network certify a commit and, for somebody else, a fail.
    Lies,
}

/// What is next.
#[derive(Clone, Copy, PartialEq, Eq)]
enum At {
    Lock,
    Confirm,
    Decide,
    Endorse,
    Take,
    Done,
}

#[derive(Clone)]
pub(super) struct Swap {
    how: How,
    at: At,
    people: [SigningKey; 2],
    nets: [Net; 2],
    agreed: Agreed,
    id: Root,
    /// The statement of each from which its word is taken.
    from: [usize; 2],
    keys: [Option<Root>; 2],
    /// The view in which they decide, and for what.
    ends: (u32, Outcome),
    log: Vec<Value>,
}

impl Swap {
    fn new(seed: &[u8], how: How) -> Result<Self, String> {
        let people = [0, 1].map(|i| key(seed, b"person", i));
        let nets = [Net::new(seed, 0, &people)?, Net::new(seed, 1, &people)?];
        let party = |i: usize, amount| Party { vault: nets[i].vault, payer: addr(&people[i]), payee: addr(&people[1 - i]), asset: asset(i), amount, follows: FOLLOWS, trees: None };
        let terms = Terms {
            parties: vec![party(0, TICKETS), party(1, COINS)],
            panel: Panel { arbiters: nets.iter().map(|n| Arbiter { vault: n.vault, deadline: DEADLINE, seals: [0; 4] }).collect(), answers: 2, patience: PATIENCE },
            passes_convicted: true,
            instances: nets.iter().map(Net::instance).collect(),
        };
        let id = terms.id();
        let signatures = people.iter().map(|k| k.sign(&agreement(&id)).to_bytes()).collect();
        let from = [nets[0].line.len(), nets[1].line.len()];
        Ok(Swap { how, at: At::Lock, people, nets, agreed: Agreed { terms, signatures }, id, from, keys: [None; 2], ends: (0, Outcome::Commit), log: vec![] })
    }

    fn lane(&self, i: usize) -> LaneKey {
        LaneKey { step: self.id, party: i as u32 }
    }

    /// A note of what network `i` just certified, or of what it refused.
    fn note(&mut self, i: usize, what: &str, begun: Instant, more: Value) {
        let c = self.nets[i].line.last().expect("the first batch");
        let mut v = json!({ "what": what, "network": i, "ms": dec(begun.elapsed().as_millis() as u64) });
        let more = more.as_object().cloned().unwrap_or_default();
        if !more.contains_key("refused") {
            v["statement"] = json!({ "number": dec(c.named.statement.number), "digest": hex32(c.named.statement.digest), "signers": c.signatures.len(), "stake": STAKES.iter().sum::<u64>(), "of": STAKES.iter().sum::<u64>() });
        }
        v.as_object_mut().expect("an object").extend(more);
        self.log.push(v);
    }

    fn lock(&mut self, i: usize) -> Result<(), String> {
        let (lane, p, payer) = (self.lane(i), self.agreed.terms.parties[i], self.people[i].clone());
        let (vk, begun, mut made) = (vk_of(&VkDesc::Lane(lane)), Instant::now(), None);
        self.nets[i].batch(true, |net, b| {
            b.register(vk).map_err(why)?;
            let key = b.create(vk, None, LaneState::Locked.commitment(&[]), 0).map_err(why)?;
            made = Some(key);
            let fund = LaneLeg { key: lane, before: LaneState::Locked, reached: vec![], agreed: None, action: Move::Fund };
            net.act(b, vec![
                (at(i), PLAIN, moves(p.asset, -(p.amount as i64)), signed(&payer)),
                (key, LaneState::Locked.commitment(&[]), moves(p.asset, p.amount as i64), shows(move |_| Proof::Lane(Box::new(fund.clone())))),
            ])
        })?;
        self.keys[i] = made;
        self.note(i, "lock", begun, json!({ "who": PEOPLE[i] }));
        Ok(())
    }

    fn shown(&self) -> Result<Vec<Shown>, String> {
        (0..2).map(|i| self.nets[i].show(self.from[i], self.keys[i].ok_or("nothing is locked there")?)).collect()
    }

    fn confirm(&mut self, i: usize, shown: Vec<Shown>) -> Result<(), String> {
        let (key, begun) = (self.keys[i].ok_or("nothing is locked")?, Instant::now());
        let leg = LaneLeg { key: self.lane(i), before: LaneState::Locked, reached: vec![], agreed: Some(self.agreed.clone()), action: Move::Confirm { shown } };
        self.nets[i].batch(true, |net, b| net.act(b, vec![(key, LaneState::Confirmed.commitment(&[]), moves(0, 0), shows(move |_| Proof::Lane(Box::new(leg.clone()))))]))?;
        self.note(i, "confirm", begun, json!({}));
        Ok(())
    }

    /// The word of network `i` at `place`.
    fn voice(&self, i: usize, place: In) -> Result<Voice, String> {
        Ok(Voice { arbiter: i as u32, word: Word::Said(Box::new(self.nets[i].said(self.from[i], &self.id, place)?)) })
    }

    /// Network `i` does `act`, and says so on the page as `what`.
    fn acts(&mut self, i: usize, act: Act, what: &str, more: Value) -> Result<(), String> {
        let begun = Instant::now();
        self.nets[i].acts(&self.agreed, act)?;
        self.note(i, what, begun, more);
        Ok(())
    }

    /// Both accept `outcome` in `view`, shown that both are for it.
    fn accept(&mut self) -> Result<(), String> {
        let (view, outcome) = self.ends;
        let words = [self.voice(1, In::Prepare(view))?, self.voice(0, In::Prepare(view))?];
        for (i, w) in words.into_iter().enumerate() {
            self.acts(i, Act::Accept { view, outcome, prepared: vec![w] }, "accept", json!({ "outcome": told(outcome) }))?;
        }
        Ok(())
    }

    fn ticks(net: &mut Net, to: u64) -> Result<(), String> {
        let n = to.saturating_sub(net.ledger.slot);
        net.batch(true, |_, b| {
            (0..n).for_each(|_| b.tick());
            Ok(vec![])
        })
    }

    /// The account of party `i` pays, on a commit the other party and on a fail back.
    fn take(&mut self, i: usize, outcome: Outcome, view: u32, words: Vec<Voice>) -> Result<(), String> {
        let Some(key) = self.keys[i] else { return Ok(()) };
        let (p, begun, lane) = (self.agreed.terms.parties[i], Instant::now(), self.lane(i));
        let to = if outcome == Outcome::Commit { 1 - i } else { i };
        let (by, agreed) = (self.people[to].clone(), self.agreed.clone());
        let com = self.nets[i].ledger.get(&key).and_then(Account::as_vk).ok_or("nothing is locked")?.commitment;
        let before = [LaneState::Locked, LaneState::Confirmed].into_iter().find(|s| wide(&s.commitment(&[])) == com).ok_or("it has paid")?;
        let signer = by.clone();
        let leg = move |d: &Digest| {
            let action = Move::Take { outcome, view, words: words.clone(), signature: signer.sign(d).to_bytes() };
            Proof::Lane(Box::new(LaneLeg { key: lane, before, reached: vec![], agreed: Some(agreed.clone()), action }))
        };
        let n = p.amount as i64;
        self.nets[i].batch(true, |net, b| net.act(b, vec![(key, LaneState::Done.commitment(&[]), moves(p.asset, -n), shows(leg)), (at(to), PLAIN, moves(p.asset, n), signed(&by))]))?;
        self.note(i, "take", begun, json!({ "who": PEOPLE[to], "outcome": told(outcome) }));
        Ok(())
    }

    fn next(&mut self) -> Result<(), String> {
        self.at = match self.at {
            At::Lock => {
                self.lock(0)?;
                if self.how == How::WalksAway { At::Decide } else { self.lock(1).map(|()| At::Confirm)? }
            }
            At::Confirm => {
                let shown = self.shown()?;
                self.confirm(0, shown.clone())?;
                self.confirm(1, shown)?;
                At::Decide
            }
            At::Decide => self.decide()?,
            At::Endorse => {
                self.accept()?;
                At::Take
            }
            At::Take => {
                let (view, outcome) = self.ends;
                let words = vec![self.voice(0, In::Accept(view))?, self.voice(1, In::Accept(view))?];
                self.take(0, outcome, view, words.clone())?;
                self.take(1, outcome, view, words)?;
                At::Done
            }
            At::Done => return Err("this swap is over".into()),
        };
        Ok(())
    }

    fn decide(&mut self) -> Result<At, String> {
        let (commit, fail) = (json!({ "outcome": "commit" }), json!({ "outcome": "fail" }));
        let leave = || Act::Enter { view: 1, words: vec![], behind: false };
        match self.how {
            How::Both => {
                for i in [0, 1] {
                    let shown = self.shown()?;
                    self.acts(i, Act::Commit { shown }, "record", commit.clone())?;
                }
            }
            How::WalksAway => {
                // Nobody can call it off early.
                let begun = Instant::now();
                let early = self.nets[0].clone().acts(&self.agreed, leave()).err().ok_or("it called the step off before the deadline")?;
                self.note(0, "early", begun, json!({ "refused": early }));
                for i in [0, 1] {
                    Self::ticks(&mut self.nets[i], DEADLINE)?;
                    self.acts(i, leave(), "late", json!({}))?;
                }
                for i in [0, 1] {
                    let first = if i == 0 { None } else { Some(self.voice(0, In::Prepare(1))?.word) };
                    let act = Act::Prepare { view: 1, outcome: Outcome::Fail, entered: vec![self.voice(1 - i, In::Enter(1))?], lock: None, first };
                    self.acts(i, act, "record", fail.clone())?;
                }
                self.ends = (1, Outcome::Fail);
            }
            How::Lies => {
                // Two histories of the first network, each certified by all of its stakers, and each good by itself: in one it is for the swap, and in the other it let the deadline pass.
                let begun = Instant::now();
                let mut other = self.nets[0].clone();
                Self::ticks(&mut other, DEADLINE)?;
                other.acts(&self.agreed, leave())?;
                let shown = self.shown()?;
                self.nets[0].acts(&self.agreed, Act::Commit { shown })?;
                self.note(0, "two", begun, json!({ "refused": "Its stakers signed that they are for the swap in one history, and that they let its deadline pass in another." }));
                let begun = Instant::now();
                let (conviction, v) = disagreement(&self.agreed.terms.instances[0], &self.nets[0].follow(self.from[0])?, &other.follow(self.from[0])?)?;
                let guilty: BTreeSet<Address> = v.culprits.clone();
                self.note(0, "convicted", begun, json!({ "refused": "", "case": format!("{:?}", v.case), "stake": v.stake, "of": v.total, "culprits": guilty.iter().map(|k| hex32(*k)).collect::<Vec<_>>() }));
                // Bo's network heard the second history. The conviction stands in the place of the first one's word from now on, for whoever heard which.
                let convicted = Voice { arbiter: 0, word: Word::Convicted(Box::new(conviction)) };
                Self::ticks(&mut self.nets[1], DEADLINE)?;
                self.acts(1, leave(), "late", json!({}))?;
                let act = Act::Prepare { view: 1, outcome: Outcome::Fail, entered: vec![convicted.clone()], lock: None, first: Some(convicted.word.clone()) };
                self.acts(1, act, "record", fail.clone())?;
                self.acts(1, Act::Accept { view: 1, outcome: Outcome::Fail, prepared: vec![convicted.clone()] }, "accept", fail)?;
                let words = vec![convicted, self.voice(1, In::Accept(1))?];
                // A commit pays nobody, whoever shows it.
                let begun = Instant::now();
                let split = self.clone().take(0, Outcome::Commit, 1, words.clone()).err().ok_or("two accounts paid by two outcomes")?;
                self.note(0, "split", begun, json!({ "refused": split }));
                self.take(0, Outcome::Fail, 1, words.clone())?;
                self.take(1, Outcome::Fail, 1, words)?;
                return Ok(At::Done);
            }
        }
        Ok(At::Endorse)
    }

    fn view(&self, id: &str) -> Value {
        let network = |i: usize| {
            let n = &self.nets[i];
            json!({
                "vault": hex32(n.vault), "batches": n.line.len(), "stakers": n.stakers.iter().zip(STAKES).map(|(k, s)| json!([hex32(addr(k)), s])).collect::<Vec<_>>(),
                "holds": ([0, 1].map(|who| n.holds(who, asset(i)).to_string())),
                "locked": self.keys[i].and_then(|k| n.ledger.get(&k)?.as_vk().map(|v| net(&v.port, asset(i)).to_string())),
            })
        };
        let at = match self.at {
            At::Lock => "lock",
            At::Confirm => "confirm",
            At::Decide => "decide",
            At::Endorse => "endorse",
            At::Take => "take",
            At::Done => "done",
        };
        let how = match self.how {
            How::Both => "both",
            How::WalksAway => "walks_away",
            How::Lies => "lies",
        };
        json!({ "id": id, "how": how, "next": at, "step": hex::encode(&wide(&self.id)[..32]), "deadline": dec(DEADLINE), "networks": [network(0), network(1)], "log": self.log })
    }
}

fn told(o: Outcome) -> &'static str {
    if o == Outcome::Commit { "commit" } else { "fail" }
}

pub(super) type Swaps = BTreeMap<String, Swap>;

impl Desk {
    pub(super) fn swap(&self, asked: &Value) -> Result<Value, String> {
        let how = match asked["how"].as_str().unwrap_or("both") {
            "both" => How::Both,
            "walks_away" => How::WalksAway,
            "lies" => How::Lies,
            _ => return Err("no such way".into()),
        };
        let id = fresh_name()?;
        let s = Swap::new(&crate::cli::fresh_secret()?, how)?;
        let v = s.view(&id);
        let mut all = lock(&self.swaps);
        while all.len() >= MOST {
            all.pop_first();
        }
        all.insert(id, s);
        Ok(v)
    }

    pub(super) fn swap_seen(&self, id: &str) -> Result<Value, String> {
        lock(&self.swaps).get(id).map(|s| s.view(id)).ok_or("no such swap: begin another".into())
    }

    pub(super) fn swap_next(&self, id: &str) -> Result<Value, String> {
        // It is worked on aside, so that others' do not wait.
        let mut s = lock(&self.swaps).get(id).cloned().ok_or("no such swap: begin another")?;
        let at = s.log.len();
        s.next()?;
        let mut all = lock(&self.swaps);
        match all.get_mut(id) {
            Some(kept) if kept.log.len() == at => *kept = s,
            _ => return Err("this step was just done: look again".into()),
        }
        Ok(all[id].view(id))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn through(how: How) -> Swap {
        let mut s = Swap::new(b"a test", how).unwrap();
        while s.at != At::Done {
            s.next().unwrap();
        }
        s
    }

    fn holds(s: &Swap) -> [[i128; 2]; 2] {
        [0, 1].map(|i| [0, 1].map(|who| s.nets[i].holds(who, asset(i))))
    }

    /// Both have what they swapped for, or both have what they had.
    #[test]
    fn a_swap_is_done_or_undone_whoever_walks_away_or_lies() {
        assert_eq!(holds(&through(How::Both)), [[4, 1], [600, 9_400]]);
        for how in [How::WalksAway, How::Lies] {
            let s = through(how);
            assert_eq!(holds(&s), [[5, 0], [0, 10_000]]);
            assert!(s.view("x")["networks"].as_array().unwrap().iter().all(|n| n["locked"].is_null() || n["locked"] == "0"));
        }
        let s = through(How::Lies);
        let guilty = s.log.iter().find(|n| n["what"] == "convicted").unwrap();
        assert_eq!((guilty["case"].as_str(), guilty["stake"].as_u64(), guilty["culprits"].as_array().map(Vec::len)), (Some("NonCollinearChains"), Some(100), Some(4)));
    }
}
