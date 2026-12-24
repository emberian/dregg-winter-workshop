// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets of claims that add up, as a node keeps them ([`partition_market`]): a loan nobody can be liquidated of, a value cut in tranches, ranges of a
//! number, a forecast in smooth bumps. Each is an account of the ledger. Whoever pays for a set has a note of each leg, to keep or to pay on; the legs
//! together are always worth what the set cost.
//!
//! **What a node sees** is how many sets there are and the notes' commitments. A split comes with a proof that its notes are what was paid for, and with
//! records that their owners alone read. It is paid from an account in the open, or from a note of the shielded account.
//!
//! **The number** of every market here is a price of the network's concentrated pool over some batches of the ledger ([`outcomes`]). It is read under the ledger's own roots, and the first
//! batch in which it is known settles the market ([`Work::settle_claims`]): every node makes and checks the same, and nobody signs or sends anything for it. A market can be on condition of
//! another question about the price ([`Given`]). One whose number nobody could show ends at `deadline`, and each leg is paid an even part.
//!
//! **Several markets at once**: sets of several are split for one payer, and notes of several redeemed for one payee, in one transaction that does all or nothing
//! ([`panzk_zkvm::solana_squared::portfolio`]).
//!
//! **The legs trade** in a hall of the market's own account ([`partition_hall`]). A batch of it is resolved with all its orders, by itself, in the first batch of
//! the ledger after its window ([`Work::clear_claims`]), and what nobody would have of a leg is paid when there is an outcome ([`Work::sweep_claims`]).

use std::collections::{BTreeMap, BTreeSet};

use dsig_binfield::BinZkProfile;
use dsig_slab::slab_circuit::SlabCircuitProof;
use dsig_solana_wire::ledger_run::Crossing;
use panzk_unimodular_clearing::account::{Deposit, Resolution, Stage};
use panzk_unimodular_clearing::bind::Terms as Opened;
use panzk_unimodular_clearing::ticket::{self, Ticket};
use panzk_zkvm::solana_squared::evidence::{Proof, VkDesc};
use panzk_zkvm::solana_squared::market_evidence::Shown;
use panzk_zkvm::solana_squared::partition_hall::{self, take_salt};
use panzk_zkvm::solana_squared::partition_market::{Basis, HallTerms, Market, MarketKey, Move, Outcome, Payout, Redeemed, To, spend_salt, split_salt};
use panzk_zkvm::solana_squared::portfolio::{self, Part};
use panzk_zkvm::solana_squared::shielded_amm::{Hash, NoteRecord, Opening, Spend};
use panzk_zkvm::solana_squared::shielded_note::pay_binding;
use panzk_zkvm::solana_squared::step::claims::{key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Auth, LIMIT, Ledger, Root, Transaction, narrow, short, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{Env, Work, address_of, dec, fresh, leg, signed, unhex, vk_account, why};
use crate::config::decode_hex_exact;
use crate::outcomes::{self, Asks, Given, Reads, Watch};
use crate::markets::{MOST_DEPOSITS, Markets, MarketsEnv, NotePays, would_fill};
use crate::wire::{BatchNotes, BinReader, BinWriter, ShieldedRecordWire};

/// Markets of a network at once.
const MOST_MARKETS: usize = 64;
/// A market's history, in bytes.
const MOST: usize = 64 << 20;
/// What one token is, in base units, and one SOL in lamports.
const TOKEN: u128 = 1_000_000;
const SOL: u128 = 1_000_000_000;
/// Slots in which a batch of a hall takes orders, and those after in which it can be resolved. The ledger does so in the first of them, so what is late is an order that waited when its market
/// came to its outcome: it goes back to its owner.
const OPEN: u64 = 3;
const CLEAR: u64 = 10;

// --- What a market is ---

/// [`Basis`], as a configuration has it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Shape {
    Ranges { cuts: Vec<u64> },
    Tranches { attach: Vec<u64> },
    /// A loan on the lamports of a set, `unit` of which are worth the number.
    Loan { unit: u64, owed: Vec<u64> },
    Forecast { cells: u32, width: u64, degree: u32 },
}

impl Shape {
    fn basis(&self) -> Basis {
        match self.clone() {
            Shape::Ranges { cuts } => Basis::Ranges { cuts },
            Shape::Tranches { attach } => Basis::Tranches { attach },
            Shape::Loan { unit, owed } => Basis::Waterfall { unit, owed },
            Shape::Forecast { cells, width, degree } => Basis::Spline { cells, width, degree },
        }
    }
}

/// A market, but for its address.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimsConfig {
    pub name: String,
    pub reads: Reads,
    pub shape: Shape,
    /// One a leg.
    pub legs: Vec<String>,
    /// Lamports of a set.
    pub q: u64,
    /// When the price is looked at, and what is asked of it.
    pub watch: Watch,
    /// Of a market on condition: the last leg is for when the condition fails, and the others are of `shape`, which has ranges.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub given: Option<Given>,
    pub deadline: u64,
}

impl ClaimsConfig {
    /// Those that a network begins with, at the pool's price: lamports for tokens.
    pub fn standard(price: [u64; 2]) -> Vec<Self> {
        let [l, t] = price.map(u128::from);
        let sol = (SOL * t / l.max(1)) as u64;
        let token = (TOKEN * l / t.max(1)) as u64;
        let part = |n: u64, percent: u64| n / 100 * percent;
        let near = |n: u64| format!("Around {}", n / 1_000_000);
        // Three cells around the price and one over it: a bump of degree 2 is centred half a cell inside.
        let width = part(sol, 50);
        // One batch, or eight in a row or some apart.
        let at = |from| Watch { from, every: 1, count: 1, asks: Asks::Last };
        let over = |from, every, count, asks| Watch { from, every, count, asks };
        vec![
            ClaimsConfig {
                name: "A loan on SOL".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Loan { unit: SOL as u64, owed: vec![part(sol, 6), part(sol, 8)] },
                legs: vec!["First lender".into(), "Second lender".into(), "Borrower".into()],
                q: 100_000_000,
                // The mean of eight batches: whoever moves the pool for one of them moves the loan by an eighth of that.
                watch: over(50, 1, 8, Asks::Mean),
                given: None,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "A token's price in tranches".into(),
                reads: Reads::LamportsForToken,
                shape: Shape::Tranches { attach: vec![part(token, 80), part(token, 110)] },
                legs: vec!["Senior".into(), "Mezzanine".into(), "Junior".into()],
                q: 2 * part(token, 100),
                watch: over(50, 1, 8, Asks::Mean),
                given: None,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "Where the price ends".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Ranges { cuts: [90, 98, 102, 110].map(|p| part(sol, p)).to_vec() },
                legs: ["Down over 10%", "Down 2 to 10%", "Within 2%", "Up 2 to 10%", "Up over 10%"].map(String::from).to_vec(),
                q: 100_000_000,
                watch: at(30),
                given: None,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "Whether SOL falls by a tenth".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Ranges { cuts: vec![1] },
                legs: vec!["It does not".into(), "It does".into()],
                q: 100_000_000,
                watch: over(10, 5, 40, Asks::Touches { up: false, level: part(sol, 90) }),
                given: None,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "Where it ends if SOL rises by 5%".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Ranges { cuts: vec![part(sol, 102), part(sol, 110)] },
                legs: ["Back under 2%", "Up 2 to 10%", "Up over 10%", "It did not rise so far"].map(String::from).to_vec(),
                q: 100_000_000,
                watch: at(160),
                given: Some(Given { watch: over(10, 5, 30, Asks::Touches { up: true, level: part(sol, 105) }), cuts: vec![1], row: 1 }),
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "A forecast of the price".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Forecast { cells: 4, width, degree: 2 },
                legs: (0..6u64).map(|i| near((width * i).saturating_sub(width / 2))).collect(),
                q: 100_000_000,
                watch: at(100),
                given: None,
                deadline: 4_000,
            },
        ]
    }

    /// The first slot whose price it asks for, and the last.
    pub fn asks(&self) -> (u64, u64) {
        let all = [Some(&self.watch), self.given.as_ref().map(|g| &g.watch)];
        let all = || all.iter().flatten();
        (all().map(|w| w.from).min().unwrap_or(0), all().map(|w| w.end()).max().unwrap_or(0))
    }

    /// What the market is under, whose number is of the pool at `pool`. What nobody would have of its legs is paid to `house`.
    pub fn key(&self, house: &[u8; 32], pool: Root) -> Result<MarketKey, String> {
        let (basis, rule) = match (&self.given, &self.shape) {
            (None, s) => (s.basis(), outcomes::rule(self.reads, &self.watch, None, pool)?),
            // The rule gives a cell already, and the basis pays the leg of its number.
            (Some(g), Shape::Ranges { cuts }) => (Basis::Ranges { cuts: (1..=cuts.len() as u64 + 1).collect() }, outcomes::rule(self.reads, &self.watch, Some((g, cuts)), pool)?),
            (Some(_), _) => return Err("a market on condition has ranges".into()),
        };
        let (first, last) = self.asks();
        // A leg's price is so many hundredths of a set, and never over a hundred: whoever goes to one more has it at any price.
        let hall = HallTerms { lot: 1, level: (self.q / 100).max(1), levels: 102, start: 0, open: OPEN, clear: CLEAR, rest: key_of(house) };
        let k = MarketKey { basis, q: self.q, rule, opens: first, deadline: self.deadline, epoch_slots: 1_000, hall: Some(hall) };
        let named = self.legs.len() == k.basis.legs() && self.legs.iter().chain([&self.name]).all(|n| (1..=48).contains(&n.len()));
        if k.sound() && partition_hall::market(&k).is_some() && last.saturating_add(1) < self.deadline && named { Ok(k) } else { Err("not a market of claims".into()) }
    }

    /// Where the market number `i` of a new network is.
    pub fn address(i: usize) -> Root {
        key_of(&[0xe1 + i as u8; 32])
    }
}

/// A market as the last batch has it.
#[derive(Clone, Debug)]
pub struct Held {
    pub of: ClaimsConfig,
    pub market: Market,
    /// The last batch of its hall that was resolved, and in which of the ledger's.
    pub cleared: Option<(u64, Resolution)>,
    /// The pool's price at the slots that its rule has asked for, each opened under the ledger's root, until it has an outcome.
    pub shown: Vec<Shown>,
}

impl PartialEq for Held {
    fn eq(&self, o: &Self) -> bool {
        self.of == o.of && self.cleared == o.cleared && self.shown == o.shown && self.market.to_bytes() == o.market.to_bytes()
    }
}
impl Eq for Held {}

pub type All = BTreeMap<Root, Held>;

fn desc(k: &MarketKey) -> VkDesc {
    VkDesc::Partition(Box::new(k.clone()))
}

fn commitment(m: &Market) -> Root {
    short(&m.state.commitment())
}

pub fn genesis(inst: &Root, house: &[u8; 32], pool: Root, all: &[ClaimsConfig]) -> Result<All, String> {
    all.iter().enumerate().map(|(i, c)| {
        let at = ClaimsConfig::address(i);
        Ok((at, Held { of: c.clone(), market: Market::new(c.key(house, pool)?, inst, &at, 0), cleared: None, shown: vec![] }))
    }).collect()
}

/// The accounts of a ledger that begins with `all`.
pub fn accounts(house: &[u8; 32], pool: Root, all: &[ClaimsConfig]) -> Result<Vec<(Root, Account)>, String> {
    let account = |h: &Held| Account::Vk(VkAccount { vk: wide(&vk_of(&desc(&h.market.key))), floor: None, commitment: wide(&commitment(&h.market)), port: vec![(NATIVE, 0)], nonce: 0 });
    Ok(genesis(&[0; 4], house, pool, all)?.iter().map(|(k, h)| (*k, account(h))).collect())
}

/// Whether the markets are the ledger's, and each has the lamports of its sets until it has an outcome.
pub fn holds(all: &All, l: &Ledger) -> bool {
    all.iter().all(|(k, h)| {
        l.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&desc(&h.market.key))) && v.commitment == wide(&commitment(&h.market)))
    })
}

pub fn write(w: &mut BinWriter, all: &All) {
    w.u32(all.len() as u32);
    for (k, h) in all {
        w.root(k);
        w.bytes(&serde_json::to_vec(&h.of).expect("a market is JSON"));
        w.bytes(&h.market.to_bytes());
        w.opt(h.cleared.as_ref(), |w, (seq, r)| {
            w.u64(*seq);
            let mut b = vec![];
            partition_hall::put_resolution(&mut b, r);
            w.bytes(&b);
        });
        w.u32(h.shown.len() as u32);
        h.shown.iter().for_each(|s| {
            let mut b = vec![];
            s.write(&mut b);
            w.bytes(&b);
        });
    }
}

pub fn read(inst: &Root, house: &[u8; 32], pool: Root, r: &mut BinReader<'_>) -> Option<All> {
    let one = |r: &mut BinReader<'_>| {
        let k = r.root()?;
        let of: ClaimsConfig = serde_json::from_slice(r.slice(MOST)?).ok()?;
        let market = Market::from_bytes(of.key(house, pool).ok()?, inst, &k, r.slice(MOST)?)?;
        let cleared = r.opt(|r| Some((r.u64()?, partition_hall::read_resolution(&mut r.slice(MOST)?)?)))?;
        let shown = (0..r.u32()?).map(|_| Shown::read(&mut r.slice(MOST)?)).collect::<Option<_>>()?;
        Some((k, Held { of, market, cleared, shown }))
    };
    (0..r.u32()?).map(|_| one(r)).collect()
}

// --- Actions ---

/// Whose lamports pay for a split.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Payer {
    /// The first account of a key, which signs the leg.
    Account { signer_pubkey_hex: String, signature_hex: String },
    Note(Box<NotePays>),
}

/// Where the lamports of a merge or a redemption go.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Taker {
    /// The first account of a key, which signs that it takes them.
    Account { signer_pubkey_hex: String, signature_hex: String },
    /// An address on Solana.
    Above { address_hex: String },
}

/// Sets of one market that somebody pays for. The proof is that the records' commitments are of a note of each leg.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Sets {
    pub market: Root,
    pub sets: u64,
    pub records: Vec<ShieldedRecordWire>,
    pub proof_hex: String,
    pub nonce: u64,
}

/// Notes of one market that somebody redeems, each leg once and in order, and the records of what is left of them.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Redeems {
    pub market: Root,
    pub notes: Vec<RedeemedNote>,
    pub records: Vec<ShieldedRecordWire>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RedeemedNote {
    pub leg: u16,
    pub amount: u64,
    pub spend_hex: String,
}

/// What somebody does with a market of claims. The records of the notes that an act makes are named by its transaction, in this order.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "do", rename_all = "snake_case")]
pub enum Act {
    /// Pay for sets, of one market or of several at once, and have a note of each leg.
    Split { of: Vec<Sets>, payer: Payer, fee: u64 },
    /// Give back a note of every leg, for what the sets cost.
    Merge { market: Root, sets: u64, spends_hex: Vec<String>, records: Vec<ShieldedRecordWire>, to: Taker, fee: u64 },
    /// A note becomes others of its leg.
    Pay { market: Root, spend_hex: String, records: Vec<ShieldedRecordWire> },
    /// Notes of legs, of one market or of several at once, for what they are paid.
    Redeem { of: Vec<Redeems>, to: Taker, fee: u64 },
    /// An order in the hall for `lots` at most of each leg from the first of `basket` to its last, at `limit` levels of the hall's prices at most for one of each together. Whoever has the key
    /// `owner_hex` takes out what it comes to.
    Bid { market: Root, batch: u64, limit: u64, lots: u64, basket: [u8; 2], salt_hex: String, owner_hex: String, payer: Payer, fee: u64 },
    /// An order to sell, at `limit` at least, with a spend of a note of each leg.
    Offer { market: Root, batch: u64, limit: u64, lots: u64, basket: [u8; 2], salt_hex: String, owner_hex: String, spends_hex: Vec<String>, records: Vec<ShieldedRecordWire> },
    /// Take out what an order came to: its lamports, if it has any, and a note of each leg.
    Take { market: Root, deposit_hex: String, records: Vec<ShieldedRecordWire>, proof_hex: Option<String>, to: Option<Taker>, fee: u64, signature_hex: String },
    /// A new market on the pool's price.
    Open { of: ClaimsConfig },
}

/// What a market does in a transaction, and the records of the notes that it makes.
type Moving<'a> = (Root, Move, &'a [ShieldedRecordWire]);

impl Payer {
    /// The account that pays.
    fn account(&self, env: &Env) -> Result<Root, String> {
        Ok(match self {
            Payer::Account { signer_pubkey_hex, .. } => crate::markets::holding(&decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?, 0),
            Payer::Note(_) => env.pool.as_ref().ok_or("no shielded account")?.notes,
        })
    }
}

impl Taker {
    fn to(&self) -> Result<To, String> {
        Ok(match self {
            Taker::Account { signer_pubkey_hex, .. } => To::Here(crate::markets::holding(&decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?, 0)),
            Taker::Above { address_hex } => To::Above(key_of(&decode_hex_exact("address_hex", address_hex)?)),
        })
    }
}

/// Every account of its owner that an act moves.
pub fn touches(a: &Act) -> Vec<Root> {
    let signer = match a {
        Act::Split { payer: Payer::Account { signer_pubkey_hex: s, .. }, .. } | Act::Merge { to: Taker::Account { signer_pubkey_hex: s, .. }, .. } | Act::Redeem { to: Taker::Account { signer_pubkey_hex: s, .. }, .. }
        | Act::Bid { payer: Payer::Account { signer_pubkey_hex: s, .. }, .. } | Act::Take { to: Some(Taker::Account { signer_pubkey_hex: s, .. }), .. } => s,
        _ => return vec![],
    };
    decode_hex_exact::<32>("", signer).map(|s| crate::markets::holding(&s, 0)).into_iter().collect()
}

/// What somebody is told whose order came after its batch.
fn closed(e: String) -> String {
    if e.contains("OutsideWindow") { "that batch of the hall has closed: send the order for the next".into() } else { e }
}

fn records(l: &[ShieldedRecordWire]) -> Result<Vec<NoteRecord>, String> {
    let one = |r: &ShieldedRecordWire| {
        Ok(NoteRecord {
            kem: Box::new(decode_hex_exact("a record", &r.ciphertext_hex)?),
            body: decode_hex_exact("a record", &r.body_hex)?,
            cm: decode_hex_exact("a record", &r.commitment_hex)?,
        })
    };
    l.iter().map(one).collect()
}

fn spend(h: &str) -> Result<Spend, String> {
    Spend::from_bytes(&unhex("a spend", h)?).ok_or("not a spend".into())
}

fn proof_of(h: &str) -> Result<SlabCircuitProof, String> {
    SlabCircuitProof::from_bytes(&unhex("a proof", h)?).ok_or("not a proof".into())
}

/// An order for the hall of `h`, its deposit, and the deposit's name.
fn order(h: &Held, t: &Ticket) -> Result<(Opened, Deposit, Hash), String> {
    let m = partition_hall::market(&h.market.key).ok_or("a market without a hall")?;
    if h.market.state.hall.as_ref().is_some_and(|x| x.book.entries().len() >= MOST_DEPOSITS) {
        return Err("the hall is full: try again when others have taken their deposits out".into());
    }
    let (terms, deposit) = t.open(&m).map_err(|e| format!("an order that the hall does not take: {e:?}"))?;
    Ok((terms, deposit, deposit.commitment(&m)))
}

fn ticket_of(sell: bool, batch: u64, limit: u64, lots: u64, basket: &[u8; 2], salt: &str, owner: &str) -> Result<Ticket, String> {
    Ok(Ticket { batch, limit, lots, sell, basket: (basket[0], basket[1]), owner: decode_hex_exact("owner_hex", owner)?, salt: decode_hex_exact("salt_hex", salt)? })
}

/// The ledger as the last batch left it, before anything is done in the next: its root, and the pool's price under it for every market that asks for this slot. What a receiver of legs in the
/// next batch has seen is in `env`.
pub fn follow(env: &mut Env, m: &mut Markets, l: &Ledger) -> Result<(), String> {
    let open = |h: &&mut Held| h.market.state.outcome.is_none();
    let first = m.claims.values().filter(|h| h.market.state.outcome.is_none()).map(|h| h.of.asks().0).min();
    m.watched.follow(l, first)?;
    for h in m.claims.values_mut().filter(open) {
        h.shown.extend(outcomes::sample(&h.market.key.rule, l, &m.clmm));
    }
    env.world.seen.ledgers.insert(env.inst, m.watched.0.clone());
    Ok(())
}

/// The move that ends a market in `slot`, when it can end: its number, once the prices shown are enough for it, or that its time is over.
fn ends(env: &Env, h: &Held, slot: u64) -> Option<Move> {
    if h.market.state.outcome.is_some() {
        return None;
    }
    let says = |s: &[Shown]| h.market.resolve(s.to_vec(), &env.inst, &env.world.seen).is_ok();
    let k = &h.market.key;
    if (k.opens..k.deadline).contains(&slot) && let Some(s) = outcomes::enough(&h.shown, says) {
        return h.market.resolve(s, &env.inst, &env.world.seen).ok();
    }
    (slot >= k.deadline).then_some(Move::Unwind)
}

/// Whether a market waits for the ledger's next slot, which has all that it asks for, or an order in its hall for its batch, or to be late.
pub fn waits(all: &All, slot: u64) -> bool {
    let in_hall = |h: &Held| partition_hall::market(&h.market.key).is_some_and(|m| h.market.opened().values().any(|t| m.window(t.batch).is_some_and(|(_, dead)| slot < dead)));
    all.values().any(|h| h.market.state.outcome.is_none() && slot > h.of.asks().1 || in_hall(h))
}

impl Work {
    pub(crate) fn claims(&mut self, env: &Env, e: &MarketsEnv, m: &mut Markets, a: &Act) -> Result<Value, String> {
        let at = match a {
            Act::Open { of } => {
                // One that is over and whose sets are all paid gives its place to a new one.
                if m.claims.len() >= MOST_MARKETS {
                    let over = m.claims.iter().find(|(k, h)| h.market.state.outcome.is_some() && self.batch.ledger().get(k).is_none_or(|a| net(&a.holds(), NATIVE) == 0)).map(|(k, _)| *k);
                    m.claims.remove(&over.ok_or("this network has all the markets it takes at once: try again when one is over")?);
                }
                if of.asks().0 <= self.slot() {
                    return Err("a market on a price that is known already".into());
                }
                let key = of.key(&e.house, e.clmm)?;
                let vk = vk_of(&desc(&key));
                self.register(vk);
                // The commitment of a market without notes says only which epoch it began in; its address comes of that and its key.
                let first = Market::new(key.clone(), &env.inst, &[0; 4], self.slot());
                let at = self.batch.create(vk, None, commitment(&first), 0).map_err(why)?;
                m.claims.insert(at, Held { of: of.clone(), market: Market::new(key, &env.inst, &at, self.slot()), cleared: None, shown: vec![] });
                return Ok(json!({ "address_hex": hex::encode(address_of(&at)) }));
            }
            Act::Split { of, payer, fee } => return self.split_all(env, m, of, payer, *fee),
            Act::Redeem { of, to, fee } => return self.redeem_all(m, of, to, *fee),
            Act::Merge { market, .. } | Act::Pay { market, .. } | Act::Bid { market, .. } | Act::Offer { market, .. } | Act::Take { market, .. } => *market,
        };
        let h = m.claims.get_mut(&at).ok_or("no such market")?;
        match a {
            Act::Open { .. } | Act::Split { .. } | Act::Redeem { .. } => unreachable!("done above"),
            Act::Merge { sets, spends_hex, records: told, to, fee, .. } => {
                let payout = Payout { to: to.to()?, fee: *fee, salt: spend_salt(&records(told)?) };
                let spends = spends_hex.iter().map(|s| spend(s)).collect::<Result<_, _>>()?;
                self.leaves(m, vec![(at, Move::Merge { sets: *sets, spends, payout, with: vec![] }, told)], &payout, to)
            }
            Act::Pay { spend_hex, records: told, .. } => {
                let salt = spend_salt(&records(told)?);
                self.alone(at, h, Move::Pay { spend: Box::new(spend(spend_hex)?), salt }, salt, told)
            }
            Act::Bid { batch, limit, lots, basket, salt_hex, owner_hex, payer, fee, .. } => {
                let t = ticket_of(false, *batch, *limit, *lots, basket, salt_hex, owner_hex)?;
                let (terms, deposit, name) = order(h, &t)?;
                let salt = short(&ticket::pay_in(&wide(&at), &[deposit], None, t.nonce()));
                let opening = Opening { exits: vec![], keys: vec![payer.account(env)?, at] };
                self.paid_for(env, m, payer, *fee, salt, opening.clone(), vec![(at, Move::Bid { deposit, terms, nonce: t.nonce(), opening }, &[])]).map_err(closed)?;
                Ok(json!({ "deposit": hex::encode(name), "batch": dec(*batch) }))
            }
            Act::Offer { batch, limit, lots, basket, salt_hex, owner_hex, spends_hex, records: told, .. } => {
                let (terms, deposit, name) = order(h, &ticket_of(true, *batch, *limit, *lots, basket, salt_hex, owner_hex)?)?;
                let (salt, spends) = (spend_salt(&records(told)?), spends_hex.iter().map(|s| spend(s)).collect::<Result<_, _>>()?);
                self.alone(at, h, Move::Offer { deposit, terms, spends, salt }, salt, told).map_err(closed)?;
                Ok(json!({ "deposit": hex::encode(name), "batch": dec(*batch) }))
            }
            Act::Take { deposit_hex, records: told, proof_hex, to, fee, signature_hex, .. } => {
                let notes = records(told)?;
                let name = decode_hex_exact("a deposit", deposit_hex)?;
                let salt = take_salt(&name, &notes);
                let proof = proof_hex.as_deref().map(|p| proof_of(p).map(Box::new)).transpose()?;
                let whom = to.as_ref().map(Taker::to).transpose()?.map(|t| (t, *fee));
                let action = Move::Take { name, notes, proof, to: whom, signature: decode_hex_exact("a signature", signature_hex)? };
                match to.as_ref().zip(whom) {
                    Some((t, (to, fee))) => self.leaves(m, vec![(at, action, told)], &Payout { to, fee, salt }, t),
                    None => self.alone(at, h, action, salt, told),
                }
            }
        }
    }

    /// Sets of all of `of` for one payer, who signs one transaction or none of it.
    fn split_all(&mut self, env: &Env, m: &mut Markets, of: &[Sets], payer: &Payer, fee: u64) -> Result<Value, String> {
        if of.is_empty() || of.len() > portfolio::MOST_MARKETS {
            return Err("sets of no market, or of too many".into());
        }
        let notes = of.iter().map(|s| records(&s.records)).collect::<Result<Vec<_>, _>>()?;
        let each: Vec<Root> = of.iter().zip(&notes).map(|(s, n)| split_salt(n, s.nonce)).collect();
        let (salt, with) = if let [one] = each[..] { (one, vec![]) } else { (portfolio::salt(&each), each) };
        let keys = std::iter::once(payer.account(env)?).chain(of.iter().map(|s| s.market)).collect();
        let opening = Opening { exits: vec![], keys };
        let mut moves: Vec<Moving<'_>> = vec![];
        for (s, notes) in of.iter().zip(notes) {
            moves.push((s.market, Move::Split { sets: s.sets, notes, proof: Box::new(proof_of(&s.proof_hex)?), nonce: s.nonce, opening: opening.clone(), with: with.clone() }, &s.records));
        }
        self.paid_for(env, m, payer, fee, salt, opening.clone(), moves)?;
        Ok(json!({ "sets": of.iter().map(|s| dec(s.sets)).collect::<Vec<_>>() }))
    }

    /// Notes of all of `of` for one payee, in one transaction.
    fn redeem_all(&mut self, m: &mut Markets, of: &[Redeems], to: &Taker, fee: u64) -> Result<Value, String> {
        if of.is_empty() || of.len() > portfolio::MOST_MARKETS {
            return Err("notes of no market, or of too many".into());
        }
        let left = of.iter().map(|x| records(&x.records)).collect::<Result<Vec<_>, _>>()?.concat();
        let payout = Payout { to: to.to()?, fee, salt: spend_salt(&left) };
        let gone = |x: &Redeems| {
            let k = &m.claims.get(&x.market).ok_or("no such market")?.market;
            let pays = k.state.outcome.as_ref().and_then(|o| k.key.pays(o)).ok_or("the market has no outcome")?;
            let worth = x.notes.iter().try_fold(0u64, |s, n| s.checked_add(n.amount.checked_mul(*pays.get(usize::from(n.leg))?)?));
            Ok::<_, String>(Part { market: x.market, gone: worth.ok_or("an amount, or no such leg")? })
        };
        let with = if of.len() == 1 { vec![] } else { of.iter().map(gone).collect::<Result<Vec<_>, _>>()? };
        let mut moves: Vec<Moving<'_>> = vec![];
        for x in of {
            let notes = x.notes.iter().map(|n| Ok(Redeemed { leg: n.leg, amount: n.amount, spend: spend(&n.spend_hex)? })).collect::<Result<_, String>>()?;
            moves.push((x.market, Move::Redeem { notes, payout, with: with.clone() }, &x.records));
        }
        self.leaves(m, moves, &payout, to)
    }

    /// Moves of markets that an account of the ledger or a shielded note pays for, in the transaction that `opening` opens with `salt`.
    #[allow(clippy::too_many_arguments)]
    fn paid_for(&mut self, env: &Env, m: &mut Markets, payer: &Payer, fee: u64, salt: Root, opening: Opening, moves: Vec<Moving<'_>>) -> Result<(), String> {
        let from = payer.account(env)?;
        let (mut legs, mut proofs, mut all) = (vec![], vec![], fee);
        for (at, action, told) in moves {
            let h = m.claims.get_mut(&at).ok_or("no such market")?;
            let made = h.market.leg(action, self.slot())?;
            all = u64::try_from(made.moved).ok().and_then(|n| all.checked_add(n)).ok_or("an amount")?;
            legs.push(leg(at, commitment(&made.after), made.moved, (NATIVE, 0), Auth::Claimed));
            h.take(at, made.after, told, &mut self.state.records);
            proofs.push(Proof::Partition(Box::new(made.leg)));
        }
        let out = Some(all).filter(|n| *n < LIMIT).ok_or("an amount")?;
        let (com, paid) = match payer {
            Payer::Account { signer_pubkey_hex, signature_hex } => {
                let com = narrow(&vk_account(self.batch.ledger(), &from)?.commitment).ok_or("a commitment")?;
                (com, Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?), signature: decode_hex_exact("a signature", signature_hex)? })
            }
            Payer::Note(x) => self.from_note(env, x, out, salt, opening)?,
        };
        legs.insert(0, leg(from, com, -signed(out)?, (NATIVE, 0), Auth::Claimed));
        proofs.insert(0, paid);
        self.run(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)
    }

    /// Resolve each batch of the halls whose window is over and that somebody waits for. Everybody who makes the batch makes the same.
    pub(crate) fn clear_claims(&mut self, m: &mut Markets) -> Result<usize, String> {
        let (slot, seq, mut n) = (self.slot(), self.state.seq, 0);
        for (at, h) in &mut m.claims {
            let Some(hall) = partition_hall::market(&h.market.key).filter(|_| h.market.state.outcome.is_none()) else { continue };
            let due: BTreeSet<u64> = h.market.opened().values().map(|t| t.batch).filter(|b| hall.window(*b).is_some_and(|(closes, dead)| closes <= slot && slot < dead)).collect();
            for b in due {
                let resolution = h.market.clearing(b)?;
                self.alone(*at, h, Move::Clear { resolution: resolution.clone() }, [b, u64::from_le_bytes(*b"ssq-legs"), at[0], at[1]], &[])?;
                h.cleared = Some((seq, resolution));
                n += 1;
            }
        }
        Ok(n)
    }

    /// Pay the legs that nobody would have, of the markets that have an outcome, to the address that each market's key names.
    pub(crate) fn sweep_claims(&mut self, m: &mut Markets) -> Result<usize, String> {
        let mut n = 0;
        for (at, h) in &mut m.claims {
            let (Some(outcome), Some(hall), Some(terms)) = (h.market.state.outcome, &h.market.state.hall, &h.market.key.hall) else { continue };
            let (pays, to) = (h.market.key.pays(&outcome).ok_or("the market's basis")?, terms.rest);
            let owed: Vec<u16> = (0..).zip(hall.kept.iter().zip(&pays)).filter(|(_, (n, p))| **n != 0 && **p != 0).map(|(i, _)| i).collect();
            for i in owed {
                let salt = [u64::from(i), u64::from_le_bytes(*b"ssq-rest"), at[0], at[1]];
                let made = h.market.leg(Move::Sweep { leg: i, salt }, self.slot())?;
                let legs = vec![leg(*at, commitment(&made.after), made.moved, (NATIVE, 0), Auth::Claimed)];
                let exits = vec![Crossing::value(to, made.moved.unsigned_abs())];
                h.take(*at, made.after, &[], &mut self.state.records);
                self.run(&Transaction { salt, legs, exits, ..Transaction::default() }, vec![Proof::Partition(Box::new(made.leg))])?;
                n += 1;
            }
        }
        Ok(n)
    }

    /// End each market whose number is known by now, or whose time is over. Everybody who makes the batch makes the same.
    pub(crate) fn settle_claims(&mut self, env: &Env, m: &mut Markets) -> Result<usize, String> {
        let (slot, mut n) = (self.slot(), 0);
        for (at, h) in &mut m.claims {
            let Some(action) = ends(env, h, slot) else { continue };
            self.alone(*at, h, action, [slot, u64::from_le_bytes(*b"ssq-ends"), at[0], at[1]], &[])?;
            h.shown.clear();
            n += 1;
        }
        Ok(n)
    }

    /// A move that no other account has a part in.
    fn alone(&mut self, at: Root, h: &mut Held, action: Move, salt: Root, told: &[ShieldedRecordWire]) -> Result<Value, String> {
        let made = h.market.leg(action, self.slot())?;
        let legs = vec![leg(at, commitment(&made.after), 0, (NATIVE, 0), Auth::Claimed)];
        h.take(at, made.after, told, &mut self.state.records);
        self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Partition(Box::new(made.leg))])?;
        Ok(Value::Null)
    }

    /// Moves of markets by which lamports leave, for one payee.
    fn leaves(&mut self, m: &mut Markets, moves: Vec<Moving<'_>>, p: &Payout, to: &Taker) -> Result<Value, String> {
        let (mut legs, mut proofs, mut exits, mut gone) = (vec![], vec![], vec![], 0u64);
        for (at, action, told) in moves {
            let h = m.claims.get_mut(&at).ok_or("no such market")?;
            let made = h.market.leg(action, self.slot())?;
            gone = gone.checked_add(made.moved.unsigned_abs()).ok_or("an amount")?;
            legs.push(leg(at, commitment(&made.after), made.moved, (NATIVE, 0), Auth::Claimed));
            h.take(at, made.after, told, &mut self.state.records);
            proofs.push(Proof::Partition(Box::new(made.leg)));
        }
        let n = gone.checked_sub(p.fee).filter(|n| *n != 0).ok_or("less than the fee")?;
        match (p.to, to) {
            (To::Here(k), Taker::Account { signer_pubkey_hex, signature_hex }) => {
                let com = narrow(&vk_account(self.batch.ledger(), &k)?.commitment).ok_or("a commitment")?;
                legs.push(leg(k, com, signed(n)?, (NATIVE, 0), Auth::Claimed));
                proofs.push(Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?), signature: decode_hex_exact("a signature", signature_hex)? });
            }
            (To::Above(k), _) => exits.push(Crossing::value(k, n)),
            _ => return Err("an account without its signature".into()),
        }
        self.run(&Transaction { salt: p.salt, legs, exits, fee: p.fee, writes: vec![] }, proofs)?;
        Ok(json!({ "lamports": dec(n) }))
    }

    /// A shielded note pays `out` in the transaction that `opening` opens with `salt`: the shielded account's commitment, and what shows the leg.
    pub(crate) fn from_note(&mut self, env: &Env, x: &NotePays, out: u64, salt: Root, opening: Opening) -> Result<(Root, Proof), String> {
        let pool = env.pool.as_ref().ok_or("no shielded account")?;
        let s = spend(&x.spend_wire_hex)?;
        crate::book::recorded(x.change.as_ref(), &s.made[0])?;
        let there = self.state.notes.clone().ok_or("no shielded account")?;
        let tx = tx_of(&salt, &[], opening.keys.iter().copied());
        fresh(env, &self.state, &there, &s, out, &pay_binding(&there.scope(), &tx, out))?;
        let clean = self.passes(env, &s, x.admission_hex.as_deref(), false)?;
        let (made, nfs) = (s.made, s.nullifiers);
        let paid = there.paid(s, out, salt, opening, self.slot())?;
        let com = paid.after.commitment();
        self.notes_made(env, paid.after, made, x.change.iter().cloned().collect(), clean);
        self.spent(&pool.shielded, nfs);
        Ok((com, Proof::Shielded(Box::new(paid.leg))))
    }
}

impl Held {
    /// The market at `at` after a move. Of the records those count that are of its notes, and they go with the batch's.
    fn take(&mut self, at: Root, after: Market, told: &[ShieldedRecordWire], batch: &mut BatchNotes) {
        let old = self.market.leaves().len();
        for r in told {
            if let Some(i) = after.leaves()[old..].iter().position(|l| hex::encode(l) == r.commitment_hex.to_ascii_lowercase()) {
                batch.markets.push((at, ShieldedRecordWire { leaf_index: (old + i) as u64, sealed_hex: None, ..r.clone() }));
            }
        }
        self.market = after;
    }
}

// --- What a node tells of them ---

fn numbers(l: &[u64]) -> Vec<Value> {
    l.iter().map(|n| dec(*n)).collect()
}

/// The hall of a market: its batch, whose orders wait, what has come of whose order, and the last prices.
fn hall_view(h: &Held, slot: u64) -> Value {
    let Some((m, hall)) = partition_hall::market(&h.market.key).zip(h.market.state.hall.as_ref()) else { return Value::Null };
    let batch = slot.saturating_sub(m.start) / m.open;
    let waits = |n: &Hash| h.market.opened().get(n).filter(|t| m.window(t.batch).is_some_and(|(_, dead)| slot < dead));
    let waiting = hall.book.entries().keys().filter_map(|n| waits(n).map(|t| (n, t))).map(|(n, t)| {
        json!({ "deposit": hex::encode(n), "batch": dec(t.batch), "sell": t.sell, "basket": [t.basket.0, t.basket.1], "limit": dec(t.limit), "lots": dec(t.lots), "owner": hex::encode(t.owner),
            "late": dec(m.window(t.batch).map_or(0, |w| w.1)) })
    });
    let ended = hall.book.entries().iter().filter(|(n, x)| x.stage != Stage::Waiting || waits(n).is_none()).filter_map(|(n, x)| {
        let (_, money, legs) = h.market.comes_to(n, slot).ok()?;
        let legs: Vec<Value> = legs.iter().map(|(leg, k)| json!({ "leg": leg, "amount": dec(*k) })).collect();
        Some(json!({ "deposit": hex::encode(n), "batch": dec(x.deposit.batch), "owner": hex::encode(x.deposit.owner), "lamports": dec(money), "legs": legs }))
    });
    let last = h.cleared.as_ref().map(|(seq, r)| {
        json!({ "seq": dec(*seq), "batch": dec(r.batch), "prices": r.prices.iter().map(ToString::to_string).collect::<Vec<_>>(), "sets": r.sets.to_string(), "orders": r.listed.len() })
    });
    json!({
        "most": dec(m.shape.max_quantity()), "batch": dec(batch), "closes": dec(m.window(batch).map_or(0, |w| w.0)),
        "waiting": waiting.collect::<Vec<_>>(), "ended": ended.collect::<Vec<_>>(), "last": last,
    })
}

/// What a market's hall is under, as its key has it.
fn hall_terms(x: &HallTerms) -> Value {
    json!({ "lot": dec(x.lot), "level": dec(x.level), "levels": x.levels, "start": dec(x.start), "open": dec(x.open), "clear": dec(x.clear), "rest": hex::encode(address_of(&x.rest)) })
}

fn rule_bytes(k: &MarketKey) -> Vec<u8> {
    let mut b = vec![];
    k.rule.write(&mut b);
    b
}

pub fn view(env: &Env, m: &Markets, slot: u64) -> Value {
    let one = |(k, h): (&Root, &Held)| {
        let key = &h.market.key;
        let outcome = h.market.state.outcome;
        let shape = match &h.of.shape {
            Shape::Ranges { cuts } => json!({ "ranges": { "cuts": numbers(cuts) } }),
            Shape::Tranches { attach } => json!({ "tranches": { "attach": numbers(attach) } }),
            Shape::Loan { unit, owed } => json!({ "loan": { "unit": dec(*unit), "owed": numbers(owed) } }),
            Shape::Forecast { cells, width, degree } => json!({ "forecast": { "cells": cells, "width": dec(*width), "degree": degree } }),
        };
        json!({
            "name": h.of.name, "reads": h.of.reads, "sets": dec(h.market.state.sets), "now": dec(h.of.reads.of(&m.clmm)),
            "watch": outcomes::view(&h.of.watch, h.of.given.as_ref(), slot),
            // What a wallet makes the account's key of, and compares with the ledger's.
            "of": {
                "address": hex::encode(address_of(k)), "shape": shape, "legs": h.of.legs, "q": dec(key.q), "opens": dec(key.opens), "deadline": dec(key.deadline),
                "epochSlots": dec(key.epoch_slots), "rule": hex::encode(rule_bytes(key)), "hall": key.hall.as_ref().map(hall_terms),
                "profile": if env.profile() == BinZkProfile::Standard128 { "standard128" } else { "everyday80" },
            },
            "outcome": outcome.map(|o| json!({ "number": if let Outcome::Valid(x) = o { dec(x) } else { Value::Null }, "pays": numbers(&key.pays(&o).unwrap_or_default()) })),
            "notes": h.market.leaves().len(), "hall": hall_view(h, slot),
        })
    };
    Value::Array(m.claims.iter().map(one).collect())
}

/// What each leg of a set is paid at each of `at`.
pub fn pays(m: &Markets, address: &str, at: &[u64]) -> Result<Value, String> {
    let h = m.claims.get(&key_of(&decode_hex_exact("a market", address)?)).ok_or("no such market")?;
    let one = |x: &u64| Ok(numbers(&h.market.key.pays(&Outcome::Valid(*x)).ok_or("the market's basis")?));
    Ok(json!({ "pays": at.iter().take(256).map(one).collect::<Result<Vec<_>, String>>()? }))
}

/// What the order `t` would come to now in a market's hall, if nobody else came. Its limit is in the hall's levels.
pub fn fills(m: &Markets, address: &str, slot: u64, (basket, sell, limit, lots): (&[u8; 2], bool, u64, u64)) -> Result<Value, String> {
    let h = m.claims.get(&key_of(&decode_hex_exact("a market", address)?)).ok_or("no such market")?;
    let market = partition_hall::market(&h.market.key).filter(|_| h.market.state.outcome.is_none()).ok_or("a market whose legs are not traded")?;
    let batch = slot.saturating_sub(market.start) / market.open;
    let t = Ticket { batch, limit, lots, sell, basket: (basket[0], basket[1]), owner: [0; 32], salt: [0; 24] };
    would_fill(&market, t, h.market.opened().values().filter(|t| t.batch == batch).map(|t| Ok(*t)))
}

/// A market's notes as everybody sees them, by which a wallet finds its own. `records` are those that this node has, and `whole` whether they are all.
pub fn notes<'a>(m: &Markets, at: &Root, records: impl Iterator<Item = &'a ShieldedRecordWire>, whole: bool) -> Result<Value, String> {
    let h = m.claims.get(at).ok_or("no such market")?;
    let record = |r: &ShieldedRecordWire| json!({ "commitment": r.commitment_hex, "leafIndex": dec(r.leaf_index), "ciphertext": r.ciphertext_hex, "body": r.body_hex, "sealed": null });
    let (leaves, spent) = (h.market.leaves().iter().map(hex::encode), h.market.spent().iter().map(|x| hex::encode(x.0)));
    Ok(json!({ "leaves": leaves.collect::<Vec<_>>(), "spent": spent.collect::<Vec<_>>(), "recordsWhole": whole, "records": records.map(record).collect::<Vec<_>>() }))
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "claims_tests.rs"]
mod tests;
