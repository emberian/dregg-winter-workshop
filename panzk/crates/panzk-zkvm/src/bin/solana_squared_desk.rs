// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared-desk [PORT]`: a SolanaSquared step ledger on this machine for the Solana² page of the web desk
//! (`dreggference/web/src/pages/solana2.ts`), over HTTP on 127.0.0.1.
//!
//! The ledger has a public pool, a shielded account that trades with it, and a faucet. Its batches are proved and checked by the engine,
//! as a member of a committee checks them, and signed by a committee of four whose keys are here: it settles on no L1 and keeps nothing
//! when it stops. Owners' keys are in their wallets. The service gets offers and proofs, and refuses a spend that does not check.
//!
//! * `GET /network`: what a wallet pins; `GET /state`: the shielded account as everybody sees it, and the last batch for a light client;
//! * `POST /faucet {address}`: two notes to a payment address; `POST /quote {sell, amount}`: what the pool pays now;
//! * `POST /swap {offer, until, spend, payout, change}`, `POST /exit {to, lamports, fee, spend, change}`: a wallet's spends.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::ExitCode;
use std::time::Instant;

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed as digest50;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address as Payee};
use dsig_solana_wire::bridge_vault::{Handoff, cert_message, members_root, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::samasika::Tip;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::batch::Place;
use panzk_zkvm::solana_squared::evidence::{Exit as Leaves, Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::fission::{self, Pool, PoolKey, Rate, Terms as PoolTerms};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Hash, Intent, NoteRecord, Offer, Opening, Shielded, ShieldedKey, Spend};
use panzk_zkvm::solana_squared::shielded_note::{exit_binding, seal_paid, swap_binding, told_paid};
use panzk_zkvm::solana_squared::step::claims::{ClaimBundle, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Auth, Batch, LIMIT, Ledger, Moves, Root, StepLeg, Transaction, settle::Settled, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, Deposit, NATIVE, VkAccount, solana_key};

/// The wallet's JSON.
#[macro_use]
#[allow(dead_code)]
#[path = "../../../../../dreggference/web/wallet-ext/wallet-wasm/src/json.rs"]
mod json;

use json::{Bytes, Hex, Json, Num, Value};

dsig_field::huge_pages_allocator!();

const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const POOL: [u8; 32] = [0xb0; 32];
const NOTES: [u8; 32] = [0xc5; 32];
const VAULT: [u8; 32] = [0xc0; 32];
const USD: u64 = 7_777;
/// Lamports a batch's proposer takes of a swap.
const FEE: u64 = 5_000;
/// Slots of a nullifier epoch: a batch is a slot.
const EPOCH_SLOTS: u64 = 16;
const START: Pool = Pool { lamports: 400_000_000_000, tokens: 90_000_000_000, fees: 0, withheld: 0 };
/// What the faucet has, and pays at once: lamports, and base units of the token.
const FAUCET: [u64; 2] = [1 << 50, 1 << 50];
const PAYS: [u64; 2] = [5_000_000_000, 1_000_000_000];
const MOST_BODY: usize = 1 << 22;

record! {
    #[derive(Clone, Debug)]
    struct Record {
        commitment: Hex<32>,
        leaf_index: Num,
        ciphertext: Bytes,
        body: Hex<40>,
        sealed: Option<Hex<16>>,
    }
}

record! {
    #[derive(Clone, Debug)]
    struct Terms {
        sell: bool,
        amount: Num,
        least: Num,
        owner: Hex<32>,
        salt_in: Hex<24>,
        salt_out: Hex<24>,
    }
}

record! {
    struct SwapRequest {
        offer: Terms,
        until: Num,
        spend: Bytes,
        payout: Record,
        change: Option<Record>,
    }
}

record! {
    struct ExitRequest {
        to: Hex<32>,
        lamports: Num,
        fee: Num,
        spend: Bytes,
        change: Option<Record>,
    }
}

record! {
    struct FaucetRequest {
        address: Bytes,
    }
}

record! {
    struct QuoteRequest {
        sell: bool,
        amount: Num,
    }
}

fn object<const N: usize>(fields: [(&str, Value); N]) -> Value {
    Value::Record(fields.map(|(k, v)| (k.into(), v)).into())
}

fn why<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

fn seed() -> Result<[u8; 32], String> {
    panzk_zkvm::fresh_zk_seed(b"solana-squared/desk/v1", [0; 32]).map_err(why)
}

fn pool_key() -> PoolKey {
    PoolKey { terms: PoolTerms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } }, asset: USD }
}

fn claimed(key: Root, commitment: Root, [lamports, amount]: [i64; 2]) -> StepLeg {
    StepLeg { key, commitment, moves: Moves { lamports, asset: USD, amount }, auth: Auth::Claimed }
}

/// A ledger between two batches.
#[derive(Clone)]
struct State {
    ledger: Ledger,
    at: Place,
    inbox: u64,
    notes: Shielded,
    pool: Pool,
    leaves: Vec<Hash>,
    spent: Vec<Hash>,
    records: Vec<Record>,
    /// Batches so far, which salts transactions.
    count: u64,
    /// The last header with its certificate and a sample, as the wallet's light client reads it.
    light: Vec<u8>,
}

struct Desk {
    world: World,
    of: StepChain,
    key: ShieldedKey,
    committee: Vec<SigningKey>,
    roster: Handoff,
    faucet: SigningKey,
    now: State,
}

impl Desk {
    fn new() -> Result<Self, String> {
        let of = StepChain { id: solana_key(&VAULT), profile: PROFILE, solana: None, floors: None };
        let mut world = World::default();
        world.add_step(of);
        let committee: Vec<SigningKey> = (100..104).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
        let members: Vec<[u8; 32]> = committee.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let roster = Handoff {
            instance: VAULT, epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32], members_root: members_root(&H, members.as_flattened()),
            committee_size: 4, fault_bound: 1, quorum: two_thirds_rule(4, 1),
        };
        let faucet = SigningKey::from_bytes(&seed()?);
        let payer = faucet.verifying_key().to_bytes();
        let key = ShieldedKey { asset: USD, pool: solana_key(&POOL), slack: [1 << 12; 2], floor: 200_000, epoch_slots: EPOCH_SLOTS, out: None };
        let notes = Shielded::new(key, of.instance(), key_of(&NOTES), 0);
        let account = |desc: &VkDesc, commitment: Root, tokens: u64| {
            let port = vec![(NATIVE, 0), (USD, tokens as i128)];
            Account::Vk(VkAccount { vk: wide(&vk_of(desc)), floor: None, commitment: wide(&commitment), port, nonce: 0 })
        };
        let accounts = vec![
            (key_of(&payer), account(&VkDesc::Signer(payer), [1, 0, 0, 0], FAUCET[1])),
            (key_of(&POOL), account(&VkDesc::FissionedPool(pool_key()), START.commitment(), START.tokens)),
            (key_of(&NOTES), account(&VkDesc::Shielded(key), notes.commitment(), 0)),
        ];
        let ledger = Ledger::genesis(accounts, &[]).map_err(why)?;
        let at = Place { instance: VAULT, epoch: 0, seq: 0, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32] };
        let now = State { ledger, at, inbox: 0, notes, pool: START, leaves: vec![], spent: vec![], records: vec![], count: 0, light: vec![] };
        let mut d = Desk { world, of, key, committee, roster, faucet, now };
        // The first batch brings the lamports in.
        let mut b = d.batch();
        let mut deposits = Vec::new();
        for (to, n) in [(payer, FAUCET[0]), (POOL, START.lamports)] {
            b.deposit(key_of(&to), n).map_err(why)?;
            deposits.push(Deposit::value(n, solana_key(&to)));
        }
        let next = d.now.clone();
        d.settle(b, next, Vec::new(), deposits, Vec::new())?;
        Ok(d)
    }

    /// The next batch, a slot later.
    fn batch(&self) -> Batch {
        let mut b = Batch::new(self.of.instance(), &self.now.ledger);
        b.tick();
        b
    }

    fn salt(&self) -> Root {
        [self.now.count + 1, 2, 0, 0]
    }

    /// Prove the batch `b`, check it as a member of the committee does, sign its header, and go on from it as `next`.
    fn settle(&mut self, b: Batch, mut next: State, proofs: Vec<Proof>, deposits: Vec<Deposit>, exits: Vec<Leaves>) -> Result<(), String> {
        let (pre, data, taken) = (&self.now.ledger, b.published(), deposits.len() as u64);
        let (batch, after) = b.prove(PROFILE, seed()?).map_err(why)?;
        let s = Settled::new(&self.now.at, pre.inbox, &pre.commitment(), batch, ClaimBundle { proofs, pq: None }, deposits, exits, data).map_err(why)?;
        s.verify(&self.world, &self.of, &self.now.at, self.now.inbox, &pre.commitment())?;
        let m = cert_message(&s.header.digest(&H));
        // `Package::to_bytes` of the wallet's light client, from the committee that is pinned.
        let mut light = vec![0];
        light.extend(s.header.to_bytes());
        light.extend([4, 3]);
        self.committee.iter().for_each(|k| light.extend(k.verifying_key().to_bytes()));
        for (i, k) in self.committee.iter().enumerate().take(3) {
            light.push(i as u8);
            light.extend(k.sign(&m).to_bytes());
        }
        light.push(s.availability.word_vars);
        light.extend(s.availability.published);
        light.extend(s.availability.sample.to_bytes());
        next.light = light;
        next.ledger = after;
        next.inbox += taken;
        next.at.seq += 1;
        next.at.inbox_chain = s.header.inbox_chain;
        next.at.trail = s.header.leaves(&dsig_solana_wire::keccak::HostKeccak256);
        next.count += 1;
        self.now = next;
        Ok(())
    }

    fn network(&self, port: u16) -> Value {
        let url = format!("http://127.0.0.1:{port}/").to_string();
        let instance: [u8; 32] = wide(&self.of.instance())[..32].try_into().expect("32 bytes");
        // It has no bridge. The name of no program stands for one.
        let bridge: [u8; 32] = digest50(b"solana-squared.desk/no-bridge", &[])[..32].try_into().expect("32 bytes");
        object([
            ("name", Value::Text("Solana² on this machine".into())), ("rpc", Value::Text(url.clone())), ("sequencer", Value::Text(url)), ("bridge", Hex(bridge).write()),
            ("vault", Hex(VAULT).write()), ("chain", Hex(self.of.digest()).write()), ("instance", Hex(instance).write()), ("anchor", Hex(self.roster.to_bytes()).write()),
            ("oneTime", Value::Bool(false)), ("notes", Value::Bool(true)),
        ])
    }

    fn state(&self) -> Value {
        let (s, k) = (&self.now, &self.key);
        let hashes = |l: &[Hash]| l.iter().map(|h| Hex(*h)).collect::<Vec<_>>().write();
        let account = object([
            ("account", Hex(NOTES).write()), ("asset", Num(k.asset).write()), ("pool", Hex(k.pool).write()), ("slack", k.slack.map(Num).write()),
            ("floor", Num(k.floor).write()), ("epochSlots", Num(k.epoch_slots).write()), ("profile", Value::Text("everyday80".into())), ("leaves", hashes(&s.leaves)), ("spent", hashes(&s.spent)),
            ("records", s.records.write()), ("exit", Value::Null),
        ]);
        let pool = object([("lamports", Num(s.pool.lamports).write()), ("tokens", Num(s.pool.tokens).write())]);
        object([
            ("batches", Num(s.count).write()), ("slot", Num(s.ledger.slot).write()), ("commitment", Hex(s.ledger.commitment()).write()),
            ("light", Bytes(s.light.clone()).write()), ("of", account), ("pool", pool), ("window", Value::List(vec![])), ("cleared", Value::Null),
        ])
    }

    fn publish(next: &mut State, cms: impl IntoIterator<Item = Hash>, records: Vec<Record>) {
        next.leaves.extend(cms);
        // A record counts where its commitment is a note.
        for mut r in records {
            if let Some(i) = next.leaves.iter().position(|l| *l == r.commitment.0) {
                r.leaf_index = Num(i as u64);
                next.records.push(r);
            }
        }
    }

    fn faucet(&mut self, r: FaucetRequest) -> Result<Value, String> {
        let to = Payee(<[u8; ADDRESS_BYTES]>::try_from(&r.address.0[..]).map_err(|_| "not a payment address")?);
        let (mut notes, mut records) = (Vec::new(), Vec::new());
        for (asset, n) in [NATIVE, USD].into_iter().zip(PAYS) {
            let (note, record) = amm::pay_to(&to, asset, n, &seed()?)?;
            let NoteRecord { kem, body, cm } = record;
            notes.push(note);
            records.push(Record { commitment: Hex(cm), leaf_index: Num(0), ciphertext: Bytes(kem.to_vec()), body: Hex(body), sealed: None });
        }
        let (mut b, nonce, payer) = (self.batch(), self.now.count, self.faucet.verifying_key().to_bytes());
        let (salt, keys) = (amm::shield_salt(&notes, nonce), vec![key_of(&payer), key_of(&NOTES)]);
        let tx = tx_of(&salt, &[], keys.iter().copied());
        let cms: Vec<Hash> = notes.iter().map(|n| n.commitment()).collect();
        let m = self.now.notes.shield(notes, nonce, Opening { exits: vec![], keys: keys.clone() }, b.ledger().slot)?;
        let pays = claimed(keys[0], [1, 0, 0, 0], PAYS.map(|n| -(n as i64)));
        let digest = b.leg_digest(&tx, &keys[0], &pays.commitment, &pays.moves).ok_or("the faucet's account")?;
        let signature = self.faucet.sign(&wide(&digest)).to_bytes();
        let legs = vec![pays, claimed(keys[1], m.after.commitment(), m.moved)];
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).map_err(why)?;
        let mut next = State { notes: m.after, ..self.now.clone() };
        Self::publish(&mut next, cms, records);
        let proofs = vec![Proof::Signed { desc: VkDesc::Signer(payer), signature }, Proof::Shielded(Box::new(m.leg))];
        self.settle(b, next, proofs, Vec::new(), Vec::new())?;
        Ok(object([("lamports", Num(PAYS[0]).write()), ("tokens", Num(PAYS[1]).write())]))
    }

    /// This ledger clears an offer when it gets it. One whose limit the price does not reach is refused, and its note is as it was.
    fn clear(&self, offer: Offer) -> Result<amm::Clearing, String> {
        amm::clear(&self.key, &pool_key(), &self.now.pool, &[offer], FEE).ok_or_else(|| "the pool's price does not meet the limit".into())
    }

    fn quote(&self, r: QuoteRequest) -> Result<Value, String> {
        if r.amount.0 >= LIMIT {
            return Err("an amount".into());
        }
        let c = self.clear(Offer { sell: r.sell, amount: r.amount.0, least: 1, owner: [0; 32], salt_in: [0; 24], salt_out: [0; 24] })?;
        if c.left != 0 {
            return Err("the pool does not serve this amount".into());
        }
        Ok(object([("pays", Num(c.fills[0].paid).write())]))
    }

    /// A spend's own check, before anything is made of it.
    fn check(&self, spend: &Spend, out: u64, binding: &Hash) -> Result<(), String> {
        if spend.nullifiers.iter().any(|n| self.now.spent.contains(n)) {
            return Err("a note spent before".into());
        }
        spend.check(&self.now.notes.scope(), out, binding, PROFILE).map_err(|_| "the proof is not of this spend".into())
    }

    fn swap(&mut self, r: SwapRequest) -> Result<Value, String> {
        let (o, until) = (&r.offer, r.until.0);
        let offer = Offer { sell: o.sell, amount: o.amount.0, least: o.least.0, owner: o.owner.0, salt_in: o.salt_in.0, salt_out: o.salt_out.0 };
        let spend = Spend::from_bytes(&r.spend.0).ok_or("not a spend")?;
        let mut b = self.batch();
        if offer.amount >= LIMIT || offer.note(USD).commitment() != spend.made[0] {
            return Err("the spend makes another offer's note".into());
        }
        if b.ledger().slot > until {
            return Err("an offer past its last slot".into());
        }
        let t = Instant::now();
        self.check(&spend, 0, &swap_binding(&self.now.notes.scope(), &self.key.digest(), until))?;
        let checked = t.elapsed();
        let c = self.clear(offer)?;
        let (made, nfs, intents) = (spend.made, spend.nullifiers, vec![Intent { offer, until, spend }]);
        // One transaction: the shielded account gives the pool its net order.
        let (salt, keys) = (self.salt(), [key_of(&NOTES), key_of(&POOL)]);
        let tx = tx_of(&salt, &[], keys.into_iter());
        let (after, moved) = self.now.notes.swapped(&intents, &c, b.ledger().slot)?;
        let com = after.commitment();
        let st = self.now.notes.statement(b.ledger(), &tx, &com, moved).ok_or("the shielded account")?;
        let m = self.now.notes.swap(&st, intents, &c, PROFILE, seed()?)?;
        let (pool, leg) = fission::prove(&pool_key(), &self.now.pool, &[c.ask], PROFILE, seed()?).map_err(why)?;
        let legs = vec![claimed(keys[0], com, moved), claimed(keys[1], pool.after.commitment(), pool.gained)];
        b.transaction(&Transaction { salt, legs, fee: FEE, ..Transaction::default() }).map_err(why)?;
        let (payout, paid, left) = (offer.payout(USD, c.fills[0].paid).commitment(), c.fills[0].paid, c.left);
        let mut next = State { notes: m.after, pool: pool.after, ..self.now.clone() };
        next.spent.extend(nfs);
        let sealed = Hex(seal_paid(&offer.salt_out, told_paid(paid, left)));
        let record = Record { commitment: Hex(payout), sealed: Some(sealed), ..r.payout };
        Self::publish(&mut next, [payout, offer.back(USD, left).commitment(), made[1], made[2]], [record].into_iter().chain(r.change).collect());
        self.settle(b, next, vec![Proof::Shielded(Box::new(m.leg)), Proof::FissionedPool(Box::new(leg))], Vec::new(), Vec::new())?;
        Ok(object([
            ("paid", Num(paid).write()),
            ("left", Num(left).write()),
            ("commitment", Hex(payout).write()),
            ("checkMicros", Num(checked.as_micros() as u64).write()),
        ]))
    }

    fn exit(&mut self, r: ExitRequest) -> Result<Value, String> {
        let (to, lamports, fee) = (key_of(&r.to.0), r.lamports.0, r.fee.0);
        let spend = Spend::from_bytes(&r.spend.0).ok_or("not a spend")?;
        let out = lamports.checked_add(fee).filter(|n| *n < LIMIT && lamports != 0).ok_or("an amount")?;
        self.check(&spend, out, &exit_binding(&self.now.notes.scope(), &to, lamports, fee))?;
        let (mut b, salt, made, nfs) = (self.batch(), self.salt(), spend.made, spend.nullifiers);
        let m = self.now.notes.exited(spend, to, lamports, fee, salt, b.ledger().slot)?;
        let legs = vec![claimed(key_of(&NOTES), m.after.commitment(), m.moved)];
        b.transaction(&Transaction { salt, legs, exits: vec![dsig_solana_wire::ledger_run::Crossing::value(to, lamports)], fee, writes: vec![] }).map_err(why)?;
        let mut next = State { notes: m.after, ..self.now.clone() };
        next.spent.extend(nfs);
        Self::publish(&mut next, made, r.change.into_iter().collect());
        self.settle(b, next, vec![Proof::Shielded(Box::new(m.leg))], Vec::new(), vec![Leaves::pay(r.to.0, lamports)])?;
        Ok(object([("lamports", Num(lamports).write())]))
    }

    fn answer(&mut self, port: u16, method: &str, path: &str, body: &[u8]) -> Result<Value, String> {
        fn read<T: Json>(b: &[u8]) -> Result<T, String> {
            T::read(&Value::parse(b).ok_or("not JSON as the wallet writes it")?)
        }
        let t = Instant::now();
        let r = match (method, path) {
            ("GET", "/network") => return Ok(self.network(port)),
            ("GET", "/state") => return Ok(self.state()),
            ("POST", "/quote") => return self.quote(read(body)?),
            ("POST", "/faucet") => read(body).and_then(|r| self.faucet(r)),
            ("POST", "/swap") => read(body).and_then(|r| self.swap(r)),
            ("POST", "/exit") => read(body).and_then(|r| self.exit(r)),
            _ => return Err("no such thing here".into()),
        };
        println!("{path} in {:.2?}: {}", t.elapsed(), r.as_ref().map_or_else(|e| format!("refused, {e}"), |_| format!("batch {}", self.now.count)));
        r
    }
}

/// One request a connection.
fn serve(d: &mut Desk, port: u16, stream: TcpStream) -> std::io::Result<()> {
    stream.set_read_timeout(Some(std::time::Duration::from_secs(10)))?;
    let mut r = BufReader::new((&stream).take(MOST_BODY as u64 + 65_536));
    let mut line = String::new();
    r.read_line(&mut line)?;
    let mut words = line.split(' ');
    let (method, path) = (words.next().unwrap_or("").to_string(), words.next().unwrap_or("").to_string());
    let mut length = 0;
    loop {
        let mut h = String::new();
        if r.read_line(&mut h)? <= 2 {
            break;
        }
        if let Some((_, n)) = h.split_once(':').filter(|(k, _)| k.eq_ignore_ascii_case("content-length")) {
            length = n.trim().parse().unwrap_or(usize::MAX);
        }
    }
    let answer = if length > MOST_BODY {
        Err("too large".into())
    } else {
        let mut body = vec![0; length];
        r.read_exact(&mut body)?;
        d.answer(port, &method, &path, &body)
    };
    let (status, name, v) = match answer {
        Ok(v) => ("200 OK", "ok", v),
        Err(e) => ("400 Bad Request", "error", Value::Text(e)),
    };
    let text = object([(name, v)]).to_string();
    // It is on this machine and has nobody's keys: any page may ask it.
    let head = "Content-Type: application/json\r\nAccess-Control-Allow-Origin: *\r\nCache-Control: no-store\r\nConnection: close";
    write!(&stream, "HTTP/1.1 {status}\r\n{head}\r\nContent-Length: {}\r\n\r\n{text}", text.len())
}

fn run() -> Result<(), String> {
    let port = std::env::args().nth(1).map_or(Ok(8752), |a| a.parse::<u16>()).map_err(|_| "usage: solana-squared-desk [PORT]")?;
    let listener = TcpListener::bind(("127.0.0.1", port)).map_err(|e| format!("port {port}: {e}"))?;
    let t = Instant::now();
    let mut d = Desk::new()?;
    println!("a ledger of {} batch in {:.2?}, at http://127.0.0.1:{port}/", d.now.count, t.elapsed());
    for stream in listener.incoming().flatten() {
        if let Err(e) = serve(&mut d, port, stream) {
            eprintln!("a request: {e}");
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
