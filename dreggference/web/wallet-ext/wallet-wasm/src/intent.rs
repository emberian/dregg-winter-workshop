// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a page may ask a wallet to sign, and what each request does.
//!
//! A receiver of SolanaSquared sees a digest. A page gives the wallet what the digest is of: the transaction's message, the state's
//! opening, the next key's description. [`read`] checks each field, says what it does and makes the digest from the same fields. A
//! field that would be signed and cannot be opened refuses the request, whatever the page says about it.

use dreggference_qwen_verify::claim::Ruling;
use dsig_field::keccak::digest50_framed as digest50;
use dsig_solana_wire::wind_out;
use panzk_unimodular_clearing::scoring_dealer::derive_drg_right_sub_asset;

use crate::credentials::{Present, Showing};
use crate::engine::pq_wallet::Keyset;
use crate::engine::qwen_gate::{Action, Config, Gate, GateKey, Move, Place, Posted, Screens, signer};
use crate::engine::step::{self, Root, chain, short, wide};
use crate::engine::{Digest, solana_key, tx_digest};
use crate::guardian;
use crate::json::{Bytes, Hex, Int, Json, Num, Value, hex};
use crate::keys::Account;
use crate::claims;
use crate::{market, ranges};
use crate::sealed::{Envelope, SealedBasket};
use crate::notes::NoteKeys;
use crate::solana::{Message, account, base58, plain, sol, split};
use crate::spend::{self, Plan};
use crate::naming::Name;
use crate::pieces::Handing;
use crate::update::Update;

type H32 = Hex<32>;
type H50 = Hex<50>;

// --- A reading ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    Info,
    Receive,
    Pay,
    Warn,
    Danger,
}

impl Json for Level {
    fn read(_: &Value) -> Result<Self, String> {
        Err("only the wallet says so".into())
    }

    fn write(&self) -> Value {
        Value::Text(["info", "receive", "pay", "warn", "danger"][*self as usize].into())
    }
}

record! {
    /// One thing a request does.
    #[derive(Clone, Debug)]
    pub struct Effect {
        pub level: Level,
        pub label: String,
        pub text: String,
    }
}

pub fn effect(level: Level, label: &str, text: impl Into<String>) -> Effect {
    Effect { level, label: label.into(), text: text.into() }
}

pub fn info(label: &str, text: impl Into<String>) -> Effect {
    effect(Level::Info, label, text)
}

pub fn warn(label: &str, text: impl Into<String>) -> Effect {
    effect(Level::Warn, label, text)
}

pub fn danger(label: &str, text: impl Into<String>) -> Effect {
    effect(Level::Danger, label, text)
}

pub fn pays(mine: bool, label: &str, text: impl Into<String>) -> Effect {
    effect(if mine { Level::Pay } else { Level::Info }, label, text)
}

record! {
    #[derive(Clone, Debug)]
    pub struct Review {
        pub title: String,
        pub effects: Vec<Effect>,
        /// The digest that is signed; for a transaction or a text, a digest of its bytes.
        pub shown: H50,
        /// Why the wallet does not sign it. Then there is no way to approve.
        pub refused: Option<String>,
        /// Of a transaction for Solana, the recent blockhash that it is good by: only the cluster that has it takes the transaction.
        pub blockhash: Option<H32>,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    MlDsa65,
    Ed25519,
}

const SCHEMES: [&str; 2] = ["ml-dsa-65", "ed25519"];

impl Json for Scheme {
    fn read(v: &Value) -> Result<Self, String> {
        match SCHEMES.iter().position(|s| v.as_str() == Some(s)) {
            Some(0) => Ok(Scheme::MlDsa65),
            Some(_) => Ok(Scheme::Ed25519),
            None => Err("not a signature scheme".into()),
        }
    }

    fn write(&self) -> Value {
        Value::Text(SCHEMES[*self as usize].into())
    }
}

/// What an approval signs.
pub enum Signs {
    Transaction { wire: Vec<u8>, at: usize, message: Vec<u8> },
    Message(Vec<u8>),
    Digest { bytes: Vec<u8>, scheme: Scheme },
    /// Several accounts of the wallet in one transaction, each with a digest of its own, signed with its Ed25519 key.
    Several(Vec<Digest>),
    /// An order that nobody reads until its batch is locked: what it holds is signed, then sealed, and then its fees are signed.
    Sealed(Box<SealedBasket>, Digest),
    /// Something that the ledger takes from anybody, sealed until its place is fixed. No key of the wallet signs it.
    Envelope(Box<Envelope>, Digest),
    /// A spend of a shielded note: a proof authorizes it, not a signature.
    Spend(Box<Plan>),
    /// Keeperless owner self-settlement of a cleared flow order: a proof authorizes it.
    FlowSelfSettle(Box<spend::SelfSettlePlan>),
    /// An `8-to-1` dust consolidation of shielded notes: a proof authorizes it.
    Consolidate(Box<spend::ConsolidatePlan>),
    /// An update of the wallet's account under its one-time keys.
    Update(Box<Update>),
    /// A name for the wallet's account: a proof takes it, as with a spend.
    Name(Box<Name>, Digest),
    /// A piece of the studio for somebody else: a proof moves it.
    Piece(Box<Handing>, Digest),
    /// What a credential shows at a venue: a proof says it.
    Present(Box<Showing>),
    /// An act on a market of claims: proofs, and a signature where an account of the wallet has a part.
    Claims(Box<claims::Plan>),
    /// A turn of a wallet of three devices, of which this wallet is one: its tree of one-time keys signs the turn's message.
    Port(Box<crate::port::Turn>, Digest),
    /// Authorize withdrawing from a permanently frozen vault (accounts, un-opened payment links, private notes).
    FrozenExit(Box<FrozenExit>, Digest),
}

impl Signs {
    pub(crate) fn shown(&self) -> Digest {
        match self {
            Signs::Transaction { message: b, .. } | Signs::Message(b) => digest50(b"solana2-wallet.shown/v1", &[b]),
            Signs::Digest { bytes, .. } => <Digest>::try_from(&bytes[..]).unwrap_or_else(|_| digest50(b"solana2-wallet.shown/v1", &[bytes])),
            Signs::Several(l) => digest50(b"solana2-wallet.several/v1", &[l.as_flattened()]),
            Signs::Spend(p) => p.shown(),
            Signs::FlowSelfSettle(p) => p.shown(),
            Signs::Consolidate(p) => p.shown(),
            Signs::Update(u) => u.shown(),
            Signs::Name(_, shown) | Signs::Piece(_, shown) | Signs::Sealed(_, shown) | Signs::Envelope(_, shown) | Signs::Port(_, shown) => *shown,
            Signs::Present(p) => p.shown(),
            Signs::Claims(p) => p.shown(),
            Signs::FrozenExit(_, shown) => *shown,
        }
    }
}

// --- What the wallet itself knows ---

record! {
    /// The deployment the user pinned. A page has no say in it.
    #[derive(Clone, Debug, Default)]
    pub struct Pins {
        /// The program of the L1 vault, and the vault.
        pub bridge: Option<H32>,
        pub vault: Option<H32>,
        /// The digest of the instance's configuration, and its name in a step ledger.
        pub chain: Option<H50>,
        pub instance: Option<H32>,
        /// Of a step ledger that runs Solana programs: the digest its messages begin their lifetime with, and the programs' addresses.
        pub solana: Option<H50>,
        pub programs: Option<Vec<H32>>,
        /// Whom orders are sealed to, by their digest.
        pub sealers: Option<H32>,
        /// Whom envelopes are sealed to under tickets that are used once, by the digest of the slab ([`crate::sealed::Slab`]).
        pub tickets: Option<H32>,
        /// The committee's entry, from which hand-overs lead to the later ones ([`crate::light`]).
        pub anchor: Option<Hex<{ crate::light::ANCHOR_BYTES }>>,
        pub flow: Option<spend::FlowMarket>,
        /// Optional pinned frozen-escape receipt verifier and slab note verifier programs.
        pub escape: Option<H32>,
        /// The pinned bridge checks its proofs and pays frozen accounts itself.
        pub direct: Option<bool>,
        pub exit_verifier: Option<H32>,
    }
}

impl Pins {
    /// What a Solana message for the instance is known by: a ledger whose receivers run its actions has one name for all.
    pub fn messages(&self) -> Option<Digest> {
        self.solana.or(self.chain).map(|c| c.0)
    }

    pub fn runs(&self, program: &[u8; 32]) -> bool {
        self.programs.iter().flatten().any(|p| p.0 == *program)
    }
}

pub fn pinned<T: Copy>(x: Option<T>, what: &str) -> Result<T, String> {
    x.ok_or_else(|| format!("no {what} is pinned in the wallet's settings"))
}

// --- Requests ---

choice! {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Ledger {
        /// A ledger whose receivers run its actions.
        Kernel,
        /// A ledger whose batches are one proof.
        Step,
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    pub struct Moved {
        asset: Num,
        delta: Int,
    }
}

record! {
    /// Units of a right that the account `home` issues: a claim that its dealer sells, or a share of its liquidity.
    #[derive(Clone, Copy, Debug)]
    pub struct Right {
        home: H32,
        kind: Num,
        delta: Int,
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    pub struct Exit {
        to: H32,
        lamports: Num,
    }
}

choice! {
    /// What a transaction's digest is of.
    #[derive(Clone, Debug)]
    pub enum Opened {
        /// A Solana message. In a step ledger `keys` are the accounts it touches there, in order.
        Message { message: Bytes, keys: Option<Vec<H32>> },
        Step { salt: H32, exits: Vec<Exit>, keys: Vec<H32> },
    }
}

choice! {
    /// What an account's commitment is of, before and after.
    #[derive(Clone, Copy, Debug)]
    pub enum State {
        /// It stays.
        Same(H50),
        /// A program's 64-bit state, or the count of lamports a treasury has released.
        Cell { before: Num, after: Num },
    }
}

choice! {
    /// What an account's key is (`evidence::VkDesc`), of the kinds a wallet can describe.
    #[derive(Clone, Debug)]
    pub enum KeyDesc {
        Signer { key: H32 },
        Devices { need: u8, devices: Vec<H50> },
        Program { program: H50, circuit: H50, owner: H32 },
        /// A treasury's: its circuit is admitted only on a `.zolean` proof that it refines the floor.
        Treasury { interface: H50, unit: Num, count: Num, circuit: H50, owner: H32 },
        /// Devices, which the account's state names, and guardians that can replace them.
        Guarded(guardian::Policy),
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Leg {
        ledger: Ledger,
        scheme: Scheme,
        /// What the account is under. A step ledger's digest has it.
        under: Option<KeyDesc>,
        key: H50,
        nonce: Num,
        slot: Num,
        state: State,
        deltas: Vec<Moved>,
        /// What of others' rights comes to the account or leaves it in the same transaction, in its order. Its holder signs for that too.
        rights: Option<Vec<Right>>,
        tx: Opened,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Handover {
        ledger: Ledger,
        scheme: Scheme,
        key: H50,
        nonce: Num,
        next: KeyDesc,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct GateDevices {
        need: u8,
        devices: Vec<H50>,
    }
}

record! {
    #[derive(Clone, Copy, Debug)]
    pub struct GateConfig {
        model: H32,
        policy: H32,
        classes: u8,
        cap: Num,
        audit_bps: Num,
        window: Num,
        grace: Num,
        activates_at: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct GateAction {
        recipient: H32,
        amount: Num,
        free: Num,
        is_new: bool,
        queued_at: Num,
        deadline: Num,
        unlock_at: Num,
        epoch: Num,
        status: u8,
        released: bool,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct GatePosted {
        id: Num,
        safe: bool,
        matures_at: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct GateState {
        held: Num,
        bond: Num,
        known: Vec<H32>,
        configs: Vec<GateConfig>,
        next: Option<GateConfig>,
        actions: Vec<GateAction>,
        posted: Vec<GatePosted>,
    }
}

choice! {
    /// The moves of a gate that somebody signs.
    #[derive(Clone, Debug)]
    pub enum GateMove {
        Queue { recipient: H32, amount: Num },
        Cancel { id: Num },
        Post { id: Num, safe: bool },
        Unbond { to: H32 },
        Propose { config: GateConfig },
    }
}

record! {
    /// A move of a gate that pays on the verdict of a language model.
    #[derive(Clone, Debug)]
    pub struct GateLeg {
        ledger: Ledger,
        key: H50,
        nonce: Num,
        slot: Num,
        owner: GateDevices,
        council: GateDevices,
        operator: GateDevices,
        lock: Num,
        review: Num,
        delay: Num,
        before: GateState,
        r#move: GateMove,
        tx: Opened,
    }
}

record! {
    /// A move of an account of devices and guardians.
    #[derive(Clone, Debug)]
    pub struct GuardedLeg {
        ledger: Ledger,
        key: H50,
        nonce: Num,
        slot: Num,
        policy: guardian::Policy,
        before: guardian::Wallet,
        r#move: guardian::Move,
        deltas: Vec<Moved>,
        tx: Opened,
    }
}

record! {
    /// An order to a public pool or an order book, good once, filled at its price or not at all.
    #[derive(Clone, Debug)]
    pub struct Order {
        pool: H50,
        asset: Num,
        sell: bool,
        amount: Num,
        least: Num,
        fee: Num,
        until: Num,
        owner: H32,
        nonce: Num,
        /// A price that it may not take the venue past. A constant-product pool takes none.
        limit: Option<market::Limit>,
    }
}

choice! {
    #[derive(Clone, Debug)]
    pub enum Request {
        Message { message: Bytes },
        Transaction { transaction: Bytes },
        Custody(Box<crate::custody::Custody>),
        Leg(Leg),
        Handover(Handover),
        Gate(Box<GateLeg>),
        Guarded(Box<GuardedLeg>),
        Order(Order),
        Quote(market::Quote),
        Basket(Box<market::Basket>),
        ShieldedBasket(Box<market::NoteBasket>),
        SealedBasket(Box<SealedBasket>),
        SubmitSealedEnvelope(Box<Envelope>),
        Collect(Box<market::Collect>),
        Gift(market::Gift),
        RangeMint(Box<ranges::Mint>),
        RangeBurn(ranges::Burn),
        RangeCollect(ranges::Collect),
        ClaimsSplit(Box<claims::Split>),
        ClaimsMerge(Box<claims::Merge>),
        ClaimsRedeem(Box<claims::Redeem>),
        ClaimsPay(Box<claims::Hand>),
        ClaimsOrder(Box<claims::Order>),
        ClaimsTake(Box<claims::Take>),
        ShieldedSwap(Box<spend::Swap>),
        SubmitFlowOrder(Box<spend::Swap>),
        SettleFlowOrder(Box<spend::SelfSettle>),
        ShieldedExit(Box<spend::Exit>),
        ReverseOrder(Box<crate::outbound::Reverse>),
        ShieldedRenew(Box<spend::Renew>),
        ShieldedConsolidate(Box<spend::Consolidate>),
        Update(Box<Update>),
        Name(Box<Name>),
        Piece(Box<Handing>),
        Present(Box<Present>),
        Port(Box<crate::port::Turn>),
        /// Where an account's lamports go if its vault is wound out.
        Escape { key: H32, to: H32 },
        /// Authorize withdrawing accounts, un-opened payment links, and private notes from a frozen vault.
        FrozenExit(Box<FrozenExit>),
        /// Where one update of a treasury pays if its vault is wound out: from the count of lamports it has released to the count after.
        Release { key: H32, to: H32, from: Num, after: Num },
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct FrozenAccountReq {
        pub address: H32,
        pub one_time: bool,
        pub vk: Option<H32>,
        pub nonce: Option<Num>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct FrozenBridgedNote {
        pub asset: Num,
        pub mint: H32,
        pub decimals: u8,
        pub bridge_opening: Bytes,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct FrozenNotesReq {
        pub direct: Option<bool>,
        pub state_root: H32,
        pub inbox: Num,
        pub exit_verifier: H32,
        pub exit_tier: u8,
        pub notes_account: H32,
        pub scope: H32,
        pub leaves: Vec<H32>,
        pub spent: Vec<H32>,
        pub records: Vec<crate::notes::Record>,
        pub pool_asset: Option<Num>,
        pub bridged: Vec<FrozenBridgedNote>,
        pub key_shown: Bytes,
        pub notes_opening: Bytes,
        pub told_json: Bytes,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct FrozenExit {
        pub to: H32,
        pub account: Option<FrozenAccountReq>,
        pub links: Option<Vec<H32>>,
        pub notes: Option<FrozenNotesReq>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct FrozenNoteOut {
        pub nullifier: H32,
        pub amount: Num,
        pub mint: Option<H32>,
        pub decimals: u8,
    }
}

// --- Reading them ---

struct Read {
    title: String,
    effects: Vec<Effect>,
    signs: Signs,
}

/// What an asset's id is called.
pub fn of_asset(asset: u64, n: u64) -> String {
    if asset == 0 { sol(n) } else { format!("{n} base units of asset {asset}") }
}

fn moved(ds: &[Moved]) -> Result<Vec<Effect>, String> {
    if ds.iter().enumerate().any(|(i, d)| d.delta.0 == 0 || ds[..i].iter().any(|e| e.asset == d.asset)) {
        return Err("a movement of nothing, or two of one asset".into());
    }
    if ds.is_empty() {
        return Ok(vec![info("Moves", "nothing in or out of the account")]);
    }
    let one = |d: &Moved| {
        let n = of_asset(d.asset.0, d.delta.0.unsigned_abs());
        if d.delta.0 < 0 { effect(Level::Pay, "Pays", n) } else { effect(Level::Receive, "Receives", n) }
    };
    Ok(ds.iter().map(one).collect())
}

/// The ledger refuses a right that does not move, or that is named twice; here each is shown as it is signed.
fn rights<'a>(all: &'a [Right], me: &'a [u8; 32]) -> impl Iterator<Item = Effect> + 'a {
    all.iter().map(|r| {
        let n = format!("{} of right {} of {}", r.delta.0.unsigned_abs(), r.kind.0, account(&solana_key(&r.home.0), me));
        if r.delta.0 < 0 { effect(Level::Pay, "Pays", n) } else { effect(Level::Receive, "Receives", n) }
    })
}

/// The digest of a leg, and of what the transaction it is in does.
struct Legal<'a> {
    ledger: Ledger,
    under: Option<Digest>,
    key: &'a Digest,
    nonce: u64,
    slot: u64,
    before: Digest,
    after: Digest,
    deltas: Vec<(u64, i64)>,
    rights: &'a [Right],
    tx: &'a Opened,
}

impl Legal<'_> {
    /// The effects of the transaction, what leaves by it, and its digest.
    fn transaction(&self, pins: &Pins, me: &[u8; 32]) -> Result<(Vec<Effect>, Vec<([u8; 32], u64)>, Digest), String> {
        let of_message = |m: &Bytes| -> Result<_, String> {
            let msg = Message::parse(&m.0).ok_or("the transaction's message is not one")?;
            if !msg.is_of(&pins.messages().ok_or("no instance is pinned in the wallet's settings")?) {
                return Err("the message is not of the pinned instance".into());
            }
            Ok((msg.effects(pins, me)?, msg.exits()))
        };
        let with_keys = |salt: &Root, exits: &[([u8; 32], u64)], keys: &[H32], mut effects: Vec<Effect>| -> Result<_, String> {
            if !keys.iter().any(|k| solana_key(&k.0) == *self.key) {
                return Err("the transaction does not touch the account".into());
            }
            effects.extend(keys.iter().filter(|k| solana_key(&k.0) != *self.key).map(|k| info("Together with", format!("account {}", account(&solana_key(&k.0), me)))));
            let (exits_, keys_): (Vec<_>, Vec<_>) = (exits.iter().map(|(to, n)| (short(to), *n)).collect(), keys.iter().map(|k| short(&k.0)).collect());
            Ok((effects, exits.to_vec(), wide(&step::tx_of(salt, &exits_, &keys_))))
        };
        match (self.ledger, self.tx) {
            (Ledger::Kernel, Opened::Message { message, .. }) => {
                let (effects, exits) = of_message(message)?;
                Ok((effects, exits, tx_digest(&message.0)))
            }
            (Ledger::Step, Opened::Message { message, keys }) => {
                let (effects, exits) = of_message(message)?;
                with_keys(&short(&tx_digest(&message.0)), &exits, keys.as_ref().ok_or("a step ledger's transaction names its accounts")?, effects)
            }
            (Ledger::Step, Opened::Step { salt, exits, keys }) => {
                let exits: Vec<_> = exits.iter().map(|e| (e.to.0, e.lamports.0)).collect();
                let shown = exits.iter().map(|(to, n)| warn("Leaves to L1", format!("{} to {}", sol(*n), account(&solana_key(to), me)))).collect();
                with_keys(&short(&salt.0), &exits, keys, shown)
            }
            (Ledger::Kernel, Opened::Step { .. }) => Err("the ledger knows a transaction by its message".into()),
        }
    }

    fn digest(&self, pins: &Pins, tx: &Digest) -> Result<Digest, String> {
        if self.ledger == Ledger::Kernel {
            let deltas: Vec<u8> = self.deltas.iter().flat_map(|(a, n)| [a.to_le_bytes(), n.to_le_bytes()].concat()).collect();
            let (nonce, slot) = (self.nonce.to_le_bytes(), self.slot.to_le_bytes());
            return Ok(digest50(b"solana-squared.leg/v1", &[tx, self.key, &nonce, &slot, &self.before, &self.after, &deltas]));
        }
        // Lamports, and one asset beside them.
        let of = |native: bool| self.deltas.iter().filter(move |d| (d.0 == 0) == native);
        if of(false).count() > 1 || solana_key(&self.key[..32].try_into().expect("32 bytes")) != *self.key {
            return Err("a step ledger's leg moves lamports and at most one asset, at an address of 32 bytes".into());
        }
        let (asset, amount) = of(false).next().copied().unwrap_or((0, 0));
        let moves = [of(true).next().map_or(0, |d| d.1) as u64, asset, amount as u64, 0];
        let under = short(&self.under.ok_or("a step ledger's leg names the account's key")?);
        let inst = short(&pinned(pins.instance, "instance name")?.0);
        let leg = chain(&[
            short(tx), short(self.key), short(&self.after), moves, short(&self.before), under, inst, [1, self.nonce, self.slot, 0],
        ]);
        if self.rights.is_empty() {
            return Ok(wide(&leg));
        }
        // `step/rights.rs`, `StepRightsBook::message`.
        let each = self.rights.iter().flat_map(|r| {
            let (home, kind) = (solana_key(&r.home.0), r.kind.0);
            [short(&home), [kind, derive_drg_right_sub_asset(&home, kind), r.delta.0 as u64, 0]]
        });
        let blocks: Vec<_> = std::iter::once(leg).chain(each).collect();
        Ok(digest50(b"solana-squared.owing-signature/v1", &[&wide(&chain(&blocks))]))
    }
}

impl KeyDesc {
    pub fn digest(&self) -> Digest {
        match self {
            KeyDesc::Signer { key } => digest50(b"solana-squared.vk.signer/v1", &[&key.0]),
            KeyDesc::Devices { need, devices } => keyset(*need, devices).digest(),
            KeyDesc::Program { program, circuit, owner } => digest50(b"solana-squared.vk.program/v1", &[&program.0, &circuit.0, &owner.0]),
            KeyDesc::Treasury { interface, unit, count, circuit, owner } => {
                let floor = digest50(b"solana-squared.vault-floor/v1", &[&interface.0, &unit.0.to_le_bytes(), &count.0.to_le_bytes()]);
                digest50(b"solana-squared.vk.vault/v1", &[&floor, &circuit.0, &owner.0])
            }
            KeyDesc::Guarded(policy) => policy.read_into().digest(),
        }
    }

    /// Whether this wallet signs for it, alone or with others.
    fn is_mine(&self, scheme: Scheme, me: &Account) -> bool {
        match (self, scheme) {
            (KeyDesc::Signer { key: k } | KeyDesc::Program { owner: k, .. } | KeyDesc::Treasury { owner: k, .. }, Scheme::Ed25519) => k == &me.public_key,
            (KeyDesc::Devices { devices, .. }, Scheme::MlDsa65) => devices.contains(&me.pq_device),
            _ => false,
        }
    }

    fn effects(&self, me: &Account) -> Result<Vec<Effect>, String> {
        let who = |k: &H32| if k == &me.public_key { format!("{} (you)", base58(&k.0)) } else { base58(&k.0) };
        Ok(match self {
            KeyDesc::Signer { key } => vec![info("Key", format!("the Ed25519 key {}", who(key)))],
            KeyDesc::Devices { need, devices } => {
                quorum(*need, devices)?;
                let list = devices.iter().map(|d| if d == &me.pq_device { "this wallet".into() } else { hex(&d.0[..8]) }).collect::<Vec<String>>();
                vec![info("Key", format!("{need} of {} devices: {}", devices.len(), list.join(", ")))]
            }
            KeyDesc::Program { program, circuit, owner } => vec![
                info("Key", format!("the circuit {} of program {}", hex(&circuit.0), hex(&program.0))),
                info("With signatures of", who(owner)),
            ],
            KeyDesc::Guarded(policy) => vec![
                warn("Key", "the devices that the account's present state names. The wallet does not see them here"),
                danger("Its devices can be replaced by", policy.text()),
            ],
            KeyDesc::Treasury { unit, count, circuit, owner, .. } => {
                let cap = unit.0 as u128 * count.0 as u128;
                vec![
                    info("Key", format!("a treasury's circuit {}", hex(&circuit.0))),
                    warn("Spend cap", format!("the floor lets one update release at most {cap} lamports")),
                    info("Takes effect only", "with a .zolean proof that the circuit refines the floor"),
                    info("With signatures of", who(owner)),
                ]
            }
        })
    }
}

fn keyset(need: u8, devices: &[H50]) -> Keyset {
    Keyset { need, devices: devices.iter().map(|d| d.0).collect() }
}

fn quorum(need: u8, devices: &[H50]) -> Result<(), String> {
    let twice = devices.iter().enumerate().any(|(i, d)| devices[..i].contains(d));
    if need == 0 || need as usize > devices.len() || twice {
        return Err("a quorum nobody or not everybody can meet".into());
    }
    Ok(())
}

fn cell(v: Num) -> Digest {
    digest50(b"solana-squared.cell/v1", &[&v.0.to_le_bytes()])
}

fn read_leg(g: &Leg, pins: &Pins, me: &Account) -> Result<Read, String> {
    let mut effects = vec![info("Account", account(&g.key.0, &me.public_key.0))];
    let (before, after) = match g.state {
        State::Same(s) => (s.0, s.0),
        State::Cell { before, after } => {
            effects.push(warn("Its state goes", format!("from {} to {}", before.0, after.0)));
            (cell(before), cell(after))
        }
    };
    effects.extend(moved(&g.deltas)?);
    if let Some(d) = &g.under {
        if !d.is_mine(g.scheme, me) {
            return Err("the account is not under a key of this wallet".into());
        }
        // Only a step ledger's digest says what the account is under.
        if g.ledger == Ledger::Step {
            effects.extend(d.effects(me)?);
        }
    }
    let legal = Legal {
        ledger: g.ledger, under: g.under.as_ref().map(KeyDesc::digest), key: &g.key.0, nonce: g.nonce.0, slot: g.slot.0, before, after,
        deltas: g.deltas.iter().map(|d| (d.asset.0, d.delta.0)).collect(), rights: g.rights.as_deref().unwrap_or_default(), tx: &g.tx,
    };
    if !legal.rights.is_empty() && g.ledger == Ledger::Kernel {
        return Err("no account of this ledger issues rights".into());
    }
    effects.extend(rights(legal.rights, &me.public_key.0));
    let (of_tx, _, tx) = legal.transaction(pins, &me.public_key.0)?;
    effects.extend(of_tx);
    effects.push(info("Good for", format!("the account's update {}, in slot {} alone", g.nonce.0, g.slot.0)));
    Ok(Read { title: "Approve an update of an account".into(), effects, signs: Signs::Digest { bytes: legal.digest(pins, &tx)?.into(), scheme: g.scheme } })
}

fn read_handover(h: &Handover, pins: &Pins, me: &Account) -> Result<Read, String> {
    let next = h.next.digest();
    let digest = match h.ledger {
        Ledger::Kernel => {
            digest50(b"solana-squared.handover/v1", &[&pinned(pins.chain, "instance")?.0, &h.key.0, &h.nonce.0.to_le_bytes(), &next])
        }
        Ledger::Step => {
            if h.key.0[32..] != [0; 18] {
                return Err("a step ledger's account is at an address of 32 bytes".into());
            }
            step::consent(&short(&pinned(pins.instance, "instance name")?.0), &short(&h.key.0), &short(&next), h.nonce.0)
        }
    };
    let mut effects = vec![info("Account", account(&h.key.0, &me.public_key.0)), danger("Gives the account another key", "whoever holds it controls the account and all it has")];
    effects.extend(h.next.effects(me)?);
    if !h.next.is_mine(Scheme::Ed25519, me) && !h.next.is_mine(Scheme::MlDsa65, me) {
        effects.push(danger("You lose the account", "no key of this wallet is in the next one"));
    }
    effects.push(info("Good for", format!("the account's update {}", h.nonce.0)));
    Ok(Read { title: "Hand an account to a new key".into(), effects, signs: Signs::Digest { bytes: digest.into(), scheme: h.scheme } })
}

fn read_gate(g: &GateLeg, pins: &Pins, me: &Account) -> Result<Read, String> {
    let config = |c: &GateConfig| Config {
        model: c.model.0, policy: c.policy.0, classes: c.classes, cap: c.cap.0, audit_bps: c.audit_bps.0, window: c.window.0,
        grace: c.grace.0, activates_at: c.activates_at.0,
    };
    let ruling = |safe: bool| if safe { Ruling::Clean } else { Ruling::Suspicious };
    let key = GateKey {
        owner: keyset(g.owner.need, &g.owner.devices), council: keyset(g.council.need, &g.council.devices),
        operator: keyset(g.operator.need, &g.operator.devices), lock: g.lock.0, review: g.review.0, delay: g.delay.0,
    };
    let before = Gate {
        held: g.before.held.0,
        bond: g.before.bond.0,
        known: g.before.known.iter().map(|k| k.0).collect(),
        configs: g.before.configs.iter().map(config).collect(),
        next: g.before.next.as_ref().map(config),
        actions: g.before.actions.iter().map(|a| Action {
            recipient: a.recipient.0, amount: a.amount.0, free: a.free.0, is_new: a.is_new, queued_at: a.queued_at.0, deadline: a.deadline.0,
            unlock_at: a.unlock_at.0, epoch: a.epoch.0, status: a.status, released: a.released,
        }).collect(),
        posted: g.before.posted.iter().map(|p| Posted { id: p.id.0, ruling: ruling(p.safe), matures_at: p.matures_at.0 }).collect(),
    };
    let who = |a: &[u8; 32]| account(&solana_key(a), &me.public_key.0);
    let action = match &g.r#move {
        GateMove::Queue { recipient, amount } => Move::Queue { recipient: recipient.0, amount: amount.0 },
        GateMove::Cancel { id } => Move::Cancel { id: id.0 },
        GateMove::Post { id, safe } => Move::Post { id: id.0, ruling: ruling(*safe) },
        GateMove::Unbond { to } => Move::Unbond { to: to.0 },
        GateMove::Propose { config: c } => Move::Propose { config: config(c) },
    };
    if !signer(&key, &action).is_some_and(|s| s.devices.contains(&me.pq_device.0)) {
        return Err("this wallet is not among the devices that sign the move".into());
    }
    let address: [u8; 32] = g.key.0[..32].try_into().expect("32 bytes");
    if solana_key(&address) != g.key.0 {
        return Err("a gate at no Solana address".into());
    }
    let at = Place { ledger: pinned(pins.vault, "vault")?.0, gate: address };
    let (after, flow) = before.step(&key, &at, g.slot.0, &Screens::default(), &action).map_err(|e| format!("the gate refuses the move: {e}"))?;
    let mut effects = vec![info("Gate", who(&address)), info("It holds", format!("{} for withdrawals and a bond of {}", sol(before.held), sol(before.bond)))];
    match (&action, after.actions.last()) {
        (Move::Queue { recipient, amount }, Some(a)) => effects.extend([
            effect(Level::Pay, "Queues a withdrawal", format!("{} to {}", sol(*amount), who(recipient))),
            info("Pays when", format!("the pinned model rules it safe by slot {}, or a review after that ends with no veto of the council", a.deadline)),
            if a.is_new { warn("New recipient", "the gate never paid this address") } else { info("Known recipient", "the gate paid this address before") },
        ]),
        (Move::Cancel { id }, _) => {
            let a = before.action(*id)?;
            effects.push(warn("Cancels a withdrawal", format!("number {id}: {} to {}", sol(a.amount), who(&a.recipient))));
        }
        (Move::Post { id, ruling }, _) => {
            let (a, ruling) = (before.action(*id)?, if *ruling == Ruling::Clean { "safe: it is paid" } else { "suspicious: it is held" });
            effects.push(warn("Posts a verdict", format!("on withdrawal {id}, {} to {}, that it is {ruling}", sol(a.amount), who(&a.recipient))));
            effects.push(danger("At stake", format!("the whole bond, {}, if a receipt of the model says otherwise", sol(before.bond))));
        }
        (Move::Unbond { to }, _) => effects.push(effect(Level::Pay, "Takes the bond out", format!("{} to {}", sol(before.bond), who(to)))),
        (Move::Propose { config: c }, _) => effects.push(danger("Proposes the gate's rules", format!(
            "from slot {}: model {}, policy {}, a posted verdict settles up to {} after {} slots, a withdrawal waits {} slots, receipts {}, bonds {}",
            after.next.map_or(0, |n| n.activates_at), hex(&c.model), hex(&c.policy), sol(c.cap), c.window, c.grace,
            if c.classes & 2 != 0 { "count" } else { "do not count" }, if c.classes & 8 != 0 { "count" } else { "do not count" },
        ))),
        _ => return Err("not a move somebody signs".into()),
    }
    let paid: u64 = flow.paid.iter().map(|p| p.1).sum();
    let legal = Legal {
        ledger: g.ledger, under: Some(key.digest()), key: &g.key.0, nonce: g.nonce.0, slot: g.slot.0, before: before.commitment(), after: after.commitment(),
        deltas: if paid == 0 { Vec::new() } else { vec![(0, -i64::try_from(paid).map_err(|_| "an amount")?)] }, rights: &[], tx: &g.tx,
    };
    let (_, exits, tx) = legal.transaction(pins, &me.public_key.0)?;
    if exits != flow.paid {
        return Err("the transaction does not pay what the move pays".into());
    }
    effects.push(info("Good for", format!("the gate's update {}, in slot {} alone", g.nonce.0, g.slot.0)));
    Ok(Read { title: "Move of a withdrawal gate".into(), effects, signs: Signs::Digest { bytes: legal.digest(pins, &tx)?.into(), scheme: Scheme::MlDsa65 } })
}

fn read_guarded(g: &GuardedLeg, pins: &Pins, me: &Account) -> Result<Read, String> {
    use guardian::Move;
    let (policy, before) = (g.policy.read_into(), g.before.read_into());
    let mine = &me.pq_device.0;
    let signs = match &g.r#move {
        Move::Post { poster, .. } => policy.posters.get(*poster as usize) == Some(mine),
        _ => before.devices.keys.contains(mine),
    };
    if !signs || before.slots.len() != policy.posters.len() {
        return Err("this wallet is not among the devices that sign the move".into());
    }
    let after = before.next(&policy, g.slot.0, &g.r#move.read_into()).map_err(|e| format!("the wallet refuses the move: {e}"))?;
    if !matches!(g.r#move, Move::Spend) && g.deltas.iter().any(|d| d.delta.0 != 0) {
        return Err("a move that is no spend moves something".into());
    }
    let mut effects = vec![info("Account", account(&g.key.0, &me.public_key.0))];
    let devices = |d: &guardian::Devices| -> Result<Vec<Effect>, String> {
        quorum(d.need, &d.keys)?;
        quorum(d.freeze, &d.keys)?;
        let mut l = vec![danger("The devices become", format!("{} of {} spend, {} freeze", d.need, d.keys.len(), d.freeze))];
        l.extend(d.keys.iter().map(|k| info("Device", if k == &me.pq_device { "this wallet".into() } else { hex(&k.0) })));
        if !d.keys.contains(&me.pq_device) {
            l.push(danger("You lose the account", "this wallet is not among the devices"));
        }
        Ok(l)
    };
    let (need, of) = (before.devices.need, before.devices.keys.len());
    let title = match &g.r#move {
        Move::Spend => {
            effects.extend(moved(&g.deltas)?);
            "Spend from an account of devices and guardians"
        }
        Move::Freeze => {
            effects.push(warn("Freezes the account", format!("nothing is spent until {need} of {of} devices unfreeze it. The freeze epoch becomes {}", after.freeze_epoch)));
            "Freeze an account"
        }
        Move::Unfreeze => {
            effects.push(warn("Unfreezes the account", "it can spend again"));
            "Unfreeze an account"
        }
        Move::Rotate { devices: d } => {
            effects.extend(devices(d)?);
            "Replace an account's devices"
        }
        Move::Cancel => {
            for r in g.before.read_into().slots.iter().filter_map(|s| s.request.as_ref()) {
                effects.push(warn("Ends a recovery", format!("the request at lane {} for {} other devices", r.lane, r.devices.keys.len())));
            }
            "Cancel every recovery"
        }
        Move::Post { poster, devices: d } => {
            effects.push(info("Asks the guardians", format!("for a recovery at lane {}", before.next_lane(*poster).unwrap_or_default())));
            effects.extend(devices(d)?);
            "Ask for a recovery"
        }
    };
    effects.push(info("Needs", match &g.r#move {
        Move::Post { .. } => "this wallet's signature alone".into(),
        Move::Freeze => format!("{} of {of} devices", before.devices.freeze),
        _ => format!("{need} of {of} devices"),
    }));
    effects.push(info("Recovered by", g.policy.text()));
    effects.push(info("Epochs", format!("freeze {}, keyset {}{}", before.freeze_epoch, before.keyset_epoch, if before.frozen { ", frozen" } else { "" })));
    let legal = Legal {
        ledger: g.ledger, under: Some(policy.digest()), key: &g.key.0, nonce: g.nonce.0, slot: g.slot.0, before: before.commitment(), after: after.commitment(),
        deltas: g.deltas.iter().map(|d| (d.asset.0, d.delta.0)).collect(), rights: &[], tx: &g.tx,
    };
    let (of_tx, _, tx) = legal.transaction(pins, &me.public_key.0)?;
    effects.extend(of_tx);
    effects.push(info("Good for", format!("the account's update {}, in slot {} alone", g.nonce.0, g.slot.0)));
    Ok(Read { title: title.into(), effects, signs: Signs::Digest { bytes: legal.digest(pins, &tx)?.into(), scheme: Scheme::MlDsa65 } })
}

fn read_order(o: &Order, pins: &Pins, me: &Account) -> Result<Read, String> {
    let words = [o.asset.0, o.sell as u64, o.amount.0, o.least.0, o.fee.0, o.until.0, o.nonce.0].map(u64::to_le_bytes).concat();
    let inst = pinned(pins.instance, "instance name")?;
    let digest = digest50(b"solana-squared.pool-order/v1", &[&solana_key(&inst.0), &o.pool.0, &solana_key(&o.owner.0), &words]);
    let digest = o.limit.as_ref().map_or(Ok(digest), |l| l.over(&digest))?;
    let (give, want) = if o.sell { (o.asset.0, 0) } else { (0, o.asset.0) };
    let mut effects = vec![
        info("Account", account(&solana_key(&o.owner.0), &me.public_key.0)),
        info("Pool", account(&o.pool.0, &me.public_key.0)),
        effect(Level::Pay, "Gives", of_asset(give, o.amount.0)),
        effect(Level::Receive, "For at least", of_asset(want, o.least.0)),
        effect(Level::Pay, "Fee, filled or not", sol(o.fee.0)),
        info("Good until", format!("slot {}, for the account's update {}", o.until.0, o.nonce.0)),
    ];
    if let Some(l) = &o.limit {
        effects.insert(4, l.effect(o.sell)?);
    }
    if o.least.0 == 0 {
        effects.push(danger("No limit", "the order takes any price"));
    }
    Ok(Read { title: "Swap with a public pool".into(), effects, signs: Signs::Digest { bytes: digest.into(), scheme: Scheme::Ed25519 } })
}

fn of_plan(mut p: Plan) -> Read {
    Read { title: p.title.into(), effects: std::mem::take(&mut p.effects), signs: Signs::Spend(Box::new(p)) }
}

fn of_claims(mut p: claims::Plan) -> Read {
    Read { title: p.title.into(), effects: std::mem::take(&mut p.effects), signs: Signs::Claims(Box::new(p)) }
}

#[inline(never)]
fn read(r: &Request, pins: &Pins, me: &Account, notes: &NoteKeys) -> Result<Read, String> {
    match r {
        Request::Message { message } => {
            if Message::parse(&message.0).is_some() {
                return Err("the message is a Solana transaction. A page asks for its signature as one".into());
            }
            let text = plain(&message.0).ok_or("the message is not plain text")?;
            let effects = vec![info("Text", text), warn("What this is good for", "whoever has the signature can show that you signed this text. It moves nothing on Solana")];
            Ok(Read { title: "Sign a text".into(), effects, signs: Signs::Message(message.0.clone()) })
        }
        Request::Custody(c) => {
            let built = c.build(pins, me.public_key.0)?;
            let wire = built.wire.0;
            // One payer. V1 signs the prefix through the last instruction, legacy the message after the signature.
            let (at, message) = if wire[0] == 0x81 {
                (wire.len() - 64, wire[..wire.len() - 64].to_vec())
            } else {
                (1, wire[65..].to_vec())
            };
            Ok(Read { title: "Solana vault transaction".into(), effects: built.effects, signs: Signs::Transaction { wire, at, message } })
        }
        Request::Transaction { transaction } => {
            let (n, at, m) = split(&transaction.0).ok_or("not a transaction")?;
            let msg = Message::parse(m).filter(|m| m.signers == n).ok_or("a transaction the wallet does not read")?;
            let mine = msg.signer(&me.public_key.0).ok_or("the transaction does not ask for this wallet's signature")?;
            let effects = msg.effects(pins, &me.public_key.0)?;
            let signs = Signs::Transaction { at: at + 64 * mine, message: m.to_vec(), wire: transaction.0.clone() };
            Ok(Read { title: "Sign a transaction".into(), effects, signs })
        }
        Request::Leg(g) => read_leg(g, pins, me),
        Request::Handover(h) => read_handover(h, pins, me),
        Request::Gate(g) => read_gate(g, pins, me),
        Request::Guarded(g) => read_guarded(g, pins, me),
        Request::Order(o) => read_order(o, pins, me),
        Request::Quote(q) => {
            let (title, effects, digest) = q.read(pins)?;
            Ok(Read { title, effects, signs: Signs::Digest { bytes: digest.into(), scheme: Scheme::Ed25519 } })
        }
        Request::Basket(b) => {
            let (title, effects, digests) = b.read(pins, me)?;
            Ok(Read { title, effects, signs: Signs::Several(digests) })
        }
        Request::ShieldedBasket(b) => b.basket.of_note(&b.of, pins, me, notes).map(of_plan),
        Request::SealedBasket(b) => {
            let (title, effects, shown) = b.read(pins, me)?;
            Ok(Read { title, effects, signs: Signs::Sealed(b.clone(), shown) })
        }
        Request::SubmitSealedEnvelope(e) => {
            let (title, effects, shown) = e.read(pins, me)?;
            Ok(Read { title, effects, signs: Signs::Envelope(e.clone(), shown) })
        }
        Request::Collect(c) => {
            let (effects, digests) = c.read(pins, me)?;
            Ok(Read { title: "Take out what orders of the hall came to".into(), effects, signs: Signs::Several(digests) })
        }
        Request::RangeMint(r) => {
            let (effects, digest) = r.read(pins, me)?;
            Ok(Read { title: "Put liquidity in the pool".into(), effects, signs: Signs::Digest { bytes: digest.into(), scheme: Scheme::Ed25519 } })
        }
        Request::RangeBurn(r) => {
            let (effects, digest) = r.read(pins)?;
            Ok(Read { title: "Take liquidity out of a range".into(), effects, signs: Signs::Digest { bytes: digest.into(), scheme: Scheme::Ed25519 } })
        }
        Request::RangeCollect(r) => {
            let (effects, digests) = r.read(pins, me)?;
            Ok(Read { title: "Take out what a range is owed".into(), effects, signs: Signs::Several(digests) })
        }
        Request::Gift(g) => {
            let (effects, digest) = g.read(pins, me)?;
            Ok(Read { title: "Take test money".into(), effects, signs: Signs::Digest { bytes: digest.into(), scheme: Scheme::Ed25519 } })
        }
        Request::ClaimsSplit(x) => x.plan(pins, me, notes).map(of_claims),
        Request::ClaimsMerge(x) => x.plan(pins, me, notes).map(of_claims),
        Request::ClaimsRedeem(x) => x.plan(pins, me, notes).map(of_claims),
        Request::ClaimsPay(x) => x.plan(pins, notes).map(of_claims),
        Request::ClaimsOrder(x) => x.plan(pins, me, notes).map(of_claims),
        Request::ClaimsTake(x) => x.plan(pins, me, notes).map(of_claims),
        Request::ShieldedSwap(s) => s.plan(pins, me, notes).map(of_plan),
        Request::SubmitFlowOrder(s) => s.flow(pins, me, notes).map(of_plan),
        Request::SettleFlowOrder(s) => s.plan(pins, me, notes).map(|mut p| Read {
            title: p.title.into(),
            effects: std::mem::take(&mut p.effects),
            signs: Signs::FlowSelfSettle(Box::new(p)),
        }),
        Request::ShieldedExit(x) => x.plan(pins, me, notes).map(of_plan),
        Request::ReverseOrder(x) => x.plan(pins, me, notes).map(of_plan),
        Request::ShieldedRenew(x) => x.plan(pins, me, notes).map(of_plan),
        Request::ShieldedConsolidate(x) => x.plan(pins, me, notes).map(|mut p| Read {
            title: p.title.into(),
            effects: std::mem::take(&mut p.effects),
            signs: Signs::Consolidate(Box::new(p)),
        }),
        Request::Update(u) => {
            let (title, effects) = u.read(pins, me)?;
            Ok(Read { title: title.into(), effects, signs: Signs::Update(u.clone()) })
        }
        Request::Name(n) => {
            let (title, effects) = n.read(pins, me)?;
            Ok(Read { title: title.into(), effects, signs: Signs::Name(n.clone(), n.shown(pins)) })
        }
        Request::Piece(p) => {
            let (title, effects) = p.read(pins, notes)?;
            Ok(Read { title: title.into(), effects, signs: Signs::Piece(p.clone(), p.shown(pins)) })
        }
        Request::Present(p) => {
            let mut showing = p.read(pins)?;
            Ok(Read { title: "Show something of a credential".into(), effects: std::mem::take(&mut showing.effects), signs: Signs::Present(Box::new(showing)) })
        }
        Request::Port(t) => {
            let (title, effects, message) = t.read(pins)?;
            Ok(Read { title: title.into(), effects, signs: Signs::Port(t.clone(), wide(&message)) })
        }
        Request::Escape { key, to } => {
            let vault = pinned(pins.vault, "vault")?;
            let digest = wide(&wind_out::consent(&vault.0, &short(&key.0), &to.0));
            let who = |a: &H32| account(&solana_key(&a.0), &me.public_key.0);
            let effects = vec![
                info("Vault", base58(&vault.0)),
                danger("If the vault is wound out", format!("all lamports of account {} go to the L1 address {}", who(key), who(to))),
                danger("Good forever", "the approval has no expiry"),
            ];
            Ok(Read { title: "Say where an account's lamports escape to".into(), effects, signs: Signs::Digest { bytes: digest.into(), scheme: Scheme::Ed25519 } })
        }
        Request::FrozenExit(fx) => {
            let vault = pinned(pins.vault, "vault")?;
            let who = |a: &H32| account(&solana_key(&a.0), &me.public_key.0);
            let mut effects = vec![
                info("Vault", base58(&vault.0)),
                danger("Withdraw from frozen vault", format!("all approved balances go to Solana address {}", who(&fx.to))),
                danger("Good forever", "one-time keys sign once for this destination"),
            ];
            let mut parts: Vec<Vec<u8>> = vec![vault.0.to_vec(), fx.to.0.to_vec()];
            if let Some(a) = &fx.account {
                effects.push(info("Account", format!("{} ({})", who(&a.address), if a.one_time { "one-time key" } else { "Ed25519" })));
                parts.push(a.address.0.to_vec());
                parts.push(vec![a.one_time as u8]);
            }
            if let Some(ls) = &fx.links {
                if !ls.is_empty() {
                    effects.push(info("Un-opened payment links", format!("{}", ls.len())));
                    for s in ls {
                        parts.push(s.0.to_vec());
                    }
                }
            }
            if let Some(nr) = &fx.notes {
                if (nr.direct == Some(true)) != (pins.direct == Some(true)) || (nr.direct == Some(true) && pins.exit_verifier != Some(nr.exit_verifier)) {
                    return Err("The note withdrawal does not match the pinned vault and verifier.".into());
                }
                if nr.direct == Some(true) {
                    parts.push(nr.exit_verifier.0.to_vec());
                }
                effects.push(info("Private notes", format!("prove unspent notes in {}", base58(&nr.notes_account.0))));
                parts.push(nr.notes_account.0.to_vec());
                parts.push(nr.state_root.0.to_vec());
                parts.push(nr.inbox.0.to_le_bytes().to_vec());
            }
            let refs: Vec<&[u8]> = parts.iter().map(|v| v.as_slice()).collect();
            let shown = digest50(b"solana2-wallet.frozen-exit/v1", &refs);
            Ok(Read { title: "Withdraw from a frozen vault".into(), effects, signs: Signs::FrozenExit(fx.clone(), shown) })
        }
        Request::Release { key, to, from, after } => {
            let vault = pinned(pins.vault, "vault")?;
            let paid = after.0.checked_sub(from.0).filter(|n| *n != 0).ok_or("an update that releases nothing")?;
            let digest = wide(&wind_out::release(&vault.0, &short(&key.0), &to.0, from.0, after.0));
            let who = |a: &H32| account(&solana_key(&a.0), &me.public_key.0);
            let effects = vec![
                info("Vault", base58(&vault.0)),
                danger("If the vault is wound out", format!("treasury {} pays {} to the L1 address {}", who(key), sol(paid), who(to))),
                info("Good for", format!("one update, once it has released {} lamports", from.0)),
            ];
            Ok(Read { title: "Pay out of a treasury whose vault has ended".into(), effects, signs: Signs::Digest { bytes: digest.into(), scheme: Scheme::Ed25519 } })
        }
    }
}

/// What `r` does. A request the wallet cannot read is refused, and has no digest.
#[inline(never)]
pub fn review(r: &Request, pins: &Pins, me: &Account, notes: &NoteKeys) -> Review {
    match read(r, pins, me, notes) {
        Ok(x) => {
            let blockhash = match (r, &x.signs) {
                (Request::Custody(c), _) => Some(c.blockhash),
                (_, Signs::Transaction { message, .. }) => Message::parse(message).and_then(|m| m.blockhash(pins)).map(Hex),
                _ => None,
            };
            Review { title: x.title, shown: Hex(x.signs.shown()), effects: x.effects, refused: None, blockhash }
        }
        Err(why) => Review {
            title: if matches!(r, Request::Present(_)) { "THE CREDENTIAL DOES NOT SHOW THIS" } else { "UNKNOWN PAYLOAD: BLIND SIGNING REFUSED" }.into(),
            effects: Vec::new(),
            shown: Hex([0; 50]),
            refused: Some(why),
            blockhash: None,
        },
    }
}

/// What approving `r` signs.
#[inline(never)]
pub fn signs(r: &Request, pins: &Pins, me: &Account, notes: &NoteKeys) -> Result<Signs, String> {
    read(r, pins, me, notes).map(|x| x.signs)
}
