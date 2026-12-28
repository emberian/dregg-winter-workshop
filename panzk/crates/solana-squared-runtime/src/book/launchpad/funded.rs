// SPDX-License-Identifier: AGPL-3.0-or-later
//! The consensus path. The HTTP worker owns no state, wallet opening or seat.
//! The public script carries a request. Each replay opens the same ledger
//! account, executes the emitted book and checks its bound claim.
use crate::book::{
    Auth, BinReader, BinWriter, Claim, Env, Ledger, MempoolAction, NATIVE, NotePays, Opening,
    Proof, Root, ShieldedRecordWire, Transaction, Work, address_of, authority, leg, narrow,
    recorded, signed, vk_account, why, wide,
};
use panzk_zkvm::{
    solana_squared::{
        autopoietic_venue::{AutopoieticLeg, AutopoieticMove},
        confidential_bonding_launch::Floor,
        shielded_note::{bytes, hash32, note_asset, words},
        step::{
            chain,
            closing::ProgramCall,
            closing::launchpad::{
                Action, CLIFF, GoodsNote, NAME, POCKETS, Pocket, Position, Registry, Transition,
                VENUES, Venue, fair_curve,
            },
        },
    },
    verifier_machine::Descriptor,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use solana_squared_wire::launchpad as wire;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::{Arc, Mutex, OnceLock},
};

fn descriptor() -> Result<&'static Descriptor, String> {
    static D: OnceLock<Descriptor> = OnceLock::new();
    if let Some(d) = D.get() {
        return Ok(d);
    }
    let d = crate::core::installed(NAME)?;
    if d.digest() != panzk_zkvm::solana_squared::step::closing::launchpad::WALLET_SHAPE {
        return Err("different launchpad descriptor".into());
    }
    Ok(D.get_or_init(|| d))
}

pub fn registry(env: &Env) -> Result<Registry, String> {
    let pool = env.pool.as_ref().ok_or("no Pool5 account")?;
    if pool.shielded.epoch_slots == 0 {
        return Err("invalid ledger epoch".into());
    }
    // Every action of anybody asks this, several times. `descriptor` has compared the
    // digest once: to take it again is to hash 900 KB for each of them.
    descriptor()?;
    Ok(Registry {
        shape: panzk_zkvm::solana_squared::step::closing::launchpad::WALLET_SHAPE,
        notes: pool.notes,
        epoch_slots: pool.shielded.epoch_slots,
    })
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub number: u64,
    pub home: Root,
    pub nonce: u64,
    pub index: u8,
    pub operation: Operation,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Operation {
    Create {
        symbol: String,
        supply: u64,
        goal: u64,
        grant: u64,
        creator: Root,
        /// The creator's first pocket. The note that fills it pays the launch's
        /// fee too, in one transaction with the pocket, so neither is had alone.
        first: First,
        pays: NotePays,
    },
    Open {
        public_key: Root,
        salt: Root,
        owner: Root,
        signer: Root,
        exit_key: Root,
        view: Root,
        amount: u64,
        pays: NotePays,
    },
    /// `tokens` bought, or sold when negative. The signature is of the state
    /// after it, so it is good at one price and in one slot, or not at all.
    Trade {
        tokens: i64,
        next_salt: Root,
        auth_hex: String,
    },
    Release {
        next_salt: Root,
        auth_hex: String,
    },
    Redeem {
        public_key: Root,
        salt: Root,
        exit_key: Root,
        view: Root,
        auth_hex: String,
    },
    Close {
        session_cm: Root,
        ticket: [[u8; 24]; 2],
        records: Box<[ShieldedRecordWire; 2]>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct First {
    pub public_key: Root,
    pub salt: Root,
    pub owner: Root,
    pub exit_key: Root,
    pub amount: u64,
}

impl Request {
    pub(crate) fn parse(path: &str, body: &[u8]) -> Result<MempoolAction, String> {
        let request: Box<Self> =
            serde_json::from_slice(body).map_err(|_| "invalid funded request")?;
        if path
            != match &request.operation {
                Operation::Create { .. } => wire::CREATE,
                Operation::Open { .. } => wire::OPEN,
                Operation::Close { .. } => wire::CLOSE,
                Operation::Release { .. } => wire::RELEASE,
                Operation::Trade { .. } => wire::TRADE,
                Operation::Redeem { .. } => wire::REDEEM,
            }
        {
            return Err("wrong launchpad route".into());
        }
        Ok(MempoolAction::Launchpad { request })
    }

    pub(crate) fn pays(&self) -> Option<&NotePays> {
        match &self.operation {
            Operation::Open { pays, .. } | Operation::Create { pays, .. } => Some(pays),
            _ => None,
        }
    }

    pub(crate) fn records(&self) -> Vec<&ShieldedRecordWire> {
        match &self.operation {
            Operation::Close { records, .. } => records.iter().collect(),
            _ => self
                .pays()
                .and_then(|x| x.change.as_ref())
                .into_iter()
                .collect(),
        }
    }

    pub(crate) fn at_risk(&self) -> u64 {
        match &self.operation {
            Operation::Open { amount, .. } => *amount,
            Operation::Create { first, .. } => first.amount,
            _ => 0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Directory(BTreeMap<Root, (u64, Venue)>);

/// What a wallet signs over before a trade, a release or a return of parked
/// tokens. It recomputes the state's commitment from these.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ask {
    pub home: Root,
    pub index: u8,
    pub slot: u64,
    pub act: Act,
    pub next_salt: Root,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Act {
    Trade(i64),
    Release,
    Redeem { public_key: Root, exit_key: Root, view: Root },
}

impl Act {
    fn action(self, v: &Venue, ask: &Ask) -> Result<Action, String> {
        let next_salt = ask.next_salt;
        Ok(match self {
            Act::Trade(tokens) => {
                let (reserves, balances) = v
                    .quote(ask.home, ask.slot, ask.index, tokens)
                    .map_err(|_| "The market has no price for that many tokens.")?;
                Action::Row {
                    reserves,
                    balances,
                    next_salt,
                    row: chain(&[
                        [tokens as u64, ask.slot, 0, 0],
                        v.session_pockets[&ask.index].session_cm(),
                        reserves,
                    ]),
                    windows: 1,
                }
            }
            Act::Release => Action::Release { next_salt },
            Act::Redeem { public_key, exit_key, view } => Action::Redeem {
                public_key,
                salt: next_salt,
                exit_key,
                view,
            },
        })
    }
}

fn symbol_of(venue: &Venue) -> Result<String, String> {
    let text = bytes(&venue.symbol);
    let name = std::str::from_utf8(&text)
        .map_err(|_| "invalid symbol")?
        .trim_end_matches('\0');
    if !wire::valid_symbol(name) {
        return Err("invalid symbol".into());
    }
    Ok(name.to_owned())
}

// A pre-directory occupant has no marker. Keep its address unavailable without
// requiring the operator to supply an opening it never received.
fn marker(home: &Root) -> Root {
    words(&hash32(b"ssq/launchpad/directory/v1", &[&bytes(home)]))
}

/// The launchpad's own key, and it together with the marker of every place that a launch can have. Both follow from the registry alone.
struct Names {
    program: Root,
    reserved: BTreeSet<Root>,
}

/// Every action asks for them, and a network has one registry for as long as it lives.
fn names(env: &Env) -> Result<Arc<Names>, String> {
    static OF: Mutex<BTreeMap<(Root, u64), Arc<Names>>> = Mutex::new(BTreeMap::new());
    let r = registry(env)?;
    let mut of = OF.lock().unwrap_or_else(|e| e.into_inner());
    Ok(of.entry((r.notes, r.epoch_slots)).or_insert_with(|| {
        let program = r.key().bound_vk();
        let reserved = (0..VENUES).map(|n| marker(&r.home(n))).chain([program]).collect();
        Arc::new(Names { program, reserved })
    }).clone())
}

/// The key that the accounts of launches are under.
pub(crate) fn program(env: &Env) -> Result<Root, String> {
    names(env).map(|n| n.program)
}

impl Directory {
    /// A generic create or program call must not initialize a launch account
    /// outside the script that also supplies its durable opening.
    pub(crate) fn reserved(env: &Env, vk: &Root) -> bool {
        names(env).is_ok_and(|n| n.reserved.contains(vk))
    }

    /// Whether the account at `k`, which is under the program, is as this
    /// directory opens it.
    pub(crate) fn opens(&self, l: &Ledger, k: &Root) -> bool {
        self.venue(k).and_then(|v| v.commitment().ok()).is_some_and(|c| {
            vk_account(l, k).is_ok_and(|a| a.commitment == wide(&c))
        })
    }

    /// A place is never free again, so it costs more the fewer there are.
    fn fee(&self) -> u64 {
        1_000_000 << (self.0.len() / 8)
    }

    pub(crate) fn contains(&self, k: &Root) -> bool {
        self.0.contains_key(k)
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Each component is already under Ledger::root through its account.
    /// The digest is a deterministic projection for comparing checkpoints.
    pub fn launchpad_root(&self) -> Result<Root, String> {
        let mut rows = Vec::new();
        for (k, (_, v)) in &self.0 {
            rows.extend([*k, v.commitment().map_err(why)?]);
        }
        Ok(chain(&rows))
    }

    pub fn venue(&self, key: &Root) -> Option<&Venue> {
        self.0.get(key).map(|(_, v)| v)
    }

    pub(crate) fn check(&self, env: &Env, l: &Ledger) -> Result<(), String> {
        let reg = match registry(env) {
            Ok(r) => r,
            Err(_) if self.is_empty() => return Ok(()),
            Err(e) => return Err(e),
        };
        let vk = reg.key().bound_vk();
        if self.is_empty() && !l.is_registered(&vk) {
            return Ok(());
        }
        let mut seen = std::collections::BTreeSet::new();
        for (key, (n, v)) in &self.0 {
            let a = vk_account(l, key)?;
            // A trade leaves nothing open behind it.
            if v.session_pockets.values().any(|p| p.balance[3] != 0) {
                return Err("a launch pocket with an open window".into());
            }
            let (cash, goods) = v.session_pockets.values().fold(
                (
                    i128::from(v.reserves[0]),
                    u128::from(v.reserves[1]) + u128::from(v.reserves[2]),
                ),
                |(c, g), p| (c + i128::from(p.balance[0]), g + u128::from(p.balance[1])),
            );
            let goods = goods
                + v.goods_notes
                    .values()
                    .map(|n| u128::from(n.amount))
                    .sum::<u128>();
            if v.pool_root().is_err()
                || !l.is_registered(&marker(key))
                || cash > crate::book::net(&a.port, NATIVE)
                || goods != u128::from(v.config[2])
                || a.nonce == 0
                || v.clock[3] != reg.epoch_slots
                || v.clock[1] != CLIFF
                || *n >= VENUES
                || reg.home(*n) != *key
                || a.vk != wide(&vk)
                || a.floor.is_some()
                || a.commitment != wide(&v.commitment().map_err(why)?)
                || !seen.insert(symbol_of(v)?)
            {
                return Err("launchpad opening differs from the ledger".into());
            }
        }
        for n in 0..VENUES {
            let k = reg.home(n);
            if !self.contains(&k)
                && l.is_registered(&marker(&k))
                && vk_account(l, &k).is_ok_and(|v| v.vk == wide(&vk) && v.nonce != 0)
            {
                return Err("checkpoint omits a launchpad account".into());
            }
        }
        Ok(())
    }

    /// Only invoked by `DeskState::to_bytes` inside the optional `u32::MAX - 4`
    /// tagged block when non-empty; empty directories omit the tag altogether so
    /// checkpoints have a single canonical encoding (and `read` rejects `n == 0`).
    pub(crate) fn write(&self, w: &mut BinWriter) {
        debug_assert!(
            !self.0.is_empty(),
            "empty launchpad directory omits the u32::MAX - 4 tag"
        );
        w.u8(self.0.len() as u8);
        for (k, (n, v)) in &self.0 {
            w.root(k);
            w.u64(*n);
            for d in [v.config, v.clock, v.creator, v.symbol, v.reserves, v.phase] {
                w.root(&d);
            }
            w.opt(v.pool.as_ref(), |w, f| {
                // Use the venue's canonical codec. TickGauge is only the framing
                // discriminant, never an instruction to execute at restoration.
                w.bytes(
                    &AutopoieticLeg {
                        key: f.key.clone(),
                        before: f.pool.clone(),
                        action: AutopoieticMove::TickGauge,
                    }
                    .to_bytes(),
                )
            });
            w.u8(v.goods_notes.len() as u8);
            for (i, n) in &v.goods_notes {
                w.u8(*i);
                w.root(&n.signer);
                w.root(&n.owner);
                w.u64(n.amount);
                w.bytes(&n.salt);
            }
            w.u8(v.session_pockets.len() as u8);
            for (i, p) in &v.session_pockets {
                w.u8(*i);
                for d in [
                    p.public_key,
                    p.owner,
                    p.signer,
                    p.exit_key,
                    p.view,
                    p.balance,
                    p.salt,
                    p.tape,
                ] {
                    w.root(&d);
                }
                w.u64(p.last_slot);
                w.u64(p.deadline);
            }
        }
    }

    pub(crate) fn read(r: &mut BinReader<'_>) -> Option<Self> {
        let n = r.u8()?;
        if n == 0 || u64::from(n) > VENUES {
            return None;
        }
        let mut d = Self::default();
        for _ in 0..n {
            let k = r.root()?;
            let id = r.u64()?;
            if id >= VENUES || d.0.last_key_value().is_some_and(|(last, _)| *last >= k) {
                return None;
            }
            let mut v = Venue {
                config: r.root()?,
                clock: r.root()?,
                creator: r.root()?,
                symbol: r.root()?,
                reserves: r.root()?,
                phase: r.root()?,
                pool: r.opt(|r| {
                    let raw = r.slice(1 << 20)?;
                    let f = AutopoieticLeg::from_bytes(raw)?;
                    if f.action != AutopoieticMove::TickGauge || f.to_bytes() != raw {
                        return None;
                    }
                    Some(Box::new(Floor {
                        key: f.key,
                        pool: f.before,
                    }))
                })?,
                goods_notes: BTreeMap::new(),
                session_pockets: BTreeMap::new(),
            };
            for _ in 0..r.u8()? {
                let i = r.u8()?;
                if i as usize >= POCKETS
                    || v.goods_notes.last_key_value().is_some_and(|(j, _)| *j >= i)
                {
                    return None;
                }
                let n = GoodsNote {
                    signer: r.root()?,
                    owner: r.root()?,
                    amount: r.u64()?,
                    salt: r.slice(24)?.try_into().ok()?,
                };
                v.goods_notes.insert(i, n);
            }
            let count = r.u8()?;
            if count as usize > POCKETS {
                return None;
            }
            for _ in 0..count {
                let i = r.u8()?;
                if i as usize >= POCKETS
                    || v.session_pockets
                        .last_key_value()
                        .is_some_and(|(j, _)| *j >= i)
                {
                    return None;
                }
                v.session_pockets.insert(
                    i,
                    Pocket {
                        public_key: r.root()?,
                        owner: r.root()?,
                        signer: r.root()?,
                        exit_key: r.root()?,
                        view: r.root()?,
                        balance: r.root()?,
                        salt: r.root()?,
                        tape: r.root()?,
                        last_slot: r.u64()?,
                        deadline: r.u64()?,
                    },
                );
            }
            d.0.insert(k, (id, v));
        }
        Some(d)
    }

    /// The state after `ask`, in the parts that its commitment is made of.
    pub(crate) fn prepare(&self, env: &Env, l: &Ledger, ask: &Ask) -> Result<Value, String> {
        let v = self.venue(&ask.home).ok_or("unknown launch")?;
        let a = vk_account(l, &ask.home)?;
        let hexed = |r: &Root| hex::encode(bytes(r));
        let pos = Position {
            home: ask.home,
            inst: env.inst,
            slot: ask.slot,
            nonce: a.nonce,
        };
        let t = Transition::prepare(registry(env)?, pos, Some(v), ask.index, ask.act.action(v, ask)?)
            .map_err(why)?;
        let was = v.session_pockets.get(&ask.index).map(|p| p.balance);
        let was = was.or_else(|| v.goods_notes.get(&ask.index).map(|n| [0, n.amount, 0, 0]));
        let (n, p) = (&t.after, t.after.session_pockets.get(&ask.index).ok_or("missing pocket")?);
        let parts = |n: &Venue| -> Result<Vec<String>, String> {
            let root = n.pool_root().map_err(why)?;
            Ok([n.config, n.clock, n.creator, n.symbol, n.reserves, n.phase, root].iter().map(hexed).collect())
        };
        let old = v.session_pockets.get(&ask.index).copied().unwrap_or_default();
        let signer = vk_account(l, &p.signer)?;
        let numbers = |r: Root| r[..3].iter().map(u64::to_string).collect::<Vec<_>>();
        Ok(json!({
            "slot": ask.slot.to_string(), "nonce": a.nonce.to_string(),
            "before": hexed(&v.commitment().map_err(why)?),
            "state": parts(n)?, "old": parts(v)?,
            "tapeWas": hexed(&old.tape), "saltWas": hexed(&old.salt), "slotWas": old.last_slot.to_string(),
            "path": n.siblings(ask.index).map_err(why)?.iter().map(hexed).collect::<Vec<_>>(),
            "tape": hexed(&p.tape), "was": numbers(was.ok_or("missing pocket")?), "now": numbers(p.balance),
            "signerNonce": signer.nonce.to_string(), "signerKey": hexed(&narrow(&signer.vk).ok_or("bad signer account")?),
        }))
    }

    pub(crate) fn view(&self, env: &Env, l: &Ledger) -> Result<Value, String> {
        let reg = registry(env)?;
        let hexed = |r: &Root| hex::encode(bytes(r));
        let mut venues = Vec::new();
        for (k, (n, v)) in &self.0 {
            let a = vk_account(l, k)?;
            let pockets: Vec<_> = v
                .session_pockets
                .iter()
                .map(|(i, p)| {
                    json!({"index":i,"signer":hexed(&p.signer),"cash":p.balance[0].to_string(),"tokens":p.balance[1].to_string(),
                        "opened":p.view[0].to_string(),"turns":p.balance[2].to_string(),"session":hexed(&p.session_cm()),"exitKey":hexed(&p.exit_key),"parked":false})
                })
                .chain(v.goods_notes.iter().map(|(i, g)| {
                    json!({"index":i,"signer":hexed(&g.signer),"cash":"0","tokens":g.amount.to_string(),"opened":"0","turns":"0","session":"","exitKey":"","parked":true})
                }))
                .collect();
            let free = (0..POCKETS as u8)
                .find(|i| !v.session_pockets.contains_key(i) && !v.goods_notes.contains_key(i));
            // What the pool buys back at its bid, and sells at its ask.
            let pool = v.pool.as_ref().map(|f| {
                json!({"bid":f.key.prices[0].to_string(),"ask":f.key.prices[1].to_string(),
                    "buys":buys(v).to_string()})
            });
            venues.push(json!({
                "symbol":symbol_of(v)?, "number":n, "home":hexed(k), "nonce":a.nonce.to_string(),
                "commitment":hexed(&v.commitment().map_err(why)?), "asset":v.phase[0].to_string(),
                "virtualSol":v.config[0].to_string(), "virtualTokens":v.config[1].to_string(),
                "least":least(v).to_string(), "supply":v.config[2].to_string(), "goal":v.config[3].to_string(),
                "sol":v.reserves[0].to_string(), "tokens":v.reserves[1].to_string(),
                "grant":v.reserves[2].to_string(), "trades":v.reserves[3].to_string(),
                "creator":hexed(&v.creator), "cliffSlot":(v.clock[0]+v.clock[1]).saturating_mul(v.clock[3]).to_string(),
                "pool":pool, "pockets":pockets, "nextIndex":free,
            }));
        }
        let next = (0..VENUES)
            .map(|n| (n, reg.home(n)))
            .find(|(_, k)| l.get(k).is_none())
            .map(|(n, k)| json!({"number":n,"home":hexed(&k)}));
        Ok(json!({"next":next, "venues":venues, "fee":self.fee().to_string(), "epochSlots":reg.epoch_slots.to_string()}))
    }
}

/// So 128 pockets that nobody trades from have the money to finish the launch.
fn least(v: &Venue) -> u64 {
    v.config[3].div_ceil(POCKETS as u64).max(2)
}

/// How many tokens the pool buys back now.
fn buys(v: &Venue) -> u64 {
    let depth = v.phase[2].min(v.phase[3]);
    v.phase[3].saturating_add(depth).saturating_sub(v.reserves[1])
}

/// The proof of a leg is a function of its claim. One that was tried alone is
/// wanted again in the batch, and by each member that runs the batch.
fn proved(t: &Transition, inst: &Root, entropy: [u8; 32]) -> Result<ProgramCall, String> {
    static KEPT: Mutex<VecDeque<([u8; 32], ProgramCall)>> = Mutex::new(VecDeque::new());
    let kept = || KEPT.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some((_, c)) = kept().iter().find(|(k, _)| *k == entropy) {
        return Ok(c.clone());
    }
    let call = t.call(inst, descriptor()?, entropy)?;
    let mut all = kept();
    if all.len() == 16 {
        all.pop_front();
    }
    all.push_back((entropy, call.clone()));
    Ok(call)
}

impl Work {
    pub(crate) fn launchpad_action(&mut self, env: &Env, req: &Request) -> Result<Value, String> {
        let fee = self.state.launchpad.fee();
        let made = self.launch_step(env, req, 0)?;
        let Operation::Create { first: f, creator, pays, .. } = &req.operation else {
            return Ok(made);
        };
        let open = Operation::Open {
            public_key: f.public_key,
            salt: f.salt,
            owner: f.owner,
            signer: *creator,
            exit_key: f.exit_key,
            view: [1, 0, 0, 0],
            amount: f.amount,
            pays: pays.clone(),
        };
        let open = Request { number: req.number, home: req.home, nonce: 1, index: 0, operation: open };
        self.launch_step(env, &open, fee)
    }

    /// One transaction of a launch account. `fee` is of an opening alone.
    fn launch_step(&mut self, env: &Env, req: &Request, fee: u64) -> Result<Value, String> {
        let reg = registry(env)?;
        let home = req.home;
        if req.number >= VENUES || reg.home(req.number) != home {
            return Err("unregistered launchpad home".into());
        }
        let vk = reg.key().bound_vk();
        let slot = self.slot();
        let pos = Position {
            home,
            inst: env.inst,
            nonce: req.nonce,
            slot,
        };
        let venue = self.state.launchpad.venue(&home);
        if let Some(v) = venue {
            let account = vk_account(self.batch.ledger(), &home)?;
            if account.nonce != req.nonce
                || account.commitment != wide(&v.commitment().map_err(why)?)
            {
                return Err("stale venue or nonce".into());
            }
        }
        let asked = |act: Act, next_salt: Root| {
            act.action(venue.ok_or("unknown launch")?, &Ask { home, index: req.index, slot, act, next_salt })
        };
        let action = match &req.operation {
            Operation::Create {
                symbol,
                supply,
                goal,
                grant,
                creator,
                ..
            } => {
                if !wire::valid_symbol(symbol)
                    || self.state.launchpad.0.values().any(|(_, v)| symbol_of(v).as_ref() == Ok(symbol))
                {
                    return Err("invalid or taken symbol".into());
                }
                let mut raw = [0; 32];
                raw[..symbol.len()].copy_from_slice(symbol.as_bytes());
                let config = fair_curve(*supply, *goal).ok_or("a supply of 1,000 tokens or more, and a goal of a lamport or more for each")?;
                if *grant > supply / 10 {
                    return Err("a creator keeps at most a tenth".into());
                }
                Action::Create {
                    config,
                    symbol: words(&raw),
                    grant: *grant,
                    creator: *creator,
                }
            }
            Operation::Open {
                public_key,
                salt,
                owner,
                signer,
                exit_key,
                view,
                amount,
                ..
            } => {
                let least = least(venue.ok_or("unknown launch")?);
                if *amount < least {
                    return Err(format!("a pocket of this launch holds at least {least} lamports"));
                }
                // Nobody could trade or bring back tokens of one without it.
                vk_account(self.batch.ledger(), signer)?;
                Action::Open {
                    public_key: *public_key,
                    salt: *salt,
                    owner: *owner,
                    signer: *signer,
                    exit_key: *exit_key,
                    view: *view,
                    amount: *amount,
                }
            }
            Operation::Trade { tokens, next_salt, .. } => asked(Act::Trade(*tokens), *next_salt)?,
            Operation::Release { next_salt, .. } => asked(Act::Release, *next_salt)?,
            Operation::Redeem { public_key, salt, exit_key, view, .. } => {
                asked(Act::Redeem { public_key: *public_key, exit_key: *exit_key, view: *view }, *salt)?
            }
            Operation::Close {
                session_cm, ticket, ..
            } => {
                let p = venue
                    .and_then(|v| v.session_pockets.get(&req.index))
                    .ok_or("no such funded pocket")?;
                if p.session_cm() != *session_cm {
                    return Err("stale pocket".into());
                }
                // Tokens that stay keep a place, which nobody else can free. But a
                // launch may have no SOL for all of them: the creator's own tokens,
                // sold after their time, take from what the others paid in.
                let all = i64::try_from(p.balance[1]).map_err(|_| "an amount")?;
                if all != 0 && venue.is_some_and(|v| v.quote(home, slot, req.index, -all).is_ok()) {
                    return Err("sell the pocket's tokens first: the launch buys them back".into());
                }
                Action::Close { ticket: *ticket }
            }
        };
        let t = Transition::prepare(reg, pos, venue, req.index, action).map_err(why)?;
        if self.state.launchpad.venue(&home).is_none() {
            if self.batch.ledger().get(&home).is_some() {
                return Err("occupied launch address".into());
            }
            self.register(marker(&home));
            self.register(vk);
            self.batch
                .create(vk, None, [0; 4], req.number)
                .map_err(why)?;
        }
        let a = vk_account(self.batch.ledger(), &home)?;
        let Claim::Leg {
            before,
            commitment,
            moves,
            tx,
            ..
        } = &t.claim
        else {
            return Err("missing claim".into());
        };
        if a.nonce != req.nonce
            || a.vk != wide(&vk)
            || a.commitment != wide(before)
            || a.floor.is_some()
        {
            return Err("stale launchpad state".into());
        }
        let mut legs = vec![leg(
            home,
            *commitment,
            moves.lamports,
            (NATIVE, 0),
            Auth::Claimed,
        )];
        let mut other = Vec::new();
        let opening = Opening {
            exits: vec![],
            keys: vec![home, reg.notes],
        };
        match &req.operation {
            Operation::Create { .. } => {}
            Operation::Open { amount, pays, .. } => {
                let out = amount.checked_add(fee).ok_or("an amount")?;
                let (root, proof) = self.from_note_asset(env, pays, NATIVE, out, t.salt, opening)?;
                legs.push(leg(
                    reg.notes,
                    root,
                    -signed(out)?,
                    (NATIVE, 0),
                    Auth::Claimed,
                ));
                other.push(proof);
            }
            Operation::Trade {
                auth_hex,
                ..
            }
            | Operation::Release {
                auth_hex,
                ..
            }
            | Operation::Redeem {
                auth_hex,
                ..
            } => {
                let signer = t
                    .after
                    .session_pockets
                    .get(&req.index)
                    .ok_or("missing signer")?
                    .signer;
                // The proof of a batch checks one-time keys, and no other signature.
                let (auth, _) = authority(auth_hex, None)?;
                let com = narrow(&vk_account(self.batch.ledger(), &signer)?.commitment)
                    .ok_or("bad signer account")?;
                legs.push(leg(signer, com, 0, (NATIVE, 0), auth));
            }
            Operation::Close { records, .. } => {
                let notes = t.outputs.ok_or("missing payout")?;
                let commitments = notes.each_ref().map(|n| n.commitment());
                for (r, cm) in records.iter().zip(&commitments) {
                    recorded(Some(r), cm)?;
                }
                // Only the cash slice belongs to the native Pool5. The second
                // record of a mixed pair opens the venue's issuer leaf.
                let n = if notes[1].asset_id == note_asset(NATIVE) {
                    2
                } else {
                    1
                };
                let m = self.state.notes.as_ref().ok_or("no notes")?.shield(
                    notes[..n].to_vec(),
                    req.nonce,
                    opening,
                    slot,
                )?;
                let asset = env.pool.as_ref().ok_or("no Pool5")?.shielded.asset;
                legs.push(leg(
                    reg.notes,
                    m.after.commitment(),
                    m.moved[0],
                    (asset, m.moved[1]),
                    Auth::Claimed,
                ));
                self.notes_made(
                    m.after,
                    commitments[..n].iter().copied(),
                    records[..n].to_vec(),
                );
                other.push(Proof::Shielded(Box::new(m.leg)));
            }
        }
        let transaction = Transaction {
            fee,
            salt: t.salt,
            legs,
            ..Default::default()
        };
        if transaction.digest() != *tx {
            return Err("wrong funding transaction".into());
        }
        // Before anybody proves anything for it.
        for g in transaction.legs.iter().filter(|g| g.auth.signature().is_some()) {
            g.auth.slot(slot).map_err(|_| "the signature is for a slot that is over")?;
        }
        if let Some(no) = self.not_signed(&transaction) {
            return Err(no);
        }
        let entropy = address_of(&t.claim.digest(&env.inst).ok_or("missing place")?);
        let call = proved(&t, &env.inst, entropy)?;
        self.run(
            &transaction,
            std::iter::once(Proof::Proven(Box::new(call)))
                .chain(other)
                .collect(),
        )?;
        self.mark_recursive();
        let directory = Arc::make_mut(&mut self.state.launchpad);
        directory.0.insert(home, (req.number, t.after));
        Ok(json!({"home":hex::encode(bytes(&home)),"commitment":hex::encode(bytes(commitment))}))
    }
}
