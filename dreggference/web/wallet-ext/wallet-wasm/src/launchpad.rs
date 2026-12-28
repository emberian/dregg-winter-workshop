// SPDX-License-Identifier: AGPL-3.0-or-later
//! Token launches: money into a pocket of a launch, trades of it, and what is left back into private notes.
//!
//! A pocket has keys of its own, made of this wallet's secret, the launch, and the pocket's place in it. Its trades are signed by an account that the wallet has for that launch alone. So a pocket does
//! not say whose it is, and its amounts are public. A trade is signed as the launch's whole state after it: at another price, or in another slot, nobody can use the signature.
use crate::{
    engine::{
        Digest, solana_key,
        shielded_note::{bytes, pay_to},
        step::{self, Keys, PLAIN, Root, chain, change_of, home_of, short, tx_of},
    },
    intent::{Level, Pins, effect, info, pinned},
    json::{Bytes, Hex, Int, Num},
    keys::{Account, NO_VAULT, in_vault},
    notes::{NoteKeys, Record},
    solana::sol,
    spend::{Plan, Shielded},
    update::{Change, Use, places, push_sig},
};
use dsig_field::keccak::{TurboShake256, digest50_framed as digest50};
use dsig_solana_wire::ledger_run::{ZERO, compress};
use panzk_unimodular_clearing::scoring_dealer::derive_drg_right_sub_asset;

type H32 = Hex<32>;

/// The digest of `ssq_launchpad/verifier.desc`, the program that an account of a launch is under (`step/closing/launchpad.rs`, `WALLET_SHAPE`).
const SHAPE: Root = [4860027116518407222, 13468514888725798519, 4878496666048060478, 10556143586529060324];

fn session_hash(tag: &[u8], input: &[u64]) -> Root {
    let mut h = TurboShake256::new(0x1f);
    h.absorb(tag);
    for &x in input {
        h.absorb_u64(x);
    }
    short(&h.digest32())
}

record! {
    /// A pocket: which launch, which of its places, and the count of the launch's account when it was opened.
    #[derive(Clone, Debug)]
    pub struct Place {
        home: H32,
        index: Num,
        opened: Num,
    }
}
record! {
    /// What anybody may know of a pocket.
    #[derive(Debug)]
    pub struct Opens {
        signer: H32,
        /// What the signer's account is under.
        signer_key: H32,
        public_key: H32,
        owner: H32,
        exit_key: H32,
    }
}
record! {
    /// A launch that is made with this first pocket of it.
    #[derive(Clone, Debug)]
    pub struct New {
        supply: Num,
        goal: Num,
        keeps: Num,
        fee: Num,
        epoch: Num,
    }
}
record! {
    #[derive(Clone, Debug)]
    pub struct Fund {
        of: Shielded,
        place: Place,
        symbol: String,
        number: Num,
        epoch_slots: Num,
        /// What the launch is before, where it is there.
        before: Option<H32>,
        new: Option<New>,
        salt: H32,
        amount: Num,
    }
}
choice! {
    #[derive(Clone, Debug)]
    pub enum Act {
        /// Tokens bought for at most `limit` lamports, or sold (negative) for at least that.
        Trade { tokens: Int, limit: Num },
        Release,
        Redeem,
    }
}
record! {
    /// The launch before and after the act, as a node has it: what its commitments are made of beside the pocket itself.
    #[derive(Clone, Debug)]
    pub struct State {
        slot: Num,
        nonce: Num,
        before: H32,
        old: Vec<H32>,
        state: Vec<H32>,
        path: Vec<H32>,
        tape: H32,
        tape_was: H32,
        salt_was: H32,
        slot_was: Num,
        was: Vec<Num>,
        now: Vec<Num>,
        signer_nonce: Num,
        /// What the signer's account is under now: its first key, or a later one.
        signer_key: H32,
        salt: H32,
        /// The counts that this wallet signed for with that account; none where it has no list of them.
        signed: Option<Vec<Num>>,
    }
}
record! {
    #[derive(Clone, Debug)]
    pub struct Turn {
        place: Place,
        symbol: String,
        /// The pocket that the user saw. Of one approval no more than one act can be done, since each of them counts a turn.
        cash: Num,
        tokens: Num,
        turns: Num,
        act: Act,
        /// No part of what is shown: it is of one slot, and is checked against `act`.
        state: Option<State>,
    }
}
record! {
    #[derive(Debug)]
    pub struct Signed {
        /// Nothing where the account's key has to change first.
        auth: Option<Bytes>,
        change: Option<Change>,
        uses: Vec<Use>,
    }
}
record! {
    #[derive(Clone, Debug)]
    pub struct Close {
        place: Place,
        cash: Num,
        tokens: Num,
        asset: Num,
    }
}
record! {
    #[derive(Debug)]
    pub struct Payout {
        ticket: Vec<Hex<24>>,
        records: Vec<Record>,
    }
}

/// Of the account that signs a wallet's trades in one launch.
fn signer_seed(inst: &Root, vault: &[u8; 32], home: &[u8; 32], keys: &NoteKeys) -> [u8; 32] {
    *in_vault("launch", vault, &keys.secret(b"launch/signer", &[&bytes(inst), home]))
}

/// A symbol as a launch has it.
fn name(symbol: &str) -> Option<Root> {
    let mut raw = [0; 32];
    raw.get_mut(..symbol.len())?.copy_from_slice(symbol.as_bytes());
    Some(short(&raw))
}

/// The commitment of a launch, of its seven other parts and a pocket's leaf with the siblings on its way up.
fn whole(parts: &[H32], path: &[H32], index: u64, leaf: Root) -> Option<Root> {
    if parts.len() != 7 || path.len() != 7 {
        return None;
    }
    let mut node = leaf;
    for (level, side) in path.iter().enumerate() {
        let side = short(&side.0);
        node = if index >> level & 1 == 1 { compress(&side, &node) } else { compress(&node, &side) };
    }
    let mut all: Vec<Root> = parts.iter().map(|h| short(&h.0)).collect();
    all.insert(6, node);
    Some(chain(&all))
}

struct Pocket {
    signer: Keys,
    at: [u8; 32],
    public_key: Root,
    owner: Root,
    exit_key: Root,
}

fn salt(x: &Hex<24>) -> Root {
    let mut s = [0; 32];
    s[..24].copy_from_slice(&x.0);
    short(&s)
}

impl Place {
    fn secret(&self, inst: &Root, keys: &NoteKeys, label: &[u8]) -> [u8; 32] {
        keys.secret(label, &[&bytes(inst), &self.home.0, &self.opened.0.to_le_bytes(), &self.index.0.to_le_bytes()])
    }

    /// Their salts are fixed when the pocket is opened, their amounts when it closes.
    fn records(&self, inst: &Root, keys: &NoteKeys, cash: u64, tokens: u64, asset: u64) -> Result<(Payout, Root), String> {
        let of = keys.secret(b"launch/address", &[&bytes(inst), &self.home.0]);
        let to = keys.at(u64::from_le_bytes(of[..8].try_into().expect("8 bytes")));
        let (half, second) = if tokens == 0 { (cash / 2, 0) } else { (0, asset) };
        let mut out = Payout { ticket: vec![], records: vec![] };
        for (label, id, amount) in [(b"launch/0", 0, cash - half), (b"launch/1", second, tokens + half)] {
            let (n, r) = pay_to(&to, id, amount, &self.secret(inst, keys, label))?;
            out.ticket.push(Hex(n.salt));
            out.records.push(r.into());
        }
        Ok((out, short(&to.owner_root())))
    }

    fn pocket(&self, pins: &Pins, keys: &NoteKeys) -> Result<(Root, Pocket), String> {
        let inst = short(&pinned(pins.instance, "instance")?.0);
        let vault = pins.vault.as_ref().ok_or(NO_VAULT)?.0;
        let (pair, owner) = self.records(&inst, keys, 0, 0, 0)?;
        let signer = Keys::new(signer_seed(&inst, &vault, &self.home.0, keys));
        let public_key = session_hash(b"DRGKEY01", &short(&self.secret(&inst, keys, b"launch/key")));
        let exit_key = compress(&compress(&salt(&pair.ticket[0]), &salt(&pair.ticket[1])), &public_key);
        Ok((inst, Pocket { at: step::account_at(&signer.vk()), signer, public_key, owner, exit_key }))
    }

    pub fn opens(&self, pins: &Pins, keys: &NoteKeys) -> Result<Opens, String> {
        let (_, p) = self.pocket(pins, keys)?;
        let h = |r: &Root| Hex(bytes(r));
        Ok(Opens { signer: Hex(p.at), signer_key: h(&p.signer.vk()), public_key: h(&p.public_key), owner: h(&p.owner), exit_key: h(&p.exit_key) })
    }

    /// The pocket in its launch's tree.
    fn leaf(&self, p: &Pocket, balance: [u64; 3], salt: &H32, tape: Root, slot: u64) -> Root {
        let mut input = [0; 11];
        input[..4].copy_from_slice(&p.public_key);
        input[4..7].copy_from_slice(&balance);
        input[7..].copy_from_slice(&short(&salt.0));
        chain(&[session_hash(b"DRGSESS1", &input), p.owner, short(&p.at), p.exit_key, [self.opened.0, 0, 0, 0], tape, [0, slot, 0, 0]])
    }
}

impl Fund {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let (v, amount, notes) = (&self.place, self.amount.0, self.of.place());
        let (inst, p) = v.pocket(pins, keys)?;
        let home = short(&v.home.0);
        let mut vk = compress(&compress(&[23, 0, 0, 0], &chain(&[SHAPE])), &compress(&notes, &[self.epoch_slots.0, 256, 0, 0]));
        for _ in 0..10 {
            vk = compress(&vk, &[19, 0, 0, 0]);
        }
        if !(2..1 << 62).contains(&amount) || v.index.0 >= 128 || home != home_of(&vk, None, &ZERO, self.number.0) {
            return Err("this is not an account of a launch".into());
        }
        let mut effects = vec![];
        let (before, fee) = match (&self.before, &self.new) {
            (Some(b), None) => (short(&b.0), 0),
            (None, Some(n)) if (v.index.0, v.opened.0) == (0, 1) && n.keeps.0 <= n.supply.0 => {
                effects.extend([
                    effect(Level::Pay, "Pays for the launch", sol(n.fee.0)),
                    info("Launches", format!("{} {}, with a goal of {}", n.supply.0, self.symbol, sol(n.goal.0))),
                    info("You keep", format!("{} {}, locked. Everybody sees that, and which pockets there are the creator's", n.keeps.0, self.symbol)),
                ]);
                let mut empty = ZERO;
                for _ in 0..7 {
                    empty = compress(&empty, &empty);
                }
                (chain(&[
                    [n.goal.0.div_ceil(3), n.supply.0.div_ceil(15), n.supply.0, n.goal.0],
                    [n.epoch.0, 256, n.keeps.0, self.epoch_slots.0],
                    short(&p.at),
                    name(&self.symbol).ok_or("a symbol of at most ten letters")?,
                    [0, n.supply.0 - n.keeps.0, n.keeps.0, 0],
                    [derive_drg_right_sub_asset(&solana_key(&v.home.0), 0), 0, 0, 0],
                    empty,
                    ZERO,
                ]), n.fee.0)
            }
            _ => return Err("a launch that is there or a new one".into()),
        };
        let leaf = v.leaf(&p, [amount, 0, 0], &self.salt, ZERO, 0);
        let binding = chain(&[inst, home, before, leaf, [v.opened.0, 1, v.index.0, amount]]);
        effects.extend([
            effect(Level::Pay, "Pays", sol(amount)),
            info("Into", format!("your pocket {} of the launch {}, for trading there", v.index.0, self.symbol)),
            info("Its amounts", "are public, and do not name this wallet"),
        ]);
        let title = if self.new.is_some() { "Launch a token" } else { "Put money into a launch" };
        self.of.pay(amount.checked_add(fee).ok_or("an amount")?, &tx_of(&binding, &[], &[home, notes]), title, effects, pins, me, keys)
    }
}

impl Turn {
    pub fn shown(&self) -> Digest {
        let act = match &self.act {
            Act::Trade { tokens, limit } => [2, tokens.0 as u64, limit.0],
            Act::Release => [3, 0, 0],
            Act::Redeem => [5, 0, 0],
        };
        // Parked tokens come back into a pocket that is opened when they do.
        let opened = if matches!(self.act, Act::Redeem) { 0 } else { self.place.opened.0 };
        let place = [self.place.index.0, opened, self.cash.0, self.tokens.0, self.turns.0];
        let words: Vec<u8> = act.iter().chain(&place).flat_map(|w| w.to_le_bytes()).collect();
        digest50(b"solana2-wallet.launch/v1", &[&self.place.home.0, self.symbol.as_bytes(), &words])
    }

    pub fn read(&self) -> (&'static str, Vec<crate::intent::Effect>) {
        let what = |n: u64| format!("{n} {}", self.symbol);
        let mut e = match &self.act {
            Act::Trade { tokens, limit } if tokens.0 > 0 => vec![
                effect(Level::Pay, "Pays at most", sol(limit.0)),
                effect(Level::Receive, "Gets", what(tokens.0 as u64)),
            ],
            Act::Trade { tokens, limit } => vec![
                effect(Level::Pay, "Sells", what(tokens.0.unsigned_abs())),
                effect(Level::Receive, "Gets at least", sol(limit.0)),
            ],
            Act::Release => vec![info("Takes", format!("the creator's {} into your pocket", self.symbol))],
            Act::Redeem => vec![info("Brings", format!("your parked {} back into a pocket", self.symbol))],
        };
        e.push(info("If it cannot be done", "nothing leaves your pocket"));
        ("Trade in a launch", e)
    }

    pub fn sign(&self, pins: &Pins, random: &[u8; 32], keys: &NoteKeys) -> Result<Signed, String> {
        let s = self.state.as_ref().ok_or("The node's part is missing.")?;
        let (inst, p) = self.place.pocket(pins, keys)?;
        let three = |l: &[Num]| <[u64; 3]>::try_from(l.iter().map(|n| n.0).collect::<Vec<_>>()).map_err(|_| "Not a balance.");
        let (was, now, home) = (three(&s.was)?, three(&s.now)?, short(&self.place.home.0));
        if was != [self.cash.0, self.tokens.0, self.turns.0] {
            return Err("Your pocket is not as you saw it. Nothing was signed.".into());
        }
        let (op, fair) = match &self.act {
            Act::Trade { tokens, limit } => (2, i128::from(now[1]) == i128::from(was[1]) + i128::from(tokens.0)
                && if tokens.0 > 0 { was[0] <= now[0].saturating_add(limit.0) } else { now[0] >= was[0].saturating_add(limit.0) }),
            Act::Release => (3, now[0] == was[0] && now[1] > was[1]),
            Act::Redeem => (5, now == [0, was[1], 0] && self.place.opened.0 == s.nonce.0),
        };
        if !fair || s.state.get(3).map(|h| short(&h.0)) != name(&self.symbol) {
            return Err("The node's price is not within what you approved. Nothing was signed.".into());
        }
        let index = self.place.index.0;
        // The signature is of the state before too, and the ledger compares that. So a node cannot say another balance than the pocket has.
        if op != 5 && whole(&s.old, &s.path, index, self.place.leaf(&p, was, &s.salt_was, short(&s.tape_was.0), s.slot_was.0)) != Some(short(&s.before.0)) {
            return Err("The node shows another pocket than the launch has. Nothing was signed.".into());
        }
        let (tape, slot) = if op == 5 { (ZERO, 0) } else { (short(&s.tape.0), s.slot.0) };
        let after = whole(&s.state, &s.path, index, self.place.leaf(&p, now, &s.salt, tape, slot)).ok_or("Not a launch.")?;
        let vault = pins.vault.as_ref().ok_or(NO_VAULT)?.0;
        let (at, count, key) = (short(&p.at), s.signer_nonce.0, short(&s.signer_key.0));
        let signer = if key == p.signer.vk() { p.signer } else {
            Keys::held(signer_seed(&inst, &vault, &self.place.home.0, keys), &key, count).ok_or("The launch's signing account is under a key that is not this wallet's.")?
        };
        let (mut auth, mut uses) = (vec![], vec![]);
        let draw = u64::from_le_bytes(random[..8].try_into().expect("8 bytes"));
        let (change, leg, choice) = places(count, &s.signed, false, 0, draw, Some(signer.choice()))?;
        if let Some(n) = change {
            let next = signer.next(count, choice).ok_or("an account that has counted to its end")?;
            let digest = change_of(&signer.vk(), &at, &next.vk(), n, &inst)[1];
            let by = signer.sign_change(n, &digest).ok_or("The account is under another key than the wallet was told.")?;
            uses.push(Use { account: Hex(p.at), nonce: Num(n), digest: Hex(bytes(&digest)) });
            return Ok(Signed { auth: None, change: Some(Change { account: Hex(p.at), next: Hex(bytes(&next.vk())), auth: Bytes(by.to_bytes()) }), uses });
        }
        let nonce = leg.ok_or("No key is left for this.")?;
        let binding = chain(&[inst, home, short(&s.before.0), after, [s.nonce.0, op, index, 0]]);
        let tx = tx_of(&binding, &[], &[home, at]);
        let digest = chain(&[tx, at, PLAIN, ZERO, PLAIN, signer.vk(), inst, [1, nonce, s.slot.0, 0]]);
        push_sig(&signer, p.at, nonce, &digest, None, &mut auth, &mut uses)?;
        Ok(Signed { auth: auth.pop(), change: None, uses })
    }
}

impl Close {
    pub fn payout(&self, pins: &Pins, keys: &NoteKeys) -> Result<Payout, String> {
        let inst = short(&pinned(pins.instance, "instance")?.0);
        Ok(self.place.records(&inst, keys, self.cash.0, self.tokens.0, self.asset.0)?.0)
    }
}
