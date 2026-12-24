// SPDX-License-Identifier: AGPL-3.0-or-later
//! Spends of shielded notes: an offer to swap one against a ledger's public pool, the renewal that takes such an offer back, and an exit to an
//! address on L1.
//!
//! **The page does not say which note.** It gives the account as everybody sees it: all commitments, all nullifiers, all payments. The
//! wallet finds its own notes among them, takes the least that is enough, and makes the tree and the root itself.
//!
//! **What is shown is what is proved.** [`plan`] makes the whole statement from the fields it shows: the notes the spend makes, the
//! account, the last slot. [`crate::keys::Keys::authorize`] makes the same plan again and hands its [`Job`] to the prover on this
//! device. The page gets the proof, the terms it asked for, and of the note that was spent its nullifier. (A site that the
//! user lets see the wallet's notes sees which one becomes spent.)
//!
//! Salts and addresses are drawn from the spend key and the request, so one request has one reading, and only this wallet can link
//! them. What comes back is paid to new addresses of the wallet by records it can find again by scanning.

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed as digest50;
use zeroize::Zeroizing;

use crate::engine::shielded_note::{
    Job, Offer, Owned, PROFILES, SPEND_KEY_SBF, ShieldedKey, Spending, WayOut, pay_binding, exit_binding, exit_notes, intent_notes, note_asset, pay_to, renew_binding, renew_notes, scope, swap_binding,
};
use crate::credentials::{Gate, Gated, Sets};
use crate::engine::credentials::GatedSpend;
use crate::engine::step::{Root, short};
use crate::engine::{Digest, solana_key};
use crate::intent::{Effect, Level, Pins, danger, effect, info, of_asset, pinned, warn};
use crate::json::{Bytes, Hex, Json, Num, Read, Value, hex};
use crate::keys::Account;
use crate::notes::{NoteKeys, Record, address};
use crate::solana::{account, sol};

/// Amounts of a step ledger are below this (`step::LIMIT`).
const LIMIT: u64 = 1 << 62;

/// The parameters of a ledger's proofs, or a venue's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    Everyday80,
    Standard128,
}

impl Json for Profile {
    fn read(v: &Value) -> Read<Self> {
        match v.as_str() {
            Some("everyday80") => Ok(Profile::Everyday80),
            Some("standard128") => Ok(Profile::Standard128),
            _ => Err("not the parameters of a proof".into()),
        }
    }

    fn write(&self) -> Value {
        Value::Text(["everyday80", "standard128"][*self as usize].into())
    }
}

impl Profile {
    pub fn of(self) -> BinZkProfile {
        PROFILES[self as usize]
    }

    pub fn effect(self) -> Effect {
        let level = match self {
            Profile::Everyday80 => "Everyday80, the receiver's choice: about 80 bits against a quantum attacker",
            Profile::Standard128 => "Standard128",
        };
        info("Proof", format!("made on this device, with parameters {level}"))
    }
}

record! {
    /// How a note leaves the account when its ledger has ended: the verifier program on Solana, the digest it seals the spend circuit's key
    /// under, and the least tier of a proof.
    #[derive(Clone, Debug)]
    pub struct AtTheEnd {
        verifier: Hex<32>,
        key: Hex<32>,
        tier: Num,
        /// That program checks every spend, and not only one of a note that leaves at the end: the network settles by proofs.
        legs: Option<bool>,
    }
}

record! {
    /// A shielded account as anybody sees it.
    #[derive(Clone, Debug)]
    pub struct Shielded {
        /// Its address in the pinned step ledger.
        account: Hex<32>,
        asset: Num,
        pool: Hex<50>,
        slack: [Num; 2],
        floor: Num,
        /// Slots of a nullifier epoch.
        epoch_slots: Num,
        /// `None`: no note of the account leaves a frozen vault by a proof.
        exit: Option<AtTheEnd>,
        pub profile: Profile,
        /// Every note's commitment, in order, and every nullifier.
        leaves: Vec<Hex<32>>,
        spent: Vec<Hex<32>>,
        records: Vec<Record>,
        /// Whether the node has every record that there was. Where it has not, a note of this wallet can be missing here, and another node may have it: the page says so.
        records_whole: Option<bool>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Swap {
        of: Shielded,
        /// Gives the asset for lamports; otherwise lamports for the asset.
        sell: bool,
        amount: Num,
        least: Num,
        /// The last slot it is good in.
        until: Num,
        /// A payment address of somebody else. Without one the wallet is paid.
        to: Option<Bytes>,
        /// The nullifiers of notes that other offers of this wallet are of: they are taken last.
        avoid: Option<Vec<Hex<32>>>,
        /// What the account's venue asks beside the spend, where it asks for anything.
        gate: Option<Gate>,
    }
}

record! {
    /// Take back an offer that was not filled: its note becomes a new one of this wallet, and the offer is good for nothing.
    #[derive(Clone, Debug)]
    pub struct Renew {
        of: Shielded,
        nullifier: Hex<32>,
        /// With it the new note is as clean at the venue as the old one.
        gate: Option<Gate>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Exit {
        of: Shielded,
        to: Hex<32>,
        lamports: Num,
        fee: Num,
        /// With it what is left of the note stays clean at the venue.
        gate: Option<Gate>,
    }
}

record! {
    /// A note of this wallet in a shielded account.
    #[derive(Clone, Debug)]
    pub struct Holding {
        commitment: Hex<32>,
        leaf_index: Num,
        asset: Num,
        amount: Num,
        spent: bool,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Terms {
        sell: bool,
        amount: Num,
        least: Num,
        owner: Hex<32>,
        salt_in: Hex<24>,
        salt_out: Hex<24>,
    }
}

record! {
    /// What the page gets beside the proof. Whoever clears a swap needs the offer; the records are for the ledger to publish.
    #[derive(Clone, Debug)]
    pub struct Public {
        offer: Option<Terms>,
        until: Option<Num>,
        /// The payout's record. Its amount and commitment are the least it may be: the rate decides (`Record::sealed`).
        payout: Option<Record>,
        change: Option<Record>,
        nullifier: Hex<32>,
        root: Hex<32>,
    }
}

/// A spend read, before it is approved.
pub struct Plan {
    pub title: &'static str,
    pub effects: Vec<Effect>,
    pub public: Public,
    profile: BinZkProfile,
    circuit: Digest,
    spending: Spending,
    gate: Option<Gated>,
}

impl Plan {
    /// What is proved, with which parameters and by which circuit, and the record of what is left.
    pub(crate) fn parts(self) -> ((BinZkProfile, Digest, Spending), Option<Record>) {
        ((self.profile, self.circuit, self.spending), self.public.change)
    }

    /// The digest of the statement to be proved.
    pub fn shown(&self) -> Digest {
        let s = &self.spending;
        let made = s.made.map(|n| n.commitment());
        digest50(b"solana2-wallet.spend/v1", &[&s.scope, &s.binding, &s.root, &s.nullifier(), made.as_flattened(), &s.out.to_le_bytes(), &[self.profile as u8], &self.asked()])
    }

    /// The digest of what a venue is shown beside the spend, or nothing.
    fn asked(&self) -> Vec<u8> {
        self.gate.as_ref().map_or(Vec::new(), |g| [&g.policy.digest()[..], &g.credential.leaf(), &g.credential.attestation.cred_root].concat())
    }

    /// The job for the prover on this device, and what the page gets beside its answer. `None` for parameters that no prover here has.
    pub fn job(self, seed: [u8; 32]) -> Option<(Zeroizing<Vec<u8>>, Public)> {
        let spend = Job { profile: self.profile, seed, circuit: self.circuit, spending: self.spending };
        let bytes = match self.gate {
            None => spend.to_bytes(),
            Some(g) => GatedSpend { policy: g.policy, credential: g.credential, sets: g.sets, spend }.to_bytes(),
        };
        Some((bytes?, self.public))
    }
}

/// One of the wallet's notes, where it is, and its nullifier.
pub struct Mine {
    pub owned: Owned,
    pub at: u32,
    pub nullifier: [u8; 32],
    pub spent: bool,
}

impl Shielded {
    fn key(&self) -> ShieldedKey {
        ShieldedKey {
            asset: self.asset.0,
            pool: self.pool.0,
            slack: self.slack.map(|n| n.0),
            floor: self.floor.0,
            epoch_slots: self.epoch_slots.0,
            // The digest the wallet knows for the spend circuit's key, as it knows the circuits: an account that names another is of another key, which is
            // no ledger's. A tier above a byte is no tier.
            out: self.exit.as_ref().map(|e| WayOut { verifier: e.verifier.0, key: SPEND_KEY_SBF, tier: u8::try_from(e.tier.0).unwrap_or(0), legs: e.legs.unwrap_or(false) }),
        }
    }

    pub fn scope(&self, pins: &Pins) -> Result<[u8; 32], String> {
        Ok(scope(&short(&pinned(pins.instance, "instance name")?.0), &short(&self.account.0)))
    }

    pub fn mine(&self, keys: &NoteKeys, scope: &[u8; 32]) -> Vec<Mine> {
        // What a spend of a whole note leaves is a note of nothing.
        let own = |owned: Owned| {
            if owned.note.amount == 0 {
                return None;
            }
            // Where the tree has it, whatever the record says.
            let cm = owned.note.commitment();
            let at = self.leaves.iter().position(|l| l.0 == cm)?;
            let nullifier = keys.nullifier(&cm, at as u64, scope);
            Some(Mine { owned, at: at as u32, nullifier, spent: self.spent.iter().any(|s| s.0 == nullifier) })
        };
        self.records.iter().flat_map(|r| keys.own_all(r, self.asset.0)).filter_map(own).collect()
    }

    pub fn holdings(&self, pins: &Pins, keys: &NoteKeys) -> Result<Vec<Holding>, String> {
        let of = |id: &[u8; 32]| [0, self.asset.0].into_iter().find(|a| note_asset(*a) == *id);
        let mine = self.mine(keys, &self.scope(pins)?).into_iter();
        Ok(mine.filter_map(|m| Some(Holding {
            commitment: Hex(m.owned.note.commitment()), leaf_index: Num(m.at.into()), asset: Num(of(&m.owned.note.asset_id)?), amount: Num(m.owned.note.amount), spent: m.spent,
        })).collect())
    }

    /// The least note of this wallet that has `amount` of `asset` and that `sets` take.
    fn pick(&self, keys: &NoteKeys, scope: &[u8; 32], asset: u64, amount: u64, avoid: &[Hex<32>], sets: Option<&Sets>) -> Result<Mine, String> {
        let enough = |m: &Mine| !m.spent && m.owned.note.asset_id == note_asset(asset) && m.owned.note.amount >= amount;
        let mut there: Vec<Mine> = self.mine(keys, scope).into_iter().filter(enough).collect();
        if there.is_empty() {
            return Err(format!("no unspent note of this wallet has {}", of_asset(asset, amount)));
        }
        there.retain(|m| sets.is_none_or(|s| s.takes(m.at, &m.owned.note.commitment())));
        let least = there.into_iter().min_by_key(|m| (avoid.iter().any(|n| n.0 == m.nullifier), m.owned.note.amount, m.at));
        least.ok_or_else(|| "the notes of this wallet that have as much are not in the venue's clean set, or are in its bad one".into())
    }

    pub fn tree(&self) -> Option<SparsePool5Tree> {
        let mut t = SparsePool5Tree::new(POOL5_QUAD_DEPTH)?;
        self.leaves.iter().try_for_each(|l| t.insert(l.0).map(drop))?;
        Some(t)
    }

    fn about(&self, me: &[u8; 32]) -> [Effect; 2] {
        [info("Shielded account", account(&solana_key(&self.account.0), me)), self.profile.effect()]
    }
}

impl Shielded {
    /// The address of the account of notes, as the ledger's key.
    pub fn place(&self) -> Root {
        short(&self.account.0)
    }

    /// The payment of `out` lamports of a note in the ledger's transaction `tx`, of which `effects` say what it is for. It goes to no venue that asks for a credential.
    pub fn pay(&self, out: u64, tx: &Root, title: &'static str, mut effects: Vec<Effect>, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let at = self.scope(pins)?;
        let binding = pay_binding(&at, tx, out);
        let mine = self.pick(keys, &at, 0, out, &[], None)?;
        let (change, change_record) = Fresh { keys, of: [&mine.nullifier, &binding, &[]] }.change(0, mine.owned.note.amount - out)?;
        let made = exit_notes(&mine.owned, out, change).ok_or("more than the note has")?;
        let tree = self.tree().ok_or("the account's notes are no tree")?;
        let spending = Spending::new(at, binding, &mine.owned, mine.at, &tree, made, out).ok_or("the note is not in the tree")?;
        effects.push(spends(0, &mine, out));
        effects.extend(self.about(&me.public_key.0));
        let public = Public { offer: None, until: None, payout: None, change: change_record, nullifier: Hex(mine.nullifier), root: Hex(spending.root) };
        Ok(Plan { title, effects, public, profile: self.profile.of(), circuit: self.key().spend_circuit(), spending, gate: None })
    }
}

/// Fresh notes back to the wallet, for one spend.
struct Fresh<'a> {
    keys: &'a NoteKeys,
    of: [&'a [u8]; 3],
}

impl Fresh<'_> {
    fn bytes(&self, what: &[u8]) -> [u8; 32] {
        self.keys.secret(what, &self.of)
    }

    fn address(&self, what: &[u8]) -> dsig_realcrypto::mlkem_diversified::Address {
        self.keys.at(u64::from_le_bytes(self.bytes(&[what, b"/address"].concat())[..8].try_into().expect("8 bytes")))
    }

    /// The owner and the salt of the change, and its record. There is one also when nothing is left: everybody sees which notes have a record.
    fn change(&self, asset: u64, left: u64) -> Result<(([u8; 32], [u8; 24]), Option<Record>), String> {
        let (note, record) = pay_to(&self.address(b"change"), asset, left, &self.bytes(b"change"))?;
        Ok(((note.owner_root, note.salt), Some(record.into())))
    }
}

/// The sets that the venue of `gate` holds the note against, if there are any.
fn sets_of(gate: &Option<Gate>) -> Result<Option<&Sets>, String> {
    Ok(gate.as_ref().map(Gate::sets).transpose()?.flatten())
}

/// What the venue gets beside the spend. What that says of the user is added to `effects`.
fn gated(gate: &Option<Gate>, effects: &mut Vec<Effect>) -> Result<Option<Gated>, String> {
    let mut g = gate.as_ref().map(Gate::read).transpose()?;
    effects.extend(g.iter_mut().flat_map(|g| std::mem::take(&mut g.effects)));
    Ok(g)
}

fn spends(asset: u64, m: &Mine, gone: u64) -> Effect {
    let (has, left) = (m.owned.note.amount, m.owned.note.amount - gone);
    let back = if left == 0 { "nothing is left of it".into() } else { format!("{} comes back to a new address of this wallet", of_asset(asset, left)) };
    info("Spends", format!("a note of {}; {back}", of_asset(asset, has)))
}

impl Swap {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let (give, want) = if self.sell { (self.of.asset.0, 0) } else { (0, self.of.asset.0) };
        if self.amount.0 == 0 || self.amount.0 >= LIMIT || self.of.asset.0 == 0 {
            return Err("an offer of nothing, of more than a ledger holds, or of lamports for lamports".into());
        }
        if self.least.0 == 0 {
            return Err("an offer without a limit takes any price".into());
        }
        let at = self.of.scope(pins)?;
        let binding = swap_binding(&at, &self.of.key().digest(), self.until.0);
        let mine = self.of.pick(keys, &at, give, self.amount.0, self.avoid.as_deref().unwrap_or(&[]), sets_of(&self.gate)?)?;
        let terms = [&[self.sell as u8][..], &self.amount.0.to_le_bytes(), &self.least.0.to_le_bytes(), self.to.as_ref().map_or(&[], |t| &t.0)].concat();
        let fresh = Fresh { keys, of: [&mine.nullifier, &binding, &terms] };
        let payee = self.to.as_ref().map_or_else(|| Ok(fresh.address(b"payout")), |t| address(&t.0))?;
        let (payout, record) = pay_to(&payee, want, self.least.0, &fresh.bytes(b"payout")).map_err(|_| "the payee has no payment address")?;
        let offer = Offer::to(&payout, self.sell, self.amount.0, self.least.0);
        let (change, change_record) = fresh.change(give, mine.owned.note.amount - self.amount.0)?;
        let made = intent_notes(self.of.asset.0, &mine.owned, &offer, change).ok_or("more than the note has")?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = Spending::new(at, binding, &mine.owned, mine.at, &tree, made, 0).ok_or("the note is not in the tree")?;
        let mut effects = vec![
            effect(Level::Pay, "Gives", format!("{}, of a shielded note", of_asset(give, self.amount.0))),
            effect(Level::Receive, "For at least", format!("{}, as a new shielded note", of_asset(want, self.least.0))),
            match &self.to {
                None => info("Paid to", "a new address of this wallet"),
                Some(t) => danger("Paid to somebody else", format!("the payment address {}, of owner {}", hex(&digest50(b"solana2-wallet/address/v1", &[&t.0])[..16]), hex(&payout.owner_root))),
            },
            spends(give, &mine, self.amount.0),
            info("If the price does not reach the limit", format!("the note stays yours and the offer waits, until slot {}. It may be filled in part, and then the rest comes back", self.until.0)),
            info("Fee", "none for the offer. The rate it is paid at has the pool's fee and the batch's in it; the limit holds after both"),
            warn("Who learns the terms", "this site and the nodes that make and check the batch. The ledger shows neither the terms nor which note paid, and that an offer waits without saying whose"),
        ];
        let gate = gated(&self.gate, &mut effects)?;
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public {
            offer: Some(Terms {
                sell: offer.sell, amount: Num(offer.amount), least: Num(offer.least), owner: Hex(offer.owner), salt_in: Hex(offer.salt_in), salt_out: Hex(offer.salt_out),
            }),
            until: Some(self.until), payout: Some(record.into()), change: change_record, nullifier: Hex(mine.nullifier), root: Hex(spending.root),
        };
        Ok(Plan { title: "Swap a shielded note", effects, public, profile: self.of.profile.of(), circuit: self.of.key().spend_circuit(), spending, gate })
    }
}

impl Renew {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let at = self.of.scope(pins)?;
        let binding = renew_binding(&at);
        let mine = self.of.mine(keys, &at).into_iter().find(|m| m.nullifier == self.nullifier.0 && !m.spent);
        let mine = mine.ok_or("no unspent note of this wallet has that nullifier: the offer was filled, or taken back before")?;
        if sets_of(&self.gate)?.is_some_and(|s| !s.takes(mine.at, &mine.owned.note.commitment())) {
            return Err("the offer's note is not in the venue's clean set, or is in its bad one".into());
        }
        let asset = [0, self.of.asset.0].into_iter().find(|a| note_asset(*a) == mine.owned.note.asset_id).ok_or("a note of another asset")?;
        let fresh = Fresh { keys, of: [&mine.nullifier, &binding, &[]] };
        let has = mine.owned.note.amount;
        let (keep, kept) = fresh.change(asset, has)?;
        let rest = (keep.0, fresh.bytes(b"rest")[..24].try_into().expect("24 bytes"));
        let made = renew_notes(&mine.owned, has, keep, rest).ok_or("more than the note has")?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = Spending::new(at, binding, &mine.owned, mine.at, &tree, made, 0).ok_or("the note is not in the tree")?;
        let mut effects = vec![
            effect(Level::Receive, "Takes back", format!("{}, to a new address of this wallet", of_asset(asset, has))),
            info("The offer", "no batch can fill it after this"),
            info("Fee", "none"),
        ];
        let gate = gated(&self.gate, &mut effects)?;
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public { offer: None, until: None, payout: None, change: kept, nullifier: Hex(mine.nullifier), root: Hex(spending.root) };
        Ok(Plan { title: "Take back an offer", effects, public, profile: self.of.profile.of(), circuit: self.of.key().spend_circuit(), spending, gate })
    }
}

impl Exit {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let out = self.lamports.0.checked_add(self.fee.0).filter(|n| self.lamports.0 != 0 && *n < LIMIT).ok_or("an exit of nothing, or of more than a ledger holds")?;
        let at = self.of.scope(pins)?;
        let binding = exit_binding(&at, &short(&self.to.0), self.lamports.0, self.fee.0);
        let mine = self.of.pick(keys, &at, 0, out, &[], sets_of(&self.gate)?)?;
        let (change, change_record) = Fresh { keys, of: [&mine.nullifier, &binding, &[]] }.change(0, mine.owned.note.amount - out)?;
        let made = exit_notes(&mine.owned, out, change).ok_or("more than the note has")?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = Spending::new(at, binding, &mine.owned, mine.at, &tree, made, out).ok_or("the note is not in the tree")?;
        let mut effects = vec![
            effect(Level::Pay, "Leaves to L1", format!("{} to {}", sol(self.lamports.0), account(&solana_key(&self.to.0), &me.public_key.0))),
            effect(Level::Pay, "Fee", sol(self.fee.0)),
            spends(0, &mine, out),
            warn("Everybody sees", "the amount and the address, but not which note it was"),
        ];
        let gate = gated(&self.gate, &mut effects)?;
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public { offer: None, until: None, payout: None, change: change_record, nullifier: Hex(mine.nullifier), root: Hex(spending.root) };
        Ok(Plan { title: "Take a shielded note out", effects, public, profile: self.of.profile.of(), circuit: self.of.key().spend_circuit(), spending, gate })
    }
}
