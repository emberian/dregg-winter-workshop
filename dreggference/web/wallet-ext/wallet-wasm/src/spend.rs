// SPDX-License-Identifier: AGPL-3.0-or-later
//! Spends of shielded notes: an order of a flow curve, which is encrypted and escrows what it gives, the renewal that takes back the note of one that
//! waits, and an exit to an address on L1.
//!
//! **The page does not say which note.** It gives the account as everybody sees it: all commitments, all nullifiers, all payments. The
//! wallet finds its own notes among them, takes the least that is enough, and makes the tree and the root itself.
//!
//! **What is shown is what is proved.** [`Swap::flow`] makes the whole statement from the fields it shows: the notes the spend makes, the
//! account, the last slot. [`crate::keys::Keys::authorize`] makes the same plan again and hands its [`Job`] to the prover on this
//! device. The page gets the proof, the terms it asked for, and of the note that was spent its nullifier. (A site that the
//! user lets see the wallet's notes sees which one becomes spent.)
//!
//! Salts and addresses are drawn from the spend key and the request, so one request has one reading, and only this wallet can link
//! them. What comes back is paid to new addresses of the wallet by records it can find again by scanning.

use dreggference_wire::pool5::SparsePool5Tree;
use dsig_binfield::BinZkProfile;
use crate::engine::flow_curve::{FlowEpochKey, FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
use crate::engine::flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap, clearing_fee};
use dsig_field::keccak::digest50_framed as digest50;
use zeroize::Zeroizing;
use std::{cell::RefCell, rc::Rc};

use crate::engine::shielded_note::{
    CONSOLIDATE_MAX_INPUTS, ConsolidateJob, Consolidating, Job, Owned, PROFILES, SPEND_KEY_SBF, ShieldedKey, Spending, WayOut,
    Offer, FlowOrderCrowd, asset_of_note, intent_notes_from_total, swap_binding, consolidate_binding, exit_binding, exit_notes_from_total, exit_notes_of_from_total, flow_order_binding_with, flow_order_notes_from_total, note_asset, pay_binding, pay_to, renew_binding, renew_notes_from_total, scope, seal_flow_amount,
};
use crate::engine::step::{Root, short};
use crate::engine::{Digest, solana_key};
use crate::intent::{Effect, Level, Pins, danger, effect, info, of_asset, pinned, warn};
use crate::json::{Bytes, Hex, Json, Num, Read, Value, hex};
use crate::keys::Account;
use crate::notes::{NoteKeys, Record, address};
use crate::solana::{account, sol};

/// Amounts of a step ledger are below this (`step::LIMIT`).
const LIMIT: u64 = 1 << 62;
/// Must stay in sync with `NEED_TWO_NOTES` in `dreggference/web/wallet-ext/src/ledger.ts`.
const NEED_TWO_NOTES: &str = "need at least 2 unspent notes of this asset to merge";
/// Maximum single-order lot count admissible by `PanZk.Pool.FlowOrderAdmission` (`flow_admit::FLOW_ADMIT_MAX_LOTS`).
const FLOW_ADMIT_MAX_LOTS: u64 = 1 << 30;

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
    pub told struct AtTheEnd {
        verifier: Hex<32>,
        key: Hex<32>,
        tier: Num,
        /// That program checks every spend, and not only one of a note that leaves at the end: the network settles by proofs.
        legs: bool,
    }
}

record! {
    /// A shielded account as anybody sees it.
    #[derive(Clone, Debug)]
    pub told struct Shielded {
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
        /// Where the node has not every record that there was (`recordsWhole`), a note of this wallet can be missing here, and another node may have it: the page says so.
        records: Vec<Record>,
    }
}

record! {
    /// The pinned market's epoch key and price ladder. A user may authorize the receiving node to collect.
    #[derive(Clone, Debug)]
    pub struct FlowMarket {
        pub epoch_key: Bytes,
        pub keeper: String,
        pub base: Num,
        pub step: Num,
        pub size: Num,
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
        /// Disclose to a keeper for a vault which follows every leg in the clearing batch.
        use_keeper: Option<bool>,
        /// Separate consent to give the receiving node a deferred collection job.
        collect_for_me: Option<bool>,
        /// Owner's explicit consent to trade now even with fewer than 3 non-public orders.
        trade_now: Option<bool>,
        /// Request a recursive spend child inside SSQFLOW2. The admission keeps its own profile.
        recursive_spend: Option<bool>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub told struct PendingFlow {
        escrow_cm: Hex<32>,
        tick: u8,
        price: Num,
        size: Num,
        k_buy: Num,
        k_sell: Num,
    }
}

record! {
    /// Public opening of the pending orders under the same certified account as the nullifier ladder.
    #[derive(Clone, Debug)]
    pub struct PendingProof {
        account: crate::node::Account,
        package: Bytes,
        notes: Bytes,
        base: Hex<50>,
        entries: Vec<PendingFlow>,
    }
}

impl PendingProof {
    fn check(&self, pins: &Pins, of: &Shielded, escrow: [u8; 32], clear: &FlowClear) -> Result<Hex<50>, String> {
        use crate::engine::shielded_note::{nullifiers_commitment_of_shown, pending_growing, pending_leaf, words};
        if self.account.at() != of.account.0 {
            return Err("The clearing is for another account.".into());
        }
        let anchor = pinned(pins.anchor, "committee")?;
        if crate::light::anchor(&anchor.0)?.instance != pinned(pins.vault, "vault")? {
            return Err("The clearing is for another vault.".into());
        }
        let account = self.account.verify(&anchor.0, &self.package.0, None, None)?;
        if account.under.as_ref().map(|x| x.0.as_slice()) != Some(&of.key().digest()[..32]) {
            return Err("Another shielded account key.".into());
        }
        if SYNC.with_borrow(|cache| cache.seen.iter().any(|(a, k, seq)| *a == anchor && *k == of.account && *seq > account.seq.0)) {
            return Err("The clearing predates the last verified notes.".into());
        }
        let root = account.commitment.ok_or("No certified shielded account commitment.")?;
        let nfs = nullifiers_commitment_of_shown(&self.notes.0, &words(root.0.first_chunk().unwrap()))
            .ok_or("The node did not open the certified account.")?;
        let mut leaves = Vec::with_capacity(self.entries.len());
        let mut last = [0; 32];
        let mut found = false;
        for entry in &self.entries {
            let terms = FlowClear { tick: entry.tick, price: entry.price.0, size: entry.size.0, k_buy: entry.k_buy.0, k_sell: entry.k_sell.0 };
            if entry.escrow_cm.0 <= last || !terms.well_formed() {
                return Err("Invalid pending order list.".into());
            }
            last = entry.escrow_cm.0;
            found |= last == escrow && terms == *clear;
            leaves.push(pending_leaf(&last, &terms.to_bytes()));
        }
        let growing = pending_growing(&self.base.0, &leaves);
        if !found || !self.notes.0.starts_with(&growing) {
            return Err("The certified account has no matching pending payout.".into());
        }
        Ladder::starting(0).absorb(&[of.spent.iter().map(|nf| nf.0).collect()], &nfs)?;
        // Per-leg accounts carry no rounding reserve. Recompute the
        // frontier before relying on a change or an absent credit.
        if of.key().on_l1() && receipt::base(of, [0; 2]) != Some(self.base.0) {
            return Err("The leaves differ from the certified account.".into());
        }
        Ok(root)
    }
}

record! {
    /// Owner self-settlement of a cleared keeperless flow-curve order (`PanZk.Pool.FlowSelfSettle`).
    #[derive(Clone, Debug)]
    pub struct SelfSettle {
        of: Shielded,
        pending: PendingProof,
        /// Primary input nullifier of the submitted flow order (and optional second nullifier for 2-input spends).
        nullifier: Hex<32>,
        second_nullifier: Option<Hex<32>>,
        sell: bool,
        amount: Num,
        least: Num,
        until: Num,
        to: Option<Bytes>,
        /// Public clearing parameters from `/state`'s `pendingFlowSettles`.
        tick: Num,
        price: Num,
        size: Num,
        k_buy: Num,
        k_sell: Num,
    }
}

record! {
    /// What is returned beside the `FlowSelfSettle` proof for `POST /flow-settle`.
    #[derive(Clone, Debug)]
    pub struct SelfSettlePublic {
        pub escrow_cm: Hex<32>,
        pub money_record: Record,
        pub goods_record: Record,
    }
}

record! {
    /// Take back an offer that was not filled, or merge two unspent notes of the same asset
    /// into one fresh note (`2-in / 3-out Pool5Spend`, settling on L1 via `Op::Renew`).
    #[derive(Clone, Debug)]
    pub struct Renew {
        of: Shielded,
        nullifier: Option<Hex<32>>,
        second_nullifier: Option<Hex<32>>,
        asset: Option<Num>,
        avoid: Option<Vec<Hex<32>>>,
    }
}

record! {
    /// Pay somebody a private note: a renewal whose first note is theirs. Nobody but the two sees who pays whom, or how much; everybody sees that some notes were renewed.
    #[derive(Clone, Debug)]
    pub struct Pay {
        of: Shielded,
        /// Asset identifier. Omitted for a payment in lamports.
        asset: Option<Num>,
        /// The payee's payment address, as the record of a name has it under `/pay`.
        to: Bytes,
        /// The name that the page looked it up by.
        name: Option<String>,
        lamports: Num,
        /// Nullifiers of notes that wait in an offer, which are spent last.
        avoid: Option<Vec<Hex<32>>>,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct Exit {
        of: Shielded,
        to: Hex<32>,
        lamports: Num,
        fee: Num,
        /// Nullifiers of notes tied to pending offers; avoided when free notes cover the exit.
        avoid: Option<Vec<Hex<32>>>,
    }
}

record! {
    /// Merge 2 to 8 fragmented shielded notes of `asset` into 1 fresh standard note of this wallet.
    #[derive(Clone, Debug)]
    pub struct Consolidate {
        of: Shielded,
        asset: Num,
        /// Nullifiers of notes tied to pending offers; skipped when selecting dust notes to consolidate.
        avoid: Option<Vec<Hex<32>>>,
        /// Optional cap on how many notes to merge (`2..=8`, default `8`).
        max_notes: Option<usize>,
    }
}

record! {
    /// What is left beside an `8-to-1` consolidation proof.
    #[derive(Clone, Debug)]
    pub struct ConsolidatePublic {
        kept: Record,
        nullifiers: Vec<Hex<32>>,
        root: Hex<32>,
        amount: Num,
        asset: Num,
        count: usize,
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
    #[derive(Debug)]
    pub struct BucketBatch {
        anchor: Hex<{ crate::light::ANCHOR_BYTES }>,
        account: crate::node::Account,
        first: Num,
        from: Num,
        epoch: Num,
        buckets: Vec<Vec<Hex<32>>>,
        notes: Bytes,
    }
}

type Ladder = crate::engine::global_nullifiers::GlobalSync;
type NetworkAnchor = Hex<{ crate::light::ANCHOR_BYTES }>;
/// The newest certified state read for each `(anchor, address)`, kept beside the one reusable ladder.
/// Switching accounts or networks replaces only the ladder; every seen `(anchor, address)` keeps its
/// high-water sequence, and an answer that does not fit takes only the matching ladder away.
struct SyncCache {
    seen: Vec<(NetworkAnchor, Hex<32>, u64)>,
    ladder: Option<(NetworkAnchor, Hex<32>, Ladder)>,
}
thread_local! { static SYNC: RefCell<SyncCache> = const { RefCell::new(SyncCache { seen: Vec::new(), ladder: None }) }; }

pub fn bucket_cursor(anchor: &NetworkAnchor, address: &Hex<32>) -> Num {
    SYNC.with_borrow(|s| Num(s.ladder.as_ref().filter(|(a, p, _)| a == anchor && p == address).map_or(0, |(_, _, l)| l.from())))
}

impl BucketBatch {
    pub fn checked_holdings(self, package: &[u8], mut holdings: Vec<Holding>, scope: &Hex<32>, keys: &NoteKeys) -> Result<Vec<Holding>, String> {
        use crate::engine::shielded_note::{nullifiers_commitment_of_shown, words};
        let account = self.account.verify(&self.anchor.0, package, None, None)?;
        let root = account.commitment.ok_or("No certified shielded account commitment.")?;
        let state = nullifiers_commitment_of_shown(&self.notes.0, &words(root.0.first_chunk().unwrap()))
            .ok_or("The bucket commitment does not match the certified account.")?;
        let address = Hex(self.account.at());
        let buckets: Vec<_> = self.buckets.into_iter().map(|b| b.into_iter().map(|v| v.0).collect()).collect();
        if self.from.0.checked_add(buckets.len() as u64).and_then(|n| n.checked_sub(1)) != Some(self.epoch.0) || self.epoch.0 == u64::MAX {
            return Err("Invalid epoch range.".into());
        }
        SYNC.with_borrow_mut(|cache| {
            let slot = cache.seen.iter_mut().find(|(a, p, _)| *a == self.anchor && *p == address);
            if slot.as_ref().is_some_and(|(_, _, seq)| account.seq.0 < *seq) {
                return Err("The node shows an older state of the notes than this wallet has seen.".into());
            }
            let kept = cache.ladder.take_if(|(a, p, _)| *a == self.anchor && *p == address).map(|(_, _, l)| l);
            let absorb = |mut ladder: Ladder| -> Result<Ladder, String> {
                if self.from.0 != ladder.from() { return Err("Stale nullifier checkpoint.".into()); }
                ladder.absorb(&buckets, &state)?;
                Ok(ladder)
            };
            let first = || absorb(Ladder::starting(self.first.0));
            // The commitment binds the order of the spends and not the borders of epochs, so a node that drew a border
            // elsewhere is read again from the first epoch: here if this batch starts there, else by the caller,
            // whom `bucket_cursor` then tells 0.
            let read = match kept {
                Some(ladder) => absorb(ladder).or_else(|e| if self.from.0 == self.first.0 { first() } else { Err(e) }),
                None => first(),
            };
            let ladder = read?;
            for h in &mut holdings {
                h.spent = !ladder.has_history_for_key(&keys.nullifier(&h.commitment.0, h.leaf_index.0, &scope.0));
            }
            match slot {
                Some((_, _, seq)) => *seq = account.seq.0,
                None => cache.seen.push((self.anchor, address, account.seq.0)),
            }
            cache.ladder = Some((self.anchor, address, ladder));
            Ok(holdings)
        })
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
    /// What is left beside the proof. An order's ciphertext and capability go to its keeper with it; the records are for the ledger to publish.
    #[derive(Clone, Debug)]
    pub struct Public {
        offer: Option<Terms>,
        flow_ciphertext: Option<Bytes>,
        /// For the wallet's local receipt check only. Never post this with the order.
        clearing_fee: Option<Num>,
        keeper_cap: Option<Bytes>,
        venue_id: Option<Hex<32>>,
        until: Option<Num>,
        /// Owner-bound crowd choice when explicitly allowing a batch with fewer than 3 non-public orders.
        crowd: Option<String>,
        /// The record of what the order is paid. Its commitment is the escrow's until the order clears.
        payout: Option<Record>,
        change: Option<Record>,
        nullifier: Hex<32>,
        second_nullifier: Option<Hex<32>>,
        root: Hex<32>,
        /// Of an order for a payment on another chain, what its lamports are locked under.
        pub locked: Option<crate::outbound::Locked>,
    }
}

struct FlowJobMeta {
    recursive: bool,
    cap: KeeperFillCap,
    enc_seed: Zeroizing<[u8; 32]>,
    epoch_key: Bytes,
    until: u64,
    money: [u8; 32],
    goods: [u8; 32],
    ladder: FlowLadder,
    most: u64,
}

/// A spend read, before it is approved.
pub struct Plan {
    pub title: &'static str,
    pub effects: Vec<Effect>,
    pub public: Public,
    profile: BinZkProfile,
    circuit: Digest,
    spending: Spending,
    masp_renew: bool,
    flow: Option<FlowJobMeta>,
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
        let nf0 = s.nullifier();
        let out_bytes = s.out.to_le_bytes();
        let prof = [self.profile as u8];
        let asked = self.asked();
        match s.second_nullifier() {
            None => digest50(b"solana2-wallet.spend/v1", &[&s.scope, &s.binding, &s.root, &nf0, made.as_flattened(), &out_bytes, &prof, &asked]),
            Some(nf1) => digest50(b"solana2-wallet.spend/v1", &[&s.scope, &s.binding, &s.root, &nf0, made.as_flattened(), &out_bytes, &prof, &asked, &nf1]),
        }
    }

    /// Who can read the order, where the spend is of one.
    fn asked(&self) -> Vec<u8> {
        let mut asked = Vec::new();
        if self.masp_renew { asked.extend_from_slice(b"MASP"); }
        // A change in who can read the order always requires fresh approval.
        if let Some(flow) = &self.flow {
            if flow.recursive { asked.extend_from_slice(b"SSQZKU1P"); }
            asked.push(u8::from(self.public.keeper_cap.is_some()));
            asked.extend_from_slice(&self.circuit);
        }
        asked
    }

    /// The job for the prover on this device, and what the page gets beside its answer. `None` for parameters that no prover here has.
    pub fn job(self, seed: [u8; 32]) -> Option<(Zeroizing<Vec<u8>>, Public)> {
        let spend = Job { profile: self.profile, seed, circuit: self.circuit, spending: self.spending };
        let mut bytes = spend.to_bytes()?;
        if self.masp_renew {
            // The machine prover takes the same witness with a fixed profile.
            let tag = if spend.spending.second.is_some() { b"SSQZKU12" } else { b"SSQZKU11" };
            bytes[..8].copy_from_slice(tag);
            bytes.remove(8);
        }
        // Only in SSQFLOW2: reserve the high bit of the nested profile byte
        // for the recursive receiver. Ordinary orders keep their exact bytes.
        if self.flow.as_ref().is_some_and(|f| f.recursive) {
            bytes[8] |= 0x80;
        }
        let bytes = match self.flow {
            None => bytes,
            Some(f) => f.cap.admit_spend_job(f.money, f.goods, f.ladder, f.most, f.until, &f.enc_seed, &f.epoch_key.0, &bytes)?,
        };
        Some((bytes, self.public))
    }
}

/// A keeperless owner self-settlement read, before it is approved.
pub struct SelfSettlePlan {
    pub title: &'static str,
    pub effects: Vec<Effect>,
    pub public: SelfSettlePublic,
    // SSQSELF1 uses the high bit of the profile index for a proof
    // checked on Solana. Approve exactly the byte sent to the worker.
    profile_idx: u8,
    predecessor: Hex<50>,
    scope: [u8; 32],
    money: [u8; 32],
    goods: [u8; 32],
    clear: FlowClear,
    cap: KeeperFillCap,
}

impl SelfSettlePlan {
    pub fn shown(&self) -> Digest {
        digest50(
            b"solana2-wallet.flow-self-settle/v2",
            &[
                &self.scope,
                &self.predecessor.0,
                &self.public.escrow_cm.0,
                &self.public.money_record.commitment.0,
                &self.public.goods_record.commitment.0,
                &self.clear.to_bytes(),
                &[self.profile_idx],
            ],
        )
    }

    pub fn job(self, seed: [u8; 32]) -> Option<(Zeroizing<Vec<u8>>, SelfSettlePublic)> {
        let bytes = self.cap.self_settle_job(self.profile_idx, &seed, &self.scope, &self.money, &self.goods, &self.clear);
        Some((bytes, self.public))
    }
}

/// An `8-to-1` dust consolidation read, before it is approved.
pub struct ConsolidatePlan {
    pub title: &'static str,
    pub effects: Vec<Effect>,
    pub public: ConsolidatePublic,
    profile: BinZkProfile,
    circuit: Digest,
    consolidating: Consolidating,
}

impl ConsolidatePlan {
    /// The digest of the consolidation statement to be proved.
    pub fn shown(&self) -> Digest {
        let c = &self.consolidating;
        let nfs = c.nullifiers();
        let out_cm = c.out_note().map(|n| n.commitment()).unwrap_or([0; 32]);
        digest50(
            b"solana2-wallet.consolidate/v1",
            &[&c.scope, &c.binding, &c.root, nfs.as_flattened(), &out_cm, &[self.profile as u8]],
        )
    }

    /// The job for `prover.wasm` and the public metadata returned to the page.
    pub fn job(self, seed: [u8; 32]) -> Option<(Zeroizing<Vec<u8>>, ConsolidatePublic)> {
        let job = ConsolidateJob {
            profile: self.profile,
            seed,
            circuit: self.circuit,
            consolidating: self.consolidating,
        };
        Some((job.to_bytes()?, self.public))
    }
}

/// One of the wallet's notes, where it is, and its nullifier.
#[derive(Clone)]
pub struct Mine {
    pub owned: Owned,
    pub at: u32,
    pub nullifier: [u8; 32],
    pub spent: bool,
}

/// One or two unspent notes selected to fund a `Pool5Spend` (`2-in / 3-out`).
struct Pick {
    first: Mine,
    second: Option<Mine>,
}

impl Pick {
    fn total(&self) -> Result<u64, String> {
        match &self.second {
            None => Ok(self.first.owned.note.amount),
            Some(sec) => self.first.owned.note.amount.checked_add(sec.owned.note.amount).ok_or_else(|| "selected notes overflow".into()),
        }
    }

    fn second_nullifier(&self) -> Option<Hex<32>> {
        self.second.as_ref().map(|sec| Hex(sec.nullifier))
    }

    fn spending(
        &self,
        scope: [u8; 32],
        binding: [u8; 32],
        tree: &SparsePool5Tree,
        made: [dreggference_wire::pool5::DrgPool5Note; 3],
        out: u64,
    ) -> Result<Spending, String> {
        let s = Spending::new(scope, binding, &self.first.owned, self.first.at, tree, made, out)
            .ok_or("the note is not in the tree")?;
        match &self.second {
            None => Ok(s),
            Some(sec) => s.with_second(&sec.owned, sec.at, tree).ok_or_else(|| "the second note is not in the tree".into()),
        }
    }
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
            out: self.exit.as_ref().map(|e| WayOut { verifier: e.verifier.0, key: SPEND_KEY_SBF, tier: u8::try_from(e.tier.0).unwrap_or(0), legs: e.legs }),
        }
    }

    pub fn scope(&self, pins: &Pins) -> Result<[u8; 32], String> {
        Ok(scope(&short(&pinned(pins.instance, "instance name")?.0), &short(&self.account.0)))
    }

    pub fn mine(&self, keys: &NoteKeys, scope: &[u8; 32]) -> Vec<Mine> {
        keys.discover(scope, Some(self.asset.0), &self.leaves, &self.spent, &self.records, [0; 3], None).expect("full history").1
    }

    /// Null requests a complete snapshot, e.g. after locking and reopening.
    pub fn sync_records(&self, pins: &Pins, keys: &NoteKeys, from: [usize; 3], prefix: Option<Hex<32>>)
        -> Result<Option<(Hex<32>, (Vec<Holding>, Hex<32>))>, String>
    {
        let scope = self.scope(pins)?;
        Ok(keys.discover(&scope, Some(self.asset.0), &self.leaves, &self.spent, &self.records, from, prefix)
            .map(|(digest, mine)| (digest, (self.show(mine), Hex(scope)))))
    }

    pub fn holdings(&self, pins: &Pins, keys: &NoteKeys) -> Result<Vec<Holding>, String> {
        Ok(self.holdings_with_scope(pins, keys)?.0)
    }

    pub fn holdings_with_scope(&self, pins: &Pins, keys: &NoteKeys) -> Result<(Vec<Holding>, Hex<32>), String> {
        let scope = self.scope(pins)?;
        Ok((self.show(self.mine(keys, &scope)), Hex(scope)))
    }

    fn show(&self, mine: Vec<Mine>) -> Vec<Holding> {
        let key = self.key();
        let of = |id: &[u8; 32]| asset_of_note(id).filter(|&a| key.allows_asset(a));
        mine.into_iter().filter_map(|m| Some(Holding {
            commitment: Hex(m.owned.note.commitment()), leaf_index: Num(m.at.into()), asset: Num(of(&m.owned.note.asset_id)?), amount: Num(m.owned.note.amount), spent: m.spent,
        })).collect()
    }

    /// The least single note of this wallet that has `amount` of `asset`;
    /// if no single note suffices, the minimal-sum pair of distinct unspent notes (`2-input Pool5Spend`).
    fn pick(&self, keys: &NoteKeys, scope: &[u8; 32], asset: u64, amount: u64, avoid: &[Hex<32>]) -> Result<Pick, String> {
        let eligible: Vec<Mine> = self
            .mine(keys, scope)
            .into_iter()
            .filter(|m| !m.spent && m.owned.note.asset_id == note_asset(asset))
            .collect();
        let is_avoid = |m: &Mine| avoid.iter().any(|n| n.0 == m.nullifier);
        let free: Vec<Mine> = eligible.iter().filter(|m| !is_avoid(m)).cloned().collect();
        let find_pair = |pool: &[Mine]| -> Option<Pick> {
            let mut best: Option<((usize, u64, u32, u32), usize, usize)> = None;
            for i in 0..pool.len() {
                for j in (i + 1)..pool.len() {
                    if pool[i].at == pool[j].at {
                        continue;
                    }
                    let Some(sum) = pool[i].owned.note.amount.checked_add(pool[j].owned.note.amount) else { continue };
                    if sum < amount {
                        continue;
                    }
                    let avoid_cnt = usize::from(is_avoid(&pool[i])) + usize::from(is_avoid(&pool[j]));
                    let key = (avoid_cnt, sum, pool[i].at.min(pool[j].at), pool[i].at.max(pool[j].at));
                    if best.as_ref().is_none_or(|b| key < b.0) {
                        best = Some((key, i, j));
                    }
                }
            }
            best.map(|(_, i, j)| Pick { first: pool[i].clone(), second: Some(pool[j].clone()) })
        };
        let fragmented = |count: usize, sum: u128| -> String {
            let held = u64::try_from(sum).unwrap_or(u64::MAX);
            format!(
                "your wallet holds {} across {} unspent notes, but no 1 or 2 notes cover {}; {}",
                of_asset(asset, held),
                count,
                of_asset(asset, amount),
                if self.key().on_l1() {
                    "merge notes first"
                } else {
                    "consolidate up to 8 notes first"
                },
            )
        };

        // 1. Prefer 1 or 2 free notes (not tied to an open order). If 3+ free notes cover `amount`
        //    but no 1 or 2 do, report fragmentation so the wallet merges free notes rather than
        //    reusing an open-order note.
        if let Some(single) = free.iter().filter(|m| m.owned.note.amount >= amount).min_by_key(|m| (m.owned.note.amount, m.at)).cloned() {
            return Ok(Pick { first: single, second: None });
        }
        if let Some(pair) = find_pair(&free) {
            return Ok(pair);
        }
        let free_sum: u128 = free.iter().map(|m| u128::from(m.owned.note.amount)).sum();
        if free_sum >= u128::from(amount) {
            return Err(fragmented(free.len(), free_sum));
        }

        // 2. Only when free notes cannot cover `amount`, consider all eligible notes (including `avoid`).
        if let Some(single) = eligible
            .iter()
            .filter(|m| m.owned.note.amount >= amount)
            .min_by_key(|m| (is_avoid(m), m.owned.note.amount, m.at))
            .cloned()
        {
            return Ok(Pick { first: single, second: None });
        }
        if let Some(pair) = find_pair(&eligible) {
            return Ok(pair);
        }

        // 3. Diagnose fragmentation (3+ eligible notes sum to >= amount) vs insufficient balance.
        let eligible_sum: u128 = eligible.iter().map(|m| u128::from(m.owned.note.amount)).sum();
        if eligible_sum >= u128::from(amount) {
            return Err(fragmented(eligible.len(), eligible_sum));
        }
        Err(format!("no unspent note of this wallet has {}", of_asset(asset, amount)))
    }

    pub fn tree(&self) -> Option<Rc<SparsePool5Tree>> {
        crate::notes::prefix_tree(&self.leaves, false)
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

    /// The payment of `out` lamports of one or two notes in the ledger's transaction `tx`, of which `effects` say what it is for.
    pub fn pay(&self, out: u64, tx: &Root, title: &'static str, effects: Vec<Effect>, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        self.pay_asset(0, out, tx, title, effects, pins, me, keys)
    }

    /// The payment of `out` units of ANY allowed `asset` (SOL or any MASP asset) of one or two notes in `tx`.
    #[allow(clippy::too_many_arguments)]
    pub fn pay_asset(&self, asset: u64, out: u64, tx: &Root, title: &'static str, mut effects: Vec<Effect>, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        if !self.key().allows_asset(asset) {
            return Err("an asset that this shielded account does not hold".into());
        }
        let at = self.scope(pins)?;
        let binding = pay_binding(&at, tx, out);
        let picked = self.pick(keys, &at, asset, out, &[])?;
        let total = picked.total()?;
        let fresh = Fresh::for_pick(keys, &picked, &binding, &[]);
        let (change, change_record) = fresh.change(asset, total - out)?;
        let made = exit_notes_of_from_total(picked.first.owned.note.asset_id, total, out, change).ok_or("more than the note has")?;
        let tree = self.tree().ok_or("the account's notes are no tree")?;
        let spending = picked.spending(at, binding, &tree, made, out)?;
        effects.push(spends(asset, &picked, out));
        effects.extend(self.about(&me.public_key.0));
        let public = Public {
            offer: None,
            flow_ciphertext: None, clearing_fee: None,
            keeper_cap: None,
            venue_id: None,
            until: None,
            crowd: None,
            payout: None,
            change: change_record,
            nullifier: Hex(picked.first.nullifier),
            second_nullifier: picked.second_nullifier(),
            root: Hex(spending.root), locked: None,
        };
        Ok(Plan { title, effects, public, profile: self.profile.of(), circuit: self.key().spend_circuit(), spending, masp_renew: false, flow: None })
    }
}

/// Fresh notes back to the wallet, for one spend.
struct Fresh<'a> {
    keys: &'a NoteKeys,
    of: Vec<&'a [u8]>,
}

impl<'a> Fresh<'a> {
    fn for_pick(keys: &'a NoteKeys, pick: &'a Pick, a: &'a [u8], b: &'a [u8]) -> Self {
        let mut of = vec![&pick.first.nullifier[..], a, b];
        if let Some(sec) = &pick.second {
            of.push(&sec.nullifier[..]);
        }
        Fresh { keys, of }
    }

    fn bytes(&self, what: &[u8]) -> [u8; 32] {
        self.keys.secret(what, &self.of)
    }

    fn address(&self, what: &[u8]) -> dsig_realcrypto::mlkem_diversified::Address {
        self.keys.at(u64::from_le_bytes(self.bytes(&[what, b"/address"].concat())[..8].try_into().expect("8 bytes")))
    }

    /// The owner and the salt of the change, and its record. There is one also when nothing is left: everybody sees which notes have a record.
    fn change(&self, asset: u64, left: u64) -> Result<(([u8; 32], [u8; 24]), Option<Record>), String> {
        self.paid(b"change", asset, left)
    }

    /// The same of a note of the wallet for `what`.
    fn paid(&self, what: &[u8], asset: u64, amount: u64) -> Result<(([u8; 32], [u8; 24]), Option<Record>), String> {
        let (note, record) = pay_to(&self.address(what), asset, amount, &self.bytes(what))?;
        Ok(((note.owner_root, note.salt), Some(record.into())))
    }
}

fn spends(asset: u64, p: &Pick, gone: u64) -> Effect {
    match &p.second {
        None => {
            let (has, left) = (p.first.owned.note.amount, p.first.owned.note.amount - gone);
            let back = if left == 0 { "nothing is left of it".into() } else { format!("{} comes back to a new address of this wallet", of_asset(asset, left)) };
            info("Spends", format!("a note of {}; {back}", of_asset(asset, has)))
        }
        Some(sec) => {
            let (a0, a1) = (p.first.owned.note.amount, sec.owned.note.amount);
            let has = a0 + a1;
            let left = has - gone;
            let back = if left == 0 { "nothing is left of them".into() } else { format!("{} comes back to a new address of this wallet", of_asset(asset, left)) };
            info("Spends", format!("two notes of {} and {} ({} total); {back}", of_asset(asset, a0), of_asset(asset, a1), of_asset(asset, has)))
        }
    }
}

#[path = "flow_receipt.rs"]
pub mod receipt;

impl Swap {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        if self.recursive_spend.is_some() {
            return Err("Only Flow orders have a recursive spend option.".into());
        }
        let (give, want) = if self.sell { (self.of.asset.0, 0) } else { (0, self.of.asset.0) };
        if self.amount.0 == 0 || self.amount.0 >= LIMIT || self.of.asset.0 == 0 {
            return Err("an offer of nothing, of more than a ledger holds, or of lamports for lamports".into());
        }
        if self.least.0 == 0 {
            return Err("an offer without a limit takes any price".into());
        }
        let at = self.of.scope(pins)?;
        let binding = swap_binding(&at, &self.of.key().digest(), self.until.0);
        let picked = self.of.pick(keys, &at, give, self.amount.0, self.avoid.as_deref().unwrap_or(&[]))?;
        let total = picked.total()?;
        let terms = [&[self.sell as u8][..], &self.amount.0.to_le_bytes(), &self.least.0.to_le_bytes(), self.to.as_ref().map_or(&[], |t| &t.0)].concat();
        let fresh = Fresh::for_pick(keys, &picked, &binding, &terms);
        let payee = self.to.as_ref().map_or_else(|| Ok(fresh.address(b"payout")), |t| address(&t.0))?;
        let (payout, record) = pay_to(&payee, want, self.least.0, &fresh.bytes(b"payout")).map_err(|_| "the payee has no payment address")?;
        let offer = Offer::to(&payout, self.sell, self.amount.0, self.least.0);
        let (change, change_record) = fresh.change(give, total - self.amount.0)?;
        let made = intent_notes_from_total(self.of.asset.0, picked.first.owned.note.asset_id, total, &offer, change).ok_or("more than the note has")?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = picked.spending(at, binding, &tree, made, 0)?;
        let mut effects = vec![
            effect(Level::Pay, "Gives", format!("{}, of a shielded note", of_asset(give, self.amount.0))),
            effect(Level::Receive, "For at least", format!("{}, as a new shielded note", of_asset(want, self.least.0))),
            match &self.to {
                None => info("Paid to", "a new address of this wallet"),
                Some(t) => danger("Paid to somebody else", format!("the payment address {}, of owner {}", hex(&digest50(b"solana2-wallet/address/v1", &[&t.0])[..16]), hex(&payout.owner_root))),
            },
            spends(give, &picked, self.amount.0),
            info("If the price does not reach the limit", format!("the note stays yours and the offer waits, until slot {}. It may be filled in part, and then the rest comes back", self.until.0)),
            info("Fee", "none for the offer. The rate it is paid at has the pool's fee and the batch's in it; the limit holds after both"),
            warn("Who learns the terms", "this site and the nodes that make and check the batch. The ledger shows neither the terms nor which note paid, and that an offer waits without saying whose"),
        ];
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public {
            flow_ciphertext: None, clearing_fee: None, keeper_cap: None, venue_id: None,
            offer: Some(Terms {
                sell: offer.sell, amount: Num(offer.amount), least: Num(offer.least), owner: Hex(offer.owner), salt_in: Hex(offer.salt_in), salt_out: Hex(offer.salt_out),
            }),
            until: Some(self.until), crowd: None, payout: Some(record.into()), change: change_record, nullifier: Hex(picked.first.nullifier), second_nullifier: picked.second_nullifier(), root: Hex(spending.root), locked: None,
        };
        Ok(Plan { title: "Swap a shielded note", effects, public, profile: self.of.profile.of(), circuit: self.of.key().spend_circuit(), spending, masp_renew: false, flow: None })
    }
}

/// Submission and settlement must derive the very same escrow from the approved terms.
struct FlowOrder<'a> {
    market: &'a FlowMarket,
    scope: [u8; 32],
    venue: [u8; 32],
    ladder: FlowLadder,
    give: u64,
    goods: u64,
    spec: FlowOrderSpec,
    collateral: u64,
    amount: u64,
    intent: Digest,
}

impl<'a> FlowOrder<'a> {
    fn new(pins: &'a Pins, of: &Shielded, sell: bool, amount: u64, least: u64, until: u64, to: Option<&Bytes>) -> Result<Self, String> {
        let market = pins.flow.as_ref().ok_or("No flow epoch key and settlement keeper are pinned for this network.")?;
        if let Some(exit) = of.exit.as_ref().filter(|exit| exit.legs) {
            use dsig_solana_wire::pcs::{TIER_EVERYDAY80, TIER_STANDARD128};
            let tier = match of.profile {
                Profile::Everyday80 => TIER_EVERYDAY80,
                Profile::Standard128 => TIER_STANDARD128,
            };
            if exit.key.0 != SPEND_KEY_SBF || exit.tier.0 == 0 || exit.tier.0 > u64::from(tier) {
                return Err("The vault requires another spend key or proof tier.".into());
            }
        }
        if amount == 0 || amount >= LIMIT || least >= LIMIT || of.asset.0 == 0 {
            return Err("an order of nothing, of more than a ledger holds, or of lamports for lamports".into());
        }
        if least == 0 {
            return Err("an order without a limit takes any price".into());
        }
        let ladder = FlowLadder { base: market.base.0, step: market.step.0, size: market.size.0 };
        let goods = ladder.size.checked_mul(GRAINS).filter(|&n| n != 0).ok_or("Invalid goods lot.")?;
        let (side, give, lots) = if sell {
            if !amount.is_multiple_of(goods) { return Err(format!("A sale must be a whole number of {goods}-unit lots.")); }
            (FlowSide::Sell, of.asset.0, amount / goods)
        } else { (FlowSide::Buy, 0, least.div_ceil(goods)) };
        // The approved maximum includes the fee. Reconstruct the identical net
        // escrow here both when placing the order and when collecting it.
        let fee = clearing_fee(if sell { 0 } else { lots }, of.key().on_l1()).ok_or("Flow fee overflow.")?;
        let amount = amount.checked_sub(fee).ok_or("The buy budget does not cover its clearing fee.")?;
        let fits = |t: &u8| ladder.collateral(FlowSide::Buy, *t).is_some_and(|unit| {
            let money = u128::from(unit) * u128::from(lots);
            if sell { money >= u128::from(least) } else { money <= u128::from(amount) }
        });
        let ticks = 0..128u8;
        let limit_tick = if sell { ticks.clone().find(fits) } else { ticks.rev().find(fits) }.ok_or("No tick satisfies the order's limit.")?;
        if lots == 0 || lots > FLOW_ADMIT_MAX_LOTS {
            return Err("Order lot quantity exceeds flow admission circuit limit.".into());
        }
        let spec = FlowOrderSpec { side, lot_qty: lots, limit_tick };
        let collateral = ladder.collateral(side, limit_tick).ok_or("Invalid lot collateral.")?;
        let scope = of.scope(pins)?;
        let venue: [u8; 32] = of.pool.0[..32].try_into().expect("32 bytes");
        let intent = digest50(b"solana2-wallet.flow-intent/v1", &[&scope, &venue, &market.epoch_key.0, market.keeper.as_bytes(),
            &[u8::from(sell)], &lots.to_le_bytes(), &[limit_tick], &amount.to_le_bytes(), &least.to_le_bytes(),
            &collateral.to_le_bytes(), &until.to_le_bytes(), to.map_or(&[], |t| t.0.as_slice())]);
        Ok(Self { market, scope, venue, ladder, give, goods, spec, collateral, amount, intent })
    }

    fn payout(&self, fresh: &Fresh<'_>, to: Option<&Bytes>) -> Result<(KeeperFillCap, crate::engine::shielded_note::NoteRecord), String> {
        let Self { venue, spec, collateral, amount, ladder, give, .. } = *self;
        let payee = to.map_or_else(|| Ok(fresh.address(b"payout")), |to| address(&to.0))?;
        let (note, record) = pay_to(&payee, give, amount, &fresh.bytes(b"payout"))?;
        let cap = KeeperFillCap { venue_id: venue, spec, collateral_per_lot: collateral, amount, owner: note.owner_root,
            salt: fresh.bytes(b"escrow")[..24].try_into().unwrap(), to: FlowPayee { money_owner: note.owner_root, goods_owner: note.owner_root, salt: note.salt } };
        cap.funded(&ladder).map_err(|e| format!("Flow order collateral: {e:?}"))?;
        Ok((cap, record))
    }
}

impl Swap {
    pub fn flow(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        self.plan_order(pins, me, keys, None)
    }

    // A receipt supplies its original inputs, even after those notes have been spent.
    fn plan_order(&self, pins: &Pins, me: &Account, keys: &NoteKeys, inputs: Option<Pick>) -> Result<Plan, String> {
        let (amount, least) = (self.amount.0, self.least.0);
        let order = FlowOrder::new(pins, &self.of, self.sell, amount, least, self.until.0, self.to.as_ref())?;
        let FlowOrder { market, scope, venue, ladder, give, goods, spec, collateral, intent, .. } = order;
        let FlowOrderSpec { lot_qty: lots, limit_tick, .. } = spec;
        let on_l1 = self.of.key().on_l1();
        if on_l1 && self.collect_for_me.unwrap_or(false) {
            return Err("This vault requires settlement in the clearing batch.".into());
        }
        let recursive = self.recursive_spend.unwrap_or(false);
        if recursive && (on_l1 || self.of.exit.is_none() || self.of.key().is_masp() || self.use_keeper.unwrap_or(false)) {
            return Err("Recursive orders require a deferred two-asset vault.".into());
        }
        let keeperless = !on_l1 && !self.collect_for_me.unwrap_or(false);
        if on_l1 && !self.use_keeper.unwrap_or(false) {
            return Err("This vault requires a keeper. Review disclosure of the order terms before submitting.".into());
        }
        let key = FlowEpochKey::from_bytes(&market.epoch_key.0).map_err(|e| format!("Invalid pinned flow epoch key: {e:?}"))?;
        let seats = key.num_seats();
        let weight: u128 = key.seat_weights.iter().map(|&w| u128::from(w)).sum();
        let committee = pins.anchor.map(|a| crate::light::anchor(&a.0)).transpose()?;
        // Of a network whose members vote for stake as many open as every quorum has and no third of it does (`slot_encrypt::opens`), which is always more than half of them.
        if u128::from(key.threshold_weight) * 2 <= weight || (keeperless && seats < 2)
            || committee.is_some_and(|c| seats < c.committee_size as usize) {
            return Err("The flow key does not cover the committee, or half of it could open an order.".into());
        }
        let picked = match inputs {
            None => self.of.pick(keys, &scope, give, amount, self.avoid.as_deref().unwrap_or(&[]))?,
            Some(original) => original,
        };
        let total = picked.total()?;
        if total < amount { return Err("The original notes do not cover the order.".into()); }
        let fresh = Fresh::for_pick(keys, &picked, &intent, &scope);
        let (cap, mut record) = order.payout(&fresh, self.to.as_ref())?;
        let (money_asset, goods_asset) = (note_asset(0), note_asset(self.of.asset.0));
        let escrow = cap.escrow(&money_asset, &goods_asset);
        let enc_seed = Zeroizing::new(fresh.bytes(b"encrypt"));
        let (ct, _) = encrypt_flow_limit_order(&key, venue, spec, collateral, escrow, cap.to, &enc_seed).map_err(|e| format!("Cannot encrypt the flow order: {e:?}"))?;
        let wire = ct.to_bytes();
        let crowd = if self.trade_now == Some(true) { FlowOrderCrowd::TradeNow } else { FlowOrderCrowd::Private };
        let binding = flow_order_binding_with(&scope, &venue, self.until.0, &wire, crowd);
        let (change, change_record) = fresh.change(give, total - amount)?;
        let third = cap.third_output(&escrow, self.of.key().on_l1()).ok_or("Flow fee overflow.")?;
        let mut made = flow_order_notes_from_total(picked.first.owned.note.asset_id, total - third.amount, cap.amount, escrow.app_tag, escrow.owner_root, escrow.salt, change).ok_or("Invalid escrow amount.")?;
        made[2] = third;
        let tree = self.of.tree().ok_or("Invalid note tree.")?;
        let spending = picked.spending(scope, binding, &tree, made, 0)?;
        record.cm = ct.escrow_note_cm;
        let want = if self.sell { 0 } else { self.of.asset.0 };
        let crowd_effect = if crowd == FlowOrderCrowd::TradeNow {
            warn(
                "Smaller batch",
                "Trade now though the others in the batch may work out your order (fewer than 3 non-public orders).",
            )
        } else {
            info(
                "Privacy batch",
                "Waits for at least 3 non-public orders (the standing maker is not counted). Hides your order against the other traders in a batch, not against somebody who puts in two orders of their own.",
            )
        };
        let terms_effect = if keeperless {
            info(
                "Who learns the terms",
                "Your wallet keeps the opening and collects after clearing. The batch sum is public. A trader who knows the other orders can infer yours.",
            )
        } else {
            warn(
                "Who learns the terms",
                if on_l1 {
                    format!("{} and producers receiving the opening can read your side, size and limit and settle in the clearing batch", market.keeper)
                } else {
                    format!("{} can read your side, size and limit and can collect while you are offline. If it stops, collect here yourself", market.keeper)
                },
            )
        };
        let mut effects = vec![
            effect(Level::Pay, "Gives at most", format!("{}, of a shielded note", of_asset(give, amount))),
            effect(Level::Receive, "For at least", format!("{} where it is filled whole, as a new shielded note", of_asset(want, least))),
            match &self.to {
                None => info("Paid to", "a new address of this wallet"),
                Some(t) => danger("Paid to somebody else", format!("the payment address {}, of owner {}. What the order does not use goes there too", hex(&digest50(b"solana2-wallet/address/v1", &[&t.0])[..16]), hex(&cap.owner))),
            },
            spends(give, &picked, amount),
            info("Clearing fee", format!("{} lamports included in the maximum, charged once when the batch spends the order, even on a partial fill or refund", made[2].amount)),
            info("Limit", format!("{lots} lots of {goods} units, at tick {limit_tick} of the market's prices")),
            info("While waiting", format!("The order can clear through slot {}. Collect both notes even for a partial or zero fill. An expired, uncleared order leaves your note unspent.", self.until.0)),
            crowd_effect,
            terms_effect,
            info("Pinned flow key", format!("{} (threshold {} of {seats})",
                hex(&digest50(b"solana2-wallet.flow-key/v1", &[&market.epoch_key.0])[..16]), key.threshold_weight)),
        ];
        if recursive {
            effects.push(info("Spend proof", "Recursive Pool5 spend for deferred clearing. This does not confirm settlement."));
        }
        if self.of.key().on_l1() {
            effects.push(info("Settlement", "The vault on Solana checks the spend and the keeper’s settlement."));
        }
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public {
            offer: None,
            until: Some(self.until),
            crowd: (crowd == FlowOrderCrowd::TradeNow).then(|| crowd.as_str().into()),
            payout: Some(record.into()),
            change: change_record,
            nullifier: Hex(picked.first.nullifier),
            second_nullifier: picked.second_nullifier(),
            root: Hex(spending.root), locked: None,
            flow_ciphertext: Some(Bytes(wire)),
            clearing_fee: Some(Num(made[2].amount)),
            keeper_cap: (!keeperless).then(|| Bytes(cap.to_bytes())),
            venue_id: Some(Hex(venue)),
        };
        Ok(Plan {
            title: "Submit a shielded flow order",
            effects,
            public,
            profile: self.of.profile.of(),
            circuit: self.of.key().spend_circuit(),
            spending,
            masp_renew: false,
            flow: Some(FlowJobMeta {
                recursive,
                cap,
                enc_seed,
                epoch_key: market.epoch_key.clone(),
                until: self.until.0,
                money: money_asset,
                goods: goods_asset,
                ladder,
                most: FLOW_ADMIT_MAX_LOTS,
            }),
        })
    }
}

impl SelfSettle {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<SelfSettlePlan, String> {
        let order = FlowOrder::new(pins, &self.of, self.sell, self.amount.0, self.least.0, self.until.0, self.to.as_ref())?;
        let FlowOrder { scope, intent, ladder, .. } = order;
        let mut of_parts: Vec<&[u8]> = vec![&self.nullifier.0[..], &intent[..], &scope[..]];
        if let Some(sec) = &self.second_nullifier {
            of_parts.push(&sec.0[..]);
        }
        let fresh = Fresh { keys, of: of_parts };
        let (cap, base_record) = order.payout(&fresh, self.to.as_ref())?;
        let tick = u8::try_from(self.tick.0).map_err(|_| "Invalid clearing tick.")?;
        let clear = FlowClear::new(&ladder, tick, self.k_buy.0, self.k_sell.0)
            .filter(|c| c.price == self.price.0 && c.size == self.size.0)
            .ok_or("Clearing does not match the pinned ladder.")?;
        let (money_asset, goods_asset) = (note_asset(0), note_asset(self.of.asset.0));
        let escrow_cm = cap.escrow(&money_asset, &goods_asset).commitment();
        let predecessor = self.pending.check(pins, &self.of, escrow_cm, &clear)?;
        if !self.of.spent.windows(2).any(|pair| pair[0] == self.nullifier && self.second_nullifier.is_none_or(|nf| pair[1] == nf)) {
            return Err("The account has not spent these order inputs together.".into());
        }
        let paid = cap.mint(&clear, &money_asset, &goods_asset).ok_or("Clearing does not settle this escrow.")?;
        if self.of.key().on_l1() {
            let mine = self.of.mine(keys, &scope);
            let input = |nf| mine.iter().find(|m| m.nullifier == nf && m.owned.note.asset_id == note_asset(order.give))
                .cloned().ok_or("Missing the original order input.");
            let pick = Pick { first: input(self.nullifier.0)?, second: self.second_nullifier.map(|nf| input(nf.0)).transpose()? };
            let left = pick.total()?.checked_sub(self.amount.0).ok_or("The inputs do not cover the order.")?;
            let (_, back) = fresh.change(order.give, left)?;
            let change = back.ok_or("Missing change record.")?.commitment;
            if self.of.leaves.iter().filter(|cm| **cm == change).count() != 1
                || [paid.money, paid.goods].iter().any(|n| self.of.leaves.contains(&Hex(n.commitment()))) {
                return Err("Missing or duplicate change, or a payout already exists.".into());
            }
        }
        let mut money_record: Record = base_record.clone().into();
        money_record.commitment = Hex(paid.money.commitment());
        money_record.sealed = Some(Bytes(seal_flow_amount(&paid.money)?.to_vec()));
        let mut goods_record: Record = base_record.into();
        goods_record.commitment = Hex(paid.goods.commitment());
        goods_record.sealed = Some(Bytes(seal_flow_amount(&paid.goods)?.to_vec()));
        let mut effects = vec![
            effect(Level::Receive, "Receives money", format!("{} as a shielded note", of_asset(0, paid.money.amount))),
            effect(Level::Receive, "Receives goods", format!("{} as a shielded note", of_asset(self.of.asset.0, paid.goods.amount))),
            info("Cleared at", format!("tick {tick}, price {}, size {}", clear.price, clear.size)),
            match &self.to {
                None => info("Paid to", "a new address of this wallet"),
                Some(_) => danger("Paid to somebody else", format!("both notes go to owner {}", hex(&cap.owner))),
            },
        ];
        effects.extend(self.of.about(&me.public_key.0));
        let public = SelfSettlePublic { escrow_cm: Hex(escrow_cm), money_record, goods_record };
        Ok(SelfSettlePlan {
            title: "Self-settle a cleared shielded flow order",
            effects,
            public,
            profile_idx: self.of.profile as u8 | (u8::from(self.of.key().on_l1()) << 7),
            predecessor,
            scope,
            money: money_asset,
            goods: goods_asset,
            clear,
            cap,
        })
    }
}

impl Renew {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let at = self.of.scope(pins)?;
        let binding = renew_binding(&at);
        let all = self.of.mine(keys, &at);
        let picked = match self.nullifier {
            Some(nf1) => {
                let first = all
                    .iter()
                    .find(|m| m.nullifier == nf1.0 && !m.spent)
                    .cloned()
                    .ok_or("no unspent note of this wallet has that nullifier: the offer was filled, or taken back before")?;
                let second = match self.second_nullifier {
                    None => None,
                    Some(nf2) => {
                        if nf2.0 == nf1.0 {
                            return Err("cannot merge a note with itself".into());
                        }
                        let sec = all
                            .iter()
                            .find(|m| m.nullifier == nf2.0 && !m.spent)
                            .cloned()
                            .ok_or("no unspent note of this wallet has that second nullifier")?;
                        if sec.at == first.at {
                            return Err("cannot merge a note with itself".into());
                        }
                        if sec.owned.note.asset_id != first.owned.note.asset_id {
                            return Err("cannot merge notes of different assets".into());
                        }
                        if !first.owned.note.is_standard() || !sec.owned.note.is_standard() {
                            return Err("only standard notes can be merged".into());
                        }
                        Some(sec)
                    }
                };
                Pick { first, second }
            }
            None => {
                if self.second_nullifier.is_some() {
                    return Err("secondNullifier requires nullifier".into());
                }
                let asset = self.asset.ok_or("name a note nullifier or an asset to merge")?.0;
                if !self.of.key().allows_asset(asset) {
                    return Err("an asset that this shielded account does not hold".into());
                }
                let avoid = self.avoid.as_deref().unwrap_or(&[]);
                let mut candidates: Vec<Mine> = all
                    .into_iter()
                    .filter(|m| {
                        !m.spent
                            && m.owned.note.asset_id == note_asset(asset)
                            && m.owned.note.is_standard()
                            && m.owned.note.amount > 0
                            && !avoid.iter().any(|n| n.0 == m.nullifier)
                    })
                    .collect();
                candidates.sort_by_key(|m| (m.owned.note.amount, m.at));
                let mut pair = Vec::with_capacity(2);
                for m in candidates {
                    if pair.iter().any(|p: &Mine| p.at == m.at) {
                        continue;
                    }
                    pair.push(m);
                    if pair.len() == 2 {
                        break;
                    }
                }
                if pair.len() < 2 {
                    return Err(NEED_TWO_NOTES.into());
                }
                let second = pair.pop().expect("two notes");
                let first = pair.pop().expect("first note");
                Pick { first, second: Some(second) }
            }
        };
        let asset = asset_of_note(&picked.first.owned.note.asset_id)
            .filter(|&a| self.of.key().allows_asset(a))
            .ok_or("a note of another asset")?;
        let has = picked.total()?;
        if has >= LIMIT {
            return Err("merged notes exceed the ledger limit".into());
        }
        let fresh = Fresh::for_pick(keys, &picked, &binding, &[]);
        let (keep, kept) = fresh.change(asset, has)?;
        let (rest, nothing) = fresh.paid(b"rest", asset, 0)?;
        let made = renew_notes_from_total(picked.first.owned.note.asset_id, has, has, keep, rest).ok_or("more than the note has")?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = picked.spending(at, binding, &tree, made, 0)?;
        let merging = picked.second.is_some();
        let mut effects = if merging {
            vec![
                effect(Level::Receive, "Merges", format!("2 notes into {} at a new address of this wallet", of_asset(asset, has))),
                info("Fee", "none"),
            ]
        } else {
            vec![
                effect(Level::Receive, "Takes back", format!("{}, to a new address of this wallet", of_asset(asset, has))),
                info("The offer", "no batch can fill it after this"),
                info("Fee", "none"),
            ]
        };
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public {
            offer: None,
            flow_ciphertext: None,
            clearing_fee: None,
            keeper_cap: None,
            venue_id: None,
            until: None,
            crowd: None,
            payout: kept,
            change: nothing,
            nullifier: Hex(picked.first.nullifier),
            second_nullifier: picked.second_nullifier(),
            root: Hex(spending.root),
            locked: None,
        };
        Ok(Plan {
            title: if merging { "Merge two private notes" } else { "Take back an offer" },
            effects,
            public,
            profile: self.of.profile.of(),
            circuit: self.of.key().spend_circuit(),
            spending,
            masp_renew: self.of.key().is_masp(),
            flow: None,
        })
    }
}

impl Pay {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let out = Some(self.lamports.0).filter(|n| *n != 0 && *n < LIMIT).ok_or("a payment of nothing, or of more than a ledger holds")?;
        if let Some(name) = &self.name {
            crate::naming::handle(name)?;
        }
        let asset = self.asset.map_or(0, |x| x.0);
        if !self.of.key().allows_asset(asset) {
            return Err("This pool does not hold that asset.".into());
        }
        let payee = address(&self.to.0)?;
        let at = self.of.scope(pins)?;
        let binding = renew_binding(&at);
        let avoid = self.avoid.as_deref().unwrap_or(&[]);
        let picked = self.of.pick(keys, &at, asset, out, avoid)?;
        let total = picked.total()?;
        // The amount and the payee are in what the notes are drawn from: another payment from the same note is of other notes.
        let to = digest50(b"solana2-wallet/pay/v1", &[&self.to.0, &out.to_le_bytes()]);
        let fresh = Fresh::for_pick(keys, &picked, &binding, &to);
        let (paid, record) = pay_to(&payee, asset, out, &fresh.bytes(b"payout")).map_err(|_| "the payee has no payment address")?;
        let (rest, change) = fresh.change(asset, total - out)?;
        let made = renew_notes_from_total(picked.first.owned.note.asset_id, total, out, (paid.owner_root, paid.salt), rest).ok_or("more than the note has")?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = picked.spending(at, binding, &tree, made, 0)?;
        let mut effects = vec![
            effect(Level::Pay, "Pays", of_asset(asset, out)),
            danger("Paid to somebody else", format!("the payment address {}", hex(&digest50(b"solana2-wallet/address/v1", &[&self.to.0])[..16]))),
        ];
        effects.extend(self.name.as_ref().map(|n| info("Looked up as", format!("@{n}"))));
        effects.extend([
            spends(asset, &picked, out),
            info("Fee", "none"),
            info("Everybody sees", "that notes were renewed. Not who paid, whom, or how much"),
        ]);
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public {
            offer: None,
            flow_ciphertext: None, clearing_fee: None,
            keeper_cap: None,
            venue_id: None,
            until: None,
            crowd: None,
            payout: Some(record.into()),
            change,
            nullifier: Hex(picked.first.nullifier),
            second_nullifier: picked.second_nullifier(),
            root: Hex(spending.root), locked: None,
        };
        Ok(Plan { title: "Pay somebody privately", effects, public, profile: self.of.profile.of(), circuit: self.of.key().spend_circuit(), spending, masp_renew: self.of.key().is_masp(), flow: None })
    }
}

impl Exit {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<Plan, String> {
        let out = self.lamports.0.checked_add(self.fee.0).filter(|n| self.lamports.0 != 0 && *n < LIMIT).ok_or("an exit of nothing, or of more than a ledger holds")?;
        let at = self.of.scope(pins)?;
        let binding = exit_binding(&at, &short(&self.to.0), self.lamports.0, self.fee.0);
        let picked = self.of.pick(keys, &at, 0, out, self.avoid.as_deref().unwrap_or(&[]))?;
        let total = picked.total()?;
        let fresh = Fresh::for_pick(keys, &picked, &binding, &[]);
        let (change, change_record) = fresh.change(0, total - out)?;
        let made = exit_notes_from_total(picked.first.owned.note.asset_id, total, out, change).ok_or("more than the note has")?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = picked.spending(at, binding, &tree, made, out)?;
        let mut effects = vec![
            effect(Level::Pay, "Leaves to L1", format!("{} to {}", sol(self.lamports.0), account(&solana_key(&self.to.0), &me.public_key.0))),
            effect(Level::Pay, "Fee", sol(self.fee.0)),
            spends(0, &picked, out),
            warn("Everybody sees", "the amount and the address, but not which note it was"),
        ];
        effects.extend(self.of.about(&me.public_key.0));
        let public = Public {
            offer: None,
            flow_ciphertext: None, clearing_fee: None,
            keeper_cap: None,
            venue_id: None,
            until: None,
            crowd: None,
            payout: None,
            change: change_record,
            nullifier: Hex(picked.first.nullifier),
            second_nullifier: picked.second_nullifier(),
            root: Hex(spending.root), locked: None,
        };
        Ok(Plan { title: "Take a shielded note out", effects, public, profile: self.of.profile.of(), circuit: self.of.key().spend_circuit(), spending, masp_renew: false, flow: None })
    }
}

impl Consolidate {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<ConsolidatePlan, String> {
        if self.of.key().on_l1() {
            return Err("This account settles every leg on L1 and does not support 8-to-1 consolidation.".into());
        }
        let asset = self.asset.0;
        if !self.of.key().allows_asset(asset) {
            return Err("an asset that this shielded account does not hold".into());
        }
        let max_notes = self.max_notes.unwrap_or(CONSOLIDATE_MAX_INPUTS).min(CONSOLIDATE_MAX_INPUTS);
        if max_notes < 2 {
            return Err("consolidation requires merging at least 2 notes".into());
        }
        let at = self.of.scope(pins)?;
        let binding = consolidate_binding(&at);
        let avoid = self.avoid.as_deref().unwrap_or(&[]);
        let mut candidates: Vec<Mine> = self
            .of
            .mine(keys, &at)
            .into_iter()
            .filter(|m| {
                !m.spent
                    && m.owned.note.asset_id == note_asset(asset)
                    && m.owned.note.is_standard()
                    && !avoid.iter().any(|n| n.0 == m.nullifier)
            })
            .collect();
        // Smallest dust notes first, deduplicating any duplicate leaf indices defensively.
        candidates.sort_by_key(|m| (m.owned.note.amount, m.at));
        let mut picked: Vec<Mine> = Vec::with_capacity(max_notes);
        let mut total = 0u64;
        for m in candidates {
            if picked.len() == max_notes {
                break;
            }
            if picked.iter().any(|p| p.at == m.at) {
                continue;
            }
            let Some(next) = total.checked_add(m.owned.note.amount).filter(|&s| s < LIMIT) else {
                continue;
            };
            total = next;
            picked.push(m);
        }
        if picked.len() < 2 {
            return Err(format!("need at least 2 unspent notes of {} to consolidate", of_asset(asset, 0)));
        }
        let mut seed_parts: Vec<&[u8]> = Vec::with_capacity(picked.len() + 1);
        seed_parts.push(&binding[..]);
        for m in &picked {
            seed_parts.push(&m.nullifier[..]);
        }
        let nonce_bytes = keys.secret(b"consolidate/address", &seed_parts);
        let nonce = u64::from_le_bytes(nonce_bytes[..8].try_into().expect("8 bytes"));
        let (addr, out_guard) = keys.at_with_guard(nonce);
        let enc_seed = keys.secret(b"consolidate", &seed_parts);
        let (out_note, out_record) = pay_to(&addr, asset, total, &enc_seed)?;
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let owned_refs: Vec<(&Owned, u32)> = picked.iter().map(|m| (&m.owned, m.at)).collect();
        let consolidating = Consolidating::new(at, binding, &owned_refs, tree.as_ref(), out_guard, out_note.salt)
            .ok_or("one of the notes to consolidate is not in the tree")?;
        let count = picked.len();
        let mut effects = vec![
            effect(Level::Receive, "Consolidates", format!("{count} notes totaling {} into 1 fresh note at a new address of this wallet", of_asset(asset, total))),
            info("Fee", "none"),
        ];
        effects.extend(self.of.about(&me.public_key.0));
        let public = ConsolidatePublic {
            kept: out_record.into(),
            nullifiers: picked.iter().map(|m| Hex(m.nullifier)).collect(),
            root: Hex(consolidating.root),
            amount: Num(total),
            asset: Num(asset),
            count,
        };
        Ok(ConsolidatePlan {
            title: "Consolidate shielded notes",
            effects,
            public,
            profile: self.of.profile.of(),
            circuit: self.of.key().consolidate_circuit_for(count).ok_or("invalid consolidation width")?,
            consolidating,
        })
    }
}

// --- DRGPAYW/v1 Shielded PayWord Streaming Tabs ---

record! {
    /// Open a `DRGPAYW/v1` shielded PayWord streaming channel note from unspent standard notes.
    #[derive(Clone, Debug)]
    pub struct PayWordOpen {
        of: Shielded,
        asset: Num,
        deposit: Num,
        max_ticks: Num,
        unit_price: Num,
        expiry_slot: Num,
        payee_owner_root: Hex<32>,
        /// Diversified wallet nonce for the payer's refund address.
        refund_nonce: Num,
    }
}

record! {
    /// Private opening details for the wallet and recipient. Never include these in a node request.
    #[derive(Clone, Debug)]
    pub struct PayWordOpenPublic {
        pub channel_commitment: Hex<32>,
        pub change: Option<Record>,
        pub pay_root: Hex<32>,
        pub chan_secret: Hex<32>,
        pub refund_address: Bytes,
        pub refund_coins: Hex<32>,
        pub salt_in: Hex<24>,
        pub payer_refund_owner: Hex<32>,
        pub nullifier: Hex<32>,
        pub second_nullifier: Option<Hex<32>>,
        pub root: Hex<32>,
    }
}

pub struct PayWordOpenPlan {
    pub title: &'static str,
    pub effects: Vec<Effect>,
    pub public: PayWordOpenPublic,
    profile: BinZkProfile,
    circuit: Digest,
    spending: Spending,
}

impl PayWordOpenPlan {
    pub fn shown(&self) -> Digest {
        let s = &self.spending;
        let made = s.made.map(|n| n.commitment());
        digest50(
            b"solana2-wallet.payword-open/v1",
            &[&s.scope, &s.binding, &s.root, &s.nullifier(), &s.second_nullifier().unwrap_or_default(),
              made.as_flattened(), &[self.profile as u8], &self.circuit, &self.public.refund_address.0, &self.public.refund_coins.0],
        )
    }

    pub fn job(self, seed: [u8; 32]) -> Option<(Zeroizing<Vec<u8>>, PayWordOpenPublic)> {
        let spend = Job { profile: self.profile, seed, circuit: self.circuit, spending: self.spending };
        let bytes = spend.to_bytes()?;
        Some((bytes, self.public))
    }
}

impl PayWordOpen {
    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<PayWordOpenPlan, String> {
        use dreggference_wire::pool5::DrgPool5Note;
        use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
        let asset = self.asset.0;
        if !self.of.key().allows_asset(asset) {
            return Err("an asset that this shielded account does not hold".into());
        }
        let deposit = self.deposit.0;
        if deposit == 0 || deposit >= LIMIT {
            return Err("invalid PayWord deposit amount".into());
        }
        let at = self.of.scope(pins)?;
        let binding = renew_binding(&at);
        let picked = self.of.pick(keys, &at, asset, deposit, &[])?;
        let total = picked.total()?;
        let addr = keys.at(self.refund_nonce.0);
        let payer_refund_owner = addr.owner_root();
        if self.payee_owner_root.0 == [0; 32] || self.payee_owner_root.0 == payer_refund_owner {
            return Err("Use a different payment address for the recipient.".into());
        }
        let chan_secret = keys.secret(b"payword/channel", &[
            &at, &picked.first.nullifier, &self.expiry_slot.0.to_le_bytes(), &self.payee_owner_root.0,
            &payer_refund_owner, &deposit.to_le_bytes(), &self.max_ticks.0.to_le_bytes(), &self.unit_price.0.to_le_bytes(),
        ]);
        let pay_seed = Zeroizing::new(keys.secret(b"payword/seed", &[&at, &chan_secret]));
        // The circuit fixes the refund salt to the channel salt. Reserve an
        // encapsulation for the refund. Only its final record is published.
        let refund_coins = keys.secret(b"payword/refund", &[&chan_secret]);
        let salt_in = pay_to(&addr, asset, 0, &refund_coins)?.0.salt;
        let terms = Pool5PayWordChannelTerms::open_registered(
            &pay_seed,
            self.max_ticks.0,
            self.unit_price.0,
            self.expiry_slot.0,
            self.payee_owner_root.0,
            payer_refund_owner,
        ).map_err(|_| "Invalid PayWord terms.")?;
        let needed = terms.registered_amount().map_err(|_| "Invalid PayWord terms.")?;
        if deposit < needed {
            return Err("deposit does not cover maxTicks * unitPrice".into());
        }
        let channel_note = terms.channel_note(note_asset(asset), deposit, &chan_secret, salt_in);
        let channel_cm = channel_note.commitment();
        let fresh = Fresh::for_pick(keys, &picked, &binding, &channel_cm);
        let (change_owner_salt, change_record) = fresh.change(asset, total - deposit)?;
        let mut zero_salt = change_owner_salt.1;
        zero_salt[0] ^= 1;
        let made = [
            channel_note,
            DrgPool5Note::standard(note_asset(asset), total - deposit, change_owner_salt.0, change_owner_salt.1),
            DrgPool5Note::standard(note_asset(asset), 0, change_owner_salt.0, zero_salt),
        ];
        let tree = self.of.tree().ok_or("the account's notes are no tree")?;
        let spending = picked.spending(at, binding, &tree, made, 0)?;
        let mut effects = vec![
            effect(Level::Pay, "Opens PayWord tab", format!("{} ({} ticks x {} each, expires slot {})", of_asset(asset, deposit), self.max_ticks.0, of_asset(asset, self.unit_price.0), self.expiry_slot.0)),
            spends(asset, &picked, deposit),
            danger("Recipient owner root", hex(&self.payee_owner_root.0)),
            warn("Expiry", "Keep the tab details to recover the deposit after expiry."),
        ];
        effects.extend(self.of.about(&me.public_key.0));
        let public = PayWordOpenPublic {
            channel_commitment: Hex(channel_note.commitment()),
            change: change_record,
            pay_root: Hex(terms.pay_root),
            chan_secret: Hex(chan_secret),
            refund_address: Bytes(addr.0.to_vec()),
            refund_coins: Hex(refund_coins),
            salt_in: Hex(salt_in),
            payer_refund_owner: Hex(payer_refund_owner),
            nullifier: Hex(picked.first.nullifier),
            second_nullifier: picked.second_nullifier(),
            root: Hex(spending.root),
        };
        Ok(PayWordOpenPlan {
            title: "Open a shielded PayWord tab",
            effects,
            public,
            profile: self.of.profile.of(),
            circuit: self.of.key().spend_circuit(),
            spending,
        })
    }
}

record! {
    /// Settle ticks (`k > 0`, payee) or reclaim unilaterally after expiry (`k == 0`, payer) on a `DRGPAYW/v1` tab.
    #[derive(Clone, Debug)]
    pub struct PayWordSettle {
        of: Shielded,
        leaf_index: Num,
        asset: Num,
        deposit: Num,
        salt_in: Hex<24>,
        chan_secret: Hex<32>,
        pay_root: Hex<32>,
        max_ticks: Num,
        unit_price: Num,
        expiry_slot: Num,
        payee_owner_root: Hex<32>,
        payer_refund_owner_root: Hex<32>,
        k: Num,
        frame: Option<Bytes>,
        refund_address: Bytes,
        refund_coins: Hex<32>,
        current_slot: Num,
        /// Diversified wallet nonce whose `(sk_spend, guard)` matches the authorized settler.
        auth_nonce: Num,
    }
}

record! {
    #[derive(Clone, Debug)]
    pub struct PayWordSettlePublic {
        pub settle_mode: Num,
        pub expiry_slot: Num,
        pub nullifier: Hex<32>,
        pub payee_commitment: Hex<32>,
        pub refund_commitment: Hex<32>,
        pub payee_record: Option<Record>,
        pub refund_record: Option<Record>,
    }
}

pub struct PayWordSettlePlan {
    pub title: &'static str,
    pub effects: Vec<Effect>,
    pub public: PayWordSettlePublic,
    profile_idx: u8,
    current_slot: u64,
    scope: [u8; 32],
    binding: [u8; 32],
    root: [u8; 32],
    asset_id: [u8; 32],
    deposit: u64,
    salt_in: [u8; 24],
    at: u32,
    chan_secret: [u8; 32],
    pay_root: [u8; 32],
    max_ticks: u64,
    unit_price: u64,
    expiry_slot: u64,
    payee_owner_root: [u8; 32],
    payer_refund_owner_root: [u8; 32],
    k: u64,
    tick_preimage: [u8; 32],
    payee_salt: [u8; 24],
    auth_sk: Zeroizing<[u8; 32]>,
    auth_guard: [u8; 32],
    path: Vec<dreggference_wire::pool_spend::QuadStep>,
}

impl PayWordSettlePlan {
    pub fn shown(&self) -> Digest {
        digest50(
            b"solana2-wallet.payword-settle/v1",
            &[
                &self.scope,
                &self.binding,
                &self.root,
                &self.public.nullifier.0,
                &self.public.payee_commitment.0,
                &self.public.refund_commitment.0,
                &self.k.to_le_bytes(),
                &self.expiry_slot.to_le_bytes(),
                &[self.profile_idx],
            ],
        )
    }

    /// Encode exact `SSQPWST1` binary job matching `shielded_payword::PayWordJob::from_bytes`.
    pub fn job(&self, seed: [u8; 32]) -> Option<(Zeroizing<Vec<u8>>, &PayWordSettlePublic)> {
        if self.path.len() != dreggference_wire::pool5::POOL5_QUAD_DEPTH {
            return None;
        }
        let mut b = Zeroizing::new(Vec::with_capacity(2048));
        b.extend_from_slice(b"SSQPWST1");
        b.push(self.profile_idx);
        b.extend_from_slice(&seed);
        b.extend_from_slice(&self.current_slot.to_le_bytes());
        for h in [
            &self.scope,
            &self.binding,
            &self.root,
            &self.asset_id,
            &self.chan_secret,
            &self.pay_root,
            &self.payee_owner_root,
            &self.payer_refund_owner_root,
            &self.tick_preimage,
            &*self.auth_sk,
            &self.auth_guard,
        ] {
            b.extend_from_slice(h);
        }
        b.extend_from_slice(&self.deposit.to_le_bytes());
        b.extend_from_slice(&self.salt_in);
        b.extend_from_slice(&self.at.to_le_bytes());
        b.extend_from_slice(&self.max_ticks.to_le_bytes());
        b.extend_from_slice(&self.unit_price.to_le_bytes());
        b.extend_from_slice(&self.expiry_slot.to_le_bytes());
        b.extend_from_slice(&self.k.to_le_bytes());
        b.extend_from_slice(&self.payee_salt);
        for step in &self.path {
            b.extend_from_slice(step.siblings.as_flattened());
        }
        Some((b, &self.public))
    }
}

impl PayWordSettle {
    // A tick can be issued only by the payer. Check the actual channel on
    // the same tree used for proving, and release just one DTIK0001 frame.
    fn channel(&self, pins: &Pins) -> Result<(dreggference_wire::pool5_payword::Pool5PayWordChannelTerms, [u8; 32], [u8; 32]), String> {
        let terms = dreggference_wire::pool5_payword::Pool5PayWordChannelTerms {
            pay_root: self.pay_root.0, max_ticks: self.max_ticks.0, unit_price: self.unit_price.0,
            expiry_slot: self.expiry_slot.0, payee_owner_root: self.payee_owner_root.0,
            payer_refund_owner_root: self.payer_refund_owner_root.0,
        };
        if !self.of.key().allows_asset(self.asset.0) || self.deposit.0 >= LIMIT
            || terms.registered_amount().map_or(true, |needed| needed > self.deposit.0)
            || self.k.0 > terms.max_ticks
        {
            return Err("Invalid PayWord terms.".into());
        }
        let scope = self.of.scope(pins)?;
        let cm = terms.channel_note(note_asset(self.asset.0), self.deposit.0, &self.chan_secret.0, self.salt_in.0).commitment();
        let at = u32::try_from(self.leaf_index.0).map_err(|_| "invalid leaf index")?;
        if self.of.leaves.get(at as usize).map(|v| v.0) != Some(cm) {
            return Err("Channel commitment does not match the ledger.".into());
        }
        let nf = dreggference_wire::pool5::pool5_nullifier(&terms.channel_key(&self.chan_secret.0), &cm, u64::from(at), &scope);
        if self.of.spent.iter().any(|x| x.0 == nf) { return Err("Tab already closed.".into()); }
        Ok((terms, scope, nf))
    }

    pub fn tick(&self, pins: &Pins, keys: &NoteKeys) -> Result<(Bytes, [u8; 32], Vec<Effect>), String> {
        use dreggference_wire::{pool5_payword::payword_chain_ts12, tab_voucher::TabTickFrame};
        let (terms, scope, nf) = self.channel(pins)?;
        let k = self.k.0;
        if k == 0 || self.current_slot.0 >= terms.expiry_slot || keys.at(self.auth_nonce.0).owner_root() != terms.payer_refund_owner_root {
            return Err("Only the payer can release a tick before expiry.".into());
        }
        let seed = Zeroizing::new(keys.secret(b"payword/seed", &[&scope, &self.chan_secret.0]));
        let preimage = payword_chain_ts12(&terms.chan_domain(), &seed, (terms.max_ticks - k) as u32);
        if payword_chain_ts12(&terms.chan_domain(), &preimage, k as u32) != terms.pay_root {
            return Err("Wrong channel.".into());
        }
        let frame = TabTickFrame { tab_id: terms.app_tag(), allowance_id: scope, tick: k as u32, preimage };
        Ok((Bytes(frame.to_wire_bytes().to_vec()), nf, vec![
            effect(Level::Pay, "Cumulative payment", of_asset(self.asset.0, k * terms.unit_price)),
            info("Tick", format!("{k} of {}", terms.max_ticks)),
            info("Recipient owner root", hex(&terms.payee_owner_root)),
        ]))
    }

    pub fn plan(&self, pins: &Pins, me: &Account, keys: &NoteKeys) -> Result<PayWordSettlePlan, String> {
        use dreggference_wire::{pool5_payword::{PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS, payword_chain_ts12}, tab_voucher::TabTickFrame};
        let (terms, scope, nf) = self.channel(pins)?;
        let is_refund = self.k.0 == 0;
        let preimage = if is_refund {
            if self.frame.is_some() || self.current_slot.0 < terms.expiry_slot {
                return Err("PayWord channel has not expired yet.".into());
            }
            terms.pay_root
        } else {
            let f = TabTickFrame::from_wire_bytes(&self.frame.as_ref().ok_or("Missing tick.")?.0).map_err(|_| "Invalid tick.")?;
            if f.tab_id != terms.app_tag() || f.allowance_id != scope || u64::from(f.tick) != self.k.0
                || payword_chain_ts12(&terms.chan_domain(), &f.preimage, f.tick) != terms.pay_root {
                return Err("Invalid PayWord tick preimage.".into());
            }
            f.preimage
        };
        let (auth_addr, auth_guard) = keys.at_with_guard(self.auth_nonce.0);
        if auth_addr.owner_root() != if is_refund { terms.payer_refund_owner_root } else { terms.payee_owner_root } {
            return Err("This wallet is not the authorized settler.".into());
        }
        let paid = self.k.0 * terms.unit_price;
        let refund = self.deposit.0 - paid;
        let asset_id = note_asset(self.asset.0);
        let at = self.leaf_index.0 as u32;
        let (path, root) = self.of.tree().and_then(|t| t.opening(at)).ok_or("Missing channel opening.")?;
        let binding = crate::engine::shielded_note::hash32(b"solana-squared.shielded-payword/v1", &[&scope]);
        let payee_enc_seed = keys.secret(b"payword/payee-record", &[&nf, &self.k.0.to_le_bytes()]);
        let (payee_salt, payee_commitment, payee_record) = if is_refund {
            ([0u8; 24], [0u8; 32], None)
        } else {
            let addr = auth_addr;
            let (note, rec) = pay_to(&addr, self.asset.0, paid, &payee_enc_seed)?;
            if note.owner_root != self.payee_owner_root.0 {
                return Err("payee address does not match channel payeeOwnerRoot".into());
            }
            (note.salt, note.commitment(), Some(rec.into()))
        };
        let refund_commitment = if refund > 0 {
            terms.payer_refund_note(asset_id, refund, self.salt_in.0).commitment()
        } else {
            [0u8; 32]
        };
        let refund_record = if refund == 0 { None } else {
            let (note, record) = pay_to(&address(&self.refund_address.0)?, self.asset.0, refund, &self.refund_coins.0)?;
            if note.commitment() != refund_commitment { return Err("Wrong refund address or salt.".into()); }
            Some(record.into())
        };
        let settle_mode = if is_refund { PAYWORD_SETTLE_MODE_REFUND } else { PAYWORD_SETTLE_MODE_TICKS };
        let mut effects = vec![
            effect(
                Level::Receive,
                if is_refund { "Reclaims expired PayWord tab" } else { "Settles PayWord tab" },
                if is_refund {
                    format!("{} returned after expiry slot {}", of_asset(self.asset.0, refund), self.expiry_slot.0)
                } else {
                    format!("{} ticks -> {} to payee, {} refunded to payer", self.k.0, of_asset(self.asset.0, paid), of_asset(self.asset.0, refund))
                },
            ),
            info("Nullifier", hex(&nf[..8])),
        ];
        effects.extend(self.of.about(&me.public_key.0));
        let public = PayWordSettlePublic {
            settle_mode: Num(settle_mode),
            expiry_slot: self.expiry_slot,
            nullifier: Hex(nf),
            payee_commitment: Hex(payee_commitment),
            refund_commitment: Hex(refund_commitment),
            payee_record,
            refund_record,
        };
        let profile_idx = PROFILES.iter().position(|&p| p == self.of.profile.of()).ok_or("Unknown profile.")? as u8
            | (u8::from(self.of.key().on_l1()) << 7);
        Ok(PayWordSettlePlan {
            title: if is_refund { "Refund expired PayWord tab" } else { "Settle PayWord tab" },
            effects,
            public,
            profile_idx,
            current_slot: self.current_slot.0,
            scope,
            binding,
            root,
            asset_id,
            deposit: self.deposit.0,
            salt_in: self.salt_in.0,
            at,
            chan_secret: self.chan_secret.0,
            pay_root: self.pay_root.0,
            max_ticks: self.max_ticks.0,
            unit_price: self.unit_price.0,
            expiry_slot: self.expiry_slot.0,
            payee_owner_root: self.payee_owner_root.0,
            payer_refund_owner_root: self.payer_refund_owner_root.0,
            k: self.k.0,
            tick_preimage: preimage,
            payee_salt,
            auth_sk: Zeroizing::new(*keys.sk_spend()),
            auth_guard,
            path,
        })
    }
}
