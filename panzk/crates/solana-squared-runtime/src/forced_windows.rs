// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sealed entries of L1's queue: the keys that they are sealed to, one a window of L1's clock ([`L1WindowKeys`]; Lean `PanZk.Zkvm.ClockWindowEnvelope`), and how the members open them
//! (Lean `PanZk.Zkvm.ForcedWindowLife`).
//!
//! **Keys.** A window is 64 slots. An epoch's keys are of `2^`[`SLABS_LOG2`] slabs of `2^`[`TICKETS_LOG2`] windows, and the vault holds their hash for the epoch. That hash goes there with the batch
//! that hands the vault over, so the keys are there an epoch before: the first batch of an epoch fixes in the state which windows the next one's keys are of, by its own slot, so that no member's
//! clock and no member's word chooses them. Each member then makes its tree of them and signs the root ([`WindowRoot`]), and a batch brings that into the state. An epoch ends by its batches and not by
//! the clock, so where the first slab is over before the epoch is, the state fixes a later range beside the first, and the latest that enough members registered counts. The manifest has
//! the first epoch's ([`FirstWindows`]).
//!
//! **Opening.** Nothing waits for a key. A batch takes a sealed entry in as it takes every other, and the state has it as one that is still shut ([`Pending`]). When the entry's window is over on L1's
//! finalized clock, and the ledger has taken in every sealed entry of it, each member gives its key of that window: its log has it first, and it is the same whoever asks. A later batch brings the keys, and
//! what they open runs before anything else in it ([`WindowOpening`]). They are among the bytes that the members vote on, and what they open is a function of them and of the state before the batch: so
//! nobody's word decides it, and nobody votes on what it cannot read. A member votes for no batch that leaves out an entry which it could open for some time ([`crate::core`], `forced`). An entry that nobody
//! opens is void when its time is over, and stops nothing until then.
//!
//! A member's tree is made of a secret of its own ([`secret_file`]) and not of the epoch's: entries that were sealed in an epoch are opened after it, when that secret is erased. This one goes when no entry
//! of the epoch can come any more, which the state says as well ([`crate::book::Seats::keeps_windows`]).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::{Handoff, INBOX_KIND_FORCED_EPOCH_ENVELOPE, MAX_INBOX_V3_PAYLOAD};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::slot_encrypt::{
    GGM_SHARED_C1_BYTES, GgmTicketMaster, GgmTicketVerdict, GgmWrapProfile, Hash, L1_WINDOW_LOG2_DEFAULT, L1_WINDOW_PREFIX_BYTES, L1_WINDOW_SLAB_FLAG, L1_WINDOW_SLAB_LOG2,
    L1WindowEpoch, L1WindowKeys, L1WindowSeatTree, NO_TICKET_KEYS, Release, Setup, SingleUseTicketColumn, l1_entry_header, l1_window_of_slot, l1_window_payload_overhead, l1_window_slab_ticket,
    open_l1_window_ticket, verify_l1_window_column,
};
use serde::{Deserialize, Serialize};
use zeroize::{Zeroize as _, Zeroizing};

use crate::book::Entry;
use crate::tickets::{opens, suffice, takes};
use crate::wire::HexBytes;

/// 32,768 windows a slab: some ten days.
pub const TICKETS_LOG2: u8 = L1_WINDOW_SLAB_LOG2;
/// Two slabs. The first is the one that the epoch before begins in, so ten days are left of them at the least when that begins.
pub const SLABS_LOG2: u8 = 1;
/// A member's columns are with the others so many windows ahead: some three hours and a half. That long it may be away, and entries are still sealed to it.
pub const AHEAD: u64 = 512;
/// So many slots the members have to open an entry, once the ledger has it and no other of its window can still come: ten minutes.
pub const OPEN_SLOTS: u64 = 1_500;

/// A window of an epoch's keys.
pub type At = (u64, u64);

/// The window of L1's slot `slot`.
pub fn window_at(slot: u64) -> u64 {
    l1_window_of_slot(slot, L1_WINDOW_LOG2_DEFAULT)
}

/// The first slot after `window`.
pub fn over(window: u64) -> u64 {
    window.saturating_add(1).saturating_mul(1 << L1_WINDOW_LOG2_DEFAULT)
}

/// The slab of the window of L1's slot `slot`.
pub fn slab_at(slot: u64) -> Option<u32> {
    l1_window_slab_ticket(window_at(slot), TICKETS_LOG2).map(|t| t.0 ^ L1_WINDOW_SLAB_FLAG)
}

/// The roster without what closed the epoch before, which is not known when the keys are made.
fn named(roster: &Handoff) -> [u8; 32] {
    Handoff { prev_entry: [0; 32], prev_closing_batch: [0; 32], ..*roster }.digest(&HostKeccak256)
}

/// The seed of the setup that the members of `roster` make their windows' keys under. It is of the vault, the epoch and the members, and everybody has it before there are any keys.
pub fn seed(roster: &Handoff) -> Hash {
    blake3::derive_key("solana-squared: the setup of an epoch's forced windows, v1", &named(roster))
}

/// The members' roots of their keys of an epoch's windows, by their places.
pub type Roots = BTreeMap<u32, Hash>;

/// The keys of `roster`'s epoch from the slab `first_slab` on: of every member whose root is among `of`, where those open an entry, and otherwise none. A member that is not has no part in opening one.
pub fn keys(roster: &Handoff, stakes: &[u64], first_slab: u32, of: &Roots) -> Option<L1WindowKeys> {
    let threshold = opens(roster, stakes).filter(|n| takes(roster, stakes) && suffice(*n, stakes, of.keys().copied()))?;
    let roots = (0..roster.committee_size).map(|i| of.get(&i).copied().unwrap_or(NO_TICKET_KEYS)).collect();
    Some(L1WindowKeys { seed: seed(roster), epoch: roster.epoch, threshold, tickets_log2: TICKETS_LOG2, slabs_log2: SLABS_LOG2, first_slab, roots })
}

/// What the vault has the hash of ([`panzk_zkvm::solana_squared::slot_encrypt::l1_window_key_hash`]).
pub fn preimage(k: &L1WindowKeys) -> Vec<u8> {
    let numbers = [k.epoch, u64::from(k.threshold), k.roots.len() as u64].map(u64::to_le_bytes);
    [b"SSQWKEY1", numbers.as_flattened(), &[k.tickets_log2, k.slabs_log2], &u64::from(k.first_slab).to_le_bytes(), &k.seed, k.roots.as_flattened()].concat()
}

/// The first epoch's keys, as the manifest has them.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FirstWindows {
    pub first_slab: u32,
    pub roots_hex: Vec<String>,
}

impl FirstWindows {
    pub fn keys(&self, roster: &Handoff, stakes: &[u64]) -> Result<L1WindowKeys, String> {
        if self.roots_hex.len() != roster.committee_size as usize {
            return Err("forced_windows: not of this committee's members".into());
        }
        let root = |(i, r): (u32, &String)| Ok::<_, String>((i, crate::config::decode_hex_exact("forced_windows.roots_hex", r)?));
        let of = (0..).zip(&self.roots_hex).map(root).collect::<Result<Roots, _>>()?;
        keys(roster, stakes, self.first_slab, &of).ok_or_else(|| "forced_windows: no keys that this committee opens an entry with".into())
    }
}

/// A member's word of its keys of the windows of an epoch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WindowRoot {
    pub epoch: u64,
    pub member: u32,
    pub first_slab: u32,
    pub root: Hash,
    pub signature: [u8; 64],
}

impl WindowRoot {
    const BYTES: usize = 8 + 4 + 4 + 32 + 64;

    fn message(roster: &Handoff, member: u32, first_slab: u32, root: &Hash) -> [u8; 50] {
        let numbers = [&member.to_le_bytes()[..], &first_slab.to_le_bytes(), &[TICKETS_LOG2, SLABS_LOG2]].concat();
        digest50_framed(b"solana-squared.forced-windows/v1", &[&named(roster), &numbers, root])
    }

    pub fn sign(key: &SigningKey, roster: &Handoff, member: u32, first_slab: u32, root: Hash) -> Self {
        let signature = key.sign(&Self::message(roster, member, first_slab, &root)).to_bytes();
        WindowRoot { epoch: roster.epoch, member, first_slab, root, signature }
    }

    /// Whether `holder`, who has the seat in `roster`, signed it for that roster. Nobody signs that it has no keys.
    pub fn is_of(&self, roster: &Handoff, holder: &[u8; 32]) -> bool {
        self.epoch == roster.epoch
            && self.member < roster.committee_size
            && self.root != NO_TICKET_KEYS
            && signed_by(holder, &Self::message(roster, self.member, self.first_slab, &self.root), &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.epoch.to_le_bytes()[..], &self.member.to_le_bytes(), &self.first_slab.to_le_bytes(), &self.root, &self.signature].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; Self::BYTES] = b.try_into().ok()?;
        Some(WindowRoot {
            epoch: u64::from_le_bytes(b[..8].try_into().ok()?),
            member: u32::from_le_bytes(b[8..12].try_into().ok()?),
            first_slab: u32::from_le_bytes(b[12..16].try_into().ok()?),
            root: b[16..48].try_into().ok()?,
            signature: b[48..].try_into().ok()?,
        })
    }
}

/// Where a member has the secret of its windows of `epoch`.
pub fn secret_file(dir: &Path, epoch: u64) -> PathBuf {
    dir.join("window-secrets").join(epoch.to_string())
}

/// The same of the first epoch, beside the member's other secret `master` of it.
pub fn first_secret(master: &Path) -> PathBuf {
    master.with_added_extension("windows")
}

/// A member's tree of keys of its windows, from its secret of them.
pub fn master(roster: &Handoff, member: u32, secret: &[u8; 32]) -> GgmTicketMaster {
    let mut h = blake3::Hasher::new_derive_key("solana-squared: a member's keys of forced windows, v1");
    h.update(secret).update(&roster.instance).update(&roster.epoch.to_le_bytes()).update(&member.to_le_bytes());
    GgmTicketMaster::from_seed(member as usize, roster.epoch, h.finalize().into())
}

/// Make the hashes over a member's keys: one for each of the windows.
pub fn tree(roster: &Handoff, member: u32, secret: &[u8; 32], first_slab: u32) -> Result<L1WindowSeatTree, String> {
    sized(roster, member, secret, first_slab, TICKETS_LOG2, SLABS_LOG2)
}

fn sized(roster: &Handoff, member: u32, secret: &[u8; 32], first_slab: u32, tickets_log2: u8, slabs_log2: u8) -> Result<L1WindowSeatTree, String> {
    let bad = |e: &dyn std::fmt::Debug| format!("the keys of forced windows: {e:?}");
    let setup = Setup::new_single_use(seed(roster), roster.committee_size as usize).map_err(|e| bad(&e))?;
    L1WindowSeatTree::build(&setup, &master(roster, member, secret), tickets_log2, first_slab, slabs_log2).map_err(|e| bad(&e))
}

/// A member's keys of an epoch's windows.
pub struct Own {
    roster: Handoff,
    member: u32,
    secret: Zeroizing<[u8; 32]>,
    tree: std::sync::Arc<L1WindowSeatTree>,
    tickets_log2: u8,
    setup: Setup,
}

impl Own {
    pub fn new(roster: Handoff, member: u32, secret: Zeroizing<[u8; 32]>, tree: std::sync::Arc<L1WindowSeatTree>) -> Result<Self, String> {
        let setup = Setup::new_single_use(seed(&roster), roster.committee_size as usize).map_err(bad)?;
        Ok(Own { roster, member, secret, tree, tickets_log2: TICKETS_LOG2, setup })
    }

    pub fn root(&self) -> Hash {
        self.tree.root()
    }

    pub fn column(&self, window: u64) -> Result<SingleUseTicketColumn, String> {
        self.tree.column(&self.setup, &master(&self.roster, self.member, &self.secret), window).map_err(bad)
    }

    /// Its key of `window`. It is a function of the window, so it can be made again until the secret is erased; the log has it before it leaves.
    pub fn release(&self, window: u64) -> Result<Release, String> {
        let (slab, j) = l1_window_slab_ticket(window, self.tickets_log2).ok_or("a window without a ticket")?;
        master(&self.roster, self.member, &self.secret).release_and_puncture(&self.setup, slab, j).map(|r| r.into_release()).map_err(bad)
    }
}

fn bad(e: impl std::fmt::Debug) -> String {
    format!("the keys of forced windows: {e:?}")
}

// --- An entry ---

/// A sealed entry that the ledger has taken in and nobody has opened: which window's keys open it, and what the envelope is bound to beside its bytes, of which this is the digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pending {
    pub at: At,
    pub amount: u64,
    pub back: [u8; 32],
    pub to: [u8; 32],
    pub payload: Hash,
    /// L1's slot of the batch that took it in.
    pub taken: u64,
    /// What it holds, once a batch has opened it, where that is a piece of a longer message ([`messages`]). It waits for the others.
    pub piece: Option<Vec<u8>>,
}

impl Pending {
    pub fn of(at: At, e: &Entry, taken: u64) -> Self {
        Pending { at, amount: e.of.amount, back: e.of.back, to: *e.of.to.first_chunk().expect("32 bytes"), payload: digest(&e.brings), taken, piece: None }
    }

    /// The last slot of L1 in which a batch leaves it for a later one to open. `lease`: the slots that L1's queue lets an entry wait, after which none of its window is left there.
    pub fn until(&self, lease: u64) -> u64 {
        over(self.at.1).saturating_add(lease).max(self.taken).saturating_add(OPEN_SLOTS)
    }

    /// Whether the keys that the members `gave` read it, as far as the seats say that it is sealed to.
    pub fn has_enough(&self, keys: &L1WindowEpoch, payload: &[u8], gave: impl Fn(&usize) -> bool) -> bool {
        sealed_to(keys.keys(), payload).is_some_and(|seats| seats.iter().filter(|i| gave(i)).count() >= keys.keys().threshold as usize)
    }

    /// What it holds, by the members' columns and the keys that they gave. `Ok(None)`: nothing, which whoever has the same finds as well. `Err`: a column is not here, or too few gave. What is no key of
    /// its member's column is left out.
    pub fn open(&self, keys: &L1WindowEpoch, instance: &[u8; 32], payload: &[u8], columns: &[SingleUseTicketColumn], given: &[Release]) -> Result<Option<Vec<u8>>, String> {
        if digest(payload) != self.payload {
            return Err("other bytes than the entry's".into());
        }
        let seats = sealed_to(keys.keys(), payload).ok_or("an entry that is sealed to nobody")?;
        let of: Vec<_> = columns.iter().filter(|k| seats.contains(&k.member)).cloned().collect();
        let mut ticket = keys.ticket(self.at.1, &of).map_err(bad)?;
        given.iter().take(keys.keys().roots.len()).for_each(|r| drop(ticket.admit_release(r)));
        let header = l1_entry_header(&[0; 32], self.amount, &self.back, &self.to, INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
        Ok(match open_l1_window_ticket(&ticket, instance, &header, payload).map_err(bad)? {
            GgmTicketVerdict::Valid { mut tape, plaintext } => {
                tape.zeroize();
                Some(plaintext)
            }
            GgmTicketVerdict::Void => None,
        })
    }
}

fn digest(payload: &[u8]) -> Hash {
    *blake3::hash(payload).as_bytes()
}

/// What a batch opens of one window: the members' columns of it and the keys that they gave ([`crate::tickets::Opening::to_bytes`]), and each entry that they open with its bytes. The state before the batch has
/// those entries. One that the keys show to hold nothing is let go of, so nobody's bytes are kept for long.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WindowOpening {
    pub epoch: u64,
    pub window: u64,
    pub by_hex: HexBytes,
    pub entries: Vec<(u64, HexBytes)>,
}

// --- Messages of several entries ---

/// The entries that one message may take. A one-time signature alone is longer than an entry holds.
pub const MOST_PIECES: usize = 8;
const PIECE: &[u8; 8] = b"SSQPIECE";
const PARTS: &[u8; 8] = b"SSQPARTS";

/// The digest of a message that its pieces name.
fn whole_digest(message: &[u8]) -> Hash {
    HostKeccak256.keccak256_slices(&[PIECE, message])
}

/// A piece of a longer message: the message's digest, which piece of how many, and its bytes. `None`: what an entry holds is a message by itself.
fn piece(holds: &[u8]) -> Option<(Hash, u8, u8, &[u8])> {
    let (of, rest) = holds.strip_prefix(PIECE)?.split_first_chunk::<32>()?;
    let ([i, n], bytes) = rest.split_first_chunk::<2>()?;
    Some((*of, *i, *n, bytes))
}

/// What an opened entry holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Holds {
    Message(Vec<u8>),
    /// A piece of one, which waits in the state for the others.
    Piece(Vec<u8>),
}

/// How `holds` is read. A piece that cannot be of any message is nothing.
pub fn read(holds: Vec<u8>) -> Option<Holds> {
    if !holds.starts_with(PIECE) {
        return Some(Holds::Message(holds));
    }
    piece(&holds).is_some_and(|(_, i, all, _)| i < all && usize::from(all) <= MOST_PIECES).then_some(Holds::Piece(holds))
}

/// The messages that the pieces of one window make, by their entries' numbers: each with the entries that it is in, and in the place of the last of them.
pub fn messages<'a>(entries: impl IntoIterator<Item = (u64, &'a [u8])>) -> BTreeMap<u64, (Vec<u64>, Vec<u8>)> {
    let mut parts: BTreeMap<(Hash, u8), BTreeMap<u8, (u64, &[u8])>> = BTreeMap::new();
    for (n, holds) in entries {
        if let Some((of, i, all, bytes)) = piece(holds) {
            parts.entry((of, all)).or_default().entry(i).or_insert((n, bytes));
        }
    }
    let whole = parts.into_iter().filter_map(|((of, all), pieces)| {
        let whole: Vec<u8> = pieces.values().flat_map(|p| p.1).copied().collect();
        let of: Vec<u64> = (pieces.len() == usize::from(all) && whole_digest(&whole) == of).then(|| pieces.values().map(|p| p.0).collect())?;
        Some((*of.iter().max()?, (of, whole)))
    });
    whole.collect()
}

/// A message as the ledger reads it. One that begins with [`PARTS`] is in parts, each with its kind and its length: text, and bytes that the text has in hex.
pub fn text_of(message: Vec<u8>) -> Vec<u8> {
    let read = || {
        let (mut rest, mut out) = (message.strip_prefix(PARTS)?, vec![]);
        while let Some(([kind, lo, hi], more)) = rest.split_first_chunk::<3>() {
            let (bytes, after) = more.split_at_checked(usize::from(u16::from_le_bytes([*lo, *hi])))?;
            match kind {
                0 => out.extend_from_slice(bytes),
                1 => out.extend_from_slice(hex::encode(bytes).as_bytes()),
                _ => return None,
            }
            rest = after;
        }
        rest.is_empty().then_some(out)
    };
    read().unwrap_or(message)
}

/// The windows' keys that a node has, by epoch: `None` for an epoch whose vault names none.
pub type Epochs = BTreeMap<u64, Option<std::sync::Arc<L1WindowEpoch>>>;

/// The seats that `payload` is sealed to, by the epoch's keys. `None`: too few to open it, one that has no keys, or bytes of another shape.
fn sealed_to(keys: &L1WindowKeys, payload: &[u8]) -> Option<Vec<usize>> {
    let (n, t) = (keys.roots.len(), keys.threshold as usize);
    if payload.len() < l1_window_payload_overhead(n, t) || payload.len() > MAX_INBOX_V3_PAYLOAD {
        return None;
    }
    let profile = GgmWrapProfile::for_threshold(t);
    let wraps = payload.get(L1_WINDOW_PREFIX_BYTES + GGM_SHARED_C1_BYTES..)?.get(..n * profile.wrap_bytes())?;
    let seats: Vec<usize> = profile.named_seats(wraps).collect();
    (seats.len() >= t && seats.iter().all(|i| keys.roots[*i] != NO_TICKET_KEYS)).then_some(seats)
}

/// The window of an entry that was posted in `slot`, where the members' keys may open it. `None`: it is void whatever anybody gives, for it names another window than its own, an epoch whose keys nobody has any
/// more or yet, a window without keys, or fewer seats than open it or one without keys.
pub fn window_of(known: &Epochs, slot: u64, payload: &[u8]) -> Option<At> {
    let (window, rest) = payload.split_first_chunk::<8>()?;
    let at = (u64::from_le_bytes(*rest.first_chunk()?), u64::from_le_bytes(*window));
    let keys = known.get(&at.0)?.as_ref()?.keys();
    (at.1 == window_at(slot) && keys.covers(at.1) && sealed_to(keys, payload).is_some()).then_some(at)
}

// --- The members' columns ---

/// The members' columns of the windows that come and of those whose entries are still shut.
#[derive(Default)]
pub struct Columns(BTreeMap<At, BTreeMap<u32, SingleUseTicketColumn>>);

impl Columns {
    /// Have the column `k` of the window `at`, if it is its member's by `keys`.
    pub fn put(&mut self, keys: &L1WindowEpoch, at: At, k: &SingleUseTicketColumn) -> bool {
        let member = k.member as u32;
        let good = !self.has(at, member) && keys.keys().epoch == at.0 && verify_l1_window_column(keys.setup(), keys.keys(), at.1, k).is_ok();
        if good {
            self.0.entry(at).or_default().insert(member, k.clone());
        }
        good
    }

    pub fn has(&self, at: At, member: u32) -> bool {
        self.0.get(&at).is_some_and(|l| l.contains_key(&member))
    }

    pub fn get(&self, at: At) -> impl Iterator<Item = &SingleUseTicketColumn> + '_ {
        self.0.get(&at).into_iter().flat_map(|l| l.values())
    }

    /// The seats of `keys` whose columns of its window `window` are not here.
    pub fn lacks(&self, keys: &L1WindowKeys, window: u64) -> Vec<u32> {
        keys.seats().map(|i| i as u32).filter(|i| !self.has((keys.epoch, window), *i)).collect()
    }

    pub fn windows(&self) -> impl Iterator<Item = At> + '_ {
        self.0.keys().copied()
    }

    pub fn retain(&mut self, keep: impl Fn(&At) -> bool) {
        self.0.retain(|at, _| keep(at));
    }
}

/// The pieces of `whole`, of these sizes.
#[cfg(test)]
pub(crate) fn cut(whole: &[u8], sizes: &[usize]) -> Vec<Vec<u8>> {
    let mut rest = whole;
    sizes.iter().enumerate().map(|(i, k)| {
        let (now, after) = rest.split_at(*k);
        rest = after;
        [&PIECE[..], &whole_digest(whole), &[i as u8, sizes.len() as u8], now].concat()
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::slot_encrypt::seal_l1_window_ticket;

    fn roster(epoch: u64) -> Handoff {
        Handoff { instance: [7; 32], epoch, members_root: [8; 32], committee_size: 4, fault_bound: 1, quorum: 3, prev_entry: [0; 32], prev_closing_batch: [0; 32] }
    }

    #[test]
    fn a_word_is_its_members_for_one_roster_and_one_range() {
        let (key, r) = (SigningKey::from_bytes(&[3; 32]), roster(2));
        let holder = key.verifying_key().to_bytes();
        let k = WindowRoot::sign(&key, &r, 1, 9, [5; 32]);
        assert_eq!(WindowRoot::from_bytes(&k.to_bytes()).as_ref(), Some(&k));
        assert!(k.is_of(&r, &holder) && k.is_of(&Handoff { prev_entry: [1; 32], ..r }, &holder));
        for bent in [WindowRoot { member: 2, ..k.clone() }, WindowRoot { first_slab: 8, ..k.clone() }, WindowRoot { root: [6; 32], ..k.clone() }] {
            assert!(!bent.is_of(&r, &holder));
        }
        assert!(!k.is_of(&Handoff { members_root: [9; 32], ..r }, &holder) && !k.is_of(&r, &[1; 32]));
        assert!(!WindowRoot::sign(&key, &r, 1, 9, NO_TICKET_KEYS).is_of(&r, &holder));
        assert_ne!(seed(&r), seed(&roster(3)));
    }

    /// Four windows a slab and two slabs, from window 160 on: a member's keys of them take no time to make.
    const FIRST: u32 = 40;

    struct Net {
        own: Vec<Own>,
        known: Epochs,
        r: Handoff,
    }

    /// The members `who` of four registered their keys of epoch 1.
    fn net(who: &[u32]) -> Net {
        let r = roster(1);
        let own: Vec<_> = (0..4).map(|i| {
            let secret = [i as u8 + 1; 32];
            let tree = sized(&r, i, &secret, FIRST, 2, 1).unwrap();
            Own { tickets_log2: 2, ..Own::new(r, i, secret.into(), tree.into()).unwrap() }
        }).collect();
        let of = who.iter().map(|i| (*i, own[*i as usize].root())).collect();
        let keys = L1WindowKeys { tickets_log2: 2, ..keys(&r, &[], FIRST, &of).unwrap() };
        Net { own, known: Epochs::from([(0, None), (1, Some(L1WindowEpoch::new(keys).unwrap().into()))]), r }
    }

    impl Net {
        fn keys(&self) -> &L1WindowEpoch {
            self.known[&1].as_ref().unwrap()
        }

        /// An entry of `window` that is sealed to `seats`.
        fn entry(&self, window: u64, seats: &[usize], what: &[u8]) -> Entry {
            let of = panzk_zkvm::solana_squared::Deposit { kind: dsig_solana_wire::bridge_vault::KIND_SEAL, ..panzk_zkvm::solana_squared::Deposit::value(0, [5; 50]) };
            let header = l1_entry_header(&[0; 32], 0, &of.back, &[5; 32], INBOX_KIND_FORCED_EPOCH_ENVELOPE, 0);
            let columns: Vec<_> = seats.iter().map(|i| self.own[*i].column(window).unwrap()).collect();
            let ticket = self.keys().ticket(window, &columns).unwrap();
            let brings = seal_l1_window_ticket(&ticket, &self.r.instance, &header, what, &[6; 32]).unwrap().0;
            Entry { of, brings }
        }

        fn open(&self, e: &Entry, w: u64, columns: &[SingleUseTicketColumn], given: &[Release]) -> Result<Option<Vec<u8>>, String> {
            Pending::of((1, w), e, 0).open(self.keys(), &self.r.instance, &e.brings, columns, given)
        }
    }

    /// Of four members one never gives. The other three open what was sealed to all four, with two there is no answer, and what one of them gave for another window counts for nothing.
    #[test]
    fn three_members_open_an_entry_that_the_fourth_keeps_silent_about() {
        let n = net(&[0, 1, 2, 3]);
        let (w, e) = (163, n.entry(163, &[0, 1, 2, 3], b"order"));
        assert_eq!(window_of(&n.known, w * 64 + 63, &e.brings), Some((1, w)));
        let columns: Vec<_> = n.own.iter().map(|o| o.column(w).unwrap()).collect();
        let mut given: Vec<_> = n.own[..2].iter().map(|o| o.release(w).unwrap()).collect();
        given.push(n.own[2].release(w + 1).unwrap());
        assert!(n.open(&e, w, &columns, &given).unwrap_err().contains("TooFewReleases"));
        given.push(n.own[2].release(w).unwrap());
        assert_eq!(n.open(&e, w, &columns, &given).unwrap().as_deref(), Some(&b"order"[..]));
        assert!(n.open(&e, w, &columns[..3], &given).is_err(), "the silent member's column is needed all the same");
        // Asked again it gives the same.
        assert_eq!(n.own[2].release(w).unwrap(), given[3]);
        // An entry that leaves out one that answers opens with nothing but the silent one's key.
        assert!(n.open(&n.entry(w, &[0, 1, 3], b"order"), w, &columns, &given).is_err());
        // Bytes of the same shape hold nothing, and other bytes than the entry's are not looked at.
        let mut junk = e.clone();
        junk.brings[16..].iter_mut().enumerate().for_each(|(i, b)| *b = (i * 31 + 7) as u8);
        assert_eq!(n.open(&junk, w, &columns, &given), Ok(None));
        assert!(Pending::of((1, w), &e, 0).open(n.keys(), &n.r.instance, &junk.brings, &columns, &given).is_err());
    }

    /// What is void at once: an entry of another window than it was posted in, of an epoch that has no keys or none any more, and what is too short or sealed to too few.
    #[test]
    fn an_entry_of_another_window_or_epoch_is_void_at_once() {
        let n = net(&[0, 1, 2]);
        let (w, e) = (163, n.entry(163, &[0, 1, 2], b"order"));
        let read = |slot: u64, e: &Entry| window_of(&n.known, slot, &e.brings);
        assert_eq!((read(w * 64, &e), read(w * 64 - 1, &e), read(w * 64 + 64, &e)), (Some((1, w)), None, None));
        let bent = |at: usize, to: u64| {
            let mut e = e.clone();
            e.brings[at..at + 8].copy_from_slice(&to.to_le_bytes());
            e
        };
        assert_eq!((read(w * 64, &bent(8, 0)), read(w * 64, &bent(8, 4)), read(7 * 64, &bent(0, 7))), (None, None, None));
        for cut in [0, 7, 8, 15, 16, 1_919] {
            assert_eq!(read(w * 64, &Entry { brings: e.brings[..cut].to_vec(), ..e.clone() }), None);
        }
        // The fourth member has no keys, so nobody can have sealed to it.
        let mut fourth = e.clone();
        let wrap = 16 + GGM_SHARED_C1_BYTES;
        fourth.brings[wrap + 72..wrap + 96].fill(1);
        assert_eq!(read(w * 64, &fourth), None);
        fourth.brings[wrap + 48..wrap + 96].fill(0);
        assert_eq!(read(w * 64, &fourth), None);
    }

    /// Pieces are read in their own order and not the queue's. With one missing, changed, or of another message there is no message, and the rest of the window is read all the same.
    #[test]
    fn a_message_of_several_entries_is_there_whole_or_not_at_all() {
        let whole: Vec<u8> = (0..100).collect();
        let p = cut(&whole, &[40, 40, 20]);
        let all = BTreeMap::from([(4, p[2].clone()), (6, p[0].clone()), (9, p[1].clone())]);
        let of = |l: &BTreeMap<u64, Vec<u8>>| messages(l.iter().map(|(n, b)| (*n, &b[..])));
        assert_eq!(of(&all), BTreeMap::from([(9, (vec![6, 9, 4], whole.clone()))]));
        for n in [4, 6, 9] {
            let mut less = all.clone();
            less.remove(&n);
            assert!(of(&less).is_empty());
            let mut bent = all.clone();
            *bent.get_mut(&n).unwrap().last_mut().unwrap() ^= 1;
            assert!(of(&bent).is_empty());
        }
        // The same piece twice counts once.
        let mut twice = all.clone();
        twice.insert(10, p[0].clone());
        assert_eq!(of(&twice), of(&all));
        // What cannot be a piece is nothing: of more than a message may have, one past the last, and one cut short.
        assert_eq!(read(p[0].clone()), Some(Holds::Piece(p[0].clone())));
        assert_eq!(read(b"alone".to_vec()), Some(Holds::Message(b"alone".to_vec())));
        for bad in [cut(&whole, &[10; 10])[0].clone(), [&PIECE[..], &[0; 32], &[2, 2]].concat(), [&PIECE[..], &[0; 33]].concat()] {
            assert_eq!(read(bad), None);
        }
    }

    #[test]
    fn a_message_in_parts_is_the_text_that_they_make() {
        let parts = [&PARTS[..], &[0, 2, 0], b"{\"", &[1, 2, 0, 0xab, 0x01], &[0, 1, 0], b"}"].concat();
        assert_eq!(text_of(parts.clone()), b"{\"ab01}");
        for bad in [parts[..parts.len() - 1].to_vec(), [&parts[..], &[7, 0, 0]].concat(), [&parts[..], &[0]].concat(), b"{}".to_vec()] {
            assert_eq!(text_of(bad.clone()), bad);
        }
    }

    /// However late the ledger takes an entry in, the members have the same time to open it.
    #[test]
    fn whoever_takes_an_entry_in_late_takes_no_time_from_it() {
        let e = Pending { at: (1, 163), amount: 0, back: [0; 32], to: [0; 32], payload: [0; 32], taken: 0, piece: None };
        assert_eq!(e.until(3_000), over(163) + 3_000 + OPEN_SLOTS);
        assert_eq!(Pending { taken: 1 << 40, ..e }.until(3_000), (1 << 40) + OPEN_SLOTS);
    }

    #[test]
    fn a_wallet_is_shown_what_the_vault_has_the_hash_of() {
        let n = net(&[0, 1, 3]);
        assert_eq!(HostKeccak256.keccak256_slices(&[&preimage(n.keys().keys())]), n.keys().key_hash());
    }

    #[test]
    fn a_column_counts_as_its_members_of_its_window_alone() {
        let n = net(&[0, 1, 2]);
        let mut have = Columns::default();
        let good = n.own[1].column(163).unwrap();
        assert!(!have.put(n.keys(), (1, 164), &good) && !have.put(n.keys(), (0, 163), &good));
        assert!(!have.put(n.keys(), (1, 163), &SingleUseTicketColumn { member: 0, ..good.clone() }));
        assert!(!have.put(n.keys(), (1, 163), &n.own[3].column(163).unwrap()), "it has no keys of the epoch");
        assert!(have.put(n.keys(), (1, 163), &good) && !have.put(n.keys(), (1, 163), &good));
        assert_eq!((have.lacks(n.keys().keys(), 163), have.get((1, 163)).count()), (vec![0, 2], 1));
        have.retain(|at| at.1 > 163);
        assert_eq!(have.get((1, 163)).count(), 0);
    }

    #[test]
    #[ignore = "measures the tree that a member makes once an epoch"]
    fn what_a_members_tree_costs() {
        let t = std::time::Instant::now();
        tree(&roster(1), 0, &[1; 32], 200).unwrap();
        println!("{} windows in {:?}", 1u32 << (TICKETS_LOG2 + SLABS_LOG2), t.elapsed());
    }
}
