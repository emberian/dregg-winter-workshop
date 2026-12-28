// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shielded cash in a step ledger, and swaps of it against a public pool (Lean `PanZk.Zkvm.ShieldedPublicLiquidity`,
//! `PanZk.Pool.SwapClear`).
//!
//! An account under a [`ShieldedKey`] holds `DRGPOOL5` notes: its port has the lamports and the tokens of all of them, and its
//! commitment is of the tree of their commitments, the roots notes may be spent under, and the nullifiers ([`View`]). A leg of it
//! is one [`Op`]:
//!
//! * [`Op::Shield`] makes notes of what another account of the transaction pays in;
//! * [`Op::Swap`] trades many owners' notes with one public venue of the ledger, at once: a constant-product pool ([`super::fission`]),
//!   a concentrated-liquidity pool ([`super::fission_clmm`]) or an order book ([`super::fission_lob`]), whichever account the key names;
//! * [`Op::Flow`] pays every order of a flow curve that cleared, two notes each, whether it was filled or not ([`super::flow_keeper`]);
//! * [`Op::Exit`] spends a note to an address above;
//! * [`Op::Renew`] spends a note into new ones of this account, and nothing moves: a payment inside it, or an owner that takes back an
//!   intent before its last slot.
//!
//! **A swap.** An owner proves with its own spend key that it makes one of its notes an *intent note* ([`intend`]): the terms are in
//! the note's tag, so whoever clears it can pay nobody else and no less ([`Offer`]). The proof is a `Pool5Spend` proof bound to
//! this account, the pool and a last slot. Whoever clears a batch or checks it learns the offers, and no key. It finds the price at which they and the pool
//! come out even ([`clear`]): what goes one way is paid with what comes the other way, and the rest is one order to the public pool, at
//! whose price everybody trades. Two sides that nearly meet trade between what the pool asks and what it pays, beside an order of the least
//! size. One proof shows that every intent that is spent has its payout note at one rate, and that every intent the leg names and does not
//! spend ([`Swap::passed`]) would not be paid more than its limit and [`NEAR`] units. The first may be filled in part, and then the rest is its
//! owner's again. So a batch leaves out nobody that it names and the price serves (Lean `PanZk.Pool.SwapClearBest`). Which intents it names
//! is the clearer's choice: nothing proves that one that waited was offered to it, and a ledger's node lists those that it saw and that were left out.
//!
//! **An intent that is not filled costs nothing.** It is a proof about a note that stays where it is. Its owner spends the note as if there had
//! been no intent, at any time ([`Shielded::renew`], [`Shielded::exit`]), and whichever leg comes first has the nullifier (Lean
//! `PanZk.Zkvm.ShieldedIntentReclaim`). After its last slot no swap takes it.
//!
//! **What an observer sees** of a swap is the order the account gave the pool and what it was paid, the rate, the fee, how many intents were
//! filled and how many not, the nullifiers of the first and the commitments. No amount, direction, limit or owner of any of them is in a
//! leg. An owner that is alone in a batch trades the batch's amount: what is hidden is who among the owners traded what.
//!
//! **Nullifiers** live in one global dynamic-depth sorted-gap Merkle tree ([`super::global_nullifiers`],
//! Lean `PanZk.Pool.GlobalNullifiers`, `PanZk.Pool.SortedGapNft`): it starts at depth
//! [`NULLIFIER_START_DEPTH`](super::shielded_note::NULLIFIER_START_DEPTH) (`16`, `65,536` leaves) and
//! doubles in `O(1)` (`HNode(root, empty[d])`) whenever `next == 2^d` up to
//! [`NULLIFIER_MAX_DEPTH`](super::shielded_note::NULLIFIER_MAX_DEPTH) (`40`, `~1.1e12` leaves). The
//! account keeps only `(depth, root, next)` (66 bytes) — never an epoch ladder or active window. Every
//! spend carries one single-nullifier sorted-gap insertion witness against the global root (`O(depth)`
//! bytes, independent of note age or elapsed quiet time), so all spends look identical in structure
//! and reveal nothing of a note's age.
//!
//! **When the ledger has ended** and its vault on Solana is frozen, the account stays as the last settled batch left it, and the owner of a
//! note leaves with it ([`Shielded::leave`], Lean `PanZk.Zkvm.ShieldedFrozenExit`): it proves a spend once more, for the slab verifier
//! that the account's key names ([`super::shielded_note::WayOut`]), and shows the vault the key, the notes' state and one global-tree
//! gap opening for each of its two nullifiers ([`Shielded::shown_unspent`]). The vault reads these as
//! `dsig_solana_wire::note_out` says, pays what the spend moves out, and keeps the two nullifiers.
//!
//! For an account whose spends keep the routed note key, birth and cover private, opt in at
//! creation with [`ShieldedKey::hiding`]. See [`hiding`] for the receiver state and wire.

mod leaving;
pub use leaving::Leaving;

pub mod flow_clear;
pub mod hiding;
pub use hiding::{HidingKey, HidingLeg, HidingShielded};

use dsig_solana_wire::ledger_run::Crossing;
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use dreggference_wire::pool_spend::quad_node_hash;
use dreggference_wire::pool5::{
    DrgPool5Note, DynamicPool5Tree, POOL5_QUAD_CAP, POOL5_QUAD_DEPTH, POOL5_QUAD_MAX_DEPTH,
    POOL5_QUAD_START_CAP, POOL5_QUAD_ZERO_HASHES, pool5_nullifier,
};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit};
use dsig_solana_wire::claim_run::{self, Head, Refused, shielded as on_l1};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::wire;
use dsig_solana_wire::prover::{ProvedSlab, encode_slbc_vk_payload_for_sbf, extend_slbc_witness, prove_solana_slab_batch_for_sbf};

use crate::checked;

use super::fission::{self, Ask, Book, Order, Pool, PoolKey};
use super::fission_clmm::{self, ClmmKey, ClmmPool};
use super::fission_lob::{self, LobKey, Orderbook};
use super::flow_curve::FlowSide;
use super::flow_keeper::{CLEARING_FEE, FlowClear, KeeperFillCap, clearing_fee};
pub use super::flow_settle::l1_flow_key;
use super::flow_settle::{self, SelfTerms, Settled, Terms};
use super::global_nullifiers::{self, GlobalArchive, GlobalBatchRebaser, GlobalSpend, GlobalVerifier, Refusal};
use super::shielded_note::{NEAR, NULLIFIER_MAX_DEPTH, NULLIFIER_START_DEPTH, SPREAD, TERMS_TAG, asset_of_note, consolidate_binding, exit_binding, exit_notes, exit_notes_of, flow_order_binding_of, flow_self_settle_binding, flow_settle_binding, intent_notes, intent_notes_for, masp_exit_binding, pay_binding, renew_binding, renew_notes, renew_notes_from_total, swap_binding};
pub use super::shielded_note::{
    CIRCUITS, CLEAR_KEY_SBF, CONSOLIDATE_CIRCUIT, ConsolidateInput, ConsolidateJob, Consolidating, FLOW_KEY_SBF, Hash, MASP_ASSET, NoteRecord, Offer, Owned, Rate, SPEND_KEY_SBF, SecondInput, ShieldedKey, Spending, WayOut, bytes, note_asset, owner_of, pay_to, receive, scope, shield_salt, words,
};
pub use super::shielded_consolidate::{Consolidation, consolidate_circuit};
pub use super::shielded_payword::{PayWordSettlement, payword_binding, payword_circuit};
pub use super::shielded_spend::{Proven, Spend, l1_spend_key, spend_circuit, tier};
use super::step::{LIMIT, Ledger, Root, short, tx_of, wide};
use super::tape::Tape;
use super::{Asset, Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;

pub use panzk_notes::solana_squared::note_keys::SLOTS;
/// Initial and maximum depth of the global dynamic-depth sorted-gap nullifier tree.
pub const NULLIFIER_DEPTH_RANGE: (usize, usize) = (NULLIFIER_START_DEPTH, NULLIFIER_MAX_DEPTH);
/// Roots a note may be spent under: the last ones, one a leg. An offer that waits is good while the account keeps its root. A frozen vault reads as many.
pub use dsig_solana_wire::note_out::ANCHORS;
const NOTE_TAG: &[u8] = b"DRGPN5\x01";

fn salt_words(s: &[u8; 24]) -> [u64; 3] {
    std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

// --- Circuits ---

/// Lean `SwapClear.clearKey 16`: `clearCircuit 16` without the words that are linear in others.
fn clear_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        let c = LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../../panzk-zkvm/artifacts/private_defi/swap_clear_16.slbc")).expect("the clearing circuit loads");
        assert_eq!([spend_circuit().digest50(), c.digest50()], CIRCUITS.each_ref(), "the circuits that keys of accounts name");
        c
    })
}

const L1_CLEAR: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/private_defi/swap_clear_6.slbc");

/// `SwapClear.clearKey 6` as the verifier on Solana has it, and the digest it is sealed under there.
pub fn l1_clear_key() -> (&'static [u8], [u8; 32]) {
    static K: OnceLock<(Vec<u8>, [u8; 32])> = OnceLock::new();
    let k = K.get_or_init(|| encode_slbc_vk_payload_for_sbf(L1_CLEAR).expect("the clearing circuit lowers to the verifier on Solana"));
    assert_eq!([l1_spend_key().1, k.1], [SPEND_KEY_SBF, CLEAR_KEY_SBF], "the circuits that keys of accounts name");
    (&k.0, k.1)
}

/// The trace of `clearKey n` that a trace of Lean `clearCircuit n` gives (`clearKey_complete`), for the circuit of an account's key: its words, read at the kept ones.
fn kept_words(flat: &[u64], l1: bool) -> Vec<u64> {
    let (own, theirs): (&[u8], &[u8]) = (include_bytes!("../../../panzk-zkvm/artifacts/private_defi/swap_clear_16.kept"), include_bytes!("../../../panzk-zkvm/artifacts/private_defi/swap_clear_6.kept"));
    let kept = if l1 { theirs } else { own }.as_chunks::<4>().0;
    kept.iter().map(|k| flat[u32::from_le_bytes(*k) as usize]).collect()
}

// --- The key and the commitment ---

/// The note tree as whoever only adds to it holds it: how many notes, and on the path of the next one the full nodes to its left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frontier {
    next: u64,
    // The last row holds the carry at exactly 4^20.
    left: [[Hash; 3]; POOL5_QUAD_MAX_DEPTH + 1],
}

impl Default for Frontier {
    fn default() -> Self {
        Frontier { next: 0, left: [[[0; 32]; 3]; POOL5_QUAD_MAX_DEPTH + 1] }
    }
}

impl Frontier {
    pub(super) fn note_count(&self) -> u64 {
        self.next
    }

    fn digit(&self, level: usize) -> usize {
        (self.next >> (2 * level)) as usize & 3
    }

    /// How many notes, and the full nodes left of the next one.
    pub(crate) fn shape(&self) -> (u64, Vec<u8>) {
        (self.next, (0..=POOL5_QUAD_MAX_DEPTH).flat_map(|l| self.left[l][..self.digit(l)].concat()).collect())
    }

    pub fn depth(&self) -> usize {
        if self.next < POOL5_QUAD_START_CAP { POOL5_QUAD_DEPTH } else { POOL5_QUAD_MAX_DEPTH }
    }

    pub fn root(&self) -> Hash {
        if self.next == POOL5_QUAD_CAP {
            return self.left[POOL5_QUAD_MAX_DEPTH][0];
        }
        (0..self.depth()).fold(POOL5_QUAD_ZERO_HASHES[0], |x, l| {
            let d = self.digit(l);
            quad_node_hash(&std::array::from_fn(|i| if i < d { self.left[l][i] } else if i == d { x } else { POOL5_QUAD_ZERO_HASHES[l] }))
        })
    }

    /// Add a note. `None` when the tree is full, or for the commitment that stands for no note.
    pub fn push(&mut self, cm: &Hash) -> Option<()> {
        if self.next >= POOL5_QUAD_CAP || *cm == POOL5_QUAD_ZERO_HASHES[0] {
            return None;
        }
        let mut x = *cm;
        for l in 0..=POOL5_QUAD_MAX_DEPTH {
            let d = self.digit(l);
            if d < 3 {
                self.left[l][d] = x;
                break;
            }
            let [a, b, c] = self.left[l];
            x = quad_node_hash(&[a, b, c, x]);
            self.left[l] = [[0; 32]; 3];
        }
        self.next += 1;
        Some(())
    }
}

/// What shows one nullifier unspent and records it into the global dynamic-depth sorted-gap tree.
pub type Routed = GlobalSpend;

/// A shielded account's state as its receiver needs it (constant 66-byte global nullifier state
/// `(depth, root, next)`).
#[derive(Clone, Debug)]
pub struct View {
    pub notes: Frontier,
    /// The last roots, newest last.
    pub anchors: Vec<Hash>,
    pub nullifiers: GlobalVerifier,
    /// Escrows of cleared keeperless flow orders awaiting owner self-settlement (`PanZk.Pool.FlowSelfSettle.Pending`).
    pub pending: BTreeMap<Hash, FlowClear>,
    /// The venue's reserve (Lean `PanZk.Pool.FlowReserve`): lamports and tokens that the account's port holds beyond its notes, because the
    /// crossings of its flow curve were paid above the batches' prices. A crossing that is paid a little under the batch's price takes the
    /// difference from here ([`FlowCrossing`]). An account whose legs L1 follows keeps none.
    pub reserve: [u64; 2],
}

impl View {
    /// Show the view, then one global-tree opening per nullifier in `nfs`.
    /// Used by both native (`note_out`, 2 nullifiers) and partition (`EscapePartition`, 1 nullifier) accounts.
    pub fn show_unspent(&self, archive: &GlobalArchive, nfs: &[Hash]) -> Result<Vec<Vec<u8>>, String> {
        let v = &self.nullifiers;
        let opening = |o: &global_nullifiers::Opening| [&o.idx.to_le_bytes()[..], &o.leaf.lo, &o.leaf.hi, o.siblings.as_flattened()].concat();
        let mut opens = Vec::new();
        for nf in nfs {
            let open = archive.open(nf).ok_or_else(|| "a note spent before".to_string())?;
            v.accept_opened(nf, &open).map_err(|e| format!("a note spent before, or its history: {e:?}"))?;
            opens.extend(opening(&open));
        }
        Ok(vec![self.shown(), opens])
    }

    /// The state of an account with no notes.
    pub fn new() -> Self {
        View { notes: Frontier::default(), anchors: Vec::new(), nullifiers: GlobalVerifier::new(), pending: BTreeMap::new(), reserve: [0; 2] }
    }

    /// The 50-byte digest that the pending keeperless flow escrows are folded over: the notes' frontier, and the reserve where there is one.
    /// A wallet takes it as it is given ([`Self::growing`] of it and the pending escrows is what the account's commitment opens to).
    pub fn flow_pending_base(&self) -> Digest {
        let (next, left) = self.notes.shape();
        let size = if next < POOL5_QUAD_START_CAP { 4 } else { 8 };
        let tree = digest50(b"solana-squared.shielded-notes/v1", &[&next.to_le_bytes()[..size], &left]);
        if self.reserve == [0; 2] {
            return tree;
        }
        digest50(b"solana-squared.flow-reserve/v1", &[&tree, self.reserve.map(u64::to_le_bytes).as_flattened()])
    }

    /// The digest of the notes' tree as it grows: how many notes, and the full nodes left of the next one.
    fn growing(&self) -> Digest {
        super::shielded_note::pending_growing(&self.flow_pending_base(), &self.pending_leaves())
    }

    pub(crate) fn pending_leaves(&self) -> Vec<Digest> {
        self.pending.iter().map(|(cm, clear)| super::shielded_note::pending_leaf(cm, &clear.to_bytes())).collect()
    }

    /// What shows a frozen vault that the escrow `cm` waits here, cleared at what is returned beside it: the base that the waiting escrows are folded over, the
    /// leaf's place, and its siblings (Lean `SolanaLift.Shown.EscapeItem`).
    pub fn pending_shown(&self, cm: &Hash) -> Option<(FlowClear, Vec<u8>)> {
        let at = self.pending.keys().position(|k| k == cm)?;
        let path = super::shielded_note::pending_path(&self.pending_leaves(), at)?;
        Some((self.pending[cm], [&self.flow_pending_base()[..], &(at as u64).to_le_bytes(), path.as_flattened()].concat()))
    }

    pub fn commitment(&self) -> Root {
        short(&digest50(b"solana-squared.shielded/v3", &[&self.growing(), self.anchors.as_flattened(), &self.nullifiers.commitment()]))
    }

    /// What the commitment is of, as a frozen vault reads it (`dsig_solana_wire::note_out`): the digest of the notes' tree, how many roots,
    /// in two bytes, and each, and of the nullifiers what their digest is of ([`GlobalVerifier::committed`]).
    pub fn shown(&self) -> Vec<u8> {
        [&self.growing()[..], &(self.anchors.len() as u16).to_le_bytes(), self.anchors.as_flattened(), &self.nullifiers.committed().concat()].concat()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        // The two high bits of the roots' count say what follows the roots.
        const _: () = assert!(ANCHORS < 0x4000);
        let (next, left) = self.notes.shape();
        let has_pending = !self.pending.is_empty();
        let has_reserve = self.reserve != [0; 2];
        let n_tag = (self.anchors.len() as u16) | if has_pending { 0x8000 } else { 0 } | if has_reserve { 0x4000 } else { 0 };
        // The old encoding could never have a live leaf index above 4^12.
        let mut out = if next < POOL5_QUAD_START_CAP {
            (next as u32).to_le_bytes().to_vec()
        } else {
            [u32::MAX.to_le_bytes().as_slice(), &next.to_le_bytes()].concat()
        };
        out.extend(left);
        out.extend(n_tag.to_le_bytes());
        out.extend_from_slice(self.anchors.as_flattened());
        if has_reserve {
            out.extend(self.reserve.map(u64::to_le_bytes).as_flattened());
        }
        if has_pending {
            out.extend((self.pending.len() as u32).to_le_bytes());
            for (cm, clear) in &self.pending {
                out.extend_from_slice(cm);
                out.extend_from_slice(&clear.to_bytes());
            }
        }
        out.extend(self.nullifiers.to_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (next, mut b) = b.split_first_chunk::<4>()?;
        let hash = |b: &mut &[u8]| {
            let (h, rest) = b.split_first_chunk::<32>()?;
            *b = rest;
            Some(*h)
        };
        let next = match u32::from_le_bytes(*next) {
            u32::MAX => {
                let (n, rest) = b.split_first_chunk::<8>()?;
                b = rest;
                let n = u64::from_le_bytes(*n);
                if !(POOL5_QUAD_START_CAP..=POOL5_QUAD_CAP).contains(&n) {
                    return None;
                }
                n
            }
            n if u64::from(n) < POOL5_QUAD_START_CAP => u64::from(n),
            _ => return None,
        };
        let mut notes = Frontier { next, ..Frontier::default() };
        for l in 0..=POOL5_QUAD_MAX_DEPTH {
            for i in 0..notes.digit(l) {
                notes.left[l][i] = hash(&mut b)?;
            }
        }
        let (n_raw, mut b) = b.split_first_chunk::<2>()?;
        let n_raw = u16::from_le_bytes(*n_raw);
        let has_pending = (n_raw & 0x8000) != 0;
        let has_reserve = (n_raw & 0x4000) != 0;
        let n = usize::from(n_raw & 0x3FFF);
        if n > ANCHORS {
            return None;
        }
        let anchors = (0..n).map(|_| hash(&mut b)).collect::<Option<Vec<_>>>()?;
        let mut reserve = [0u64; 2];
        if has_reserve {
            let (r, rest) = b.split_first_chunk::<16>()?;
            b = rest;
            reserve = [u64::from_le_bytes(r[..8].try_into().expect("8 bytes")), u64::from_le_bytes(r[8..].try_into().expect("8 bytes"))];
            // One state has one encoding.
            if reserve == [0; 2] {
                return None;
            }
        }
        let mut pending = BTreeMap::new();
        if has_pending {
            let (p_len, rest) = b.split_first_chunk::<4>()?;
            b = rest;
            let p_len = u32::from_le_bytes(*p_len) as usize;
            if p_len > b.len() / 65 {
                return None;
            }
            for _ in 0..p_len {
                let cm = hash(&mut b)?;
                let (c_bytes, rest) = b.split_first_chunk::<33>()?;
                b = rest;
                let clear = FlowClear::from_bytes(c_bytes)?;
                if cm == [0; 32] || !clear.well_formed() || pending.insert(cm, clear).is_some() {
                    return None;
                }
            }
        }
        Some(View { notes, anchors, nullifiers: GlobalVerifier::from_bytes(b)?, pending, reserve })
    }

    /// Record a cleared keeperless escrow awaiting owner self-settlement (Lean `Pending`, preserving `Nodup`).
    pub(super) fn add_pending(&mut self, cm: Hash, clear: FlowClear) -> Result<(), String> {
        if cm == [0; 32] || self.pending.contains_key(&cm) || self.pending.len() >> super::shielded_note::PENDING_DEPTH != 0 {
            return Err("a flow escrow of nothing, one that waits already, or one more than the account holds".into());
        }
        self.pending.insert(cm, clear);
        Ok(())
    }

    /// Consume a pending cleared escrow once (Lean `Pending.take`, `self_settle_nullifier_prevents_double_claim`).
    pub(super) fn take_pending(&mut self, cm: &Hash) -> Result<FlowClear, String> {
        self.pending.remove(cm).ok_or_else(|| "no pending cleared flow escrow with this commitment".into())
    }

    /// What [`GlobalVerifier::commitment`] is in `shown` ([`Self::shown`]), when that is of the account whose commitment is `account`.
    pub fn nullifiers_of(shown: &[u8], account: &Root) -> Option<Digest> {
        super::shielded_note::nullifiers_commitment_of_shown(shown, account)
    }

    /// No-op: the global sorted-gap nullifier tree requires zero epoch rollovers.
    /// Spend `nfs` sequentially against the global sorted-gap tree (auto-doubling depth when full).
    pub(super) fn spend(&mut self, nfs: &[Hash], routed: &[Routed]) -> Result<(), String> {
        if nfs.len() != routed.len() {
            return Err("a nullifier without its history, or a history without its nullifier".into());
        }
        for (nf, r) in nfs.iter().zip(routed) {
            if r.nk != *nf {
                return Err("a history of another nullifier".into());
            }
            self.nullifiers.spend(r).map_err(|e| match e {
                Refusal::Full => "the global nullifier tree reached its maximum depth".to_string(),
                e => format!("a note spent before, or its history: {e:?}"),
            })?;
        }
        Ok(())
    }

    pub(super) fn add(&mut self, cms: impl IntoIterator<Item = Hash>) -> Result<(), String> {
        cms.into_iter().try_for_each(|c| self.notes.push(&c).ok_or("a note the tree does not take".into()))
    }

    /// The root after a leg may be spent under from now on.
    pub(super) fn close(&mut self) {
        self.anchors.push(self.notes.root());
        let old = self.anchors.len().saturating_sub(ANCHORS);
        self.anchors.drain(..old);
    }
}

/// One offer that is filled: its place among the offers, how much of it is taken, and what that is paid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fill {
    pub at: usize,
    pub take: u64,
    pub paid: u64,
}

/// What a batch of offers comes to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clearing {
    /// The one order to the public pool.
    pub ask: Ask,
    /// What the pool pays for it.
    pub paid: u64,
    pub fee: u64,
    pub rate: Rate,
    /// Who is paid. All of each is taken, but for the first.
    pub fills: Vec<Fill>,
    /// Who the rate does not reach.
    pub passed: Vec<usize>,
    /// What is left of the first.
    pub left: u64,
    /// The lamports and tokens rounding leaves.
    pub rest: [u64; 2],
}

impl Clearing {
    /// What offer `at` is paid. `None` when it is passed over.
    pub fn paid_to(&self, at: usize) -> Option<u64> {
        self.fills.iter().find(|f| f.at == at).map(|f| f.paid)
    }
}

/// What a shielded account moves when its order `ask` for `(NATIVE, asset)` on `pool` was paid `paid`.
fn moves_for(key: &ShieldedKey, pool: Key, asset: Asset, ask: &Ask, paid: u64, fee: u64) -> Option<[i64; 2]> {
    if paid == 0 || asset == NATIVE {
        return None;
    }
    let m = Order { pool, asset, ask: *ask, fee, until: 0 }.moves(paid)?;
    // Lamports and tokens go opposite ways, or there is no rate.
    (m.iter().all(|n| n.unsigned_abs() >= key.floor.max(1)) && (m[0] > 0) != (m[1] > 0)).then_some(m)
}

/// What a shielded account moves when its order `ask` was paid `paid`.
fn moves(key: &ShieldedKey, ask: &Ask, paid: u64, fee: u64) -> Option<[i64; 2]> {
    moves_for(key, key.pool, key.asset, ask, paid, fee)
}

const PARTS: u128 = 10_000;
/// Words of a rate are below this.
const RATE_LIMIT: u64 = 1 << 50;

/// Whether an account that moves `m` may pay its owners `rate` (Lean `SwapPub.Priced`, `Shown.one`): who gives what the pool is given is paid as the
/// account is, to a part of 10,000, the others at least that less [`SPREAD`], and the two rates together are no better than one price.
fn priced(m: [i64; 2], rate: &Rate) -> bool {
    if (m[0] > 0) == (m[1] > 0) || m.contains(&0) || rate.iter().any(|w| *w == 0 || *w >= RATE_LIMIT) || m.iter().any(|n| n.unsigned_abs() >= LIMIT) {
        return false;
    }
    let ([l, t], [a, b, c, d]) = (m.map(|n| u128::from(n.unsigned_abs())), rate.map(u128::from));
    let as_good = |off: u128, gave: u128, gotten: u128, x: u128, y: u128| gotten * x * (PARTS - off) <= y * gave * PARTS;
    let (lamports, tokens) = if m[0] < 0 { (1, SPREAD.into()) } else { (SPREAD.into(), 1) };
    as_good(lamports, l, t, a, b) && as_good(tokens, t, l, d, c) && b * c <= a * d
}

/// The public venue a shielded account trades with, as it is before the order.
#[derive(Clone, Copy, Debug)]
pub enum PublicVenue<'a> {
    Pool(&'a PoolKey, &'a Pool),
    Clmm(&'a ClmmKey, &'a ClmmPool),
    Orderbook(&'a LobKey, &'a Orderbook),
}

impl PublicVenue<'_> {
    /// What the venue pays for an order alone; `0` when it is not filled, and `None` for one it has no lane for.
    pub fn paid(&self, ask: Ask) -> Option<u64> {
        Some(match self {
            PublicVenue::Pool(key, pool) => fission::replay(key, pool, &[ask])?.1[0],
            PublicVenue::Clmm(key, pool) => fission_clmm::replay(key, pool, &[ask.into()])?.1[0],
            PublicVenue::Orderbook(key, book) => fission_lob::replay_asks(key, book, &[ask])?.1[0],
        })
    }

    /// The largest order of at most `max` that the venue fills: ticks and resting quotes end somewhere. `0` when it fills none.
    fn deepest(&self, sell: bool, max: u64) -> u64 {
        let fills = |amount: u64| self.paid(Ask { sell, amount, least: 1 }).is_some_and(|p| p != 0);
        if fills(max) {
            return max;
        }
        // An order that fills, by halves; then the last one below the least that does not.
        let mut lo = max / 2;
        while lo != 0 && !fills(lo) {
            lo /= 2;
        }
        let mut hi = (2 * lo + 1).min(max);
        while hi - lo > 1 && lo != 0 {
            let mid = lo + (hi - lo) / 2;
            if fills(mid) { lo = mid } else { hi = mid }
        }
        lo
    }
}

/// [`clear_on`] a constant-product pool.
pub fn clear(key: &ShieldedKey, amm: &PoolKey, pool: &Pool, offers: &[Offer], fee: u64) -> Option<Clearing> {
    clear_on(key, PublicVenue::Pool(amm, pool), offers, fee)
}

/// [`clear_on`] a concentrated-liquidity pool.
pub fn clear_clmm(key: &ShieldedKey, amm: &ClmmKey, pool: &ClmmPool, offers: &[Offer], fee: u64) -> Option<Clearing> {
    clear_on(key, PublicVenue::Clmm(amm, pool), offers, fee)
}

/// [`clear_on`] an order book.
pub fn clear_lob(key: &ShieldedKey, lob: &LobKey, book: &Orderbook, offers: &[Offer], fee: u64) -> Option<Clearing> {
    clear_on(key, PublicVenue::Orderbook(lob, book), offers, fee)
}

/// An order of the account's to its venue, and what the account moves by it.
#[derive(Clone, Copy)]
struct Trade {
    ask: Ask,
    paid: u64,
    m: [i64; 2],
}

impl Trade {
    /// What the account gives and what it gets.
    fn sides(&self) -> [u128; 2] {
        let [l, t] = self.m.map(|n| u128::from(n.unsigned_abs()));
        if self.ask.sell { [t, l] } else { [l, t] }
    }

    /// The rate at which who gives what the pool is given is paid `b` for `a`, and who gives the other asset `back` for `b`.
    fn rate(&self, a: u64, b: u64, back: u64) -> Rate {
        if self.ask.sell { [b, back, b, a] } else { [a, b, back, b] }
    }
}

/// The offers, and what is asked of a clearing of them.
struct Batch<'a> {
    offers: &'a [Offer],
    slack: [u64; 2],
}

/// Who is filled, how much is left of the first, and the rests.
type Filled = (Vec<Fill>, u64, [u64; 2]);

impl Batch<'_> {
    /// What the account has over, of both assets, when it moves `m` and takes `takes` of the offers.
    fn rests(&self, m: [i64; 2], rate: &Rate, takes: &[u64]) -> Option<[i128; 2]> {
        let mut r = m.map(i128::from);
        for (o, take) in self.offers.iter().zip(takes) {
            r[o.sell as usize] += i128::from(*take);
            r[!o.sell as usize] -= i128::from(o.pays(rate, *take)?);
        }
        Some(r)
    }

    /// All of every offer whose limit `rate` meets.
    fn met(&self, rate: &Rate) -> Option<Vec<u64>> {
        self.offers.iter().map(|o| Some(if o.pays(rate, o.amount)? >= o.least { o.amount } else { 0 })).collect()
    }

    /// The rate `a` for `b`, with what lies between the two directions as small as pays for the account's own trade, and `more` units
    /// of what the pool pays. `None` when nobody is there to pay for it.
    fn rate(&self, t: &Trade, a: u64, b: u64, more: u64) -> Option<Rate> {
        let [gave, got] = t.sides();
        let short = i128::try_from(gave * u128::from(b)).ok()? - i128::try_from(got * u128::from(a)).ok()? + i128::from(more) * i128::from(a);
        let (mut back, mut met) = (a, self.met(&t.rate(a, b, a))?);
        while short > 0 {
            let others: i128 = self.offers.iter().zip(&met).filter(|(o, _)| o.sell != t.ask.sell).map(|(_, n)| i128::from(*n)).sum();
            if others == 0 {
                return None;
            }
            back = a.checked_sub(u64::try_from((short + others - 1) / others).ok()?).filter(|b| *b != 0)?;
            // Who is paid less may leave, and then the others pay for more.
            let now = self.met(&t.rate(a, b, back))?;
            if now == met {
                break;
            }
            met = now;
        }
        Some(t.rate(a, b, back))
    }

    /// Fill at `rate` whom it serves. Where that does not come out even, offers at their limit are passed over from the last on, and one of
    /// them is filled in part.
    fn fill(&self, t: &Trade, rate: &Rate) -> Option<Filled> {
        let (x, mut takes, mut part) = (t.ask.sell as usize, self.met(rate)?, None);
        let even = |r: &[i128; 2]| r.iter().zip(self.slack).all(|(r, s)| (0..=i128::from(s)).contains(r));
        for (i, o) in self.offers.iter().enumerate().rev() {
            let r = self.rests(t.m, rate, &takes)?;
            let worth = o.pays(rate, o.amount)?;
            if even(&r) {
                break;
            }
            if takes[i] == 0 || worth > o.least.saturating_add(NEAR) {
                continue;
            }
            // Of what the pool is given there is too much, and this one gives less; or too little, and this one is paid less of it.
            let keep = if o.sell == t.ask.sell && r[x] > 0 {
                i128::from(o.amount) - r[x]
            } else if o.sell != t.ask.sell && r[x] < 0 {
                let paid = i128::from(worth) + r[x];
                let [n, d] = if o.sell { [rate[2], rate[3]] } else { [rate[1], rate[0]] };
                if paid <= 0 { 0 } else { (((paid + 1) * i128::from(d) - 1) / i128::from(n)).min(i128::from(o.amount)) }
            } else {
                continue;
            };
            takes[i] = u64::try_from(keep.max(0)).ok()?;
            if takes[i] != 0 && o.pays(rate, takes[i])? == 0 {
                takes[i] = 0;
            }
            if takes[i] != 0 {
                part = Some(i);
                break;
            }
        }
        let r = self.rests(t.m, rate, &takes)?;
        if !even(&r) || !priced(t.m, rate) {
            return None;
        }
        let order = part.into_iter().chain((0..takes.len()).filter(|i| Some(*i) != part && takes[*i] != 0));
        let fills: Vec<Fill> = order.map(|at| Some(Fill { at, take: takes[at], paid: self.offers[at].pays(rate, takes[at])? })).collect::<Option<_>>()?;
        let left = self.offers[fills.first()?.at].amount - fills[0].take;
        Some((fills, left, r.map(|n| n as u64)))
    }

    /// The price beside the account's trade `t` at which the offers come out even with it.
    fn at(&self, t: &Trade) -> Option<(Rate, Filled)> {
        let [gave, got] = t.sides();
        let up = (RATE_LIMIT / 2) as u128 / gave.max(got).max(1);
        // The account's own price, a rounded up: who gives what it gave is not paid more than it has.
        let (own, b) = if up != 0 { (gave * up, got * up) } else {
            let down = gave.max(got) / (RATE_LIMIT / 2) as u128 + 1;
            (gave.div_ceil(down), got / down)
        };
        let (own, b) = (u64::try_from(own).ok()?, u64::try_from(b).ok().filter(|b| *b != 0)?);
        let (lo, hi) = (own - (u128::from(own) * u128::from(SPREAD) / PARTS) as u64, own + own / PARTS as u64);
        // As the price rises less of what the pool is given comes in, and more of it is owed. Where nobody on the other side is left to pay for the
        // batch, nothing is owed.
        let over = |a: u64| match self.rate(t, a, b, 0) {
            Some(r) => self.rests(t.m, &r, &self.met(&r)?).map(|r| r[t.ask.sell as usize]),
            None => {
                let met = self.met(&t.rate(a, b, a))?;
                Some(self.offers.iter().zip(met).filter(|(o, _)| o.sell == t.ask.sell).map(|(_, n)| i128::from(n)).sum::<i128>() - gave as i128)
            }
        };
        let at = last(lo, hi, |a| over(a).is_some_and(|n| n >= 0));
        let near = [at, at.map(|a| (a + 1).min(hi)), Some(own), Some(lo)];
        near.into_iter().flatten().find_map(|a| {
            [0, 1, 2, 4, 8, 16].into_iter().find_map(|more| {
                let rate = self.rate(t, a, b, more)?;
                Some((rate, self.fill(t, &rate)?))
            })
        })
    }
}

/// The last of `lo..=hi` at which `yes`, which holds from `lo` up to some place. `None` when it does not hold at `lo`.
fn last(lo: u64, hi: u64, yes: impl Fn(u64) -> bool) -> Option<u64> {
    if lo > hi || !yes(lo) {
        return None;
    }
    let (mut lo, mut hi) = (lo, hi);
    while lo < hi {
        let mid = hi - (hi - lo) / 2;
        if yes(mid) { lo = mid } else { hi = mid - 1 }
    }
    Some(lo)
}

/// Clear `offers` against `venue`: the price at which what the served give, what they are paid and one order to the venue come out even, `fee`
/// included. `None` when it finds no such price: nobody's limit is met, there are none, or more than the account's key clears at once, or the venue is not deep enough.
///
/// It is a search over orders, and what is over after rounding and fees does not only fall along it. So it can also miss a price that is there, and then
/// `None` is no proof that nobody's limit is met. Lean `SwapClearBest` is of the clearings that it finds.
///
/// The larger the order, the worse its price: fewer who give what it gives are served, and those on the other side are owed more. So
/// it is the largest order that what comes in still covers. Where even the least order is too large, both ways, the sides meet inside the
/// venue's own spread.
pub fn clear_on(key: &ShieldedKey, venue: PublicVenue<'_>, offers: &[Offer], fee: u64) -> Option<Clearing> {
    if offers.is_empty() || offers.len() > key.slots() || offers.iter().any(|o| o.amount == 0 || o.amount >= LIMIT) {
        return None;
    }
    let of = Batch { offers, slack: key.slack };
    let trade = |sell: bool, amount: u64| -> Option<Trade> {
        let ask = Ask { sell, amount, least: 1 };
        let paid = venue.paid(ask)?;
        Some(Trade { ask, paid, m: moves(key, &ask, paid, fee)? })
    };
    let done = |t: Trade, (rate, (fills, left, rest)): (Rate, Filled)| {
        let passed = (0..offers.len()).filter(|i| fills.iter().all(|f| f.at != *i)).collect();
        Clearing { ask: Ask { least: t.paid, ..t.ask }, paid: t.paid, fee, rate, fills, passed, left, rest }
    };
    // What the account has over of what it gives, at its own price and with all that this price serves.
    let over = |t: &Trade| -> Option<i128> {
        let [gave, got] = t.sides();
        let shift = 128 - gave.max(got).leading_zeros();
        let down = shift.saturating_sub(49);
        let (a, b) = (gave.div_ceil(1 << down) as u64, (got >> down) as u64);
        let rate = t.rate(a, b, a);
        Some(of.rests(t.m, &rate, &of.met(&rate)?)?[t.ask.sell as usize])
    };
    let mut least = Vec::new();
    for sell in [false, true] {
        let most = venue.deepest(sell, LIMIT - 1);
        // The least order the key allows: past it every order is allowed.
        let Some(first) = last(0, most, |n| trade(sell, n).is_none()).map_or(Some(0), |n| (n < most).then_some(n + 1)) else { continue };
        let Some(start) = trade(sell, first) else { continue };
        let covered = |n: u64| trade(sell, n).and_then(|t| over(&t)).is_some_and(|r| r >= 0);
        // The batch's fee weighs less on a larger order, until the pool's price does. From the best of the doublings of the least order down, the
        // first that is covered; past that one, prices only get worse.
        let doublings: Vec<Trade> = (0..62u32).map_while(|k| first.max(1).checked_mul(1u64 << k).filter(|n| *n <= most)).filter_map(|n| trade(sell, n)).collect();
        let worse = |a: &Trade, b: &Trade| a.sides()[1] * b.sides()[0] < b.sides()[1] * a.sides()[0];
        let best = (1..doublings.len()).fold(0, |i, j| if worse(&doublings[i], &doublings[j]) { j } else { i });
        if let Some(i) = (0..=best).rev().find(|i| doublings.get(*i).is_some_and(|t| covered(t.ask.amount))) {
            let to = if i == best { most } else { doublings[i + 1].ask.amount };
            let n = last(doublings[i].ask.amount, to, covered);
            for n in [n, n.and_then(|n| n.checked_add(1)), n.and_then(|n| n.checked_sub(1))].into_iter().flatten().filter(|n| (first..=most).contains(n)) {
                if let Some(t) = trade(sell, n) {
                    if let Some(c) = of.at(&t) {
                        return Some(done(t, c));
                    }
                }
            }
        }
        least.push(start);
    }
    least.into_iter().find_map(|t| Some(done(t, of.at(&t)?)))
}

/// Clear `offers` in a Unified MASP against `venue` for `(NATIVE, asset)` at `pool_key`.
pub fn clear_masp_on(key: &ShieldedKey, asset: Asset, pool_key: Key, venue: PublicVenue<'_>, offers: &[Offer], fee: u64) -> Option<Clearing> {
    if !key.is_masp() || asset == NATIVE {
        return None;
    }
    let pair_key = ShieldedKey { asset, pool: pool_key, ..*key };
    clear_on(&pair_key, venue, offers, fee)
}

/// Clear `offers` inside a Unified MASP purely peer-to-peer at uniform `rate` across ANY distinct pair
/// `pair = [a, b]` (e.g., Bridged SPL USDC <-> Token-2022 / ERC-20 / `DRGRIGHT/v1`), with zero external
/// pool order (`m = [0, 0]`).
pub fn clear_masp_p2p(key: &ShieldedKey, pair: [Asset; 2], offers: &[Offer], rate: Rate) -> Option<Clearing> {
    if !key.is_masp()
        || pair[0] == pair[1]
        || offers.is_empty()
        || offers.len() > key.slots()
        || offers.iter().any(|o| o.amount == 0 || o.amount >= LIMIT)
        || rate.iter().any(|&w| w == 0 || w >= RATE_LIMIT)
        || u128::from(rate[1]) * u128::from(rate[2]) > u128::from(rate[0]) * u128::from(rate[3])
    {
        return None;
    }
    let of = Batch { offers, slack: key.slack };
    let takes = of.met(&rate)?;
    let r = of.rests([0, 0], &rate, &takes)?;
    if !r.iter().zip(key.slack).all(|(x, s)| (0..=i128::from(s)).contains(x)) {
        return None;
    }
    let fills: Vec<Fill> = (0..takes.len())
        .filter(|&i| takes[i] != 0)
        .map(|at| Some(Fill { at, take: takes[at], paid: offers[at].pays(&rate, takes[at])? }))
        .collect::<Option<_>>()?;
    if fills.is_empty() {
        return None;
    }
    let left = offers[fills[0].at].amount - fills[0].take;
    let passed = (0..offers.len()).filter(|i| fills.iter().all(|f| f.at != *i)).collect();
    Some(Clearing {
        ask: Ask { sell: false, amount: 0, least: 0 },
        paid: 0,
        fee: 0,
        rate,
        fills,
        passed,
        left,
        rest: r.map(|n| n as u64),
    })
}

/// The public words of a clearing for an arbitrary pair `pair = [a, b]` (Lean `publics`).
fn clear_words_pair(key: &ShieldedKey, pair: [Asset; 2], m: [i64; 2], rate: &Rate, back: &Hash, slots: &[(Hash, Hash)]) -> Vec<u64> {
    let [a, b] = m;
    let side = |d: i64, slack: u64| [d.max(0) as u64, d.min(0).unsigned_abs(), slack];
    let mut p = Vec::with_capacity(23 + 8 * key.slots());
    p.extend(words(&note_asset(pair[0])));
    p.extend(words(&note_asset(pair[1])));
    p.extend(rate);
    p.extend(side(a, key.slack[0]));
    p.extend(side(b, key.slack[1]));
    p.push(NEAR);
    p.extend(words(back));
    for i in 0..key.slots() {
        let (x, y) = slots.get(i).copied().unwrap_or(([0; 32], [0; 32]));
        p.extend(words(&x));
        p.extend(words(&y));
    }
    p
}

/// The public words of a clearing (Lean `publics`): what the account moves, the rate, and the notes.
fn clear_words(key: &ShieldedKey, m: [i64; 2], rate: &Rate, back: &Hash, slots: &[(Hash, Hash)]) -> Vec<u64> {
    clear_words_pair(key, [NATIVE, key.asset], m, rate, back, slots)
}

/// The witness of a clearing for an arbitrary distinct asset pair `pair = [a, b]`.
fn clear_witness_pair(key: &ShieldedKey, pair: [Asset; 2], m: [i64; 2], rate: &Rate, slots: &[(Offer, u64)], public: &[u64]) -> Option<Vec<u64>> {
    let mask = |b: bool| if b { u64::MAX } else { 0 };
    let mut t = Tape(public.to_vec());
    let (a, b) = (words(&note_asset(pair[0])), words(&note_asset(pair[1])));
    let [ra, rb, rc, rd] = *rate;
    let (zero, none) = (t.word(0), t.words([0; 4]));
    t.nonzero(ra);
    t.nonzero(rd);
    // Gave asset_a, gave asset_b, got asset_a, got asset_b.
    let mut sums = [zero; 4];
    for i in 0..key.slots() {
        let (o, take) = slots.get(i).copied().unwrap_or((Offer { sell: false, amount: 0, least: 0, owner: [0; 32], salt_in: [0; 24], salt_out: [0; 24] }, 0));
        let (live, fill) = (i < slots.len(), take != 0);
        // `asksM`.
        t.words([mask(live), mask(o.sell), mask(fill), o.amount, o.least]);
        let owner = t.words(words(&o.owner));
        let (salt_in, salt_out) = (t.words(salt_words(&o.salt_in)), t.words(salt_words(&o.salt_out)));
        let [num] = t.select(o.sell, [rc], [rb]);
        let [den] = t.select(o.sell, [rd], [ra]);
        let worth = t.divide(o.amount, num, den)?;
        t.at_most(o.least, worth);
        let most = t.add(o.least, NEAR)?;
        // `headM`, or the rest of `slotM`.
        let paid = if i == 0 {
            // Nothing is left of what is not filled.
            let left = if fill { o.amount - take } else { 0 };
            let taken = o.amount - left;
            t.words([taken, left, mask(left != 0 || live != fill), mask(live != fill)]);
            t.at_most(worth, most);
            let paid = t.divide(taken, num, den)?;
            let give = t.select(o.sell, b, a);
            t.sponge_parts(NOTE_TAG, &[&give, &[left], &owner, &none, &salt_in]);
            paid
        } else {
            t.word(mask(live != fill));
            t.at_most(worth, most);
            worth
        };
        // `lotM`.
        let taken = if i == 0 && fill { take } else { o.amount };
        let (give, want) = (t.select(o.sell, b, a), t.select(o.sell, a, b));
        let tag = t.sponge_parts(TERMS_TAG, &[&owner, &[o.least], &salt_out, &want]);
        t.sponge_parts(NOTE_TAG, &[&give, &[o.amount], &owner, &tag, &salt_in]);
        t.sponge_parts(NOTE_TAG, &[&want, &[paid], &owner, &none, &salt_out]);
        let [gives] = t.select(fill, [taken], [0]);
        let [gets] = t.select(fill, [paid], [0]);
        let moved = [t.select(o.sell, [0], [gives]), t.select(o.sell, [gives], [0]), t.select(o.sell, [gets], [0]), t.select(o.sell, [0], [gets])];
        for (s, [n]) in sums.iter_mut().zip(moved) {
            *s = t.add(*s, n)?;
        }
    }
    for (i, slack) in key.slack.into_iter().enumerate() {
        let have = t.add(sums[i], m[i].max(0) as u64)?;
        let gone = t.add(sums[i + 2], m[i].min(0).unsigned_abs())?;
        let rest = t.word(have.checked_sub(gone)?);
        t.at_most(rest, slack);
    }
    Some(kept_words(&t.0, key.on_l1()))
}

/// The witness of a clearing: the words Lean `clearM` allocates, but for those [`kept_words`] leaves out. `slots` has the offers in the order of
/// the slots, each with what is taken of it, `0` when it is passed over.
fn clear_witness(key: &ShieldedKey, m: [i64; 2], rate: &Rate, slots: &[(Offer, u64)], public: &[u64]) -> Option<Vec<u64>> {
    clear_witness_pair(key, [NATIVE, key.asset], m, rate, slots, public)
}

// --- Legs ---

/// What a transaction's digest is of, but for its salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub exits: Vec<Crossing>,
    pub keys: Vec<Root>,
}

impl Opening {
    pub(super) fn opens(&self, tx: &Digest, salt: &Root) -> bool {
        wide(&tx_of(salt, &self.exits, self.keys.iter().copied())) == *tx
    }
}

#[derive(Clone, Debug)]
pub struct Swap {
    pub ask: Ask,
    pub paid: u64,
    pub fee: u64,
    pub rate: Rate,
    /// The spends of the intents that are filled, and the last slot of each.
    pub intents: Vec<Spend>,
    pub until: Vec<u64>,
    /// The payout note of each intent.
    pub payouts: Vec<Hash>,
    /// The note of what is left of the first.
    pub back: Hash,
    /// The intent notes of the offers that the rate does not reach. Nothing of theirs is spent.
    pub passed: Vec<Hash>,
    pub proof: Proven,
}

impl Swap {
    fn made(&self) -> Vec<Hash> {
        let change = self.intents.iter().flat_map(|x| [x.made[1], x.made[2]]);
        self.payouts.iter().copied().chain([self.back]).chain(change).collect()
    }
}

/// The spend that makes an order's escrow note, and what it is bound to beside the account and the venue.
#[derive(Clone, Debug)]
pub struct FlowSpend {
    pub spend: Spend,
    pub until: u64,
    /// [`super::shielded_note::flow_order_digest`] of the order's ciphertext and crowd rule.
    pub ciphertext: Hash,
}

/// The orders of a flow curve cleared in one block (Lean `PanZk.Pool.FlowKeeperSettle` & `FlowSelfSettle.Hybrid`):
/// `orders` are settled in-block by a keeper, and `waiting` are keeperless orders recorded in `View::pending` at `paid.clear`.
#[derive(Clone, Debug)]
pub struct FlowBatch {
    /// Kept orders settled in-block by a keeper.
    pub orders: Vec<FlowSpend>,
    /// Keeperless orders whose escrows enter `View::pending` for later owner `Op::FlowSelfSettle`.
    pub waiting: Vec<FlowSpend>,
    pub paid: FlowPaid,
}

/// Owner self-settlement of one cleared keeperless flow order (Lean `PanZk.Pool.FlowSelfSettle`).
#[derive(Clone, Debug)]
pub struct FlowSelfSettle {
    pub escrow_cm: Hash,
    /// Commitments of the two minted notes `[to_money, to_goods]`.
    pub notes: [Hash; 2],
    /// Encrypted amount memos `[money, goods]` (`seal_flow_amount`).
    pub amounts: [[u8; 24]; 2],
    pub proof: Proven,
    pub salt: Root,
}

impl FlowSelfSettle {
    pub fn to_bytes(&self) -> Vec<u8> {
        let p = self.proof.to_bytes();
        let mut b = Vec::with_capacity(32 * 3 + 48 + 32 + 4 + p.len());
        b.extend_from_slice(&self.escrow_cm);
        b.extend_from_slice(&self.notes[0]);
        b.extend_from_slice(&self.notes[1]);
        b.extend_from_slice(&self.amounts[0]);
        b.extend_from_slice(&self.amounts[1]);
        b.extend_from_slice(&bytes(&self.salt));
        b.extend_from_slice(&(p.len() as u32).to_le_bytes());
        b.extend_from_slice(&p);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (escrow_cm, b) = b.split_first_chunk::<32>()?;
        let (m, b) = b.split_first_chunk::<32>()?;
        let (g, b) = b.split_first_chunk::<32>()?;
        let (am, b) = b.split_first_chunk::<24>()?;
        let (ag, b) = b.split_first_chunk::<24>()?;
        let (salt_b, b) = b.split_first_chunk::<32>()?;
        let (len, b) = b.split_first_chunk::<4>()?;
        let len = u32::from_le_bytes(*len) as usize;
        if b.len() != len {
            return None;
        }
        let proof = Proven::from_bytes(b)?;
        Some(FlowSelfSettle {
            escrow_cm: *escrow_cm,
            notes: [*m, *g],
            amounts: [*am, *ag],
            proof,
            salt: words(salt_b),
        })
    }
}

/// How they are paid: what the batch cleared at, the notes and the proofs. A batch's public part has this, and its orders beside it.
#[derive(Clone, Debug)]
pub struct FlowPaid {
    /// What the two notes of each kept order hold, for who has their salt alone ([`super::shielded_note::seal_flow_amount`]): the record by which an owner finds them is older than the amounts.
    pub amounts: Vec<[[u8; 24]; 2]>,
    pub clear: FlowClear,
    /// The money note and the goods note of each kept order.
    pub notes: Vec<[Hash; 2]>,
    /// For each run of [`FLOW_RUN`] (or [`FLOW_RUN_L1`] on L1) kept orders the grains that came from outside of it and went there, and the proof that it is paid.
    pub runs: Vec<([u64; 2], Proven, u64)>,
    /// What the pool paid for the grains that the buyers and the sellers do not have of each other. `None` where there are none.
    pub pool_paid: Option<u64>,
    /// Residual `[into, out]` grains attributable to keeperless `waiting` orders (`[0, 0]` for pure-keeper batches; verified against `clear.bought(demand)` / `clear.sold(demand)` by `Hybrid.crossed`).
    pub waiting_crossed: [u64; 2],
    /// Escrow commitments of the batch's keeperless `waiting` orders (empty for pure-keeper batches).
    pub waiting_escrows: Vec<Hash>,
}

/// The orders that one proof settles off-chain.
pub const FLOW_RUN: usize = flow_settle::SIZES[1];
/// The orders that one proof settles for L1 (`FlowKeeperSettle.settleKey 4`).
pub const FLOW_RUN_L1: usize = flow_settle::L1_SIZE;

/// The orders that one flow-settlement proof settles for `key`.
pub fn flow_run(key: &ShieldedKey) -> usize {
    if key.on_l1() { FLOW_RUN_L1 } else { FLOW_RUN }
}

/// What a flow curve's venue is called in its orders: the pool's address.
pub fn flow_venue(key: &ShieldedKey) -> Hash {
    bytes(&short(&key.pool))
}

/// The order that gets the grains a batch lacks from the pool, or sells it those that are too many, at the batch's price or better. What the pool pays beyond that
/// stays in the account's port and is its reserve's ([`FlowCrossing`]), so whoever makes a batch gains nothing by its choice.
pub fn flow_ask(clear: &FlowClear, into: u128, out: u128) -> Result<Option<Ask>, String> {
    let n = u64::try_from(into.abs_diff(out)).map_err(|_| "an amount")?;
    let of = |unit: u64| n.checked_mul(unit).filter(|x| *x < LIMIT).ok_or("an amount");
    let (money, goods) = (of(clear.price)?, of(clear.size)?);
    Ok(match into.cmp(&out) {
        core::cmp::Ordering::Equal => None,
        core::cmp::Ordering::Greater => Some(Ask { sell: false, amount: money, least: goods }),
        core::cmp::Ordering::Less => Some(Ask { sell: true, amount: goods, least: money }),
    })
}

/// Of [`fission::PARTS`] parts of what a crossing owes the orders, those that the venue's reserve adds at most (Lean `FlowReserve.reserveParts`).
pub const FLOW_RESERVE_PARTS: u64 = 100;

/// What a reserve that has `has` adds at most to a crossing that owes the orders `owed` (Lean `FlowReserve.cover`): a hundredth of it, rounded down, no
/// more than it has, and not all of it, so that the venue is asked for something.
pub fn flow_cover(owed: u64, has: u64, num: u64, den: u64) -> u64 {
    flow_cover_with_parts(owed, has, num, den, FLOW_RESERVE_PARTS)
}

/// Explicit reserve policy in parts per fission::PARTS. The clearing fee still
/// bounds every draw even when the policy permits the entire shortfall.
pub fn flow_cover_with_parts(owed: u64, has: u64, num: u64, den: u64, parts: u64) -> u64 {
    // A payout unit is num/den lamports at this clearing. Subtract BEFORE dividing:
    // even an exact multiple must cost more than it gets (Lean FlowReserve.drawCap).
    if num == 0 || den == 0 {
        return 0;
    }
    let cap = (u128::from(CLEARING_FEE) * u128::from(den) - 1) / u128::from(num);
    let part = (u128::from(owed) * u128::from(parts.min(fission::PARTS)) / u128::from(fission::PARTS)) as u64;
    part.min(has).min(owed.saturating_sub(1)).min(u64::try_from(cap).unwrap_or(u64::MAX))
}

/// The grains that a batch's orders do not have of each other, as the order to the venue that has them (Lean `FlowReserve.Crossing`).
///
/// The orders' notes take `owed` of what the venue pays, which is the grains at the batch's price, whatever the venue paid. What it paid beyond that is
/// the reserve's from then on ([`View::reserve`]), and what it paid less the reserve gives, up to [`flow_cover`]. So a batch whose price is within the
/// pool's fee of the pool's own is paid as well, where a pool that takes a fee pays nobody the price it stands at; and no note is ever made of money
/// that is not there (Lean `Crossing.settle_conserves`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowCrossing {
    /// The order as the venue is given it: its `least` is `owed` less what the reserve adds.
    pub ask: Ask,
    pub owed: u64,
}

impl FlowCrossing {
    /// [`flow_ask`] with the reserve capped at the authenticated ladder's top
    /// price. Choosing a lower clearing tick cannot buy a larger draw.
    pub fn new(clear: &FlowClear, into: u128, out: u128, reserve: [u64; 2], top: u64) -> Result<Option<Self>, String> {
        Self::with_parts(clear, into, out, reserve, top, FLOW_RESERVE_PARTS)
    }

    pub fn with_parts(clear: &FlowClear, into: u128, out: u128, reserve: [u64; 2], top: u64, parts: u64) -> Result<Option<Self>, String> {
        if parts > fission::PARTS {
            return Err("reserve fraction exceeds one".into());
        }
        Ok(flow_ask(clear, into, out)?.map(|ask| {
            let owed = ask.least;
            let (num, den) = if ask.sell { (1, 1) } else { (top.max(clear.price), clear.size) };
            let cover = flow_cover_with_parts(owed, reserve[Self::paid_in(&ask)], num, den, parts);
            FlowCrossing { ask: Ask { least: owed - cover, ..ask }, owed }
        }))
    }

    /// Which of the reserve's two the venue pays in: lamports for tokens, tokens for lamports.
    pub fn paid_in(ask: &Ask) -> usize {
        usize::from(!ask.sell)
    }

    /// What the reserve gives at most.
    pub fn cover(&self) -> u64 {
        self.owed - self.ask.least
    }

    /// The reserve after the venue paid `paid` (Lean `Crossing.settle`): with what was paid beyond `owed`, or without what was missing. `None` when the
    /// venue paid less than it was asked, or `reserve` is not the one the order was made for.
    pub fn settle(&self, reserve: [u64; 2], paid: u64) -> Option<[u64; 2]> {
        if paid < self.ask.least {
            return None;
        }
        let at = Self::paid_in(&self.ask);
        let mut after = reserve;
        // What is beyond `owed` comes in, or what is missing goes out: no sum on the way that the result does not need.
        after[at] = if paid >= self.owed { reserve[at].checked_add(paid - self.owed)? } else { reserve[at].checked_sub(self.owed - paid)? };
        Some(after)
    }
}

/// A clearing, and the crossing it takes with what the venue pays for it and by which of its ways. No crossing: the orders have all grains of each other.
pub type FlowRoute<R> = (FlowClear, Option<(FlowCrossing, u64, R)>);

/// **Which clearing is paid** (Lean `FlowReserve.Tried.best`), of those the sums make ([`FlowClear::candidates`], in their order): the first for which `venue` pays the
/// batch's price or better, and where it pays none of them that, the one of which the reserve gives least, by the batch's price, among those it pays with
/// what the reserve adds. `None`: the venue pays none, and the orders stay as they are. `venue` says what it pays for an order, and by which of its ways;
/// `None` for one it does not fill. Whoever makes a batch and whoever checks it find the same one.
pub fn flow_route<R>(
    clears: &[FlowClear], demand: &super::flow_curve::AggregateExcessDemand, reserve: [u64; 2], top: u64, venue: impl Fn(&FlowCrossing) -> Option<(u64, R)>,
) -> Option<FlowRoute<R>> {
    flow_route_with_parts(clears, demand, reserve, top, FLOW_RESERVE_PARTS, venue)
}

/// Use the same reserve fraction for every candidate clearing. Both producer
/// and verifier must use the policy of the same venue.
pub fn flow_route_with_parts<R>(
    clears: &[FlowClear], demand: &super::flow_curve::AggregateExcessDemand, reserve: [u64; 2], top: u64, parts: u64, venue: impl Fn(&FlowCrossing) -> Option<(u64, R)>,
) -> Option<FlowRoute<R>> {
    let tried = clears.iter().filter_map(|c| match FlowCrossing::with_parts(c, c.bought(demand), c.sold(demand), reserve, top, parts).ok()? {
        None => Some((*c, None)),
        Some(x) => {
            let (paid, way) = venue(&x)?;
            x.settle(reserve, paid)?;
            Some((*c, Some((x, paid, way))))
        }
    });
    // What the reserve gives is tokens when grains were bought and lamports when they were sold: lamports times the grain's size on both sides.
    let given = |t: &FlowRoute<R>| {
        t.1.as_ref().map_or(0, |(x, paid, _)| u128::from(x.owed.saturating_sub(*paid)) * u128::from(if x.ask.sell { t.0.size } else { t.0.price }))
    };
    tried.min_by_key(given)
}

/// Route candidate clearings using an authenticated [`OpenedFlow`] (supports both full 256-tick
/// openings and zero-depth-leak clamped clearings without fabricating a 256-tick curve).
pub fn flow_route_opened<R>(
    clears: &[FlowClear], opened: &OpenedFlow, reserve: [u64; 2], top: u64, venue: impl Fn(&FlowCrossing) -> Option<(u64, R)>,
) -> Option<FlowRoute<R>> {
    let tried = clears.iter().filter_map(|c| {
        let bought = opened.bought(c)?;
        let sold = opened.sold(c)?;
        match FlowCrossing::with_parts(c, bought, sold, reserve, top, FLOW_RESERVE_PARTS).ok()? {
            None => Some((*c, None)),
            Some(x) => {
                let (paid, way) = venue(&x)?;
                x.settle(reserve, paid)?;
                Some((*c, Some((x, paid, way))))
            }
        }
    });
    let given = |t: &FlowRoute<R>| {
        t.1.as_ref().map_or(0, |(x, paid, _)| u128::from(x.owed.saturating_sub(*paid)) * u128::from(if x.ask.sell { t.0.size } else { t.0.price }))
    };
    tried.min_by_key(given)
}

impl FlowPaid {
    /// Sum of the L1 statements. Check the proofs against the spend
    /// commitments before using this amount to settle a transaction.
    pub fn charged(&self) -> Result<u64, String> {
        self.runs.iter().try_fold(0u64, |sum, r| sum.checked_add(r.2)).filter(|n| *n < LIMIT)
            .ok_or_else(|| "flow fee overflow".into())
    }


    /// Pay the orders that `caps` open, which cleared at `clear`, for the account `key` with the scope `scope`. `pool_paid` is what its pool pays for [`flow_ask`].
    pub fn prove(
        key: &ShieldedKey, scope: &Hash, clear: FlowClear, caps: &[KeeperFillCap], pool_paid: Option<u64>, profile: BinZkProfile, seed: [u8; 32],
    ) -> Result<Self, String> {
        Self::prove_hybrid(key, scope, clear, caps, [0, 0], Vec::new(), pool_paid, profile, seed)
    }

    /// What a batch says that lets all of its orders wait for their owners: no more than the clearing, the grains that cross, what the venue paid for them, and the escrows. It has no proof and nothing to choose, so whoever
    /// opens the sums makes the same one.
    pub fn waiting(clear: FlowClear, demand: &super::flow_curve::AggregateExcessDemand, pool_paid: Option<u64>, escrows: Vec<Hash>) -> Result<Self, String> {
        Self::waiting_grains(clear, clear.bought(demand), clear.sold(demand), pool_paid, escrows)
    }

    /// Same as [`Self::waiting`] from an [`OpenedFlow`] (works identically in zero-leak price-only mode).
    pub fn waiting_opened(clear: FlowClear, opened: &OpenedFlow, pool_paid: Option<u64>, escrows: Vec<Hash>) -> Result<Self, String> {
        let bought = opened.bought(&clear).ok_or_else(|| "clearing candidate not present in opened flow".to_string())?;
        let sold = opened.sold(&clear).ok_or_else(|| "clearing candidate not present in opened flow".to_string())?;
        Self::waiting_grains(clear, bought, sold, pool_paid, escrows)
    }

    fn waiting_grains(clear: FlowClear, bought: u128, sold: u128, pool_paid: Option<u64>, escrows: Vec<Hash>) -> Result<Self, String> {
        let crossed = |more: u128, less: u128| u64::try_from(more.saturating_sub(less)).map_err(|_| "more grains than an order can be of".to_string());
        Ok(FlowPaid {
            clear, notes: vec![], runs: vec![], amounts: vec![], pool_paid,
            waiting_crossed: [crossed(bought, sold)?, crossed(sold, bought)?], waiting_escrows: escrows,
        })
    }

    /// Pay the kept orders in `caps` (which may be empty for a pure-keeperless batch), recording `waiting_crossed`
    /// grains and `waiting_escrows` for the keeperless `waiting` orders of the same clearing (`PanZk.Pool.FlowSelfSettle.Hybrid`).
    #[allow(clippy::too_many_arguments)]
    pub fn prove_hybrid(
        key: &ShieldedKey,
        scope: &Hash,
        clear: FlowClear,
        caps: &[KeeperFillCap],
        waiting_crossed: [u64; 2],
        waiting_escrows: Vec<Hash>,
        pool_paid: Option<u64>,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, String> {
        let (mut notes, mut runs) = (Vec::with_capacity(caps.len()), Vec::new());
        let on_l1 = key.on_l1();
        for (i, run) in caps.chunks(flow_run(key)).enumerate() {
            let [mut bought, mut sold] = [0u64; 2];
            for c in run {
                let n = c.fill(&clear).ok_or("an escrow that does not cover its order")?.0;
                let side = if c.spec.side == FlowSide::Sell { &mut sold } else { &mut bought };
                *side = side.checked_add(n).ok_or("an amount")?;
            }
            let (into, out) = (bought.saturating_sub(sold), sold.saturating_sub(bought));
            let t = Terms { venue: flow_venue(key), money: note_asset(NATIVE), goods: note_asset(key.asset), clear, into, out };
            let seed = digest50(b"solana-squared.flow-run/v1", &[&seed, &(i as u64).to_le_bytes()])[..32].try_into().expect("32 bytes");
            let (orders, proof) = t.prove_for(run, &flow_settle_binding(scope), profile, seed, on_l1)?;
            notes.extend(orders.iter().map(|[_, m, g]| [*m, *g]));
            let fee = if on_l1 {
                run.iter().filter(|c| c.spec.side == FlowSide::Buy)
                    .try_fold(0u64, |n, c| n.checked_add(clearing_fee(c.spec.lot_qty, true)?)).ok_or("fee overflow")?
            } else { 0 };
            runs.push(([into, out], proof, fee));
        }
        let amounts = caps.iter().map(|cap| {
            let mint = cap.mint(&clear, &note_asset(NATIVE), &note_asset(key.asset)).ok_or("Invalid flow mint.")?;
            Ok::<_, String>([super::shielded_note::seal_flow_amount(&mint.money)?, super::shielded_note::seal_flow_amount(&mint.goods)?])
        }).collect::<Result<Vec<_>, _>>()?;
        Ok(FlowPaid { clear, notes, runs, pool_paid, amounts, waiting_crossed, waiting_escrows })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.clear.to_bytes().to_vec();
        b.push(self.pool_paid.is_some() as u8);
        b.extend(self.pool_paid.unwrap_or(0).to_le_bytes());
        b.extend((self.notes.len() as u32).to_le_bytes());
        b.extend(self.notes.as_flattened().as_flattened());
        b.extend((self.runs.len() as u32).to_le_bytes());
        for (crossed, proof, fee) in &self.runs {
            let p = proof.to_bytes();
            crossed.iter().chain([&(p.len() as u64)]).for_each(|n| b.extend(n.to_le_bytes()));
            b.extend(p);
            if matches!(proof, Proven::OnL1(_)) { b.extend(fee.to_le_bytes()); }
        }
        b.extend(self.amounts.as_flattened().as_flattened());
        if self.waiting_crossed != [0, 0] || !self.waiting_escrows.is_empty() {
            b.extend(self.waiting_crossed[0].to_le_bytes());
            b.extend(self.waiting_crossed[1].to_le_bytes());
            b.extend((self.waiting_escrows.len() as u32).to_le_bytes());
            b.extend(self.waiting_escrows.as_flattened());
        }
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (clear, b) = b.split_first_chunk::<33>()?;
        let (has, b) = b.split_first()?;
        let (paid, b) = b.split_first_chunk::<8>()?;
        let (n, b) = b.split_first_chunk::<4>()?;
        let (n, paid) = (u32::from_le_bytes(*n) as usize, u64::from_le_bytes(*paid));
        let (notes, b) = b.split_at_checked(n.checked_mul(64)?)?;
        let (n_runs, mut b) = b.split_first_chunk::<4>()?;
        let n_runs = u32::from_le_bytes(*n_runs) as usize;
        if n_runs > n {
            return None;
        }
        let mut runs = Vec::with_capacity(n_runs);
        for _ in 0..n_runs {
            let (head, rest) = b.split_first_chunk::<24>()?;
            let [into, out, len] = std::array::from_fn(|i| u64::from_le_bytes(head[8 * i..8 * i + 8].try_into().expect("8 bytes")));
            let (p, rest) = rest.split_at_checked(usize::try_from(len).ok()?)?;
            let proof = Proven::from_bytes(p)?;
            let fee = if matches!(proof, Proven::OnL1(_)) {
                let (due, tail) = rest.split_first_chunk::<8>()?;
                b = tail;
                u64::from_le_bytes(*due)
            } else {
                b = rest;
                0
            };
            runs.push(([into, out], proof, fee));
        }
        let pool_paid = match has {
            0 if paid == 0 => None,
            1 => Some(paid),
            _ => return None,
        };
        let notes = notes.as_chunks::<32>().0.as_chunks::<2>().0.to_vec();
        let amt_bytes = n.checked_mul(48)?;
        let (amt_slice, tail) = b.split_at_checked(amt_bytes)?;
        let (waiting_crossed, waiting_escrows) = if tail.is_empty() {
            ([0, 0], Vec::new())
        } else {
            let (wc0, rest) = tail.split_first_chunk::<8>()?;
            let (wc1, rest) = rest.split_first_chunk::<8>()?;
            let (wn, rest) = rest.split_first_chunk::<4>()?;
            let wn = u32::from_le_bytes(*wn) as usize;
            if rest.len() != wn.checked_mul(32)? {
                return None;
            }
            let escrows = rest.as_chunks::<32>().0.to_vec();
            ([u64::from_le_bytes(*wc0), u64::from_le_bytes(*wc1)], escrows)
        };
        let amounts = amt_slice.as_chunks::<24>().0.as_chunks::<2>().0.to_vec();
        Some(FlowPaid { clear: FlowClear::from_bytes(clear)?, notes, runs, pool_paid, amounts, waiting_crossed, waiting_escrows })
    }

    /// The grains that came from outside of the kept orders alone.
    pub fn kept_crossed(&self) -> [u128; 2] {
        [0, 1].map(|i| self.runs.iter().map(|r| u128::from(r.0[i])).sum())
    }

    /// The grains that came from outside of all orders in the batch (`kept` + `waiting`) and went there.
    pub fn crossed(&self) -> [u128; 2] {
        let kept = self.kept_crossed();
        [kept[0] + u128::from(self.waiting_crossed[0]), kept[1] + u128::from(self.waiting_crossed[1])]
    }

    /// The order to the pool, what the account moves by it, and the account's reserve after, where `reserve` is the one before. An account whose legs L1
    /// follows keeps none: it is paid the batch's price or not at all, as the program there has it.
    /// Used only to replay the reserve balance of a previously checked leg.
    /// Construction and verification both require the authenticated top in FlowBatch::moves.
    fn moves(&self, key: &ShieldedKey, reserve: [u64; 2]) -> Result<(Option<Ask>, [i64; 2], [u64; 2]), String> {
        self.moves_at(key, reserve, reserve, self.clear.price)
    }

    /// `lends`: what the reserve may give of itself to these orders ([`OpenedFlow::lends`]). What they are paid beyond the batch's price it takes in any case.
    fn moves_at(&self, key: &ShieldedKey, reserve: [u64; 2], lends: [u64; 2], top: u64) -> Result<(Option<Ask>, [i64; 2], [u64; 2]), String> {
        let [into, out] = self.crossed();
        let has = if key.on_l1() { [0; 2] } else { reserve };
        match (FlowCrossing::new(&self.clear, into, out, if key.on_l1() { [0; 2] } else { lends }, top)?, self.pool_paid) {
            (None, None) => Ok((None, [0, 0], reserve)),
            (Some(x), Some(paid)) => {
                let after = x.settle(has, paid).ok_or("a pool that does not pay the batch's price")?;
                let m = Order { pool: key.pool, asset: key.asset, ask: x.ask, fee: 0, until: 0 }.moves(paid).ok_or("an amount")?;
                Ok((Some(x.ask), m, if key.on_l1() { reserve } else { after }))
            }
            _ => Err("a pool that does not pay the batch's price".into()),
        }
    }
}

/// A receiver's admitted sum, built under its own market and epoch key. No
/// fields of this object are read from the serialized shielded leg.
pub struct AdmittedFlow<'a> {
    terms: super::flow_admit::AdmitStatement,
    epoch: &'a super::flow_curve::FlowEpochKey,
    sum: super::flow_curve::FlowBatchAccumulator,
    orders: BTreeMap<Hash, (Hash, Hash)>,
    notes: Vec<Hash>,
}

impl<'a> AdmittedFlow<'a> {
    pub fn new(terms: super::flow_admit::AdmitStatement, epoch: &'a super::flow_curve::FlowEpochKey) -> Self {
        Self { terms, epoch, sum: super::flow_curve::FlowBatchAccumulator::new(), orders: BTreeMap::new(), notes: vec![] }
    }

    pub fn push(&mut self, cm: Hash, ct: &super::flow_curve::FlowOrderCiphertext,
        crowd: super::shielded_note::FlowOrderCrowd,
        proof: &super::flow_admit::FlowAdmissionProof, profile: BinZkProfile) -> Result<(), String> {
        if self.orders.contains_key(&cm) {
            return Err("a sum with one order twice".into());
        }
        super::flow_admit::verify_flow_admission(&self.terms, &cm, self.epoch, ct, proof, profile)?;
        self.sum.push(ct).map_err(|e| format!("the orders' sum: {e:?}"))?;
        self.orders.insert(cm, (super::shielded_note::flow_order_digest(&ct.to_bytes(), crowd), proof.fee_cm));
        self.notes.push(cm);
        Ok(())
    }

    pub fn finish(self) -> Result<(super::flow_curve::FlowBatchAggregate, Vec<Hash>), String> {
        let n = u32::try_from(self.notes.len()).map_err(|_| "too many flow orders")?;
        Ok((self.sum.finish(n).map_err(|e| format!("the orders' sum: {e:?}"))?, self.notes))
    }

    pub fn open(self, scope: Hash, seq: u64, shares: &[super::flow_curve::FlowBatchShare]) -> Result<OpenedFlow, String> {
        let Self { terms, epoch, sum, orders, notes } = self;
        let n = u32::try_from(notes.len()).map_err(|_| "too many flow orders")?;
        if n < 2 {
            return Err("a sum of fewer than two orders".into());
        }
        let aggregate = sum.finish(n).map_err(|e| format!("the orders' sum: {e:?}"))?;
        let demand = super::flow_curve::reconstruct_excess_demand(epoch, &aggregate, seq, shares)
            .map_err(|e| format!("the opening of the sum: {e:?}"))?;
        Ok(OpenedFlow { scope, seq, terms, orders, notes, data: OpenedFlowData::FullCurve(demand) })
    }

    /// Authenticate a zero-depth-leak clamped clearing certificate against the admitted sum
    /// without reconstructing or publishing any 256-tick curve.
    pub fn open_zero_leak(
        self,
        scope: Hash,
        seq: u64,
        cert: super::flow_zero_leak::ZeroLeakClearingCert,
        reserve: bool,
    ) -> Result<OpenedFlow, String> {
        let Self { terms, epoch, sum, orders, notes } = self;
        let n = u32::try_from(notes.len()).map_err(|_| "too many flow orders")?;
        if n < 2 {
            return Err("a sum of fewer than two orders".into());
        }
        if n > super::flow_zero_leak::MAX_BATCH_ORDERS {
            return Err("too many flow orders for zero-leak clearing".into());
        }
        let aggregate = sum.finish(n).map_err(|e| format!("the orders' sum: {e:?}"))?;
        cert.verify(epoch, &aggregate, seq, &terms.ladder, reserve)
            .map_err(|e| format!("zero-leak clearing certificate: {e:?}"))?;
        Ok(OpenedFlow { scope, seq, terms, orders, notes, data: OpenedFlowData::ZeroLeak(cert) })
    }
}

#[derive(Debug)]
enum OpenedFlowData {
    FullCurve(super::flow_curve::AggregateExcessDemand),
    ZeroLeak(super::flow_zero_leak::ZeroLeakClearingCert),
}

/// The signed opening carried by the receiver for this batch alone. The
/// checked ciphertext digests bind the opening to the spends in the leg.
#[derive(Debug)]
pub struct OpenedFlow {
    scope: Hash,
    seq: u64,
    terms: super::flow_admit::AdmitStatement,
    orders: BTreeMap<Hash, (Hash, Hash)>,
    notes: Vec<Hash>,
    data: OpenedFlowData,
}

impl OpenedFlow {
    pub fn seq(&self) -> u64 { self.seq }

    /// Full 256-tick curve (present ONLY in legacy full-curve mode; `None` in zero-leak mode).
    pub fn demand_opt(&self) -> Option<&super::flow_curve::AggregateExcessDemand> {
        match &self.data {
            OpenedFlowData::FullCurve(d) => Some(d),
            OpenedFlowData::ZeroLeak(_) => None,
        }
    }

    pub fn zero_leak_cert(&self) -> Option<&super::flow_zero_leak::ZeroLeakClearingCert> {
        match &self.data {
            OpenedFlowData::ZeroLeak(c) => Some(c),
            OpenedFlowData::FullCurve(_) => None,
        }
    }

    pub fn venue_id(&self) -> Hash { self.terms.venue }

    pub fn clearing_tick(&self) -> u8 {
        match &self.data {
            OpenedFlowData::FullCurve(d) => super::flow_keeper::clearing_tick(d),
            OpenedFlowData::ZeroLeak(c) => c.outcome.tick,
        }
    }

    pub fn matched_lots(&self) -> u64 {
        match &self.data {
            OpenedFlowData::FullCurve(d) => d.clearable_volume_at(usize::from(super::flow_keeper::clearing_tick(d))),
            OpenedFlowData::ZeroLeak(c) => c.outcome.matched_lots,
        }
    }

    /// Valid clearing candidates in venue trial order.
    pub fn candidates(&self, on_l1: bool) -> Vec<FlowClear> {
        match &self.data {
            OpenedFlowData::FullCurve(d) => {
                if on_l1 {
                    FlowClear::candidates(&self.terms.ladder, d)
                } else {
                    FlowClear::clearings(&self.terms.ladder, d)
                }
            }
            OpenedFlowData::ZeroLeak(c) => c.outcome.candidates.iter().map(|cand| cand.clear).collect(),
        }
    }

    /// Aggregate bought grains for a valid clearing candidate `c`.
    pub fn bought(&self, c: &FlowClear) -> Option<u128> {
        match &self.data {
            OpenedFlowData::FullCurve(d) => Some(c.bought(d)),
            OpenedFlowData::ZeroLeak(cert) => cert.outcome.candidates.iter().find(|cand| cand.clear == *c).map(|cand| cand.bought_grains),
        }
    }

    /// Aggregate sold grains for a valid clearing candidate `c`.
    pub fn sold(&self, c: &FlowClear) -> Option<u128> {
        match &self.data {
            OpenedFlowData::FullCurve(d) => Some(c.sold(d)),
            OpenedFlowData::ZeroLeak(cert) => cert.outcome.candidates.iter().find(|cand| cand.clear == *c).map(|cand| cand.sold_grains),
        }
    }

    /// Version-separated canonical digest binding the admitted spends and the clearing outcome
    /// (independent of which quorum subset opened it; never feeds a synthetic curve to v1!).
    pub fn canonical_digest(&self) -> Digest {
        match &self.data {
            OpenedFlowData::FullCurve(d) => {
                dsig_field::keccak::digest50_framed(b"solana-squared.opened-sum/v1", &[&d.to_bytes(), self.notes.as_flattened()])
            }
            OpenedFlowData::ZeroLeak(cert) => {
                let mut sb = [0u8; 14];
                for (i, &(m, b)) in cert.search_bits.iter().enumerate() {
                    sb[2 * i] = m;
                    sb[2 * i + 1] = u8::from(b);
                }
                dsig_field::keccak::digest50_framed(
                    b"solana-squared.opened-sum/v2-zero-leak",
                    &[&cert.venue_id, &cert.log_seq.to_le_bytes(), &sb, &cert.outcome.to_bytes(), self.notes.as_flattened()],
                )
            }
        }
    }

    /// The sum of all third outputs, checked by admission (Lean FlowReserve.charge_eq).
    pub fn fee(&self, key: &ShieldedKey) -> Result<u64, String> {
        let lots = match &self.data {
            OpenedFlowData::FullCurve(d) => d.buy_demand_by_tick[0],
            OpenedFlowData::ZeroLeak(cert) => {
                cert.outcome.fee_lots.ok_or_else(|| "use the charged settlement when the clearing hides fee lots".to_string())?
            }
        };
        clearing_fee(lots, key.on_l1()).filter(|n| *n < LIMIT).ok_or_else(|| "flow fee overflow".into())
    }

    /// What of `reserve` these orders can have: all of it where they paid for a lot at least, and nothing where they did not (Lean `FlowReserve.fundedDraw`).
    pub fn lends(&self, key: &ShieldedKey, reserve: [u64; 2]) -> Result<[u64; 2], String> {
        Ok(if key.on_l1() || self.fee(key)? < CLEARING_FEE { [0; 2] } else { reserve })
    }

    pub fn notes(&self) -> &[Hash] { &self.notes }

    fn check(&self, key: &ShieldedKey, scope: &Hash, f: &FlowBatch) -> Result<(), String> {
        let c = f.paid.clear;
        let valid_clears = self.candidates(key.on_l1());
        if *scope != self.scope || self.terms.venue != flow_venue(key)
            || self.terms.money != note_asset(NATIVE) || self.terms.goods != note_asset(key.asset)
            || !valid_clears.contains(&c)
            || self.orders.len() != f.orders.len() + f.waiting.len()
            || f.orders.iter().chain(&f.waiting).any(|o| self.orders.get(&o.spend.made[0]) != Some(&(o.ciphertext, o.spend.made[2]))) {
            return Err("a deferred clearing outside the admitted sum".into());
        }
        let bought = self.bought(&c).ok_or("missing bought grains in opened flow")?;
        let sold = self.sold(&c).ok_or("missing sold grains in opened flow")?;
        let [into, out] = f.paid.kept_crossed();
        let (a, b) = (bought + out, sold + into);
        if f.paid.waiting_crossed.map(u128::from) != [a.saturating_sub(b), b.saturating_sub(a)] {
            return Err("deferred grains differ from the signed opening".into());
        }
        Ok(())
    }
}

impl FlowBatch {
    pub fn to_bytes(&self) -> Vec<u8> {
        let write_spends = |b: &mut Vec<u8>, spends: &[FlowSpend]| {
            b.extend((spends.len() as u32).to_le_bytes());
            for o in spends {
                let s = o.spend.to_bytes();
                b.extend(o.until.to_le_bytes());
                b.extend(o.ciphertext);
                b.extend((s.len() as u32).to_le_bytes());
                b.extend(s);
            }
        };
        let mut b = Vec::new();
        write_spends(&mut b, &self.orders);
        let paid_b = self.paid.to_bytes();
        if self.waiting.is_empty() {
            b.extend(paid_b);
            return b;
        }
        // High bit of the order count marks a length-prefixed payment followed by deferred spends.
        b[3] |= 0x80;
        b.extend((paid_b.len() as u32).to_le_bytes());
        b.extend(paid_b);
        write_spends(&mut b, &self.waiting);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let read_spends = |b: &mut &[u8], mask: u32| -> Option<Vec<FlowSpend>> {
            let (n, rest) = b.split_first_chunk::<4>()?;
            *b = rest;
            let n = (u32::from_le_bytes(*n) & mask) as usize;
            let mut out = Vec::with_capacity(n.min(1024));
            for _ in 0..n {
                let (head, rest) = b.split_first_chunk::<44>()?;
                let (s, rest) = rest.split_at_checked(u32::from_le_bytes(head[40..].try_into().expect("4 bytes")) as usize)?;
                let until = u64::from_le_bytes(head[..8].try_into().expect("8 bytes"));
                out.push(FlowSpend { spend: Spend::from_bytes(s)?, until, ciphertext: head[8..40].try_into().expect("32 bytes") });
                *b = rest;
            }
            Some(out)
        };
        let mut cur = b;
        let hybrid = *b.get(3)? & 0x80 != 0;
        let orders = read_spends(&mut cur, 0x7fff_ffff)?;
        if !hybrid {
            return Some(FlowBatch { orders, waiting: vec![], paid: FlowPaid::from_bytes(cur)? });
        }
        let (paid_len, rest) = cur.split_first_chunk::<4>()?;
        let (paid_slice, rest) = rest.split_at_checked(u32::from_le_bytes(*paid_len) as usize)?;
        let paid = FlowPaid::from_bytes(paid_slice)?;
        cur = rest;
        let waiting = read_spends(&mut cur, u32::MAX)?;
        if waiting.is_empty() { return None }
        cur.is_empty().then_some(FlowBatch { orders, waiting, paid })
    }

    /// The escrow and the two notes of each kept order.
    fn settled(&self) -> Vec<Settled> {
        self.orders.iter().zip(&self.paid.notes).map(|(o, [m, g])| [o.spend.made[0], *m, *g]).collect()
    }

    // Both proof formats use the same escrow, order and authenticated clearing checks.
    fn check_layout(&self, key: &ShieldedKey, scope: &Hash, opening: Option<&OpenedFlow>) -> Result<(), String> {
        let n = self.orders.len();
        let on_l1 = key.on_l1();
        let chunk = flow_run(key);
        if (n == 0 && self.waiting.is_empty()) || !self.paid.clear.well_formed()
            || self.paid.notes.len() != n || self.paid.amounts.len() != n || self.paid.runs.len() != n.div_ceil(chunk) {
            return Err("a malformed flow payment".into());
        }
        let mut seen = std::collections::BTreeSet::new();
        if self.orders.iter().chain(&self.waiting).any(|o| o.spend.made[0] == [0; 32] || !seen.insert(o.spend.made[0]))
            || !self.paid.waiting_escrows.iter().copied().eq(self.waiting.iter().map(|o| o.spend.made[0])) {
            return Err("duplicate, zero or mismatched flow escrows".into());
        }
        if !self.waiting.is_empty() && on_l1 {
            return Err("Solana follows this account's legs, and reads no order that waits".into());
        }
        if self.waiting.is_empty() && self.paid.waiting_crossed != [0, 0] {
            return Err("waiting crossed grains without waiting orders".into());
        }
        if !on_l1 || opening.is_some() {
            let o = opening.ok_or("no authenticated opening for flow fees")?;
            o.check(key, scope, self)?;
        }
        Ok(())
    }

    /// Check that every order is one of this account, every kept order is paid, and waiting escrows are distinct.
    pub fn check(&self, key: &ShieldedKey, scope: &Hash, profile: BinZkProfile, opening: Option<&OpenedFlow>) -> Result<(), String> {
        self.check_with_wide(key, scope, profile, opening, false)
    }

    /// `allow_wide`: the tree has grown to depth 20, so the orders' spends may be of that circuit.
    pub fn check_with_wide(&self, key: &ShieldedKey, scope: &Hash, profile: BinZkProfile, opening: Option<&OpenedFlow>, allow_wide: bool) -> Result<(), String> {
        self.check_layout(key, scope, opening)?;
        let on_l1 = key.on_l1();
        let chunk = flow_run(key);
        let venue = flow_venue(key);
        for ((run, spends), ([into, out], proof, due)) in self.settled().chunks(chunk).zip(self.orders.chunks(chunk)).zip(&self.paid.runs) {
            let t = Terms { venue, money: note_asset(NATIVE), goods: note_asset(key.asset), clear: self.paid.clear, into: *into, out: *out };
            let cms = spends.iter().map(|o| o.spend.made[2]).collect::<Vec<_>>();
            if !on_l1 && *due != 0 { return Err("unexpected settlement fee".into()) }
            t.check_for(run, &flow_settle_binding(scope), profile, proof, on_l1.then_some((&cms[..], *due)))?;
        }
        self.orders
            .iter()
            .chain(&self.waiting)
            .try_for_each(|o| o.spend.check_for_depth(scope, 0, &flow_order_binding_of(scope, &venue, o.until, &o.ciphertext), profile, on_l1, allow_wide))
    }

    pub fn nullifiers(&self) -> Vec<Hash> {
        self.orders.iter().chain(&self.waiting).flat_map(|o| o.spend.nullifiers).collect()
    }

    /// On L1 the settlement proves the total. The pool still pays in full.
    fn moves(&self, key: &ShieldedKey, reserve: [u64; 2], opened: Option<&OpenedFlow>) -> Result<(Option<Ask>, [i64; 2], [u64; 2]), String> {
        let (fee, lends, top) = if key.on_l1() {
            (self.paid.charged()?, [0; 2], self.paid.clear.price)
        } else {
            let o = opened.ok_or("no authenticated opening for flow fees")?;
            (o.fee(key)?, o.lends(key, reserve)?, o.terms.ladder.price(127).ok_or("flow ladder overflow")?)
        };
        let (ask, mut m, after) = self.paid.moves_at(key, reserve, lends, top)?;
        m[0] = m[0].checked_sub(fee as i64).filter(|v| v.unsigned_abs() < LIMIT).ok_or("flow fee overflow")?;
        Ok((ask, m, after))
    }

    /// The two notes of each kept order, then each order's change. The
    /// third output is consumed as fees, so it must never be a tree leaf.
    pub fn made(&self, _key: &ShieldedKey) -> Vec<Hash> {
        self.paid
            .notes
            .iter()
            .flatten()
            .copied()
            .chain(self.orders.iter().chain(&self.waiting).map(|o| o.spend.made[1]))
            .collect()
    }
}

/// A cross-asset batch swap inside a Unified MASP across ANY distinct pair `pair = [a, b]`:
/// either routed against a public pool (`venue = Some(pool_key)` with `pair[0] == NATIVE`), or
/// pure internal peer-to-peer crossing (`venue = None`, zero net flow out of the pool) across any
/// two assets (e.g., bridged SPL USDC <-> Token-2022 / ERC-20 / `DRGRIGHT/v1`).
#[derive(Clone, Debug)]
pub struct MaspSwap {
    pub pair: [Asset; 2],
    pub venue: Option<Key>,
    pub swap: Swap,
}

/// Canonical per-asset net deltas (dropping zero sums), checking signed overflow and `LIMIT`.
fn canonical_deltas(deltas: &[Delta]) -> Result<BTreeMap<Asset, i64>, String> {
    let mut map: BTreeMap<Asset, i64> = BTreeMap::new();
    for d in deltas {
        let cur = map.get(&d.asset).copied().unwrap_or(0);
        let next = cur.checked_add(d.delta).filter(|v| v.unsigned_abs() < LIMIT).ok_or("an amount")?;
        if next == 0 {
            map.remove(&d.asset);
        } else {
            map.insert(d.asset, next);
        }
    }
    Ok(map)
}

fn deltas_from_pair(pair: [Asset; 2], moved: [i64; 2]) -> Vec<Delta> {
    let mut out = Vec::new();
    if moved[0] != 0 {
        out.push(Delta { asset: pair[0], delta: moved[0] });
    }
    if moved[1] != 0 && pair[1] != pair[0] {
        out.push(Delta { asset: pair[1], delta: moved[1] });
    }
    out
}

#[derive(Clone, Debug)]
pub enum Op {
    /// Notes in the clear, paid for by the transaction's other accounts.
    Shield { notes: Vec<DrgPool5Note>, nonce: u64, opening: Opening },
    Swap(Box<Swap>),
    /// Cross-asset swap across ANY distinct pair `[a, b]` inside a Unified MASP account.
    MaspSwap(Box<MaspSwap>),
    /// Every order of a flow curve that cleared (`orders` paid in-block, `waiting` recorded in `View::pending`).
    Flow(Box<FlowBatch>),
    /// Owner self-settlement of one cleared keeperless flow escrow (`PanZk.Pool.FlowSelfSettle`).
    FlowSelfSettle(Box<FlowSelfSettle>),
    /// Lamports to an address above, and a fee.
    Exit { spend: Box<Spend>, to: Root, lamports: u64, fee: u64, salt: Root },
    /// Payment of `out` units of any allowed asset (`NATIVE`, `key.asset`, or in MASP mode ANY
    /// canonical ledger asset) to other accounts of the ledger or bridged token exits (`Crossing::is_token`).
    Pay { spend: Box<Spend>, out: u64, salt: Root, opening: Opening },
    /// A note into others of this account. Nothing moves.
    Renew { spend: Box<Spend>, salt: Root },
    /// Merge 2 to 8 notes of the same asset into 1 fresh standard note of this account (`Pool5Consolidate`). Nothing moves.
    Consolidate { consolidation: Box<Consolidation>, salt: Root },
    /// Settle (`settle_mode = 0`) or unilaterally refund after expiry (`settle_mode = 1`) a `DRGPAYW/v1`
    /// shielded PayWord streaming channel note into payee proceeds and/or payer refund notes. Nothing moves.
    PayWordSettle { settlement: Box<PayWordSettlement>, salt: Root },
}

/// Chosen by the verifier, never inferred from the prover's wire format.
/// The ordinary account entry point always selects Account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpendReceiver {
    Account(BinZkProfile),
    Machine,
}

/// A leg of a shielded account.
#[derive(Clone, Debug)]
pub struct ShieldedLeg {
    pub key: ShieldedKey,
    pub before: View,
    pub op: Op,
    /// The history of each nullifier the op spends, in order.
    pub routed: Vec<Routed>,
}

/// How many notes an account under `key` may have. The program that a way out names, for every leg or for the last exit of a frozen
/// vault, reads a tree of depth 12 and one that is not full: a pool that grew past it could neither settle there nor be left.
fn note_room(key: &ShieldedKey) -> u64 {
    if key.out.is_some() { POOL5_QUAD_START_CAP - 1 } else { POOL5_QUAD_CAP }
}

impl Op {
    /// Nullifiers and new commitments in ledger order, for construction and replay.
    fn changes(&self, key: &ShieldedKey) -> (Vec<Hash>, Vec<Hash>) {
        match self {
            Op::Shield { notes, .. } => (vec![], notes.iter().map(DrgPool5Note::commitment).collect()),
            Op::Swap(s) => (s.intents.iter().flat_map(|x| x.nullifiers).collect(), s.made()),
            Op::MaspSwap(ms) => (ms.swap.intents.iter().flat_map(|x| x.nullifiers).collect(), ms.swap.made()),
            Op::Flow(f) => (f.nullifiers(), f.made(key)),
            Op::FlowSelfSettle(s) => (vec![], s.notes.to_vec()),
            Op::Exit { spend, .. } | Op::Pay { spend, .. } | Op::Renew { spend, .. } => (spend.nullifiers.to_vec(), spend.made.to_vec()),
            Op::Consolidate { consolidation, .. } => (consolidation.active_nullifiers(), vec![consolidation.out_cm]),
            Op::PayWordSettle { settlement, .. } => (vec![settlement.nullifier], settlement.output_commitments()),
        }
    }

    /// What a leg leaves in the state beside notes and nullifiers: pending escrows, and the reserve.
    fn apply_pending(&self, key: &ShieldedKey, view: &mut View) -> Result<(), String> {
        match self {
            Op::Flow(f) => {
                for w in &f.waiting {
                    view.add_pending(w.spend.made[0], f.paid.clear)?;
                }
                view.reserve = f.paid.moves(key, view.reserve)?.2;
            }
            Op::FlowSelfSettle(s) => {
                view.take_pending(&s.escrow_cm)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// Carry it out on `view`, with its proofs checked: exact per-asset `DeltaVec` moved by the account.
    #[allow(clippy::too_many_arguments)]
    fn apply(
        &self,
        key: &ShieldedKey,
        view: &mut View,
        routed: &[Routed],
        scope: &Hash,
        st: &LegStatement,
        book: &Book,
        receiver: SpendReceiver,
    ) -> Result<Vec<Delta>, String> {
        let profile = match receiver {
            SpendReceiver::Account(p) => p,
            SpendReceiver::Machine => {
                if key.on_l1() || !matches!(self, Op::Exit { .. } | Op::Pay { .. } | Op::Renew { .. }) {
                    return Err("not a recursive Pool5 spend".into());
                }
                BinZkProfile::Common128
            }
        };
        // `allow_wide`: the tree has grown to depth 20, so a spend under a new anchor is of the wide circuit; one under a kept
        // depth-12 anchor is still of the first. Before that only the first is read.
        let check_spend = |spend: &Spend, asset: &Hash, out: u64, binding: &Hash, allow_wide: bool| match receiver {
            SpendReceiver::Account(p) => spend.check_of_depth(scope, (asset, out), binding, p, key.on_l1(), allow_wide),
            SpendReceiver::Machine if allow_wide => spend.check_machine(scope, (asset, out), binding),
            SpendReceiver::Machine => spend.check_machine_for_depth(scope, (asset, out), binding, false),
        };
        // A floor no swap can meet would keep every token the account takes in (`Order::moves` stays under `LIMIT`).
        if key.floor == 0 || key.floor >= LIMIT {
            return Err("a key whose floor no swap can meet".into());
        }
        let moved: Vec<Delta> = match self {
            Op::Shield { notes, nonce, opening } => {
                if !opening.opens(&st.tx, &shield_salt(notes, *nonce)) {
                    return Err("notes the transaction does not name".into());
                }
                if key.is_masp() {
                    let mut sums: BTreeMap<Asset, i64> = BTreeMap::new();
                    for n in notes {
                        if !n.is_standard() {
                            return Err("a note with a tag".into());
                        }
                        let asset = asset_of_note(&n.asset_id).ok_or("a note with a non-canonical asset id")?;
                        let amt = i64::try_from(n.amount).ok().filter(|&a| (a as u64) < LIMIT).ok_or("an amount")?;
                        let cur = sums.get(&asset).copied().unwrap_or(0);
                        let next = cur.checked_add(amt).filter(|&a| (a as u64) < LIMIT).ok_or("an amount")?;
                        if next != 0 {
                            sums.insert(asset, next);
                        }
                    }
                    view.spend(&[], routed)?;
                    view.add(notes.iter().map(DrgPool5Note::commitment))?;
                    sums.into_iter().map(|(asset, delta)| Delta { asset, delta }).collect()
                } else {
                    let mut sum = [0i64; 2];
                    for n in notes {
                        let i = [NATIVE, key.asset].iter().position(|a| note_asset(*a) == n.asset_id).ok_or("a note of another asset")?;
                        if !n.is_standard() {
                            return Err("a note with a tag".into());
                        }
                        sum[i] = i64::try_from(n.amount).ok().and_then(|a| sum[i].checked_add(a)).ok_or("an amount")?;
                    }
                    view.spend(&[], routed)?;
                    view.add(notes.iter().map(DrgPool5Note::commitment))?;
                    deltas_from_pair([NATIVE, key.asset], sum)
                }
            }
            Op::Swap(s) => {
                if key.is_masp() {
                    return Err("use Op::MaspSwap for a unified multi-asset shielded pool".into());
                }
                let n = s.intents.len();
                if n == 0 || n + s.passed.len() > key.slots() || s.payouts.len() != n || s.until.len() != n {
                    return Err("a swap of too many intents, or without a payout and a last slot for each".into());
                }
                if s.until.iter().any(|u| st.slot > *u) {
                    return Err("intents past their last slot".into());
                }
                let m = moves(key, &s.ask, s.paid, s.fee).ok_or("a swap that moves nothing")?;
                if !priced(m, &s.rate) {
                    return Err("a rate that is not the account's own trade's".into());
                }
                if s.passed.contains(&[0; 32]) {
                    return Err("no intent, passed over".into());
                }
                if s.intents.iter().any(|x| !view.anchors.contains(&x.anchor)) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let filled = s.intents.iter().map(|x| x.made[0]).zip(s.payouts.iter().copied());
                let slots: Vec<_> = filled.chain(s.passed.iter().map(|x| (*x, [0; 32]))).collect();
                let public = clear_words(key, m, &s.rate, &s.back, &slots);
                // The proofs are apart from each other.
                let digest = key.digest();
                let spends = || s.intents.iter().zip(&s.until).map(|(x, until)| (x, swap_binding(scope, &digest, *until)));
                let clearing = || {
                    match (&s.proof, key.on_l1()) {
                        (Proven::Here(p), false) => checked::slab(clear_circuit(), &public, &st.digest(), profile, p),
                        (p @ Proven::OnL1(_), true) => p.check_l1(l1_clear_key(), &public, profile),
                        _ => Err("a proof in another form than the account's key asks for".into()),
                    }
                    .map_err(|e| format!("the clearing: {e}"))
                };
                let allow_wide = !key.on_l1() && view.notes.depth() == POOL5_QUAD_MAX_DEPTH;
                if checked::is_deferring() {
                    // What is put off is put off on this thread. Another one would check it, and this one is to wait for none.
                    clearing()?;
                    spends().try_for_each(|(x, b)| x.check_for_depth(scope, 0, &b, profile, key.on_l1(), allow_wide))?;
                } else {
                    std::thread::scope(|sc| {
                        let spends: Vec<_> = spends().map(|(x, b)| sc.spawn(move || x.check_for_depth(scope, 0, &b, profile, key.on_l1(), allow_wide))).collect();
                        clearing()?;
                        spends.into_iter().try_for_each(|h| h.join().map_err(|_| "a spend's verifier".to_string())?)
                    })?;
                }
                let nfs: Vec<Hash> = s.intents.iter().flat_map(|x| x.nullifiers).collect();
                view.spend(&nfs, routed)?;
                view.add(s.made())?;
                book.order(st.tx, key.pool, key.asset, &s.ask, s.paid);
                deltas_from_pair([NATIVE, key.asset], m)
            }
            Op::MaspSwap(ms) => {
                if !key.is_masp() {
                    return Err("Op::MaspSwap requires a unified MASP key".into());
                }
                let pair = ms.pair;
                if pair[0] == pair[1] {
                    return Err("a MASP swap requires two distinct assets".into());
                }
                let s = &ms.swap;
                let n = s.intents.len();
                if n == 0 || n + s.passed.len() > key.slots() || s.payouts.len() != n || s.until.len() != n {
                    return Err("a swap of too many intents, or without a payout and a last slot for each".into());
                }
                if s.until.iter().any(|u| st.slot > *u) {
                    return Err("intents past their last slot".into());
                }
                let m = match ms.venue {
                    Some(venue_pool) => {
                        if pair[0] != NATIVE {
                            return Err("public-venue MASP swap must pair NATIVE with the pool asset".into());
                        }
                        let m = moves_for(key, venue_pool, pair[1], &s.ask, s.paid, s.fee).ok_or("a swap that moves nothing")?;
                        if !priced(m, &s.rate) {
                            return Err("a rate that is not the account's own trade's".into());
                        }
                        m
                    }
                    None => {
                        if s.ask.amount != 0 || s.paid != 0 || s.fee != 0 {
                            return Err("an internal P2P MASP swap cannot emit a public pool order".into());
                        }
                        if s.rate.iter().any(|&w| w == 0 || w >= RATE_LIMIT)
                            || u128::from(s.rate[1]) * u128::from(s.rate[2]) > u128::from(s.rate[0]) * u128::from(s.rate[3])
                        {
                            return Err("invalid clearing rate for internal MASP swap".into());
                        }
                        [0, 0]
                    }
                };
                if s.passed.contains(&[0; 32]) {
                    return Err("no intent, passed over".into());
                }
                if s.intents.iter().any(|x| !view.anchors.contains(&x.anchor)) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let filled = s.intents.iter().map(|x| x.made[0]).zip(s.payouts.iter().copied());
                let slots: Vec<_> = filled.chain(s.passed.iter().map(|x| (*x, [0; 32]))).collect();
                let public = clear_words_pair(key, pair, m, &s.rate, &s.back, &slots);
                let digest = key.digest();
                let spends = || s.intents.iter().zip(&s.until).map(|(x, until)| (x, swap_binding(scope, &digest, *until)));
                let clearing = || {
                    match (&s.proof, key.on_l1()) {
                        (Proven::Here(p), false) => checked::slab(clear_circuit(), &public, &st.digest(), profile, p),
                        (p @ Proven::OnL1(_), true) => p.check_l1(l1_clear_key(), &public, profile),
                        _ => Err("a proof in another form than the account's key asks for".into()),
                    }
                    .map_err(|e| format!("the clearing: {e}"))
                };
                if checked::is_deferring() {
                    clearing()?;
                    spends().try_for_each(|(x, b)| x.check_for(scope, 0, &b, profile, key.on_l1()))?;
                } else {
                    std::thread::scope(|sc| {
                        let spends: Vec<_> = spends().map(|(x, b)| sc.spawn(move || x.check_for(scope, 0, &b, profile, key.on_l1()))).collect();
                        clearing()?;
                        spends.into_iter().try_for_each(|h| h.join().map_err(|_| "a spend's verifier".to_string())?)
                    })?;
                }
                let nfs: Vec<Hash> = s.intents.iter().flat_map(|x| x.nullifiers).collect();
                view.spend(&nfs, routed)?;
                view.add(s.made())?;
                if let Some(venue_pool) = ms.venue {
                    book.order(st.tx, venue_pool, pair[1], &s.ask, s.paid);
                }
                deltas_from_pair(pair, m)
            }
            Op::Flow(f) => {
                if key.is_masp() {
                    return Err("flow-curve legs require a paired market key".into());
                }
                if key.on_l1() && (!f.waiting.is_empty() || f.orders.len() > on_l1::MAX_FLOW_ORDERS) {
                    return Err("more flow orders than L1 takes in one leg, or deferred self-settle on L1".into());
                }
                if f.orders.iter().chain(&f.waiting).any(|o| st.slot > o.until) {
                    return Err("an order past its last slot".into());
                }
                if f.orders.iter().chain(&f.waiting).any(|o| !view.anchors.contains(&o.spend.anchor)) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let opened = book.flow.borrow_mut().take();
                let (ask, m, reserve) = f.moves(key, view.reserve, opened.as_deref())?;
                let allow_wide = !key.on_l1() && view.notes.depth() == POOL5_QUAD_MAX_DEPTH;
                f.check_with_wide(key, scope, profile, opened.as_deref(), allow_wide)?;
                for w in &f.waiting {
                    view.add_pending(w.spend.made[0], f.paid.clear)?;
                }
                let subsidised = reserve[0] < view.reserve[0] || reserve[1] < view.reserve[1];
                view.reserve = reserve;
                view.spend(&f.nullifiers(), routed)?;
                view.add(f.made(key))?;
                if let Some((ask, paid)) = ask.zip(f.paid.pool_paid) {
                    // A subsidised residual needs the public pool leg. A trader's
                    // own venue can participate only when it pays in full.
                    let bound = st.tx == wide(&on_l1::residual_tx(short(&key.pool), short(&st.key), key.asset, st.slot, st.nonce));
                    if (key.on_l1() && !bound) || subsidised {
                        book.order(st.tx, key.pool, key.asset, &ask, paid);
                    } else {
                        book.crossing(st.tx, key.pool, key.asset, &ask, paid);
                    }
                }
                deltas_from_pair([NATIVE, key.asset], m)
            }
            Op::FlowSelfSettle(s) => {
                if !(Opening { exits: vec![], keys: vec![short(&st.key)] }).opens(&st.tx, &s.salt) {
                    return Err("the transaction does something else".into());
                }
                let clear = view.take_pending(&s.escrow_cm)?;
                let terms = SelfTerms { venue: flow_venue(key), money: note_asset(NATIVE), goods: note_asset(key.asset), clear };
                terms.check_for(&[s.escrow_cm, s.notes[0], s.notes[1]], &flow_self_settle_binding(scope), profile, &s.proof, key.on_l1())?;
                view.spend(&[], routed)?;
                view.add(s.notes)?;
                vec![]
            }
            Op::Exit { spend, to, lamports, fee, salt } => {
                let only = Opening { exits: vec![Crossing::value(*to, *lamports)], keys: vec![short(&st.key)] };
                if !only.opens(&st.tx, salt) {
                    return Err("the transaction pays somebody else".into());
                }
                let out = lamports.checked_add(*fee).filter(|n| *n < LIMIT && *n != 0).ok_or("an amount")?;
                if !view.anchors.contains(&spend.anchor) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let allow_wide = !key.on_l1() && view.notes.depth() == POOL5_QUAD_MAX_DEPTH;
                check_spend(spend, &[0; 32], out, &exit_binding(scope, to, *lamports, *fee), allow_wide)?;
                view.spend(&spend.nullifiers, routed)?;
                view.add(spend.made)?;
                vec![Delta { asset: NATIVE, delta: -(out as i64) }]
            }
            Op::Pay { spend, out, salt, opening } => {
                // The owner signs the whole transaction (`pay_binding`), so its exits are the owner's too.
                if !opening.opens(&st.tx, salt) || !opening.exits.iter().all(Crossing::is_token) || !opening.keys.contains(&short(&st.key)) {
                    return Err("the transaction pays somebody else".into());
                }
                let out = Some(*out).filter(|n| *n < LIMIT && *n != 0).ok_or("an amount")?;
                if !view.anchors.contains(&spend.anchor) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let allow_wide = !key.on_l1() && view.notes.depth() == POOL5_QUAD_MAX_DEPTH;
                if key.is_masp() {
                    let net_map = canonical_deltas(&st.deltas)?;
                    if net_map.len() != 1 {
                        return Err("a MASP payment must debit exactly one asset".into());
                    }
                    let (&pay_asset, &delta) = net_map.iter().next().expect("one asset");
                    if delta != -(out as i64) {
                        return Err("a MASP payment delta must equal -out".into());
                    }
                    let asset = note_asset(pay_asset);
                    check_spend(spend, &asset, out, &pay_binding(scope, &short(&st.tx), out), allow_wide)?;
                    view.spend(&spend.nullifiers, routed)?;
                    view.add(spend.made)?;
                    vec![Delta { asset: pay_asset, delta: -(out as i64) }]
                } else {
                    // The same opening binds a payment in the pool's other asset.
                    // Verify the public asset in the spend, even when the quantity
                    // and transaction happen to agree with a lamport payment.
                    let token = fission::moved(st, key.asset)? == [0, -(out as i64)];
                    let pay_asset = if token { key.asset } else { NATIVE };
                    let asset = note_asset(pay_asset);
                    check_spend(spend, &asset, out, &pay_binding(scope, &short(&st.tx), out), allow_wide)?;
                    view.spend(&spend.nullifiers, routed)?;
                    view.add(spend.made)?;
                    vec![Delta { asset: pay_asset, delta: -(out as i64) }]
                }
            }
            Op::Renew { spend, salt } => {
                if !(Opening { exits: vec![], keys: vec![short(&st.key)] }).opens(&st.tx, salt) {
                    return Err("the transaction does something else".into());
                }
                if !view.anchors.contains(&spend.anchor) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let allow_wide = !key.on_l1() && view.notes.depth() == POOL5_QUAD_MAX_DEPTH;
                check_spend(spend, &[0; 32], 0, &renew_binding(scope), allow_wide)?;
                view.spend(&spend.nullifiers, routed)?;
                view.add(spend.made)?;
                vec![]
            }
            Op::Consolidate { consolidation, salt } => {
                if key.on_l1() {
                    return Err("L1 shielded legs do not yet support 8-to-1 consolidation".into());
                }
                if !(Opening { exits: vec![], keys: vec![short(&st.key)] }).opens(&st.tx, salt) {
                    return Err("the transaction does something else".into());
                }
                if !view.anchors.contains(&consolidation.anchor) {
                    return Err("a consolidation under a root the account does not keep".into());
                }
                let nfs = consolidation.active_nullifiers();
                if nfs.len() < 2 {
                    return Err("a consolidation must merge at least two notes".into());
                }
                consolidation.check(scope, &consolidate_binding(scope), profile)?;
                view.spend(&nfs, routed)?;
                view.add([consolidation.out_cm])?;
                vec![]
            }
            Op::PayWordSettle { settlement, salt } => {
                if !(Opening { exits: vec![], keys: vec![short(&st.key)] }).opens(&st.tx, salt) {
                    return Err("the transaction does something else".into());
                }
                if !view.anchors.contains(&settlement.anchor) {
                    return Err("a PayWord settlement under a root the account does not keep".into());
                }
                settlement.check_at(scope, &payword_binding(scope), st.slot, profile, key.on_l1())?;
                view.spend(&[settlement.nullifier], routed)?;
                view.add(settlement.output_commitments())?;
                vec![]
            }
        };
        if view.notes.next > note_room(key) {
            return Err("more notes than the account's way out can read".into());
        }
        view.close();
        Ok(moved)
    }
}

impl ShieldedLeg {
    /// Check the leg that `st` states in the ledger `inst`, but for its orders and deliveries, which `book` settles. The account's
    /// key is compared by the caller.
    pub fn verify(&self, inst: &Root, st: &LegStatement, book: &Book, profile: BinZkProfile) -> Result<(), String> {
        self.verified_view(inst, st, book, SpendReceiver::Account(profile)).map(drop)
    }

    /// Keep the checked post-state for the parallel reducer, without replaying the spend.
    pub(super) fn verified_view(&self, inst: &Root, st: &LegStatement, book: &Book, receiver: SpendReceiver) -> Result<View, String> {
        let mut view = self.before.clone();
        if wide(&view.commitment()) != st.before {
            return Err("not the shielded account's state".into());
        }
        let moved = self.op.apply(&self.key, &mut view, &self.routed, &scope(inst, &short(&st.key)), st, book, receiver)?;
        if wide(&view.commitment()) != st.after {
            return Err("the shielded account's state after".into());
        }
        if self.key.is_masp() {
            if canonical_deltas(&st.deltas)? != canonical_deltas(&moved)? {
                return Err("the leg does not move what the notes do".into());
            }
        } else {
            let mut want = [0i64; 2];
            for d in &moved {
                if d.asset == NATIVE {
                    want[0] = want[0].checked_add(d.delta).ok_or("an amount")?;
                } else if d.asset == self.key.asset {
                    want[1] = want[1].checked_add(d.delta).ok_or("an amount")?;
                } else if d.delta != 0 {
                    return Err("a leg of an asset the pool does not have".into());
                }
            }
            if fission::moved(st, self.key.asset)? != want {
                return Err("the leg does not move what the notes do".into());
            }
        }
        Ok(view)
    }
}

// --- What L1 is shown ---

/// What shows the vault's program a leg (`dsig_solana_wire::claim_run::shielded`).
#[derive(Clone, Debug)]
pub struct OnL1 {
    /// The active nullifiers that there is room for.
    pub room: usize,
    /// What is written into the memory: the account before, its active nullifiers, the op and the witness.
    pub account: Vec<u8>,
    pub active: Vec<u8>,
    pub op: Vec<u8>,
    pub witness: Vec<u8>,
    /// Bytes of the witness that end the epochs before the leg's: more the longer nobody has touched the account, and nothing of what its users do.
    pub ended: usize,
    /// The proofs that the verifier's program checks beside it.
    pub proofs: Vec<ProvedSlab>,
}

impl View {
    fn l1_image(&self) -> (Vec<u8>, Vec<u8>) {
        let mut v = self.notes.next.to_le_bytes().to_vec();
        v.extend(self.notes.left[..POOL5_QUAD_DEPTH].iter().flatten().flatten());
        v.extend((self.anchors.len() as u64).to_le_bytes());
        v.extend(self.anchors.as_flattened());
        v.resize(v.len() + 32 * (ANCHORS + 1 - self.anchors.len()), 0);
        v.extend(self.nullifiers.l1_image());
        (v, Vec::new())
    }
}

impl ShieldedLeg {
    /// The parts of a proof on L1 of the leg `st` in the ledger `inst`. An account whose key names no program there has none.
    pub fn on_l1(&self, inst: &Root, st: &LegStatement, profile: BinZkProfile) -> Result<OnL1, String> {
        if !self.key.on_l1() {
            return Err("an account of notes whose legs its key does not have L1 shown".into());
        }
        if self.before.notes.next >= POOL5_QUAD_START_CAP {
            return Err("the frozen program needs a depth-12 frontier".into());
        }
        let k = &self.key;
        // The key as a frozen vault is shown it, then the op.
        let mut w: Vec<u8> = k.parts(CIRCUITS.each_ref()).concat();
        // The head of a spend, as `Spend::to_bytes` begins.
        let head = |s: &Spend| [&s.anchor[..], s.nullifiers.as_flattened(), s.made.as_flattened()].concat();
        let scope = scope(inst, &short(&st.key));
        let slab = |p: &Proven, key, words: &[u64]| p.slab(key, words, profile).ok_or("a proof in a form that L1 does not read");
        let spent = |s: &Spend, out, binding: Hash| slab(&s.proof, SPEND_KEY_SBF, &s.words(&scope, out, &binding));
        let mut proofs = Vec::new();
        match &self.op {
            Op::Shield { notes, nonce, opening } => {
                let few = |n: usize| u8::try_from(n).map_err(|_| "more accounts or exits than a leg names");
                w.push(0);
                w.extend(nonce.to_le_bytes());
                w.extend([few(notes.len())?, few(opening.keys.len())?, few(opening.exits.len())?]);
                for n in notes {
                    w.extend(&n.asset_id[..8]);
                    w.extend(n.amount.to_le_bytes());
                    w.extend(n.owner_root);
                    w.extend(n.salt);
                }
                opening.keys.iter().for_each(|k| w.extend(bytes(k)));
                opening.exits.iter().for_each(|x| w.extend([&bytes(&x.to)[..], &x.n.to_le_bytes(), &x.kind.to_le_bytes(), &bytes(&x.data)].concat()));
            }
            Op::Exit { spend, to, lamports, fee, salt } => {
                w.push(1);
                w.extend([&bytes(salt)[..], &bytes(to), &lamports.to_le_bytes(), &fee.to_le_bytes(), &head(spend)].concat());
                proofs.push(spent(spend, lamports + fee, exit_binding(&scope, to, *lamports, *fee))?);
            }
            Op::Renew { spend, salt } => {
                w.push(2);
                w.extend([&bytes(salt)[..], &head(spend)].concat());
                proofs.push(spent(spend, 0, renew_binding(&scope))?);
            }
            Op::Swap(s) => {
                w.extend([3, s.ask.sell as u8]);
                [s.ask.amount, s.ask.least, s.paid, s.fee].iter().chain(&s.rate).for_each(|n| w.extend(n.to_le_bytes()));
                w.extend([s.intents.len() as u8, s.passed.len() as u8]);
                s.until.iter().for_each(|u| w.extend(u.to_le_bytes()));
                s.intents.iter().for_each(|x| w.extend(head(x)));
                w.extend(s.payouts.as_flattened());
                w.extend(s.back);
                w.extend(s.passed.as_flattened());
                for (x, until) in s.intents.iter().zip(&s.until) {
                    proofs.push(spent(x, 0, swap_binding(&scope, &k.digest(), *until))?);
                }
                let m = moves(k, &s.ask, s.paid, s.fee).ok_or("a swap that moves nothing")?;
                let filled = s.intents.iter().map(|x| x.made[0]).zip(s.payouts.iter().copied());
                let slots: Vec<_> = filled.chain(s.passed.iter().map(|x| (*x, [0; 32]))).collect();
                proofs.push(slab(&s.proof, CLEAR_KEY_SBF, &clear_words(k, m, &s.rate, &s.back, &slots))?);
            }
            Op::Flow(f) => {
                if !f.waiting.is_empty() {
                    return Err("L1 flow legs do not yet support deferred self-settle".into());
                }
                let n = f.orders.len();
                let runs_n = f.paid.runs.len();
                if n == 0 || n > on_l1::MAX_FLOW_ORDERS || f.paid.notes.len() != n || runs_n != n.div_ceil(FLOW_RUN_L1) {
                    return Err("a flow batch of a shape L1 does not take".into());
                }
                let c = &f.paid.clear;
                w.extend([4, c.tick, f.paid.pool_paid.is_some() as u8, n as u8, runs_n as u8]);
                [c.price, c.size, c.k_buy, c.k_sell, f.paid.pool_paid.unwrap_or(0)].iter().for_each(|x| w.extend(x.to_le_bytes()));
                f.orders.iter().for_each(|o| w.extend(o.until.to_le_bytes()));
                f.orders.iter().for_each(|o| w.extend(o.ciphertext));
                f.orders.iter().for_each(|o| w.extend(head(&o.spend)));
                w.extend(f.paid.notes.as_flattened().as_flattened());
                for ([into, out], _, fee) in &f.paid.runs {
                    w.extend(into.to_le_bytes());
                    w.extend(out.to_le_bytes());
                    w.extend(fee.to_le_bytes());
                }
                let venue = flow_venue(k);
                for o in &f.orders {
                    proofs.push(spent(&o.spend, 0, flow_order_binding_of(&scope, &venue, o.until, &o.ciphertext))?);
                }
                for ((run, spends), ([into, out], proof, due)) in f.settled().chunks(FLOW_RUN_L1).zip(f.orders.chunks(FLOW_RUN_L1)).zip(&f.paid.runs) {
                    let t = Terms { venue, money: note_asset(NATIVE), goods: note_asset(k.asset), clear: *c, into: *into, out: *out };
                    let cms = spends.iter().map(|o| o.spend.made[2]).collect::<Vec<_>>();
                    let pub_words = t.public_words(run, Some((&cms, *due))).ok_or("a flow settlement that L1 does not take")?;
                    proofs.push(slab(proof, FLOW_KEY_SBF, &pub_words)?);
                }
            }
            Op::FlowSelfSettle(s) => {
                let clear = *self.before.pending.get(&s.escrow_cm).ok_or("no waiting escrow")?;
                let index = self.before.pending.keys().position(|cm| cm == &s.escrow_cm).ok_or("no waiting escrow")?;
                let leaves = self.before.pending_leaves();
                let path = super::shielded_note::pending_path(&leaves, index).ok_or("no path to waiting escrow")?;
                w.push(on_l1::COLLECT);
                w.extend(bytes(&s.salt));
                w.extend(s.escrow_cm);
                w.extend(s.notes.as_flattened());
                w.extend(clear.to_bytes());
                w.extend((index as u32).to_le_bytes());
                for (level, digest) in path.iter().enumerate() {
                    if (index >> level) & 1 == 1 {
                        w.extend(digest);
                    }
                }
                w.extend(leaves[index + 1..].as_flattened());
                let t = SelfTerms { venue: flow_venue(k), money: note_asset(NATIVE), goods: note_asset(k.asset), clear };
                let public = t.public_words(&[s.escrow_cm, s.notes[0], s.notes[1]]).ok_or("bad collection terms")?;
                if flow_settle::l1_self_key().1 != on_l1::SELF_KEY_SBF {
                    return Err("a different self-settlement circuit than the vault's".into());
                }
                proofs.push(slab(&s.proof, on_l1::SELF_KEY_SBF, &public)?);
            }
            Op::Pay { spend, out, salt, opening } => {
                let few = |n: usize| u8::try_from(n).ok().filter(|&m| usize::from(m) <= on_l1::MAX_PAY_OPENING).ok_or("more accounts or exits than a leg names");
                let out_i = i64::try_from(*out).map_err(|_| "an amount")?;
                let moved = fission::moved(st, k.asset)?;
                let token = if moved == [-out_i, 0] {
                    false
                } else if moved == [0, -out_i] {
                    true
                } else {
                    return Err("a payment whose movement does not match its amount".into());
                };
                let asset = note_asset(if token { k.asset } else { NATIVE });
                w.push(on_l1::PAY);
                w.push(u8::from(token));
                w.extend(bytes(salt));
                w.extend(out.to_le_bytes());
                w.extend([few(opening.keys.len())?, few(opening.exits.len())?]);
                w.extend(head(spend));
                opening.keys.iter().for_each(|k| w.extend(bytes(k)));
                opening.exits.iter().for_each(|x| w.extend([&bytes(&x.to)[..], &x.n.to_le_bytes(), &x.kind.to_le_bytes(), &bytes(&x.data)].concat()));
                let words = spend.words_of(&scope, (&asset, *out), &pay_binding(&scope, &short(&st.tx), *out));
                proofs.push(slab(&spend.proof, SPEND_KEY_SBF, &words)?);
            }
            Op::MaspSwap(_) => {
                return Err("a MASP swap, which L1 claim_run does not follow".into());
            }
            Op::Consolidate { .. } => {
                return Err("a consolidation, which L1 does not follow".into());
            }
            Op::PayWordSettle { settlement: s, salt } => {
                if super::shielded_payword::l1_payword_key().1 != on_l1::PAYWORD_KEY_SBF {
                    return Err("the vault pins a different PayWord circuit".into());
                }
                w.push(on_l1::PAYWORD);
                w.extend(bytes(salt));
                w.extend(s.anchor);
                w.extend(s.nullifier);
                w.extend(s.payee_proceeds_cm);
                w.extend(s.payer_refund_cm);
                w.extend(s.expiry_slot.to_le_bytes());
                w.extend(s.settle_mode.to_le_bytes());
                proofs.push(slab(&s.proof, on_l1::PAYWORD_KEY_SBF, &s.words(&scope, &payword_binding(&scope)))?);
            }
        }
        let extra = if matches!(&self.op, Op::FlowSelfSettle(_)) {
            on_l1::COLLECTION_ROOM
        } else {
            if !self.before.pending.is_empty() {
                let leaves = self.before.pending_leaves();
                let path = super::shielded_note::pending_path(&leaves, 0).ok_or("no path to first waiting escrow")?;
                w.extend(path.iter().fold(leaves[0], |l, r| dsig_field::keccak::hash_node(&l, r)));
            }
            0
        };
        let (account, active) = self.before.l1_image();
        let (mut v, mut witness) = (self.before.nullifiers.clone(), Vec::new());
        let ended = 0;
        for r in &self.routed {
            v.l1_spend(r, &mut witness).map_err(|e| format!("a nullifier's history: {e:?}"))?;
        }
        Ok(OnL1 { room: extra, account, active, op: w, witness, ended, proofs })
    }
}

/// The head of the account in which the verifier's program finished a check of `p`.
pub fn checked_stage(p: &ProvedSlab) -> Vec<u8> {
    let mut s = vec![0; wire::STAGE_STATE_OFF];
    s[..8].copy_from_slice(wire::STAGE_MAGIC);
    s[wire::STAGE_VK_DIGEST..wire::STAGE_STATEMENTS_ROOT].copy_from_slice(&p.vk_digest);
    s[wire::STAGE_STATEMENTS_ROOT..wire::STAGE_TIER].copy_from_slice(&p.statements_root);
    (s[wire::STAGE_TIER], s[wire::STAGE_PHASE], s[wire::STAGE_KIND]) = (p.security_tier, wire::PHASE_VERIFIED, wire::STAGE_KIND_SLAB);
    s[wire::STAGE_BATCH_COUNT..wire::STAGE_RESERVED].copy_from_slice(&p.batch_count.to_le_bytes());
    s
}

impl OnL1 {
    /// Bytes of memory it takes.
    pub fn space(&self) -> usize {
        on_l1::space(self.room, self.op.len(), self.witness.len())
    }

    /// Carry it out by the vault program's own code, in calls of `units`, with the word of `verifier` for the proofs, whose checks are not made here
    /// ([`Proven::check_l1`]): how many calls it takes. `data` is where the memory of the claims' account has it.
    pub fn run(&self, h: &mut Head, m: &mut [u8], data: usize, begin: &[u8], verifier: &[u8; 32], units: u64) -> Result<usize, Refused> {
        for (at, b) in self.writes() {
            claim_run::write(h, m, data + at, b)?;
        }
        on_l1::begin(h, m, begin)?;
        for (i, p) in self.proofs.iter().enumerate() {
            on_l1::spent(h, m, &HostKeccak256, verifier, &checked_stage(p), i as u8)?;
        }
        (1..).find_map(|n| on_l1::go(h, m, units).map(|done| done.then_some(n)).transpose()).expect("it ends")
    }

    /// What is written, and where in its memory.
    pub fn writes(&self) -> [(usize, &[u8]); 4] {
        let at = on_l1::places(self.room, self.op.len());
        [(at[0], &self.account), (at[1], &self.active), (at[2], &self.op), (at[3], &self.witness)]
    }
}

// --- The operator's side ---

/// The first leaf for each commitment. Split a full bucket by successive
/// nibbles of the commitment itself. The full keys stay in the buckets, so
/// common prefixes and duplicate notes never change which leaf is returned.
/// A snapshot shares the root, and an append detaches only one path.
#[derive(Clone, Debug, PartialEq, Eq)]
enum NotePositions {
    Bucket(Arc<Vec<(Hash, u64)>>),
    Branch(Arc<[Option<Self>; 16]>),
}

impl NotePositions {
    fn new() -> Self {
        Self::Bucket(Arc::default())
    }

    fn digit(cm: &Hash, depth: usize) -> usize {
        usize::from((cm[depth / 2] >> (4 * (depth % 2))) & 15)
    }

    fn get(&self, cm: &Hash, depth: usize) -> Option<u64> {
        match self {
            Self::Bucket(entries) => entries.iter().find(|(key, _)| key == cm).map(|&(_, at)| at),
            Self::Branch(children) => children[Self::digit(cm, depth)].as_ref()?.get(cm, depth + 1),
        }
    }

    fn record(&mut self, cm: Hash, at: u64, depth: usize) {
        if let Self::Bucket(entries) = self {
            if entries.iter().any(|(key, _)| key == &cm) {
                return;
            }
            if entries.len() < 32 {
                Arc::make_mut(entries).push((cm, at));
                return;
            }
            // Distinct keys in an overflowing bucket differ in at least
            // one remaining nibble, so splitting stops before depth 64.
            let mut split = Self::Branch(Arc::default());
            for &(key, pos) in entries.iter() {
                split.record(key, pos, depth);
            }
            *self = split;
        }
        if let Self::Branch(children) = self {
            let child = &mut Arc::make_mut(children)[Self::digit(&cm, depth)];
            child.get_or_insert_with(Self::new).record(cm, at, depth + 1);
        }
    }
}

/// Optional archival trees retained by sequencers, archival witness mirrors, and wallets,
/// and omitted entirely by $O(1)$-RAM stateless [`Shielded::new_verifier_only`] consensus validators.
#[derive(Clone, Debug)]
struct ShieldedArchive {
    tree: DynamicPool5Tree,
    /// The first position for each commitment. The tree retains every occurrence.
    first: NotePositions,
    /// Single global dynamic-depth sorted-gap nullifier tree.
    archive: GlobalArchive,
}

/// Detached archival witness provider kept outside consensus validators so validators can run in
/// pure `VerifierOnly` (`< 16 KB` RAM forever) while sequencers/mirrors supply `GlobalSpend`
/// witnesses and frozen-vault openings.
#[derive(Clone, Debug)]
pub struct DetachedArchive {
    tree: DynamicPool5Tree,
    first: NotePositions,
    archive: GlobalArchive,
}

impl DetachedArchive {
    pub fn new() -> Self {
        Self {
            tree: DynamicPool5Tree::default(),
            first: NotePositions::new(),
            archive: GlobalArchive::new(),
        }
    }

    pub fn from_global_archive(archive: GlobalArchive) -> Self {
        Self {
            tree: DynamicPool5Tree::default(),
            first: NotePositions::new(),
            archive,
        }
    }

    pub fn archive(&self) -> &GlobalArchive {
        &self.archive
    }

    pub fn record_notes(&mut self, cms: &[Hash]) -> Result<(), String> {
        for &cm in cms {
            let (at, _) = self.tree.insert(cm).ok_or("a note the tree does not take")?;
            self.first.record(cm, at, 0);
        }
        Ok(())
    }

    pub fn find(&self, cm: &Hash) -> Option<u64> {
        self.first.get(cm, 0)
    }

    pub fn opening(&self, at: u64) -> Option<(Vec<dreggference_wire::pool_spend::QuadStep>, Hash)> {
        self.tree.opening(at)
    }

    /// Provision a pre-state [`GlobalSpend`] witness against the current root without mutating `self`
    /// (simulating an independent spender or mirror proving against the pre-batch root).
    pub fn provision_pre_state(&self, nf: &Hash) -> Result<Routed, String> {
        let mut copy = self.archive.clone();
        copy.insert(nf).map_err(|e| format!("a nullifier's insertion: {e:?}"))
    }

    /// Provision sequential [`GlobalSpend`] witnesses for `nfs` in batch order and advance `self`.
    pub fn provision_batch(&mut self, nfs: &[Hash]) -> Result<Vec<Routed>, String> {
        self.archive.provision_batch(nfs).map_err(|e| format!("a nullifier's insertion: {e:?}"))
    }

    /// Follow a committed leg's nullifiers and output commitments in this detached archive.
    pub fn follow_op(&mut self, key: &ShieldedKey, op: &Op) -> Result<Vec<Routed>, String> {
        let (nfs, cms) = op.changes(key);
        let routed = self.provision_batch(&nfs)?;
        self.record_notes(&cms)?;
        Ok(routed)
    }

    /// Produce frozen-vault unspent openings for `nfs` against `view`.
    pub fn show_unspent(&self, view: &View, nfs: &[Hash]) -> Result<Vec<Vec<u8>>, String> {
        view.show_unspent(&self.archive, nfs)
    }
}

impl Default for DetachedArchive {
    fn default() -> Self {
        Self::new()
    }
}

/// A shielded account as an operator (archival) or consensus validator (`VerifierOnly`, `< 16 KB`
/// constant RAM forever) holds it.
#[derive(Clone, Debug)]
pub struct Shielded {
    pub key: ShieldedKey,
    inst: Root,
    address: Root,
    /// `Some(..)` on full archival / sequencer nodes; `None` on $O(1)$-RAM stateless `VerifierOnly` validators.
    archival: Option<ShieldedArchive>,
    view: Arc<View>,
    /// Non-committed epoch range metadata for grouping `/pool/buckets` pages in oblivious sync.
    first_epoch: u64,
    cur_epoch: u64,
}

/// A leg made, with the account after it.
pub struct Made {
    pub leg: ShieldedLeg,
    pub after: Shielded,
    /// Legacy 2-asset movement `[NATIVE, key.asset]` (for MASP accounts, `moved[0]` holds `NATIVE`
    /// delta and `deltas` carries the full per-asset `DeltaVec`).
    pub moved: [i64; 2],
    /// Complete per-asset balance deltas (`DeltaVec`) across all touched assets.
    pub deltas: Vec<Delta>,
}

/// What an owner hands to whoever clears: the proof, and what it asks.
#[derive(Clone, Debug)]
pub struct Intent {
    pub offer: Offer,
    pub until: u64,
    pub spend: Spend,
}

impl Shielded {
    /// The account made at `slot` (full archival mode).
    pub fn new(key: ShieldedKey, inst: Root, address: Root, slot: u64) -> Self {
        let born = key.epoch(slot);
        let mut view = View::new();
        view.close();
        let tree = DynamicPool5Tree::default();
        Shielded {
            key,
            inst,
            address,
            archival: Some(ShieldedArchive { tree, first: NotePositions::new(), archive: GlobalArchive::new() }),
            view: Arc::new(view),
            first_epoch: born,
            cur_epoch: born,
        }
    }

    /// A genesis account in pure **$O(1)$-RAM `VerifierOnly` mode** (0 archived leaves, 0 archived
    /// nullifiers, `< 16 KB` RAM forever: `66 B` `GlobalVerifier` + `256`-anchor ring + `Frontier`).
    pub fn new_verifier_only(key: ShieldedKey, inst: Root, address: Root, slot: u64) -> Self {
        let born = key.epoch(slot);
        let mut view = View::new();
        view.close();
        Self::verifier_only(key, inst, address, view, born, born)
    }

    /// Construct a `VerifierOnly` stateless account directly from an authenticated [`View`].
    pub fn verifier_only(key: ShieldedKey, inst: Root, address: Root, view: View, first_epoch: u64, cur_epoch: u64) -> Self {
        Shielded { key, inst, address, archival: None, view: Arc::new(view), first_epoch, cur_epoch }
    }

    /// Drop all archival note/nullifier trees, returning an $O(1)$-RAM `VerifierOnly` snapshot
    /// with the exact same [`View`] and [`Self::commitment`].
    pub fn into_verifier_only(&self) -> Self {
        Shielded {
            key: self.key,
            inst: self.inst,
            address: self.address,
            archival: None,
            view: Arc::clone(&self.view),
            first_epoch: self.first_epoch,
            cur_epoch: self.cur_epoch,
        }
    }

    /// Whether this account runs in $O(1)$-RAM stateless `VerifierOnly` mode (zero archival trees).
    pub fn is_verifier_only(&self) -> bool {
        self.archival.is_none()
    }

    /// The compact consensus [`View`] (`Frontier` + `<= 256` anchors + `66 B` `GlobalVerifier`).
    pub fn view(&self) -> &View {
        &self.view
    }

    /// Number of historical note commitments held in archival RAM (`0` in `VerifierOnly` mode).
    pub fn archived_note_count(&self) -> usize {
        self.archival.as_ref().map_or(0, |a| a.tree.len() as usize)
    }

    /// Number of historical spent nullifiers held in archival RAM (`0` in `VerifierOnly` mode).
    pub fn archived_nullifier_count(&self) -> u64 {
        self.archival.as_ref().map_or(0, |a| a.archive.next().saturating_sub(1))
    }

    /// Estimated RAM footprint (bytes) of this `Shielded` handle's consensus/archival state.
    /// In `VerifierOnly` mode (with empty `pending`), stays strictly `< 16,384 B` forever even at
    /// `10^9` notes and `10^9` nullifiers.
    pub fn estimated_ram_bytes(&self) -> usize {
        let view_heap = self.view.anchors.capacity() * core::mem::size_of::<Hash>()
            + self.view.pending.len() * (core::mem::size_of::<Hash>() + core::mem::size_of::<FlowClear>() + 32);
        let base = core::mem::size_of::<Self>() + core::mem::size_of::<View>() + view_heap;
        match &self.archival {
            None => base,
            Some(a) => base + a.archive.leaf_bytes() + (a.tree.len() as usize) * 64,
        }
    }

    /// The current note root from the append frontier, including the empty tree.
    pub fn note_root(&self) -> Hash {
        self.view.notes.root()
    }

    /// The account's nullifier state in full.
    pub fn nullifiers(&self) -> &GlobalVerifier {
        &self.view.nullifiers
    }

    /// Genesis epoch for `/pool/buckets` pagination (not committed into the account digest).
    pub fn first_epoch(&self) -> u64 {
        self.first_epoch
    }

    /// Latest observed epoch for `/pool/buckets` pagination (not committed into the account digest).
    pub fn epoch(&self) -> u64 {
        self.cur_epoch
    }

    /// The account from its public history: every note's commitment in order, the roots it keeps, and the nullifiers spent, in order.
    #[allow(clippy::too_many_arguments)]
    pub fn restore(
        key: ShieldedKey, inst: Root, address: Root, slot: u64, leaves: &[Hash], anchors: Vec<Hash>, spent: &[(Hash, u64)], epoch: u64,
    ) -> Result<Self, String> {
        Self::new(key, inst, address, slot).extend_history(leaves, anchors, spent, epoch)
    }

    /// Continue a restored account with just the new commitments and spends, and
    /// the full new anchor window. Check the resulting commitment against the
    /// ledger before keeping it. A failed update consumes the partial account.
    pub fn extend_history(mut self, leaves: &[Hash], anchors: Vec<Hash>, spent: &[(Hash, u64)], epoch: u64) -> Result<Self, String> {
        if anchors.len() > ANCHORS {
            return Err("more roots than the account keeps".into());
        }
        self.add_notes(leaves)?;
        let view = Arc::make_mut(&mut self.view);
        view.anchors = anchors;
        let archive = &mut self.archival.as_mut().ok_or("extend_history requires an archival shielded account")?.archive;
        for (nf, at) in spent {
            if *at < self.cur_epoch {
                return Err("nullifier history epochs must be non-decreasing".into());
            }
            self.cur_epoch = *at;
            let s = archive.insert(nf).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            view.spend(&[*nf], &[s])?;
        }
        if epoch < self.cur_epoch {
            return Err("account epoch precedes a recorded nullifier epoch".into());
        }
        self.cur_epoch = epoch;
        Ok(self)
    }

    /// Bare 50-byte notes-frontier digest before folding any pending keeperless flow escrows.
    pub fn flow_pending_base(&self) -> Digest {
        self.view.flow_pending_base()
    }

    /// Cleared keeperless flow escrows awaiting owner self-settlement (`PanZk.Pool.FlowSelfSettle.Pending`).
    pub fn pending(&self) -> &BTreeMap<Hash, FlowClear> {
        &self.view.pending
    }

    /// Restore pending cleared flow escrows after [`Self::restore`].
    pub fn restore_pending(&mut self, pending: BTreeMap<Hash, FlowClear>) {
        Arc::make_mut(&mut self.view).pending = pending;
    }

    /// What the account's port holds beyond its notes by its flow curve's crossings ([`View::reserve`]): lamports and tokens.
    pub fn reserve(&self) -> [u64; 2] {
        self.view.reserve
    }

    /// Restore the reserve after [`Self::restore`].
    pub fn restore_reserve(&mut self, reserve: [u64; 2]) {
        Arc::make_mut(&mut self.view).reserve = reserve;
    }

    /// The global nullifier archive tree (panics if called on a `VerifierOnly` account; prefer [`Self::archive_opt`]).
    pub fn archive(&self) -> &GlobalArchive {
        &self.archival.as_ref().expect("archival shielded account").archive
    }

    /// The global nullifier archive tree if this account holds archival state (`None` in `VerifierOnly` mode).
    pub fn archive_opt(&self) -> Option<&GlobalArchive> {
        self.archival.as_ref().map(|a| &a.archive)
    }

    /// The state as [`View::shown`] shows it.
    pub fn shown(&self) -> Vec<u8> {
        self.view.shown()
    }

    /// The roots notes may be spent under, newest last.
    pub fn anchors(&self) -> &[Hash] {
        &self.view.anchors
    }

    pub fn commitment(&self) -> Root {
        self.view.commitment()
    }

    /// Bytes of L1's account of claims that a leg takes which clears orders of a flow curve at `_slot`:
    /// constant in age (`O(depth)`, where `depth` doubles only when lifetime spends pass `2^depth`).
    pub fn l1_clearing_bytes(&self, _slot: u64) -> Result<(usize, usize), String> {
        let v = &self.view.nullifiers;
        // The key, the numbers of the clearing, and the root of the escrows that wait.
        let op = dsig_solana_wire::note_out::KEY + 5 + 5 * 8 + 50;
        // Its last slot, its ciphertext's digest, its spend, its two notes and what its run crossed.
        let order = 8 + 32 + 192 + 64 + 16;
        // Account for a possible depth doubling if `next` is within 4,096 leaves of `2^depth`,
        // so `SPARE_CLAIMS` keeps its full margin even if concurrent spends cross the boundary.
        let near_grow = v.next().saturating_add(4_096) > (1u64 << v.depth()) && v.depth() < v.max_depth();
        let per_nf = v.l1_spend_bytes().max(8 + 100 + 100 * (v.depth() + usize::from(near_grow)));
        Ok((claim_run::space(0, 0, on_l1::space(0, op, 0), 0) + 8, order + 2 * per_nf))
    }

    pub fn scope(&self) -> Hash {
        scope(&self.inst, &self.address)
    }

    /// Notes made so far, up to `4^20` (read from the `Frontier`, works identically in `VerifierOnly` and `Archival` modes).
    pub fn notes(&self) -> u64 {
        self.view.notes.next
    }

    /// Active proof depth of the note commitment tree (`12` below `4^12`, `20` from `4^12` to `4^20`).
    pub fn note_depth(&self) -> usize {
        self.view.notes.depth()
    }

    /// Live dynamic-depth note commitment tree (`None` in `VerifierOnly` mode).
    pub fn tree(&self) -> Option<&DynamicPool5Tree> {
        self.archival.as_ref().map(|a| &a.tree)
    }

    /// Where the note with this commitment is (`None` in `VerifierOnly` mode, and past `2^32`: [`Self::find_pos`]).
    pub fn find(&self, cm: &Hash) -> Option<u32> {
        self.find_pos(cm).and_then(|at| u32::try_from(at).ok())
    }

    /// Full 64-bit leaf index of the first occurrence of `cm` (`None` in `VerifierOnly` mode).
    pub fn find_pos(&self, cm: &Hash) -> Option<u64> {
        self.archival.as_ref()?.first.get(cm, 0)
    }

    /// Prepare a spend of `owned` against the live tree root (depth 12 below `4^12`, depth 20 at/above `4^12`).
    pub fn spending(&self, owned: &Owned, made: [DrgPool5Note; 3], out: u64, binding: Hash) -> Option<Spending> {
        let at = self.find_pos(&owned.note.commitment())?;
        Spending::new_at(self.scope(), binding, owned, at, self.tree()?, made, out)
    }

    /// Prepare a spend of `owned` against a retained historical `prefix_len` root (depth 12 for prefixes `< 4^12`).
    pub fn spending_at_prefix(&self, owned: &Owned, prefix_len: u64, made: [DrgPool5Note; 3], out: u64, binding: Hash) -> Option<Spending> {
        let at = self.find_pos(&owned.note.commitment())?;
        Spending::new_at_prefix(self.scope(), binding, owned, at, prefix_len, self.tree()?, made, out)
    }

    #[cfg(test)]
    pub(crate) fn from_uniform_prefix_for_test(
        key: ShieldedKey, inst: Root, address: Root, slot: u64, count: u64, leaf: Hash,
    ) -> Self {
        let born = key.epoch(slot);
        let tree = DynamicPool5Tree::from_uniform_prefix(count, leaf).expect("valid uniform prefix");
        let mut view = View::new();
        view.notes.next = count;
        if count > 0 {
            let mut full = leaf;
            for l in 0..POOL5_QUAD_MAX_DEPTH {
                for i in 0..view.notes.digit(l) {
                    view.notes.left[l][i] = full;
                }
                full = quad_node_hash(&[full; 4]);
            }
            if count == POOL5_QUAD_CAP {
                view.notes.left[POOL5_QUAD_MAX_DEPTH][0] = full;
            }
        }
        assert_eq!(tree.root(), view.notes.root());
        view.close();
        let mut first = NotePositions::new();
        if count > 0 {
            first.record(leaf, 0, 0);
        }
        Shielded { key, inst, address, archival: Some(ShieldedArchive { tree, first, archive: GlobalArchive::new() }), view: Arc::new(view), first_epoch: born, cur_epoch: born }
    }

    pub(crate) fn add_notes(&mut self, cms: &[Hash]) -> Result<(), String> {
        if self.view.notes.next + cms.len() as u64 > note_room(&self.key) {
            return Err("more notes than the account's way out can read".into());
        }
        Arc::make_mut(&mut self.view).add(cms.iter().copied())?;
        if let Some(a) = &mut self.archival {
            for &cm in cms {
                let (at, _) = a.tree.insert(cm).ok_or("a note the tree does not take")?;
                a.first.record(cm, at, 0);
            }
            debug_assert_eq!(a.tree.root(), self.view.notes.root());
        }
        Ok(())
    }

    /// Prove that `owned`, a note of this account, becomes `made` and `out` units of `owned`'s asset.
    fn spend(&self, owned: &Owned, made: [DrgPool5Note; 3], out: u64, binding: Hash, profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let a = self.archival.as_ref().ok_or("proving a spend requires archival note tree")?;
        let at = a.first.get(&owned.note.commitment(), 0).ok_or("no such note")?;
        Spending::new_at(self.scope(), binding, owned, at, &a.tree, made, out).ok_or("no such note")?.prove_for(profile, seed, self.key.on_l1())
    }

    /// Prove that `first` and `second`, two distinct notes of this account, become `made` and `out` units.
    #[allow(clippy::too_many_arguments)]
    fn spend_two(&self, first: &Owned, second: &Owned, made: [DrgPool5Note; 3], out: u64, binding: Hash, profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let a = self.archival.as_ref().ok_or("proving a spend requires archival note tree")?;
        let at1 = a.first.get(&first.note.commitment(), 0).ok_or("no such note")?;
        let at2 = a.first.get(&second.note.commitment(), 0).ok_or("no such second note")?;
        Spending::new_at(self.scope(), binding, first, at1, &a.tree, made, out)
            .and_then(|s| s.with_second_at(second, at2, &a.tree))
            .ok_or("invalid two-input spend")?
            .prove_for(profile, seed, self.key.on_l1())
    }

    /// The owner's part of a swap: `owned` becomes an intent note of `offer` and change, spendable in this account's swaps until the
    /// slot `until`. Made by the owner, who keeps its key.
    pub fn intend(&self, owned: &Owned, offer: Offer, change_salt: [u8; 24], until: u64, profile: BinZkProfile, seed: [u8; 32]) -> Result<Intent, String> {
        self.intend_to(owned, offer, (owned.note.owner_root, change_salt), until, profile, seed)
    }

    /// [`Self::intend`] with the change at another address: its owner and salt.
    pub fn intend_to(&self, owned: &Owned, offer: Offer, change: (Hash, [u8; 24]), until: u64, profile: BinZkProfile, seed: [u8; 32]) -> Result<Intent, String> {
        let made = intent_notes(self.key.asset, owned, &offer, change).ok_or("more than the note has, or another asset")?;
        let spend = self.spend(owned, made, 0, swap_binding(&self.scope(), &self.key.digest(), until), profile, seed)?;
        Ok(Intent { offer, until, spend })
    }

    /// The owner's part of a Unified MASP swap across ANY distinct asset pair `pair = [a, b]`.
    pub fn masp_intend(
        &self,
        pair: [Asset; 2],
        owned: &Owned,
        offer: Offer,
        change_salt: [u8; 24],
        until: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Intent, String> {
        if !self.key.is_masp() || pair[0] == pair[1] {
            return Err("masp_intend requires a unified MASP account and two distinct assets".into());
        }
        let made = intent_notes_for(pair, owned, &offer, (owned.note.owner_root, change_salt))
            .ok_or("more than the note has, or another asset")?;
        let spend = self.spend(owned, made, 0, swap_binding(&self.scope(), &self.key.digest(), until), profile, seed)?;
        Ok(Intent { offer, until, spend })
    }

    /// Update the non-committed epoch cursor for `/pool/buckets` pagination.
    fn advance(&mut self, slot: u64) -> Result<(), String> {
        self.cur_epoch = self.cur_epoch.max(self.key.epoch(slot));
        Ok(())
    }

    /// Record the spends sequentially into the global tree, retaining both their witnesses and the resulting state.
    fn stage(&self, nfs: &[Hash], slot: u64) -> Result<(Self, Vec<Routed>), String> {
        let mut next = self.clone();
        next.advance(slot)?;
        let view = Arc::make_mut(&mut next.view);
        let archive = &mut next.archival.as_mut().ok_or("staging nullifier witnesses requires an archival shielded account or detached witness provider")?.archive;
        let mut out = Vec::with_capacity(nfs.len());
        for nf in nfs {
            if !archive.is_unspent(nf) {
                return Err("a note spent before".into());
            }
            let r = archive.insert(nf).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            view.nullifiers.spend(&r).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            out.push(r);
        }
        Ok((next, out))
    }

    #[cfg(test)]
    fn history(&self, nfs: &[Hash], slot: u64) -> Result<Vec<Routed>, String> {
        self.stage(nfs, slot).map(|(_, routed)| routed)
    }

    /// Follow a leg the ledger took at `slot`: works identically in $O(1)$-RAM `VerifierOnly` mode
    /// (zero archival trees) and in full `Archival` mode.
    pub fn follow(&self, op: &Op, routed: &[Routed], slot: u64) -> Result<Shielded, String> {
        let (nfs, cms) = op.changes(&self.key);
        let mut next = self.clone();
        next.advance(slot)?;
        Arc::make_mut(&mut next.view).spend(&nfs, routed)?;
        if let Some(a) = &mut next.archival {
            for r in routed {
                a.archive.insert(&r.nk).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            }
        }
        let mut after = next.finish(&cms)?;
        op.apply_pending(&self.key, Arc::make_mut(&mut after.view))?;
        Ok(after)
    }

    /// Verify a complete [`ShieldedLeg`] against `st` (checking ZK proofs, anchor membership,
    /// `GlobalVerifier` witnesses, `before`/`after` commitments, and exact per-asset `DeltaVec`
    /// conservation) and advance `self` — works in pure $O(1)$-RAM `VerifierOnly` mode with ZERO
    /// archived leaves or nullifiers in RAM!
    pub fn verify_and_follow(
        &self,
        leg: &ShieldedLeg,
        st: &LegStatement,
        book: &Book,
        profile: BinZkProfile,
    ) -> Result<Shielded, String> {
        if leg.key != self.key || leg.before.commitment() != self.view.commitment() {
            return Err("leg key or pre-state view does not match validator state".into());
        }
        leg.verify(&self.inst, st, book, profile)?;
        let after = self.follow(&leg.op, &leg.routed, st.slot)?;
        if wide(&after.commitment()) != st.after {
            return Err("post-follow commitment mismatch".into());
        }
        Ok(after)
    }

    /// Rebase a batch of concurrent `(Op, pre_state_routed)` pairs (whose `GlobalSpend` witnesses
    /// were independently supplied against THIS validator's pre-batch root by spenders or archival
    /// mirrors) using [`GlobalBatchRebaser::rebase_batch`] (`GlobalNullifiers.stepBatch`, ZERO
    /// `GlobalArchive`!) and apply every op sequentially in deterministic batch order.
    pub fn follow_rebased_batch(
        &self,
        ops: &[(Op, Vec<Routed>)],
        slot: u64,
    ) -> Result<(Shielded, Vec<ShieldedLeg>), String> {
        let mut all_pre: Vec<Routed> = Vec::new();
        let mut counts: Vec<usize> = Vec::with_capacity(ops.len());
        for (op, pre_routed) in ops {
            let (nfs, _) = op.changes(&self.key);
            if nfs.len() != pre_routed.len() || nfs.iter().zip(pre_routed).any(|(nf, r)| r.nk != *nf) {
                return Err("pre-state witness count or nullifier mismatch".into());
            }
            counts.push(pre_routed.len());
            all_pre.extend(pre_routed.iter().cloned());
        }
        let rebased = GlobalBatchRebaser::rebase_batch(&self.view.nullifiers, &all_pre)
            .map_err(|e| format!("batch witness rebase refused: {e:?}"))?;
        let mut cur = self.clone();
        let mut legs = Vec::with_capacity(ops.len());
        let mut offset = 0usize;
        for ((op, _), count) in ops.iter().zip(counts) {
            let slice = rebased[offset..offset + count].to_vec();
            offset += count;
            let before = (*cur.view).clone();
            let next = cur.follow(op, &slice, slot)?;
            legs.push(ShieldedLeg { key: self.key, before, op: op.clone(), routed: slice });
            cur = next;
        }
        Ok((cur, legs))
    }

    /// Build a [`Made`] leg using externally provisioned sequential `GlobalSpend` witnesses
    /// (works in pure `VerifierOnly` mode with ZERO `GlobalArchive`!).
    pub fn make_with_witnesses(&self, op: Op, deltas: Vec<Delta>, routed: Vec<Routed>, slot: u64) -> Result<Made, String> {
        let after = self.follow(&op, &routed, slot)?;
        let moved = self.pair_moved(&deltas);
        Ok(Made { after, leg: ShieldedLeg { key: self.key, before: (*self.view).clone(), op, routed }, moved, deltas })
    }

    fn finish(mut self, cms: &[Hash]) -> Result<Self, String> {
        self.add_notes(cms)?;
        Arc::make_mut(&mut self.view).close();
        Ok(self)
    }

    fn pair_moved(&self, deltas: &[Delta]) -> [i64; 2] {
        let mut m = [0i64; 2];
        for d in deltas {
            if d.asset == NATIVE {
                m[0] = m[0].saturating_add(d.delta);
            } else if !self.key.is_masp() && d.asset == self.key.asset {
                m[1] = m[1].saturating_add(d.delta);
            }
        }
        m
    }

    fn made_deltas(&self, op: Op, deltas: Vec<Delta>, slot: u64) -> Result<Made, String> {
        let (nfs, cms) = op.changes(&self.key);
        let (next, routed) = self.stage(&nfs, slot)?;
        let mut after = next.finish(&cms)?;
        op.apply_pending(&self.key, Arc::make_mut(&mut after.view))?;
        let moved = self.pair_moved(&deltas);
        Ok(Made { after, leg: ShieldedLeg { key: self.key, before: (*self.view).clone(), op, routed }, moved, deltas })
    }

    fn made(&self, op: Op, moved: [i64; 2], slot: u64) -> Result<Made, String> {
        let deltas = deltas_from_pair([NATIVE, self.key.asset], moved);
        let (nfs, cms) = op.changes(&self.key);
        let (next, routed) = self.stage(&nfs, slot)?;
        let mut after = next.finish(&cms)?;
        op.apply_pending(&self.key, Arc::make_mut(&mut after.view))?;
        Ok(Made { after, leg: ShieldedLeg { key: self.key, before: (*self.view).clone(), op, routed }, moved, deltas })
    }

    /// Make `notes` in the transaction that `opening` opens with the salt [`shield_salt`], at `slot`.
    /// For Unified MASP accounts (`self.key.is_masp()`), shields ANY number of distinct canonical
    /// assets in one transaction and records the exact multi-asset [`Made::deltas`] (`DeltaVec`).
    pub fn shield(&self, notes: Vec<DrgPool5Note>, nonce: u64, opening: Opening, slot: u64) -> Result<Made, String> {
        if self.key.is_masp() {
            let mut sums: BTreeMap<Asset, i64> = BTreeMap::new();
            for n in &notes {
                if !n.is_standard() {
                    return Err("a note with a tag".into());
                }
                let asset = asset_of_note(&n.asset_id).ok_or("a note with a non-canonical asset id")?;
                let amt = i64::try_from(n.amount).ok().filter(|&a| (a as u64) < LIMIT).ok_or("an amount")?;
                let cur = sums.get(&asset).copied().unwrap_or(0);
                let next = cur.checked_add(amt).filter(|&a| (a as u64) < LIMIT).ok_or("an amount")?;
                if next != 0 {
                    sums.insert(asset, next);
                }
            }
            let deltas: Vec<Delta> = sums.into_iter().map(|(asset, delta)| Delta { asset, delta }).collect();
            return self.made_deltas(Op::Shield { notes, nonce, opening }, deltas, slot);
        }
        let sum = |a| notes.iter().filter(|n| n.asset_id == note_asset(a)).map(|n| n.amount as i64).sum::<i64>();
        let moved = [sum(NATIVE), sum(self.key.asset)];
        self.made(Op::Shield { notes, nonce, opening }, moved, slot)
    }

    /// The account after a swap of `intents` cleared as `c` at `slot`, before anything is proved, and what the leg moves.
    pub fn swapped(&self, intents: &[Intent], c: &Clearing, slot: u64) -> Result<(Shielded, [i64; 2]), String> {
        let nfs = Self::spent_by(intents, c);
        let (next, _) = self.stage(&nfs, slot)?;
        let next = next.finish(&self.made_by(intents, c))?;
        Ok((next, moves(&self.key, &c.ask, c.paid, c.fee).ok_or("a swap that moves nothing")?))
    }

    /// The nullifiers of a swap of `intents` cleared as `c`: of those that are filled.
    pub fn spent_by(intents: &[Intent], c: &Clearing) -> Vec<Hash> {
        c.fills.iter().flat_map(|f| intents[f.at].spend.nullifiers).collect()
    }

    /// The notes it makes, in the tree's order: the payouts in the order of `c.fills`, what is left of the first, and each one's change.
    pub fn made_by(&self, intents: &[Intent], c: &Clearing) -> Vec<Hash> {
        let change = c.fills.iter().flat_map(|f| [intents[f.at].spend.made[1], intents[f.at].spend.made[2]]);
        self.payouts(intents, c).into_iter().chain([self.back(intents, c)]).chain(change).collect()
    }

    fn payouts(&self, intents: &[Intent], c: &Clearing) -> Vec<Hash> {
        c.fills.iter().map(|f| intents[f.at].offer.payout(self.key.asset, f.paid).commitment()).collect()
    }

    fn back(&self, intents: &[Intent], c: &Clearing) -> Hash {
        intents[c.fills[0].at].offer.back(self.key.asset, c.left).commitment()
    }

    /// Pay the orders of a flow curve, at `slot`.
    pub fn flowed(&self, f: FlowBatch, slot: u64, opened: Option<&OpenedFlow>) -> Result<Made, String> {
        let m = f.moves(&self.key, self.view.reserve, opened)?.1;
        self.made(Op::Flow(Box::new(f)), m, slot)
    }

    /// The private inputs of the waiting leg. Verifies the actual machine spends, checks
    /// the opened batch in admission order, and stages the ledger replay on a copy.
    /// The digest is `Pool5FlowClear.spendProg` folded from zero. The opening and the
    /// venue payment are still inputs here. This produces no custody authorization.
    pub fn prepare_waiting(&self, f: FlowBatch, slot: u64, seq: u64, opened: &OpenedFlow) -> Result<(Made, Root), String> {
        if self.key.on_l1() || self.key.is_masp() || opened.seq() != seq || !f.orders.is_empty()
            || !(2..=48).contains(&f.waiting.len())
            || opened.notes() != f.paid.waiting_escrows.as_slice()
        {
            return Err("not the ordered waiting spends of this batch".into());
        }
        let scope = self.scope();
        f.check_layout(&self.key, &scope, Some(opened))?;
        let venue = flow_venue(&self.key);
        let mut digest = [0; 4];
        for o in &f.waiting {
            if slot > o.until || !self.view.anchors.contains(&o.spend.anchor) {
                return Err("an expired order or stale anchor".into());
            }
            let binding = flow_order_binding_of(&scope, &venue, o.until, &o.ciphertext);
            o.spend.check_machine(&scope, (&[0; 32], 0), &binding)?;
            for field in [&o.spend.made[0], &o.ciphertext, &o.spend.made[2]] {
                digest = super::step::h(digest, words(field));
            }
        }
        let made = self.flowed(f, slot, Some(opened))?;
        if made.after.pending().len() >= 1usize << super::shielded_note::PENDING_DEPTH {
            return Err("no spare slot in the packed waiting frontier".into());
        }
        Ok((made, digest))
    }

    /// Settle one pending cleared keeperless flow escrow by its owner's `FlowSelfSettle` proof, at `slot`.
    pub fn self_settled(&self, s: FlowSelfSettle, slot: u64) -> Result<Made, String> {
        self.made(Op::FlowSelfSettle(Box::new(s)), [0, 0], slot)
    }

    /// The owner's part of an order of a flow curve: `owned` becomes the escrow note, change and the fee commitment.
    pub fn escrow(&self, owned: &Owned, made: [DrgPool5Note; 3], until: u64, ciphertext: Hash, profile: BinZkProfile, seed: [u8; 32]) -> Result<FlowSpend, String> {
        let binding = flow_order_binding_of(&self.scope(), &flow_venue(&self.key), until, &ciphertext);
        Ok(FlowSpend { spend: self.spend(owned, made, 0, binding, profile, seed)?, until, ciphertext })
    }

    /// What a leg of this account states in the transaction `tx` of the ledger as `l` is.
    pub fn statement(&self, l: &Ledger, tx: &Root, after: &Root, moved: [i64; 2]) -> Option<LegStatement> {
        let v = l.get(&self.address)?.as_vk()?;
        Some(LegStatement {
            tx: wide(tx),
            key: wide(&self.address),
            nonce: v.nonce,
            slot: l.slot,
            before: v.commitment,
            after: wide(after),
            deltas: vec![Delta { asset: NATIVE, delta: moved[0] }, Delta { asset: self.key.asset, delta: moved[1] }],
        })
    }

    /// Build a [`LegStatement`] with an arbitrary multi-asset `DeltaVec` (for Unified MASP legs).
    pub fn statement_deltas(&self, l: &Ledger, tx: &Root, after: &Root, deltas: Vec<Delta>) -> Option<LegStatement> {
        let v = l.get(&self.address)?.as_vk()?;
        Some(LegStatement {
            tx: wide(tx),
            key: wide(&self.address),
            nonce: v.nonce,
            slot: l.slot,
            before: v.commitment,
            after: wide(after),
            deltas,
        })
    }

    /// Build a [`LegStatement`] directly from explicit `(tx, nonce, slot, after, deltas)` without a step `Ledger`
    /// (for multi-asset `State::apply` / `Form::Kernel` and stateless validator tests).
    pub fn masp_statement(&self, tx: &Root, nonce: u64, slot: u64, after: &Root, deltas: Vec<Delta>) -> LegStatement {
        LegStatement {
            tx: wide(tx),
            key: wide(&self.address),
            nonce,
            slot,
            before: wide(&self.commitment()),
            after: wide(after),
            deltas,
        }
    }

    /// Prove a Unified MASP cross-asset swap across ANY distinct pair `pair = [a, b]`:
    /// with `venue = Some(pool_key)` when clearing residual flow against a public venue (`pair[0] == NATIVE`),
    /// or `venue = None` for pure internal P2P crossing (`m = [0, 0]`) between arbitrary assets.
    #[allow(clippy::too_many_arguments)]
    pub fn masp_swap(
        &self,
        pair: [Asset; 2],
        venue: Option<Key>,
        st: &LegStatement,
        intents: Vec<Intent>,
        c: &Clearing,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Made, String> {
        if !self.key.is_masp() || pair[0] == pair[1] {
            return Err("masp_swap requires a unified MASP key and two distinct assets".into());
        }
        let m = match venue {
            Some(pool_key) => {
                if pair[0] != NATIVE {
                    return Err("public-venue MASP swap must pair NATIVE with the pool asset".into());
                }
                moves_for(&self.key, pool_key, pair[1], &c.ask, c.paid, c.fee).ok_or("a swap that moves nothing")?
            }
            None => [0, 0],
        };
        if c.fills.is_empty() || intents.len() > self.key.slots() || c.fills.len() + c.passed.len() != intents.len() || c.fills.iter().any(|f| f.at >= intents.len()) {
            return Err("a clearing of other intents".into());
        }
        let payouts: Vec<Hash> = c.fills.iter().map(|f| intents[f.at].offer.payout_for(pair, f.paid).commitment()).collect();
        let back = intents[c.fills[0].at].offer.back_for(pair, c.left).commitment();
        let passed: Vec<Hash> = c.passed.iter().map(|i| intents[*i].spend.made[0]).collect();
        let filled = c.fills.iter().map(|f| intents[f.at].spend.made[0]).zip(payouts.iter().copied());
        let slots: Vec<_> = filled.chain(passed.iter().map(|x| (*x, [0; 32]))).collect();
        let public = clear_words_pair(&self.key, pair, m, &c.rate, &back, &slots);
        let offers: Vec<(Offer, u64)> = c.fills.iter().map(|f| (f.at, f.take)).chain(c.passed.iter().map(|i| (*i, 0))).map(|(i, n)| (intents[i].offer, n)).collect();
        let w = clear_witness_pair(&self.key, pair, m, &c.rate, &offers, &public).ok_or("offers this clearing does not pay")?;
        let mut rng = XofRng::bound(seed, b"solana-squared/masp-swap-clear/v1", &[&st.digest()], &[&w]);
        let proof = if self.key.on_l1() {
            let w = zeroize::Zeroizing::new(extend_slbc_witness(L1_CLEAR, &w).map_err(|e| format!("the clearing: {e:?}"))?);
            let placed: Vec<(u16, u64)> = (0..).zip(public.iter().copied()).collect();
            let entropy = bytes(&std::array::from_fn(|_| rng.next_u64()));
            Proven::OnL1(prove_solana_slab_batch_for_sbf(l1_clear_key().0, &[&w], &[&placed], tier(profile), &entropy).proof_bytes)
        } else {
            let p = prove_slab_circuit(clear_circuit(), &public, &w, &st.digest(), profile, Destination::Offchain, &mut rng);
            Proven::Here(p.map_err(|e| format!("the clearing: {e:?}"))?)
        };
        let (spends, until) = c.fills.iter().map(|f| (intents[f.at].spend.clone(), intents[f.at].until)).unzip();
        let swap = Swap { ask: c.ask, paid: c.paid, fee: c.fee, rate: c.rate, intents: spends, until, payouts, back, passed, proof };
        let deltas = deltas_from_pair(pair, m);
        self.made_deltas(Op::MaspSwap(Box::new(MaspSwap { pair, venue, swap })), deltas, st.slot)
    }

    /// Prove a swap of `intents` cleared as `c`, for the leg `st`.
    pub fn swap(&self, st: &LegStatement, intents: Vec<Intent>, c: &Clearing, profile: BinZkProfile, seed: [u8; 32]) -> Result<Made, String> {
        let m = moves(&self.key, &c.ask, c.paid, c.fee).ok_or("a swap that moves nothing")?;
        if c.fills.is_empty() || intents.len() > self.key.slots() || c.fills.len() + c.passed.len() != intents.len() || c.fills.iter().any(|f| f.at >= intents.len()) {
            return Err("a clearing of other intents".into());
        }
        let (payouts, back) = (self.payouts(&intents, c), self.back(&intents, c));
        let passed: Vec<Hash> = c.passed.iter().map(|i| intents[*i].spend.made[0]).collect();
        let filled = c.fills.iter().map(|f| intents[f.at].spend.made[0]).zip(payouts.iter().copied());
        let slots: Vec<_> = filled.chain(passed.iter().map(|x| (*x, [0; 32]))).collect();
        let public = clear_words(&self.key, m, &c.rate, &back, &slots);
        let offers: Vec<(Offer, u64)> = c.fills.iter().map(|f| (f.at, f.take)).chain(c.passed.iter().map(|i| (*i, 0))).map(|(i, n)| (intents[i].offer, n)).collect();
        let w = clear_witness(&self.key, m, &c.rate, &offers, &public).ok_or("offers this clearing does not pay")?;
        let mut rng = XofRng::bound(seed, b"solana-squared/swap-clear/v2", &[&st.digest()], &[&w]);
        let proof = if self.key.on_l1() {
            let w = zeroize::Zeroizing::new(extend_slbc_witness(L1_CLEAR, &w).map_err(|e| format!("the clearing: {e:?}"))?);
            let placed: Vec<(u16, u64)> = (0..).zip(public.iter().copied()).collect();
            let entropy = bytes(&std::array::from_fn(|_| rng.next_u64()));
            Proven::OnL1(prove_solana_slab_batch_for_sbf(l1_clear_key().0, &[&w], &[&placed], tier(profile), &entropy).proof_bytes)
        } else {
            let p = prove_slab_circuit(clear_circuit(), &public, &w, &st.digest(), profile, Destination::Offchain, &mut rng);
            Proven::Here(p.map_err(|e| format!("the clearing: {e:?}"))?)
        };
        let (spends, until) = c.fills.iter().map(|f| (intents[f.at].spend.clone(), intents[f.at].until)).unzip();
        let swap = Swap { ask: c.ask, paid: c.paid, fee: c.fee, rate: c.rate, intents: spends, until, payouts, back, passed, proof };
        self.made(Op::Swap(Box::new(swap)), m, st.slot)
    }

    /// Spend `owned` into a note of `amount` under `keep` and one of the rest under `rest`, both in this account, in a transaction of its own
    /// with the salt `salt`, at `slot`. Its owner asks nobody: an intent of the same note is good for nothing after it.
    #[allow(clippy::too_many_arguments)]
    pub fn renew(
        &self, owned: &Owned, amount: u64, keep: (Hash, [u8; 24]), rest: (Hash, [u8; 24]), salt: Root, slot: u64, profile: BinZkProfile, seed: [u8; 32],
    ) -> Result<Made, String> {
        let made = renew_notes(owned, amount, keep, rest).ok_or("more than the note has")?;
        let spend = self.spend(owned, made, 0, renew_binding(&self.scope()), profile, seed)?;
        self.renewed(spend, salt, slot)
    }

    /// Merge two distinct standard notes `first` and `second` of the same asset into one fresh note under `keep`
    /// via a 2-in/3-out `Op::Renew` (`Body::Renew`, opcode 2, supported on L1 proof vaults without 8-to-1 consolidation).
    #[allow(clippy::too_many_arguments)]
    pub fn merge_two(
        &self, first: &Owned, second: &Owned, keep: (Hash, [u8; 24]), rest: (Hash, [u8; 24]), salt: Root, slot: u64, profile: BinZkProfile, seed: [u8; 32],
    ) -> Result<Made, String> {
        if !first.note.is_standard() || !second.note.is_standard() {
            return Err("only standard notes can be merged".into());
        }
        if first.note.asset_id != second.note.asset_id {
            return Err("cannot merge notes of different assets".into());
        }
        if first.note.commitment() == second.note.commitment() {
            return Err("cannot merge a note with itself".into());
        }
        let total = first.note.amount.checked_add(second.note.amount).ok_or("merged note amount overflows")?;
        let made = renew_notes_from_total(first.note.asset_id, total, total, keep, rest).ok_or("invalid merge notes")?;
        let spend = self.spend_two(first, second, made, 0, renew_binding(&self.scope()), profile, seed)?;
        self.renewed(spend, salt, slot)
    }

    /// The renewal that the owner proved as `spend`, elsewhere, at `slot`.
    pub fn renewed(&self, spend: Spend, salt: Root, slot: u64) -> Result<Made, String> {
        self.made(Op::Renew { spend: Box::new(spend), salt }, [0, 0], slot)
    }

    /// Consolidate `2..=8` owned notes into one fresh standard note under `(out_guard, out_salt)`, at `slot`.
    #[allow(clippy::too_many_arguments)]
    pub fn consolidate(
        &self,
        owned_notes: &[&Owned],
        out_guard: Hash,
        out_salt: [u8; 24],
        salt: Root,
        slot: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Made, String> {
        if self.key.on_l1() {
            return Err("L1 shielded legs do not yet support 8-to-1 consolidation".into());
        }
        let a = self.archival.as_ref().ok_or("proving a consolidation requires archival note tree")?;
        let pairs: Vec<(&Owned, u32)> = owned_notes
            .iter()
            .map(|&o| a.first.get(&o.note.commitment(), 0).and_then(|at| Some((o, u32::try_from(at).ok()?))).ok_or("no such note"))
            .collect::<Result<_, _>>()?;
        let c = Consolidating::new(self.scope(), consolidate_binding(&self.scope()), &pairs, &a.tree, out_guard, out_salt)
            .ok_or("invalid consolidation inputs")?;
        let consolidation = c.prove(profile, seed)?;
        self.consolidated(consolidation, salt, slot)
    }

    /// The `8-to-1` consolidation that the owner proved as `consolidation`, elsewhere, at `slot`.
    pub fn consolidated(&self, consolidation: Consolidation, salt: Root, slot: u64) -> Result<Made, String> {
        if consolidation.nullifiers.iter().filter(|&&nf| nf != [0; 32]).count() < 2 {
            return Err("a consolidation must merge at least two notes".into());
        }
        self.made(Op::Consolidate { consolidation: Box::new(consolidation), salt }, [0, 0], slot)
    }

    /// Settle (`settle_mode = 0`) or unilaterally refund after expiry (`settle_mode = 1`) a `DRGPAYW/v1`
    /// shielded PayWord channel note at `slot`.
    pub fn payword_settled(&self, settlement: PayWordSettlement, salt: Root, slot: u64) -> Result<Made, String> {
        let scope = self.scope();
        settlement
            .statement(&scope, &payword_binding(&scope))
            .check_onchain_invariants(slot)
            .map_err(|e| format!("a PayWord settlement violates slot or mode invariants: {e:?}"))?;
        self.made(Op::PayWordSettle { settlement: Box::new(settlement), salt }, [0, 0], slot)
    }

    /// Spend `owned` to the address `to` above, in the transaction of this account alone with the salt `salt`, at `slot`.
    #[allow(clippy::too_many_arguments)]
    pub fn exit(
        &self,
        owned: &Owned,
        to: Root,
        lamports: u64,
        fee: u64,
        salt: Root,
        change_salt: [u8; 24],
        slot: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Made, String> {
        let out = lamports.checked_add(fee).ok_or("an amount")?;
        let made = exit_notes(owned, out, (owned.note.owner_root, change_salt)).ok_or("more than the note has, or no lamports")?;
        let spend = self.spend(owned, made, out, exit_binding(&self.scope(), &to, lamports, fee), profile, seed)?;
        self.exited(spend, to, lamports, fee, salt, slot)
    }

    /// The exit that the owner proved as `spend`, elsewhere, at `slot`.
    pub fn exited(&self, spend: Spend, to: Root, lamports: u64, fee: u64, salt: Root, slot: u64) -> Result<Made, String> {
        let out = lamports.checked_add(fee).ok_or("an amount")?;
        self.made(Op::Exit { spend: Box::new(spend), to, lamports, fee, salt }, [-(out as i64), 0], slot)
    }

    /// The payment of `out` lamports to other accounts that the owner proved as `spend`, elsewhere, at `slot`.
    pub fn paid(&self, spend: Spend, out: u64, salt: Root, opening: Opening, slot: u64) -> Result<Made, String> {
        self.made(Op::Pay { spend: Box::new(spend), out, salt, opening }, [-i64::try_from(out).map_err(|_| "an amount")?, 0], slot)
    }

    /// Release bearer units to the other legs of the transaction.
    pub fn paid_right(&self, spend: Spend, out: u64, salt: Root, opening: Opening, slot: u64) -> Result<Made, String> {
        if out == 0 || out >= LIMIT || self.key.asset == NATIVE {
            return Err("invalid bearer payment".into());
        }
        self.made(Op::Pay { spend: Box::new(spend), out, salt, opening }, [0, -(out as i64)], slot)
    }

    /// Release `out` units of ANY allowed `asset` (SOL, bridged SPL / Token-2022 / ERC-20, or
    /// `DRGRIGHT/v1`) from this account in `Op::Pay`.
    pub fn paid_asset(&self, asset: Asset, spend: Spend, out: u64, salt: Root, opening: Opening, slot: u64) -> Result<Made, String> {
        if out == 0 || out >= LIMIT || !self.key.allows_asset(asset) {
            return Err("invalid asset payment".into());
        }
        self.made_deltas(Op::Pay { spend: Box::new(spend), out, salt, opening }, vec![Delta { asset, delta: -(out as i64) }], slot)
    }

    /// Prove a payment of `out` units of ANY canonical asset held by `owned` (SOL, bridged SPL /
    /// Token-2022 / ERC-20, or `DRGRIGHT/v1`) in transaction `tx` and keep any change.
    pub fn pay_asset(&self, owned: &Owned, out: u64, tx: &Root, change_salt: [u8; 24], profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let asset = asset_of_note(&owned.note.asset_id).ok_or("non-canonical note asset")?;
        if !self.key.allows_asset(asset) || out == 0 || out >= LIMIT {
            return Err("invalid asset payment".into());
        }
        let made = exit_notes_of(owned, out, (owned.note.owner_root, change_salt)).ok_or("more than the note has")?;
        self.spend(owned, made, out, pay_binding(&self.scope(), tx, out), profile, seed)
    }

    /// Prove a payment in this account's bearer asset and keep any change.
    pub fn pay_right(&self, owned: &Owned, out: u64, tx: &Root, change_salt: [u8; 24], profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let asset = note_asset(self.key.asset);
        if owned.note.asset_id != asset || self.key.asset == NATIVE || out == 0 || out >= LIMIT {
            return Err("invalid bearer payment".into());
        }
        let left = owned.note.amount.checked_sub(out).ok_or("more than the note has")?;
        let made = std::array::from_fn(|i| {
            let mut salt = change_salt;
            salt[0] ^= i as u8;
            DrgPool5Note::standard(asset, if i == 0 { left } else { 0 }, owned.note.owner_root, salt)
        });
        self.spend(owned, made, out, pay_binding(&self.scope(), tx, out), profile, seed)
    }

    /// Prove the payment of `out` lamports of `owned` in the transaction `tx`.
    pub fn pay_out(&self, owned: &Owned, out: u64, tx: &Root, change_salt: [u8; 24], profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let made = exit_notes(owned, out, (owned.note.owner_root, change_salt)).ok_or("more than the note has, or no lamports")?;
        self.spend(owned, made, out, pay_binding(&self.scope(), tx, out), profile, seed)
    }

    /// The nullifier `owned` is spent under, for its owner to know whether it was.
    pub fn nullifier(&self, owned: &Owned) -> Option<Hash> {
        let cm = owned.note.commitment();
        Some(pool5_nullifier(&owned.key, &cm, self.find_pos(&cm)?, &self.scope()))
    }

    /// The account with `cm` waiting, as a batch that cleared at `clear` leaves it.
    #[cfg(test)]
    pub(super) fn with_waiting(mut self, cm: Hash, clear: FlowClear) -> Self {
        Arc::make_mut(&mut self.view).add_pending(cm, clear).unwrap();
        self
    }

    /// What shows that the escrow `cm` waits in this state, and the state's own bytes before it: what an escape of its money reads (`super::frozen_escape`).
    pub fn shown_pending(&self, cm: &Hash) -> Option<(FlowClear, Vec<Vec<u8>>)> {
        self.view.pending_shown(cm).map(|(clear, path)| (clear, vec![self.view.shown(), path]))
    }

    /// Where a note of the account is in its tree, the path to it, and the root (depth 12 alone, which a frozen vault's exit
    /// reads; `None` in `VerifierOnly` mode).
    pub(super) fn placed_note(&self, cm: &Hash) -> Option<(u32, Vec<dreggference_wire::pool_spend::QuadStep>, Hash)> {
        let a = self.archival.as_ref()?;
        let at = a.first.get(cm, 0)?;
        let (path, root) = a.tree.opening(at)?;
        (path.len() == POOL5_QUAD_DEPTH).then_some((u32::try_from(at).ok()?, path, root))
    }

    /// The key as a frozen vault reads it: what its digest is of (`dsig_solana_wire::note_out::KEY`).
    pub fn key_shown(&self) -> Vec<u8> {
        self.key.parts([spend_circuit().digest50(), clear_circuit().digest50()]).concat()
    }

    /// What shows a frozen vault that neither of `nfs` was spent in this state, which is the settled one: the notes' state, then one item
    /// for each closed block of the cover of the account's epochs (the block's root, what shows it in the map of closed blocks, and an
    /// opening for each nullifier), then the two openings of the current epoch's block. `Err` when one of them was spent.
    pub fn shown_unspent(&self, nfs: &[Hash; 2]) -> Result<Vec<Vec<u8>>, String> {
        self.shown_unspent_of(nfs)
    }

    /// [`Self::shown_unspent`] of as many nullifiers as whoever reads it asks for: a vault beside its verifier takes one note at a time (`super::frozen_escape`).
    pub fn shown_unspent_of(&self, nfs: &[Hash]) -> Result<Vec<Vec<u8>>, String> {
        let a = self.archival.as_ref().ok_or("shown_unspent requires archival GlobalArchive or DetachedArchive::show_unspent")?;
        self.view.show_unspent(&a.archive, nfs)
    }

    /// What `owned`, a note of lamports of this account, leaves a frozen vault by: a spend of all of it that has `to`, an address on
    /// Solana, paid `out` lamports. What is left of the note goes into notes under `change_salt` that no tree takes.
    pub fn leaving(&self, owned: &Owned, to: &Hash, out: u64, change_salt: [u8; 24]) -> Result<Spending, String> {
        let a = self.archival.as_ref().ok_or("leaving requires archival note tree")?;
        let made = exit_notes(owned, out, (owned.note.owner_root, change_salt)).filter(|_| out != 0 && out < LIMIT).ok_or("more than the note has, or no lamports")?;
        let at = a.first.get(&owned.note.commitment(), 0).ok_or("no such note")?;
        Spending::new_at(self.scope(), exit_binding(&self.scope(), &words(to), out, 0), owned, at, &a.tree, made, out).ok_or("no such note".into())
    }

    /// What `owned`, a note of ANY allowed asset of a Unified MASP account, leaves a frozen vault by
    /// (for [`dsig_solana_wire::note_out::NoteOut::open_masp`]).
    pub fn leaving_masp_asset(&self, vault: &Hash, owned: &Owned, to: &Hash, out: u64, change_salt: [u8; 24]) -> Result<Spending, String> {
        let a = self.archival.as_ref().ok_or("leaving requires archival note tree")?;
        let asset = asset_of_note(&owned.note.asset_id).ok_or("non-canonical note asset")?;
        if !self.key.allows_asset(asset) || out == 0 || out >= LIMIT {
            return Err("more than the note has, or disallowed asset".into());
        }
        let made = exit_notes_of(owned, out, (owned.note.owner_root, change_salt)).ok_or("more than the note has")?;
        let at = a.first.get(&owned.note.commitment(), 0).ok_or("no such note")?;
        let sc = self.scope();
        let bind = masp_exit_binding(vault, &sc, to, asset, out);
        Spending::new_at(sc, bind, owned, at, &a.tree, made, out).ok_or("no such note".into())
    }

    /// Prove [`Self::leaving_masp_asset`] for the verifier named in the account's key, at the key's tier.
    pub fn leave_masp_asset(&self, vault: &Hash, owned: &Owned, to: &Hash, out: u64, change_salt: [u8; 24], seed: [u8; 32]) -> Result<Leaving, String> {
        let way = self.key.out.ok_or("a key that names no verifier: no note leaves by a proof")?;
        let tier = SolanaSecurityTier::from_tag(way.tier).ok_or("a key without a tier")?;
        Leaving::prove(&self.leaving_masp_asset(vault, owned, to, out, change_salt)?, to, tier, seed)
    }

    /// Prove [`Self::leaving`] for the verifier of the account's key, at the key's tier.
    pub fn leave(&self, owned: &Owned, to: &Hash, out: u64, change_salt: [u8; 24], seed: [u8; 32]) -> Result<Leaving, String> {
        let way = self.key.out.ok_or("a key that names no verifier: no note leaves by a proof")?;
        let tier = SolanaSecurityTier::from_tag(way.tier).ok_or("a key without a tier")?;
        Leaving::prove(&self.leaving(owned, to, out, change_salt)?, to, tier, seed)
    }
}

/// How much of a leg is proofs, in bytes: the spends', and the clearing's.
pub fn proof_bytes(op: &Op) -> BTreeMap<&'static str, usize> {
    let mut m = BTreeMap::new();
    match op {
        Op::Swap(s) => {
            m.insert("spends", s.intents.iter().map(|x| x.proof.byte_len()).sum());
            m.insert("clearing", s.proof.byte_len());
        }
        Op::MaspSwap(ms) => {
            m.insert("spends", ms.swap.intents.iter().map(|x| x.proof.byte_len()).sum());
            m.insert("clearing", ms.swap.proof.byte_len());
        }
        Op::Exit { spend, .. } | Op::Pay { spend, .. } | Op::Renew { spend, .. } => {
            m.insert("spends", spend.proof.byte_len());
        }
        Op::Consolidate { consolidation, .. } => {
            m.insert("consolidation", consolidation.proof.byte_len());
        }
        Op::PayWordSettle { settlement, .. } => {
            m.insert("payword_settlement", settlement.proof.byte_len());
        }
        Op::Flow(f) => {
            m.insert("spends", f.orders.iter().chain(&f.waiting).map(|o| o.spend.proof.byte_len()).sum());
            m.insert("settlement", f.paid.runs.iter().map(|r| r.1.byte_len()).sum());
        }
        Op::FlowSelfSettle(s) => {
            m.insert("self_settlement", s.proof.to_bytes().len());
        }
        Op::Shield { .. } => {}
    }
    m
}

#[cfg(test)]
#[path = "masp_stateless_tests.rs"]
mod masp_stateless_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::Asset;

    const WAY: WayOut = WayOut { verifier: [0xC1; 32], key: [0xC2; 32], tier: 1, legs: false };

    fn account() -> Shielded {
        let key = ShieldedKey { asset: 7, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: Some(WAY) };
        Shielded::new(key, [1, 2, 3, 4], [5, 6, 7, 8], 0)
    }

    fn assert_replay(before: &Shielded, made: &Made, slot: u64) {
        let replay = before.follow(&made.leg.op, &made.leg.routed, slot).unwrap();
        assert_eq!(replay.commitment(), made.after.commitment());
        assert_eq!(replay.view.to_bytes(), made.after.view.to_bytes());
        assert_eq!(replay.note_root(), made.after.note_root());
        assert_eq!(replay.notes(), made.after.notes());
        assert_eq!(replay.archival.as_ref().unwrap().first, made.after.archival.as_ref().unwrap().first);
    }

    /// The numbers of Lean `FlowReserve`'s examples: what a reserve adds, and what a crossing leaves of it.
    #[test]
    fn the_reserve_adds_a_hundredth_and_never_more_than_it_has() {
        assert_eq!(flow_cover_with_parts(10_000, 500, 1, 1, 0), 0);
        assert_eq!(flow_cover_with_parts(10_000, 500, 1, 1, 250), 250);
        let cover = |owed, has| flow_cover(owed, has, 1000, 4096);
        assert_eq!([cover(4096, 1000), cover(4096, 7), cover(1, 1000), cover(0, 1000)], [40, 7, 0, 0]);
        let max = u64::MAX;
        assert_eq!([cover(99, 1000), cover(100, 1000), cover(max, max)], [0, 1, 20_479]);
        assert_eq!(flow_cover(max, max, 1, 1), 4_999);
        let even = FlowClear { tick: 1, price: 50_000, size: 1_000, k_buy: 256, k_sell: 256 };
        for (buy, sell, cap) in [(20, 0, 99), (0, 20, 4_999)] {
            let x = FlowCrossing::new(&even, buy, sell, [max; 2], 50_000).unwrap().unwrap();
            assert_eq!(x.cover(), cap);
            assert!(x.settle([max; 2], x.owed - cap).is_some());
            assert!(x.settle([max; 2], x.owed - cap - 1).is_none(), "equality is forbidden");
        }
        assert_eq!(flow_cover(max, max, 18_176, 4096), 1_126);
        assert_eq!(flow_cover(max, max, 1, max), max / 100);
        assert_eq!(flow_cover(max, max, max, 1), 0);
        // Even at the lowest tick the trader cannot pick the valuation. A token
        // worth more than one lot fee at the top is never subsidised.
        let cheap = FlowClear { tick: 0, price: 312_500, size: 4096, k_buy: 171, k_sell: 256 };
        let x = FlowCrossing::new(&cheap, 2, 0, [0, 1000], 40_000_000).unwrap().unwrap();
        assert_eq!(x.cover(), 0);
        assert!(x.settle([0, 1000], x.owed - 1).is_none());
        // One grain bought: 1000 lamports for 4096 tokens at the batch's price.
        let clear = FlowClear { tick: 63, price: 1000, size: 4096, k_buy: 256, k_sell: 256 };
        let of = |tokens: u64| FlowCrossing::new(&clear, 1, 0, [0, tokens], clear.price).unwrap().unwrap();
        let policy = |parts| FlowCrossing::with_parts(&clear, 1, 0, [0, 1000], clear.price, parts);
        assert_eq!(policy(0).unwrap().unwrap().cover(), 0);
        assert_eq!(policy(FLOW_RESERVE_PARTS).unwrap().unwrap(), of(1000));
        assert!(policy(fission::PARTS + 1).is_err());
        let x = of(1000);
        assert_eq!((x.ask, x.owed, x.cover()), (Ask { sell: false, amount: 1000, least: 4056 }, 4096, 40));
        assert_eq!(x.settle([9, 1000], 4084), Some([9, 988]));
        assert_eq!(x.settle([9, 1000], 4055), None, "more than a hundredth is missing");
        assert_eq!(of(0).settle([9, 0], 4084), None, "an empty reserve gives nothing");
        assert_eq!(of(0).settle([9, 0], 4200), Some([9, 104]), "what is paid beyond the batch's price is the reserve's");
        assert_eq!(x.settle([9, 30], 4056), None, "a reserve that is not the one the order was made for");
        // A reserve near the top of its range takes what fits, and no more.
        assert_eq!(of(0).settle([9, u64::MAX - 150], 4200), Some([9, u64::MAX - 46]));
        assert_eq!(of(0).settle([9, u64::MAX - 50], 4200), None);
        // One grain sold: 4096 tokens for 1000 lamports, and the reserve of lamports answers.
        let y = FlowCrossing::new(&clear, 0, 1, [500, 0], clear.price).unwrap().unwrap();
        assert_eq!((y.ask, y.owed), (Ask { sell: true, amount: 4096, least: 990 }, 1000));
        assert_eq!(y.settle([500, 3], 993), Some([493, 3]));
        assert_eq!(FlowCrossing::new(&clear, 5, 5, [500, 3], clear.price).unwrap(), None);
        // An account whose legs L1 follows keeps no reserve: the batch's price or nothing, and nothing is counted.
        let paid = |pool_paid| FlowPaid { amounts: vec![], clear, notes: vec![], runs: vec![], pool_paid: Some(pool_paid), waiting_crossed: [1, 0], waiting_escrows: vec![] };
        let own = account().key;
        let l1 = ShieldedKey { out: Some(WayOut { legs: true, ..WAY }), ..own };
        assert_eq!(paid(4084).moves(&own, [0, 1000]).unwrap(), (Some(x.ask), [-1000, 4084], [0, 988]));
        assert_eq!(paid(4200).moves(&own, [0, 0]).unwrap().2, [0, 104]);
        assert!(paid(4084).moves(&l1, [0, 0]).is_err());
        assert_eq!(paid(4200).moves(&l1, [0, 0]).unwrap(), (Some(of(0).ask), [-1000, 4200], [0, 0]));
    }

    /// A reserve is in the account's commitment and in its bytes; an account without one has the commitment and the bytes it had before there was such a thing.
    #[test]
    fn a_reserve_is_in_the_accounts_commitment_and_none_changes_nothing() {
        let mut v = (*account().view).clone();
        v.add([[7; 32], [8; 32]]).unwrap();
        v.close();
        let (bare, bytes) = (v.commitment(), v.to_bytes());
        let (next, left) = v.notes.shape();
        assert_eq!(v.flow_pending_base(), digest50(b"solana-squared.shielded-notes/v1", &[&(next as u32).to_le_bytes(), &left]));
        assert_eq!(View::from_bytes(&bytes).unwrap().reserve, [0; 2]);
        let mut seen = vec![bare];
        for reserve in [[5, 0], [0, 5], [5, 5], [u64::MAX, 1]] {
            v.reserve = reserve;
            let b = v.to_bytes();
            assert_eq!(b.len(), bytes.len() + 16);
            let back = View::from_bytes(&b).unwrap();
            assert_eq!((back.reserve, back.commitment(), back.to_bytes()), (reserve, v.commitment(), b.clone()));
            assert!(!seen.contains(&v.commitment()));
            seen.push(v.commitment());
            // What a frozen vault and a wallet read begins with the digest that the pending escrows are folded over.
            assert_eq!(&v.shown()[..50], &v.flow_pending_base()[..]);
            // One state has one encoding: a reserve of nothing is not written.
            let at = 4 + left.len() + 2 + 32 * v.anchors.len();
            let mut none = b.clone();
            none[at..at + 16].fill(0);
            assert!(View::from_bytes(&none).is_none());
        }
        // Pending escrows are folded over it, as a wallet folds them.
        let clear = FlowClear { tick: 63, price: 1000, size: 4096, k_buy: 256, k_sell: 256 };
        v.add_pending([3; 32], clear).unwrap();
        let leaf = super::super::shielded_note::pending_leaf(&[3; 32], &clear.to_bytes());
        assert_eq!(&v.shown()[..50], &super::super::shielded_note::pending_growing(&v.flow_pending_base(), &[leaf])[..]);
        let back = View::from_bytes(&v.to_bytes()).unwrap();
        assert_eq!((back.reserve, back.pending.len(), back.commitment()), (v.reserve, 1, v.commitment()));
    }

    /// Every waiting escrow has a path to the digest that the account's state begins with, by the hash of a node and the leaf's place alone; and no other clearing,
    /// place or base has it. A state in which none waits is as it was.
    #[test]
    fn a_waiting_escrow_is_shown_by_a_path() {
        use super::super::shielded_note::{PENDING_DEPTH, pending_leaf};
        use dsig_field::keccak::hash_node;
        let mut v = (*account().view).clone();
        v.add([[7; 32], [8; 32]]).unwrap();
        v.close();
        assert_eq!(&v.shown()[..50], &v.flow_pending_base()[..]);
        let over = |cm: &Hash, clear: &FlowClear, shown: &[u8]| {
            let (at, path) = (u64::from_le_bytes(shown[50..58].try_into().unwrap()), shown[58..].as_chunks::<50>().0);
            assert_eq!(path.len(), PENDING_DEPTH);
            let root = path.iter().enumerate().fold(pending_leaf(cm, &clear.to_bytes()), |x, (l, s)| if at >> l & 1 == 1 { hash_node(s, &x) } else { hash_node(&x, s) });
            digest50(b"solana-squared.flow-pending/v2", &[&shown[..50], &root])
        };
        let clear = |i: u64| FlowClear { tick: 63, price: 1000 + i, size: 4096, k_buy: 256, k_sell: i };
        for n in 1..=9u8 {
            // Not in the order of their commitments.
            v.add_pending([n.wrapping_mul(83); 32], clear(n.into())).unwrap();
            for (cm, c) in v.pending.clone() {
                let (of, shown) = v.pending_shown(&cm).unwrap();
                assert_eq!((of, &over(&cm, &c, &shown)[..]), (c, &v.shown()[..50]));
                assert_ne!(over(&cm, &clear(99), &shown)[..], v.shown()[..50]);
                for byte in [0, 50, 58, shown.len() - 1] {
                    let mut other = shown.clone();
                    other[byte] ^= 1;
                    assert_ne!(over(&cm, &c, &other)[..], v.shown()[..50], "{n} {byte}");
                }
            }
        }
        assert!(v.pending_shown(&[1; 32]).is_none());
        let back = View::from_bytes(&v.to_bytes()).unwrap();
        assert_eq!(back.commitment(), v.commitment());
        for cm in v.pending.keys().copied().collect::<Vec<_>>() {
            v.take_pending(&cm).unwrap();
        }
        assert_eq!(&v.shown()[..50], &v.flow_pending_base()[..]);
    }

    /// Batches drawn at random against a pool that takes a fee, one after another. Whichever clearing is paid, the orders' notes, what the pool was given
    /// and the reserve after are the escrows, the reserve before and what the pool paid, to the unit and in both assets (Lean
    /// `FlowReserve.bought_crossing_conserves`); the pool's account gains what the notes' account loses, with its fee; the reserve gives no more than its
    /// bound; with no reserve the clearing is the one it was before there was one; and batches at the pool's own price, which nobody paid then, are paid.
    #[test]
    fn a_crossing_is_paid_to_the_unit_and_the_reserve_carries_the_pools_fee() {
        use super::super::fission::{Rate, Terms};
        use super::super::flow_curve::{AggregateExcessDemand, FLOW_TICKS, FlowOrderSpec};
        use super::super::flow_keeper::{FlowLadder, FlowPayee};

        let (money, goods) = (note_asset(NATIVE), note_asset(7));
        let amm = PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } }, asset: 7 };
        let mut pool = Pool { lamports: 40_000_000_000, tokens: 9_000_000_000, fees: 0, withheld: 0 };
        // Its tick 63 is the pool's own price to a sixth of a hundredth, well inside the pool's fee.
        let ladder = FlowLadder::around(pool.lamports, pool.tokens);
        assert_eq!(ladder, FlowLadder { base: 284, step: 284, size: 4096 });
        let mut x = 11u64;
        let mut draw = |n: u64| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 33) % n
        };
        let mut reserve = [0u64; 2];
        let (mut full, mut helped, mut exact, mut unpaid) = (0, 0, 0, 0);
        for round in 0..600 {
            let caps: Vec<KeeperFillCap> = (0..2 + draw(6))
                .map(|i| {
                    let (side, lot_qty, limit_tick, over) = (if draw(2) == 1 { FlowSide::Sell } else { FlowSide::Buy }, 1 + draw(40), 60 + draw(8) as u8, draw(3));
                    let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
                    let n = i as u8;
                    KeeperFillCap {
                        venue_id: [9; 32],
                        spec: FlowOrderSpec { side, lot_qty, limit_tick },
                        collateral_per_lot,
                        amount: lot_qty * collateral_per_lot + over,
                        owner: [n; 32],
                        salt: [n; 24],
                        to: FlowPayee { money_owner: [n ^ 0x40; 32], goods_owner: [n ^ 0x41; 32], salt: [n ^ 0x42; 24] },
                    }
                })
                .collect();
            let sum = |side, meets: fn(u8, usize) -> bool| -> [u64; FLOW_TICKS] {
                std::array::from_fn(|t| caps.iter().filter(|c| c.spec.side == side && meets(c.spec.limit_tick, t)).map(|c| c.spec.lot_qty).sum())
            };
            let agg = AggregateExcessDemand {
                venue_id: [9; 32],
                log_seq: round,
                buy_demand_by_tick: sum(FlowSide::Buy, |l, t| t <= l.into()),
                sell_supply_by_tick: sum(FlowSide::Sell, |l, t| usize::from(l) <= t),
            };
            let clears = FlowClear::candidates(&ladder, &agg);
            let venue = |ask: &Ask| fission::replay(&amm, &pool, &[*ask]).and_then(|(after, paid)| (paid[0] != 0).then_some((paid[0], after)));
            // Before there was a reserve: the first clearing that the pool pays the batch's price for.
            let old = clears.iter().copied().find(|c| flow_ask(c, c.bought(&agg), c.sold(&agg)).unwrap().is_none_or(|a| venue(&a).is_some()));
            assert_eq!(flow_route(&clears, &agg, [0; 2], ladder.price(127).unwrap(), |x| venue(&x.ask)).map(|r| r.0), old, "round {round}");
            let Some((c, crossing)) = flow_route(&clears, &agg, reserve, ladder.price(127).unwrap(), |x| venue(&x.ask)) else {
                // Nobody is paid: before there was a reserve nobody was, either.
                assert!(old.is_none(), "round {round}");
                unpaid += usize::from(!clears.is_empty());
                continue;
            };
            assert!(old.is_none_or(|o| o == c), "round {round}");
            let (mut got, mut gave) = ([0i128; 2], [0i128; 2]);
            for k in &caps {
                let m = k.mint(&c, &money, &goods).unwrap();
                got[0] += i128::from(m.money.amount);
                got[1] += i128::from(m.goods.amount);
                gave[usize::from(k.spec.side == FlowSide::Sell)] += i128::from(k.amount);
            }
            let (moved, after, pool_after) = match crossing {
                None => {
                    exact += 1;
                    ([0i64; 2], reserve, pool)
                }
                Some((x, paid, pool_after)) => {
                    let m = Order { pool: [0; 50], asset: 7, ask: x.ask, fee: 0, until: 0 }.moves(paid).unwrap();
                    let after = x.settle(reserve, paid).unwrap();
                    let at = FlowCrossing::paid_in(&x.ask);
                    let (num, den) = if x.ask.sell { (1, 1) } else { (ladder.price(127).unwrap(), c.size) };
                    let draw = reserve[at].saturating_sub(after[at]);
                    assert!(draw <= flow_cover(x.owed, reserve[at], num, den) && after[1 - at] == reserve[1 - at]);
                    assert!(u128::from(draw) * u128::from(num) < u128::from(CLEARING_FEE) * u128::from(den));
                    if paid >= x.owed {
                        full += 1;
                        assert_eq!(after[at], reserve[at] + (paid - x.owed));
                    } else {
                        helped += 1;
                        assert!(old.is_none(), "round {round}: the reserve gives where the pool pays no clearing the batch's price");
                    }
                    for i in 0..2 {
                        assert_eq!(i128::from(pool_after.holds()[i]) - i128::from(pool.holds()[i]), -i128::from(m[i]), "round {round}");
                    }
                    assert!(pool_after.fees > pool.fees, "a pool that trades takes its fee");
                    (m, after, pool_after)
                }
            };
            for i in 0..2 {
                assert_eq!(gave[i] + i128::from(moved[i]) + i128::from(reserve[i]), got[i] + i128::from(after[i]), "asset {i} in round {round}");
            }
            (reserve, pool) = (after, pool_after);
        }
        assert!(full > 200 && helped > 30 && exact > 30 && unpaid < helped, "{full} {helped} {exact} {unpaid}");
        assert!(reserve.iter().all(|r| *r != 0), "{reserve:?}");
    }

    #[test]
    fn note_snapshots_keep_their_openings_after_forks_and_failed_appends() {
        // Even a long common prefix must split correctly, and a duplicate
        // on either side of a split must leave the first index unchanged.
        let cm = |i: u32| {
            let mut h = [0x42; 32];
            h[28..].copy_from_slice(&i.to_be_bytes());
            h
        };
        let mut leaves: Vec<_> = (0..257).map(cm).collect();
        leaves[30] = cm(2);
        leaves[255] = cm(2);
        let s = account().finish(&leaves).unwrap();
        let before = (s.view.to_bytes(), s.commitment(), s.note_root(), s.anchors().to_vec());
        let opening = s.archival.as_ref().unwrap().tree.opening(256).unwrap();
        let sibling = s.clone();
        assert!(Arc::ptr_eq(&s.view, &sibling.view));
        let (NotePositions::Branch(left), NotePositions::Branch(right)) = (&s.archival.as_ref().unwrap().first, &sibling.archival.as_ref().unwrap().first) else { panic!("the bucket should split") };
        assert!(Arc::ptr_eq(left, right));

        let fork = sibling.finish(&[cm(257), cm(2)]).unwrap();
        assert_eq!(fork.archival.as_ref().unwrap().tree.opening_at(256, 257), Some(opening.clone()));
        assert_eq!(fork.find(&cm(257)), Some(257));
        assert!(s.clone().finish(&[cm(258), [0; 32]]).is_err());
        let other = s.clone().finish(&[cm(259)]).unwrap();
        assert_eq!(other.archival.as_ref().unwrap().tree.opening_at(256, 257), Some(opening.clone()));
        assert_eq!(other.find(&cm(259)), Some(257));
        assert_ne!(fork.note_root(), other.note_root());
        assert_eq!(s.archival.as_ref().unwrap().tree.opening(256), Some(opening));
        assert_eq!((s.view.to_bytes(), s.commitment(), s.note_root(), s.anchors().to_vec()), before);
        for branch in [&s, &fork, &other] {
            for (at, key) in leaves.iter().enumerate() {
                assert_eq!(branch.find(key), Some(if *key == cm(2) { 2 } else { at as u32 }));
            }
            assert!(branch.find(&cm(258)).is_none());
        }
        assert!(s.find(&cm(257)).is_none() && other.find(&cm(257)).is_none());
        assert!(s.find(&cm(259)).is_none() && fork.find(&cm(259)).is_none());
    }

    #[test]
    fn note_index_keeps_the_first_position_through_replay_and_restore() {
        let before = account();
        let (a, b) = (note(NATIVE, 7, 1), note(NATIVE, 11, 2));
        let deposit = before.shield(vec![a.note, b.note, a.note], 0, Opening { exits: vec![], keys: vec![] }, 0).unwrap();
        assert_replay(&before, &deposit, 0);
        let s = deposit.after;
        let (x, y, z) = (a.note.commitment(), b.note.commitment(), note(NATIVE, 18, 3).note.commitment());
        let spend = unproved(&s, &a, [z, y, z]);
        let spent = spend.nullifiers.map(|nf| (nf, s.key.epoch(13)));
        let made = s.renewed(spend, [0; 4], 13).unwrap();
        assert_replay(&s, &made, 13);
        assert!(s.find(&z).is_none());
        let after = made.after;
        let leaves = [x, y, x, z, y, z];
        let restored = Shielded::restore(s.key, s.inst, s.address, 0, &leaves, after.anchors().to_vec(), &spent, s.key.epoch(13)).unwrap();
        assert_eq!(restored.view.to_bytes(), after.view.to_bytes());
        assert_eq!(restored.commitment(), after.commitment());
        assert_eq!(restored.shown_unspent(&[[8; 32], [9; 32]]).unwrap(), after.shown_unspent(&[[8; 32], [9; 32]]).unwrap());
        for cm in [x, y, z, [0; 32]] {
            let expected = leaves.iter().position(|v| v == &cm).map(|i| i as u32);
            assert_eq!(after.find(&cm), expected);
            assert_eq!(restored.find(&cm), expected);
        }
        for i in 0..leaves.len() as u32 {
            assert_eq!(restored.archival.as_ref().unwrap().tree.opening(i.into()), after.archival.as_ref().unwrap().tree.opening(i.into()));
        }
    }

    /// What an operator does with a leg that spends `nfs` at `slot`.
    fn spent(s: &Shielded, nfs: &[Hash], slot: u64) -> Shielded {
        let (next, routed) = s.stage(nfs, slot).unwrap();
        let mut check = (*s.view).clone();
        check.spend(nfs, &routed).unwrap();
        assert_eq!(check.nullifiers.commitment(), next.view.nullifiers.commitment(), "the leg's verifier ends where the account does");
        next
    }

    use super::super::shielded_note::{NULLIFIER_MAX_DEPTH, NULLIFIER_START_DEPTH, SPEND_KEY_SBF};
    use dreggference_wire::pool5::Pool5SpendPublic;
    use dreggference_wire::pool5_banked::{BankedCircuit, verify_banked_sbf};
    use dsig_solana_wire::keccak::HostKeccak256;
    use dsig_solana_wire::ledger_run::{ZERO, chain_from};
    use dsig_solana_wire::places::{EMPTY, digit, lone, place};
    use dsig_solana_wire::note_out::{self, NoteOut, Refused};

    const VAULT: Hash = [8; 32];
    const TO: Hash = [0x77; 32];

    /// A settled state whose one account is `s`, with `port` lamports: its digest, and what opens the account's record in it
    /// (`dsig_solana_wire::wind_out::account`). It took in three entries.
    fn settled(s: &Shielded, port: u64) -> ([u8; 50], Vec<u8>) {
        let rec = [s.address, short(&s.key.digest()), [5, 3, 0, 0], ZERO, s.commitment(), [1, port, 0, 0]];
        let leaf = chain_from(ZERO, &rec);
        let accounts = lone(digit(&place(&s.address), 0), leaf);
        let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
        let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
        (wide(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]])), blocks.iter().flat_map(|w| w.to_le_bytes()).collect())
    }

    fn open(s: &Shielded, state: &[u8; 50], begun: &[u8]) -> Result<NoteOut, Refused> {
        NoteOut::open(&HostKeccak256, &[1; 32], &VAULT, state, 3, &s.inst, begun)
    }

    /// An account with notes spent in four epochs, the last of them its current one, shows a frozen vault what the vault reads: two
    /// nullifiers it never spent are taken, and the statement is the one a proof of that spend is for. Each nullifier it did spend is
    /// refused where its block has it, a root it does not keep is refused, and no byte of what is shown can be another.
    #[test]
    fn a_frozen_vault_reads_what_the_account_shows() {
        let mut s = account();
        let old: [Hash; 5] = [[0x11; 32], [0x12; 32], [0x13; 32], [0x14; 32], [0x15; 32]];
        for (i, (nfs, slot)) in [(&old[..2], 0), (&old[2..3], 3), (&old[3..4], 6), (&old[4..], 23)].into_iter().enumerate() {
            s = spent(&s, nfs, slot);
            Arc::make_mut(&mut s.view).add([[0x60 + i as u8; 32]]).unwrap();
            Arc::make_mut(&mut s.view).close();
        }
        assert_eq!((s.first_epoch(), s.epoch(), s.anchors().len()), (0, 11, 5));
        let (state, record) = settled(&s, 1_000);
        let (out, made) = (400u64, [[0x31; 32], [0x32; 32], [0x33; 32]]);
        let anchor = *s.anchors().last().unwrap();
        let begun = |nfs: &[Hash; 2], anchor: &Hash| [&TO[..], &out.to_le_bytes(), anchor, nfs.as_flattened(), made.as_flattened(), &s.key_shown(), &record].concat();
        let fresh: [Hash; 2] = [[0x41; 32], [0x42; 32]];
        let items = s.shown_unspent(&fresh).unwrap();
        // Always 2 items regardless of age: the notes' state, and the two global-tree openings.
        assert_eq!(items.len(), 2);

        // The run before each item, and after the last.
        let mut runs = vec![open(&s, &state, &begun(&fresh, &anchor)).unwrap()];
        for item in &items {
            let mut run = runs.last().unwrap().clone();
            assert!(!run.whole());
            run.items(item).unwrap();
            runs.push(run);
        }
        let run = runs.last().unwrap();
        assert!(run.whole());
        assert_eq!((run.verifier, run.vk, run.tier, run.port, run.out, run.to), (WAY.verifier, WAY.key, 1, 1_000, out, TO));
        let scope = s.scope();
        let public = Pool5SpendPublic {
            pool_root: anchor, pool_scope: scope, nf0: fresh[0], nf1: fresh[1], cm_out: made, pub_asset: note_asset(NATIVE), pub_out: out,
            binding: exit_binding(&scope, &words(&TO), out, 0),
        };
        assert_eq!(run.statement, public.statements_root());

        // Every root the account keeps, and none it does not.
        for a in s.anchors() {
            open(&s, &state, &begun(&fresh, a)).unwrap().items(&items[0]).unwrap();
        }
        assert_eq!(open(&s, &state, &begun(&fresh, &[0x60; 32])).unwrap().items(&items[0]), Err(Refused::Anchor));

        // A spent nullifier, first or second: the account has nothing to show for it, and what an unspent pair shows is not taken for it.
        for nf in &old {
            for pair in [[*nf, fresh[1]], [fresh[0], *nf]] {
                assert!(s.shown_unspent(&pair).unwrap_err().contains("a note spent before"));
                let mut run = open(&s, &state, &begun(&pair, &anchor)).unwrap();
                let read = items.iter().try_for_each(|i| run.items(i));
                assert_eq!((read, run.whole()), (Err(Refused::Spent), false));
            }
        }

        // One bit of each byte: of what a run begins with, only the spend's can be another, and then it is another statement.
        let data = begun(&fresh, &anchor);
        for at in 0..data.len() {
            let mut other = data.clone();
            other[at] ^= 1 << (at % 8);
            if let Ok(r) = open(&s, &state, &other) {
                assert!(at < note_out::SPEND && r.statement != run.statement, "byte {at} of what a run begins with");
            }
        }
        for (n, item) in items.iter().enumerate() {
            for at in 0..item.len() {
                let mut other = item.clone();
                other[at] ^= 1 << (at % 8);
                assert!(runs[n].clone().items(&other).is_err(), "byte {at} of item {n}");
            }
        }
    }

    /// The vault agrees with the account on depth bounds, key size, and `global_nullifier` mapping.
    #[test]
    fn the_vault_and_account_agree_on_global_nullifier_params() {
        assert_eq!((note_out::START_DEPTH, note_out::MAX_DEPTH), (NULLIFIER_START_DEPTH, NULLIFIER_MAX_DEPTH));
        assert_eq!(account().key_shown().len(), note_out::KEY);
        for i in 0u8..32 {
            let nf = [i; 32];
            assert_eq!(note_out::global_nullifier(&nf), global_nullifiers::global_nullifier(&nf));
        }
    }

    /// An account that had more legs than it keeps roots: the vault reads its state whole, takes a spend under the oldest root that is kept, and none under the
    /// one before it.
    #[test]
    fn a_frozen_vault_reads_an_account_that_keeps_all_its_roots() {
        let mut s = account();
        let mut roots = Vec::new();
        for i in 0..=ANCHORS as u32 {
            let mut cm = [0x60; 32];
            cm[..4].copy_from_slice(&i.to_le_bytes());
            Arc::make_mut(&mut s.view).add([cm]).unwrap();
            Arc::make_mut(&mut s.view).close();
            roots.push(s.view.notes.root());
        }
        assert_eq!(s.anchors(), &roots[1..]);
        let (state, record) = settled(&s, 1_000);
        let fresh: [Hash; 2] = [[0x41; 32], [0x42; 32]];
        let items = s.shown_unspent(&fresh).unwrap();
        assert_eq!(items[0].len(), note_out::STATE_LEN);
        let read = |anchor: &Hash| {
            let begun = [&TO[..], &400u64.to_le_bytes(), anchor, fresh.as_flattened(), &[0x31; 96], &s.key_shown(), &record].concat();
            let mut run = open(&s, &state, &begun).unwrap();
            items.iter().try_for_each(|i| run.items(i)).map(|()| run.whole())
        };
        assert_eq!((read(&roots[1]), read(&roots[ANCHORS]), read(&roots[0])), (Ok(true), Ok(true), Err(Refused::Anchor)));
    }

    /// A note of lamports leaves: its owner's proof for Solana is of the statement the vault computes from what it is shown, under the
    /// key that a wallet pins, and another recipient or amount is another statement.
    #[test]
    fn a_note_is_proved_for_the_verifier_on_solana() {
        let (sk, guard) = ([0x51; 32], [0x52; 32]);
        let note = DrgPool5Note::standard(note_asset(NATIVE), 900, owner_of(&sk, &guard), [9; 24]);
        let owned = Owned { note, key: sk, guard };
        let s = account().shield(vec![note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
        let left = s.leave(&owned, &TO, 400, [3; 24], [4; 32]).unwrap();
        assert_eq!((left.nullifiers[0], left.anchor), (s.nullifier(&owned).unwrap(), *s.anchors().last().unwrap()));
        assert!(verify_banked_sbf(BankedCircuit::Spend, POOL5_QUAD_DEPTH, SolanaSecurityTier::Everyday80, &left.proof));

        let (state, record) = settled(&s, 900);
        let mut run = open(&s, &state, &[left.shown(), s.key_shown(), record.clone()].concat()).unwrap();
        s.shown_unspent(&left.nullifiers).unwrap().iter().for_each(|i| run.items(i).unwrap());
        assert!(run.whole());
        assert_eq!(run.statement, left.proof.statements_root);
        for other in [Leaving { to: VAULT, ..left.clone() }, Leaving { out: 401, ..left.clone() }] {
            assert_ne!(open(&s, &state, &[other.shown(), s.key_shown(), record.clone()].concat()).unwrap().statement, left.proof.statements_root);
        }
        // More than the note has, and nothing.
        assert!(s.leaving(&owned, &TO, 901, [3; 24]).is_err() && s.leaving(&owned, &TO, 0, [3; 24]).is_err());
        assert_eq!(left.proof.vk_digest, SPEND_KEY_SBF);
    }

    /// The vault is frozen after a batch of the flow curve was cleared, and with one order that no batch took. Nothing of that order is in the settled state but the note it is of, so its owner
    /// leaves with all of it, escrow and change; so does an owner that gave no order, and one that the batch paid. The note that a cleared order was of does not leave: the vault finds its
    /// nullifier. The lamports of the port are what those that can leave are worth (Lean `PanZk.Zkvm.ShieldedFlowFrozenExit`).
    #[test]
    fn an_uncleared_order_leaves_a_frozen_vault_and_a_cleared_one_does_not_again() {
        use super::super::flow_curve::FlowOrderSpec;
        use super::super::flow_keeper::{FlowLadder, FlowPayee, GRAINS};

        let profile = BinZkProfile::Everyday80;
        let ladder = FlowLadder { base: 10, step: 1, size: 7 };
        let clear = FlowClear::new(&ladder, 50, GRAINS, GRAINS).unwrap();
        // Ann gave no order, Ben's was not cleared, Cat buys and Dan sells.
        let [ann, ben, cat, dan] = [note(NATIVE, 900_000, 21), note(NATIVE, 700_000, 22), note(NATIVE, 60_000, 23), note(7, 5_000, 24)];
        let s = account().shield([ann, ben, cat, dan].map(|o| o.note).to_vec(), 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
        let order = |o: &Owned, side, limit_tick, i: u8| {
            let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
            let own = o.note.owner_root;
            let cap = KeeperFillCap {
                venue_id: flow_venue(&s.key), spec: FlowOrderSpec { side, lot_qty: 2, limit_tick }, collateral_per_lot, amount: 2 * collateral_per_lot, owner: own, salt: [i; 24],
                to: FlowPayee { money_owner: own, goods_owner: own, salt: [i ^ 0x40; 24] },
            };
            let of = |amount, salt| DrgPool5Note::standard(o.note.asset_id, amount, own, salt);
            let escrow = cap.escrow(&note_asset(NATIVE), &note_asset(7));
            let fee = cap.fee_note(&escrow).unwrap();
            let made = [escrow, of(o.note.amount - cap.amount - fee.amount, [i ^ 0x80; 24]), fee];
            let given = s.escrow(o, made, 20, [i; 32], profile, [i; 32]).unwrap();
            (cap, given, made)
        };
        let (_, waits, ben_made) = order(&ben, FlowSide::Buy, 65, 1);
        let (buy, bought, cat_made) = order(&cat, FlowSide::Buy, 70, 2);
        let (sell, sold, dan_made) = order(&dan, FlowSide::Sell, 50, 3);
        assert_eq!((waits.spend.nullifiers[0], ben_made[0].amount + ben_made[1].amount + ben_made[2].amount), (s.nullifier(&ben).unwrap(), 700_000));
        let [cat_paid, dan_paid] = [&buy, &sell].map(|c| c.mint(&clear, &note_asset(NATIVE), &note_asset(7)).unwrap());
        let paid = FlowPaid::prove(&s.key, &s.scope(), clear, &[buy, sell], None, profile, [9; 32]).unwrap();
        let batch = FlowBatch { orders: vec![bought, sold], waiting: Vec::new(), paid };
        let venue = flow_venue(&s.key);
        let mut opened = OpenedFlow {
            scope: s.scope(), seq: 3,
            terms: super::super::flow_admit::AdmitStatement { venue, money: note_asset(NATIVE), goods: note_asset(7), ladder, most: 2 },
            notes: batch.orders.iter().map(|o| o.spend.made[0]).collect(),
            orders: batch.orders.iter().map(|o| (o.spend.made[0], (o.ciphertext, o.spend.made[2]))).collect(),
            data: OpenedFlowData::FullCurve(super::super::flow_curve::AggregateExcessDemand {
                venue_id: venue, log_seq: 3, buy_demand_by_tick: std::array::from_fn(|i| if i <= 70 { 2 } else { 0 }),
                sell_supply_by_tick: std::array::from_fn(|i| if i >= 50 { 2 } else { 0 }),
            }),
        };
        let set_buy0 = |o: &mut OpenedFlow, v: u64| {
            let OpenedFlowData::FullCurve(ref mut d) = o.data else { unreachable!() };
            d.buy_demand_by_tick[0] = v;
        };
        set_buy0(&mut opened, 0);
        let mut attempt = batch.clone();
        attempt.paid.runs[0].0 = [0, 10];
        attempt.paid.pool_paid = Some(499);
        attempt.paid.clear.price = 50;
        // Ten grains sold at 50 are owed 500, and the pool pays 499. Sellers alone have paid no fee: the reserve gives them nothing, and takes what is beyond the price.
        assert_eq!(attempt.moves(&s.key, [100, 0], Some(&opened)).unwrap_err(), "a pool that does not pay the batch's price");
        attempt.paid.pool_paid = Some(503);
        assert_eq!(attempt.moves(&s.key, [100, 0], Some(&opened)).unwrap().2, [103, 0]);
        // With one lot bought it gives the one that is missing.
        set_buy0(&mut opened, 1);
        attempt.paid.pool_paid = Some(499);
        assert_eq!(attempt.moves(&s.key, [100, 0], Some(&opened)).unwrap().2, [99, 0]);
        set_buy0(&mut opened, u64::MAX);
        assert!(opened.fee(&s.key).is_err());
        set_buy0(&mut opened, 2);
        // Same real inputs and fee notes, now with machine proofs, and both orders
        // waiting. The synthetic opened sum above is a fixture, not a custody proof.
        let mut waiting = batch.orders.clone();
        for (o, (owned, outputs, seed)) in waiting.iter_mut().zip([(&cat, cat_made, 2u8), (&dan, dan_made, 3u8)]) {
            let binding = flow_order_binding_of(&s.scope(), &venue, o.until, &o.ciphertext);
            let at = s.find(&owned.note.commitment()).unwrap();
            let proof = Spending::new(s.scope(), binding, owned, at, &s.archival.as_ref().unwrap().tree, outputs, 0)
                .unwrap().prove_machine([seed; 32]).unwrap();
            assert_eq!(proof.nullifiers, o.spend.nullifiers);
            o.spend = proof;
        }
        let paid = FlowPaid::waiting_opened(clear, &opened, None, opened.notes().to_vec()).unwrap();
        let deferred = FlowBatch { orders: vec![], waiting, paid };
        let (staged, digest) = s.prepare_waiting(deferred.clone(), 3, 3, &opened).unwrap();
        assert_eq!(digest, super::super::step::chain(&deferred.waiting.iter().flat_map(|o|
            [words(&o.spend.made[0]), words(&o.ciphertext), words(&o.spend.made[2])]).collect::<Vec<_>>()));
        assert_eq!(staged.moved, [-10_000, 0]);
        assert_eq!(staged.after.notes(), s.notes() + 2);
        assert_eq!(staged.after.pending().len(), 2);
        assert_replay(&s, &staged, 3);
        for o in &deferred.waiting {
            let [escrow, change, charge] = o.spend.made;
            assert_eq!(staged.after.view().pending_shown(&escrow).unwrap().0, clear);
            assert!(staged.after.find(&change).is_some());
            assert!(staged.after.find(&escrow).is_none() && staged.after.find(&charge).is_none());
        }
        assert!(s.prepare_waiting(deferred.clone(), 3, 4, &opened).is_err());
        assert!(s.prepare_waiting(deferred.clone(), 21, 3, &opened).is_err());
        let mut changed = deferred.clone();
        changed.waiting.swap(0, 1);
        changed.paid.waiting_escrows.swap(0, 1);
        assert!(s.prepare_waiting(changed, 3, 3, &opened).is_err());
        let mut changed = deferred.clone();
        changed.waiting[0].spend = batch.orders[0].spend.clone();
        assert!(s.prepare_waiting(changed, 3, 3, &opened).err().unwrap().contains("recursive spend"));
        let mut changed = deferred.clone();
        changed.waiting[0].spend.made[2][0] ^= 1;
        assert!(s.prepare_waiting(changed, 3, 3, &opened).is_err());
        assert!(staged.after.prepare_waiting(deferred, 3, 3, &opened).is_err());
        let made = s.flowed(batch, 3, Some(&opened)).unwrap();
        let book = Book::default();
        book.flow.replace(Some(Arc::new(opened)));
        made.leg.verify(&s.inst, &LegStatement { key: wide(&s.address), ..state(&made, s.commitment(), 3) }, &book, profile).unwrap();
        assert_eq!(made.moved, [-10_000, 0]);
        let end = made.after;
        // The freeze. No escrow is a note of the settled tree, the cleared ones as little as the one that waits.
        for x in [&ben_made, &cat_made, &dan_made] {
            assert_eq!(end.find(&x[0].commitment()), None);
            assert_eq!(end.find(&x[2].commitment()), None);
        }
        let of = |note: DrgPool5Note, by: &Owned| Owned { note, ..*by };
        let leaves = [ann, ben, of(cat_paid.money, &cat), of(cat_made[1], &cat), of(dan_paid.money, &dan)];
        let port = 900_000 + 700_000 + 60_000 - 10_000;
        assert_eq!(leaves.iter().map(|o| o.note.amount).sum::<u64>(), port);

        let (root, record) = settled(&end, port);
        let begin = |x: &Leaving| open(&end, &root, &[x.shown(), end.key_shown(), record.clone()].concat()).unwrap();
        for (i, o) in leaves.iter().enumerate() {
            let left = end.leave(o, &TO, o.note.amount, [3; 24], [i as u8; 32]).unwrap();
            assert_eq!(left.nullifiers[0], end.nullifier(o).unwrap());
            assert!(verify_banked_sbf(BankedCircuit::Spend, POOL5_QUAD_DEPTH, SolanaSecurityTier::Everyday80, &left.proof), "note {i}");
            let mut run = begin(&left);
            end.shown_unspent(&left.nullifiers).unwrap().iter().for_each(|item| run.items(item).unwrap());
            assert!(run.whole() && (run.statement, run.out, run.port) == (left.proof.statements_root, o.note.amount, port), "note {i}");
        }

        // Cat's old note is in the tree still, and a proof of its spend holds. It has nothing to show for its nullifier, and what is shown for another is not taken for it.
        let old = end.leave(&cat, &TO, 60_000, [3; 24], [9; 32]).unwrap();
        assert!(end.shown_unspent(&old.nullifiers).unwrap_err().contains("a note spent before"));
        let mut run = begin(&old);
        let other = end.shown_unspent(&[[0x41; 32], old.nullifiers[1]]).unwrap();
        assert_eq!((other.iter().try_for_each(|item| run.items(item)), run.whole()), (Err(Refused::Spent), false));
        // The ledger's token is no lamports: a vault has none of it to pay.
        assert!(end.leaving(&of(cat_paid.goods, &cat), &TO, cat_paid.goods.amount, [3; 24]).is_err());
    }

    /// Wallets keep up with an account by whole epochs: what each asks for is said by when it last asked. One that was away for the whole
    /// history and one that came back often have the same state, know their spent nullifiers from the others, and have for these the
    /// openings that the account's operator would have made. An answer that lacks a nullifier, has another, or reorders nullifiers
    /// is not taken and leaves the wallet as it was.
    #[test]
    fn a_wallet_makes_its_own_openings_from_whole_epochs() {
        let mut s = account();
        let mut often = global_nullifiers::GlobalSync::starting(0);
        let mut epochs: Vec<global_nullifiers::Bucket> = Vec::new();
        for (i, slot) in [0u64, 1, 3, 6, 7, 23].into_iter().enumerate() {
            let nfs = [[0x20 + 2 * i as u8; 32], [0x21 + 2 * i as u8; 32]];
            s = spent(&s, &nfs, slot);
            Arc::make_mut(&mut s.view).add([[0x60 + i as u8; 32]]).unwrap();
            Arc::make_mut(&mut s.view).close();
            epochs.resize(s.key.epoch(slot) as usize + 1, vec![]);
            epochs.last_mut().unwrap().extend(nfs);
            // Slots 0 and 1, and 6 and 7, are one epoch: the wallet asks for that one again.
            let state = View::nullifiers_of(&s.shown(), &s.commitment()).unwrap();
            often.absorb(&epochs[often.from() as usize..], &state).unwrap();
            assert_eq!((often.from(), often.epoch()), (s.key.epoch(slot), s.key.epoch(slot)));
        }
        let state = View::nullifiers_of(&s.shown(), &s.commitment()).unwrap();
        assert_eq!(state, s.nullifiers().commitment());
        assert!(View::nullifiers_of(&s.shown(), &account().commitment()).is_none());

        let mut away = global_nullifiers::GlobalSync::starting(0);
        let mut other = epochs.clone();
        other[0].pop();
        let mut swapped = epochs.clone();
        swapped[3][0] = [0x99; 32];
        // Reordering nullifiers across two non-empty epochs changes leaf slots and fails commitment check.
        let mut reordered = epochs.clone();
        let moved = reordered[1].pop().unwrap();
        reordered[3].push(moved);
        for wrong in [&other[..], &swapped, &reordered, &epochs[1..], &epochs[..11], &[]] {
            assert!(away.absorb(wrong, &state).is_err());
            assert_eq!((away.from(), away.epoch()), (0, 0));
        }
        away.absorb(&epochs, &state).unwrap();
        for w in [&often, &away] {
            assert!(epochs.iter().flatten().all(|nf| w.history(nf).is_none()));
            let fresh = [[0x41; 32], [0x42; 32]];
            for nf in &fresh {
                let open = w.history(nf).unwrap();
                s.nullifiers().accept_opened(nf, &open).unwrap();
                assert_eq!(open, s.archive().open(nf).unwrap());
            }
        }
    }

    /// The receiver refuses a second spend of a nullifier at any age (including after 100,000+ quiet
    /// epochs), a forged witness for another nullifier, and a stale pre-state witness.
    #[test]
    fn a_spent_note_stays_spent_across_epochs() {
        let s = account();
        let (a, b, fresh) = ([0x11; 32], [0x22; 32], [0x33; 32]);
        let s = spent(&s, &[a, b], 0);
        assert!(s.history(&[a], 1).unwrap_err().contains("a note spent before"));
        let s1 = spent(&s, &[fresh], 3);
        assert!(s1.history(&[b], 3).unwrap_err().contains("a note spent before"));
        // Even 500,000 epochs later (over 10 years), `a` stays spent and fresh spends stay O(1).
        let mut s3 = s1.clone();
        s3.advance(1_000_000).unwrap();
        assert_eq!(s3.epoch(), 500_000);
        assert!(s3.history(&[a], 1_000_000).unwrap_err().contains("a note spent before"));
        let mut v = (*s3.view).clone();
        // Another note's insertion witness under this nullifier is refused.
        let mut forged = s3.history(&[[0x44; 32]], 1_000_000).unwrap();
        forged[0].nk = a;
        assert!(v.clone().spend(&[a], &forged).unwrap_err().contains("a note spent before, or its history"));
        // So is that witness as it is, which would leave the note spent under the other's nullifier.
        let others = s3.history(&[[0x44; 32]], 1_000_000).unwrap();
        assert!(v.clone().spend(&[a], &others).unwrap_err().contains("a history of another nullifier"));
        v.clone().spend(&[[0x44; 32]], &others).unwrap();
        // A stale witness from an earlier tree state is refused.
        let stale = s.history(&[[0x55; 32]], 0).unwrap();
        assert!(v.spend(&[[0x55; 32]], &stale).unwrap_err().contains("a note spent before, or its history"));
    }

    // --- What L1 makes of a leg ---

    use dsig_solana_wire::claim_run::{HEAD, MESSAGE};

    const INST: Root = [5; 4];
    const NOTES: Root = [8, 1, 1, 1];
    const VERIFIER: Hash = [0x77; 32];

    fn l1_key(epoch_slots: u64) -> ShieldedKey {
        ShieldedKey { asset: 7, pool: wide(&[4, 4, 4, 4]), slack: [1 << 12; 2], floor: 1_000, epoch_slots, out: Some(WayOut::by(VERIFIER, 1).for_legs()) }
    }

    fn state(m: &Made, before: Root, slot: u64) -> LegStatement {
        let tx = match &m.leg.op {
            Op::Shield { notes, nonce, opening } => tx_of(&shield_salt(notes, *nonce), &opening.exits, opening.keys.iter().copied()),
            Op::Exit { to, lamports, salt, .. } => tx_of(salt, &[Crossing::value(*to, *lamports)], [NOTES].into_iter()),
            Op::Renew { salt, .. } | Op::Consolidate { salt, .. } | Op::PayWordSettle { salt, .. } => tx_of(salt, &[], [NOTES].into_iter()),
            Op::Pay { salt, opening, .. } => tx_of(salt, &opening.exits, opening.keys.iter().copied()),
            Op::FlowSelfSettle(s) => tx_of(&s.salt, &[], [NOTES].into_iter()),
            _ => [6; 4],
        };
        let deltas = vec![Delta { asset: NATIVE, delta: m.moved[0] }, Delta { asset: 7, delta: m.moved[1] }];
        LegStatement { tx: wide(&tx), key: wide(&NOTES), nonce: 3, slot, before: wide(&before), after: wide(&m.after.commitment()), deltas }
    }

    /// An open account of claims of a ledger with the instance `INST`, with room for `n` bytes.
    fn claims(n: usize) -> Vec<u64> {
        let mut w = vec![0u64; (HEAD + MESSAGE + n).div_ceil(8)];
        let (h, m) = claim_run::split(slice(&mut w)).unwrap();
        let data = [&[0u8; 8][..], super::super::step::step_book().book_digest(), &[0, 0]].concat();
        claim_run::open(h, m, &[1; 32], &[2; 32], &data, 0, |_| None).unwrap();
        h.inst = INST;
        w
    }

    fn slice(w: &mut [u64]) -> &mut [u8] {
        // SAFETY: words are bytes.
        unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), 8 * w.len()) }
    }

    fn begun(st: &LegStatement, leg: &OnL1) -> Vec<u8> {
        let d = |i: usize| st.deltas[i];
        let dg = |x: &Digest| x[..32].to_vec();
        let n = |l: &[u64]| l.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let long = [leg.room, leg.op.len(), leg.witness.len()].iter().flat_map(|l| (*l as u32).to_le_bytes()).collect();
        [dg(&st.tx), dg(&st.key), dg(&st.after), n(&[d(0).delta as u64, d(1).asset, d(1).delta as u64]), dg(&st.before), n(&[st.nonce, st.slot]), long].concat()
    }

    /// The claims after L1 has carried the leg out in calls of `units`, and how many it took.
    fn on_chain(leg: &OnL1, st: &LegStatement, units: u64) -> Result<(Vec<u64>, usize), claim_run::Refused> {
        let mut w = claims(leg.space());
        let (h, m) = claim_run::split(slice(&mut w)).unwrap();
        let calls = leg.run(h, m, MESSAGE, &begun(st, leg), &VERIFIER, units)?;
        Ok((w, calls))
    }

    fn claim(key: &ShieldedKey, st: &LegStatement) -> Root {
        use super::super::step::{chain, claims::Claim, Moves};
        let of = Claim::Leg {
            tx: short(&st.tx), key: short(&st.key), commitment: short(&st.after), moves: Moves { lamports: st.deltas[0].delta, asset: 7, amount: st.deltas[1].delta },
            before: short(&st.before), vk: short(&key.digest()), nonce: st.nonce, slot: st.slot,
        };
        chain(&[of.digest(&INST).unwrap()])
    }

    /// A spend of the note `owned` whose proof is not one: for what does not check it.
    fn unproved(s: &Shielded, owned: &Owned, made: [Hash; 3]) -> Spend {
        let two = super::super::shielded_note::owner_of(&s.nullifier(owned).unwrap(), &[1; 32]);
        Spend { anchor: *s.anchors().last().unwrap(), nullifiers: [s.nullifier(owned).unwrap(), two], made, proof: Proven::OnL1(b"SLAB".to_vec()) }
    }

    fn note(asset: Asset, amount: u64, n: u64) -> Owned {
        let (key, guard) = (bytes(&[n, 1, 2, 3]), bytes(&[n, 4, 5, 6]));
        let salt = bytes(&[n, 7, 8, 9])[..24].try_into().unwrap();
        Owned { note: DrgPool5Note::standard(note_asset(asset), amount, owner_of(&key, &guard), salt), key, guard }
    }

    /// The pool that the account of [`legs`] trades with, and its fees.
    const POOL: Pool = Pool { lamports: 1 << 40, tokens: 1 << 40, fees: 0, withheld: 0 };
    const TERMS: fission::Terms = fission::Terms { fee: fission::Rate { parts: 30, cap: LIMIT }, transfer: fission::Rate { parts: 0, cap: 0 } };

    /// The legs of an account through payments in, out and inside, and trades, over many epochs: each with its turn, its kind, and what the pool was asked and paid.
    fn legs(key: ShieldedKey, turns: u64, rng: &mut XofRng, mut each: impl FnMut(u64, usize, &OnL1, &LegStatement, Option<(Ask, u64)>, &mut XofRng)) {
        let profile = BinZkProfile::Everyday80;
        let mut s = Shielded::new(key, INST, NOTES, 9);
        let (mut slot, mut mine, mut made_so_far) = (9u64, Vec::<Owned>::new(), 0u64);
        let mut fresh = || { made_so_far += 1; made_so_far };
        for turn in 0..turns {
            let mut asked = None;
            slot += [0, 1, 3, 9, 40][(rng.next_u64() % 5) as usize];
            let before = s.commitment();
            let kind = if turn < 4 { 0 } else { (rng.next_u64() % 4) as usize };
            let made = match kind {
                0 => {
                    let of: Vec<Owned> = (0..1 + rng.next_u64() % 4).map(|i| note(if i % 2 == 0 { NATIVE } else { 7 }, 5_000_000 + rng.next_u64() % 1_000_000, fresh())).collect();
                    let notes = of.iter().map(|o| o.note).collect();
                    mine.extend(of);
                    s.shield(notes, turn, Opening { exits: vec![Crossing::value([turn, 2, 3, 4], 77); turn as usize % 3], keys: vec![[9; 4], NOTES] }, slot).unwrap()
                }
                1 | 2 => {
                    let Some(at) = mine.iter().position(|o| o.note.asset_id == note_asset(NATIVE)) else { continue };
                    let owned = mine.remove(at);
                    let out = if kind == 1 { 1_000_000 } else { 0 };
                    let rest = note(NATIVE, owned.note.amount - out, fresh());
                    let spend = unproved(&s, &owned, [rest.note, note(NATIVE, 0, fresh()).note, note(NATIVE, 0, fresh()).note].map(|n| n.commitment()));
                    mine.push(rest);
                    if kind == 1 { s.exited(spend, [3; 4], out - 5_000, 5_000, [turn, 1, 0, 0], slot).unwrap() } else { s.renewed(spend, [turn, 2, 0, 0], slot).unwrap() }
                }
                _ => {
                    let sells: Vec<usize> = (0..mine.len()).filter(|i| mine[*i].note.asset_id == note_asset(NATIVE)).take(2).collect();
                    if sells.is_empty() { continue }
                    let intents: Vec<Intent> = sells.iter().rev().map(|i| {
                        let o = mine.remove(*i);
                        let to = note(7, 0, fresh());
                        let offer = Offer { sell: false, amount: o.note.amount, least: 1, owner: to.note.owner_root, salt_in: [turn as u8; 24], salt_out: to.note.salt };
                        let made = [offer.note(7).commitment(), note(NATIVE, 0, fresh()).note.commitment(), note(NATIVE, 0, fresh()).note.commitment()];
                        Intent { offer, until: slot, spend: unproved(&s, &o, made) }
                    }).collect();
                    let offers: Vec<Offer> = intents.iter().map(|x| x.offer).collect();
                    let c = clear(&key, &PoolKey { terms: TERMS, asset: 7 }, &POOL, &offers, 5_000).expect("a price");
                    asked = Some((c.ask, c.paid));
                    let (payouts, back) = (s.payouts(&intents, &c), s.back(&intents, &c));
                    let (intents, until) = c.fills.iter().map(|f| (intents[f.at].spend.clone(), intents[f.at].until)).unzip();
                    let swap = Swap { ask: c.ask, paid: c.paid, fee: c.fee, rate: c.rate, intents, until, payouts, back, passed: vec![[turn as u8 + 1; 32]; turn as usize % 3], proof: Proven::OnL1(b"SLAB".to_vec()) };
                    let m = moves(&key, &c.ask, c.paid, c.fee).unwrap();
                    s.made(Op::Swap(Box::new(swap)), m, slot).unwrap()
                }
            };
            assert_replay(&s, &made, slot);
            let st = state(&made, before, slot);
            let leg = made.leg.on_l1(&INST, &st, profile).unwrap();
            // What is said beforehand of its size is enough for it, and not much more.
            let spends = made.leg.routed.len() / 2;
            if spends > 0 {
                let (none, each) = s.l1_clearing_bytes(slot).unwrap();
                let (takes, said) = (claim_run::space(0, 0, leg.space(), 0) - leg.ended, none + spends * each);
                assert!(takes <= said && said <= takes + 1_000 * (1 + spends), "turn {turn}, kind {kind}: {takes} bytes, and {said} were said");
            }
            each(turn, kind, &leg, &st, asked, rng);
            s = made.after;
        }
    }

    /// L1 follows the account as the engine does: the same claim, or both refuse.
    // As in unproved(), the stage is an oracle here. The wallet gate separately
    // builds and checks the actual banked proof. This test compares every word
    // the vault binds, the single nullifier, and the optional output order.
    #[test]
    fn l1_payword_consumes_once_and_observes_expiry() {
        let key = l1_key(4);
        let pool = Shielded::new(key, INST, NOTES, 1)
            .shield(vec![note(NATIVE, 5_000_000, 1).note], 0, Opening { exits: vec![], keys: vec![NOTES] }, 1).unwrap().after;
        for (mode, payee, refund) in [(0, [21; 32], [22; 32]), (0, [21; 32], [0; 32]), (1, [0; 32], [22; 32])] {
            let proof = PayWordSettlement {
                anchor: *pool.anchors().last().unwrap(), nullifier: [9; 32],
                payee_proceeds_cm: payee, payer_refund_cm: refund, expiry_slot: 30, settle_mode: mode,
                proof: Proven::OnL1(b"SLAB".to_vec()),
            };
            let made = pool.payword_settled(proof.clone(), [41; 4], 30).unwrap();
            let st = state(&made, pool.commitment(), 30);
            let leg = made.leg.on_l1(&INST, &st, BinZkProfile::Everyday80).unwrap();
            assert_eq!(leg.proofs.len(), 1);
            assert_eq!(leg.proofs[0].vk_digest, on_l1::PAYWORD_KEY_SBF);
            let (mut w, _) = on_chain(&leg, &st, 1_300_000).unwrap();
            assert_eq!(claim_run::split(slice(&mut w)).unwrap().0.claims, claim(&key, &st));
            let early = LegStatement { slot: 29, ..st.clone() };
            assert_eq!(on_chain(&leg, &early, 1_300_000).is_ok(), mode == 0);
            assert!(made.after.payword_settled(proof, [42; 4], 31).is_err());
            let mut wrong = leg.clone();
            wrong.proofs[0].vk_digest = on_l1::SELF_KEY_SBF;
            assert!(on_chain(&wrong, &st, 1_300_000).is_err());
        }
    }

    #[test]
    fn l1_follows_an_account_of_notes_as_the_engine_does() {
        let key = l1_key(4);
        let (mut kinds, mut most, mut widest) = ([0; 4], 0, 0);
        legs(key, 72, &mut XofRng::bound([3; 32], b"l1-notes", &[], &[]), |turn, kind, leg, st, _, rng| {
            kinds[kind] += 1;
            let (mut w, calls) = on_chain(leg, st, 1_300_000).unwrap_or_else(|e| panic!("turn {turn}, kind {kind}: {e:?}"));
            let h = claim_run::split(slice(&mut w)).unwrap().0;
            assert_eq!(h.claims, claim(&key, st), "turn {turn}, kind {kind}");
            assert_eq!(h.phase == claim_run::IDLE, kind != 3, "an order waits for the pool's leg");
            // However small the calls are, it is the same.
            if turn % 7 == 0 {
                assert_eq!(on_chain(leg, st, 1_000_000).unwrap().0[..HEAD / 8], w[..HEAD / 8]);
            }
            (most, widest) = (most.max(calls), widest.max(leg.space()));
            // Another account after, another amount, another slot; and any word of what is shown.
            for bent in [LegStatement { after: wide(&[1; 4]), ..st.clone() }, LegStatement { deltas: vec![Delta { asset: NATIVE, delta: 1 }, st.deltas[1]], ..st.clone() }, LegStatement { tx: wide(&[2; 4]), ..st.clone() }] {
                assert!(kind == 3 && bent.tx != st.tx || on_chain(leg, &bent, 1_300_000).is_err(), "turn {turn}, kind {kind}");
            }
            for part in 0..4 {
                let mut bent = leg.clone();
                let b = [&mut bent.account, &mut bent.active, &mut bent.op, &mut bent.witness].into_iter().nth(part).unwrap();
                if b.is_empty() { continue }
                let at = (rng.next_u64() % b.len() as u64) as usize;
                b[at] ^= 1 << (rng.next_u64() % 8);
                // It is refused, or L1 establishes another claim, as of an account under another key. Only a part of the account that its commitment does not name, and
                // nothing reads, leaves the claim as it is.
                if let Ok((mut w, _)) = on_chain(&bent, st, 1_300_000) {
                    let same = claim_run::split(slice(&mut w)).unwrap().0.claims == claim(&key, st);
                    assert!(part == 0 || !same, "turn {turn}, kind {kind}, part {part}, byte {at}");
                }
            }
        });
        println!("{kinds:?} payments in, out, inside and trades; at most {most} calls and {widest} bytes");
        assert!(kinds.iter().all(|n| *n > 5));
    }

    // --- The two programs of the vault ---

    use dsig_solana_wire::bridge_vault::{CLAIMS_NOTES, CLAIMS_NOTES_GO, CLAIMS_POOL, CLAIMS_SPENT};
    use litesvm::LiteSVM;
    use solana_account::Account;
    use solana_address::Address;
    use solana_instruction::{AccountMeta, Instruction};
    use solana_keypair::Keypair;
    use solana_message::{VersionedMessage, v1};
    use solana_signer::Signer as _;
    use solana_transaction::versioned::VersionedTransaction;

    const VAULT_PROGRAM: Address = Address::new_from_array([0x51; 32]);
    const CLAIMS: Address = Address::new_from_array([0x52; 32]);
    const STAGE: Address = Address::new_from_array([0x53; 32]);

    /// The Rust vault and the one that Lean writes, each on a chain of its own.
    struct Vaults {
        svm: [LiteSVM; 2],
        payer: Keypair,
        /// The most units that a call took of each.
        most: [u64; 2],
    }

    impl Vaults {
        fn new(lean: (&str, &str)) -> Self {
            let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("../../..");
            let at = |name, or: &str| std::env::var_os(name).map_or_else(|| root.join(or), Into::into);
            let payer = Keypair::new_from_array([41; 32]);
            let svm = [
                at("SOLANA_SQUARED_SBF_SO", "dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so"),
                at(lean.0, lean.1),
            ]
            .map(|so| {
                let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
                svm.add_program(VAULT_PROGRAM, &std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))).unwrap();
                svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
                svm
            });
            Vaults { svm, payer, most: [0; 2] }
        }

        fn put(&mut self, k: Address, owner: Address, data: &[u8]) {
            for svm in &mut self.svm {
                svm.set_account(k, Account { lamports: 1 << 40, data: data.to_vec(), owner, executable: false, rent_epoch: u64::MAX }).unwrap();
            }
        }

        /// One instruction on the account of claims.
        fn send(&mut self, what: &str, op: u8, data: &[u8], stage: bool) -> Option<Vec<u8>> {
            let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), AccountMeta::new(CLAIMS, false)];
            accounts.extend(stage.then(|| AccountMeta::new_readonly(STAGE, false)));
            self.call(what, op, data, accounts, CLAIMS)
        }

        /// One instruction to both: the bytes of `on` after it, which are the same, or `None` when both refuse.
        fn call(&mut self, what: &str, op: u8, data: &[u8], accounts: Vec<AccountMeta>, on: Address) -> Option<Vec<u8>> {
            let ix = Instruction { program_id: VAULT_PROGRAM, accounts, data: [&[op][..], data].concat() };
            let after: Vec<_> = self.svm.iter_mut().zip(&mut self.most).map(|(svm, most)| {
                svm.expire_blockhash();
                let config = v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000).with_loaded_accounts_data_size_limit(64 << 20);
                let m = v1::Message::try_compile_with_config(&self.payer.pubkey(), std::slice::from_ref(&ix), svm.latest_blockhash(), config).unwrap();
                match svm.send_transaction(VersionedTransaction::try_new(VersionedMessage::V1(m), &[&self.payer]).unwrap()) {
                    Ok(done) => {
                        *most = (*most).max(done.compute_units_consumed);
                        Ok(svm.get_account(&on).unwrap().data)
                    }
                    Err(e) => Err(e.err),
                }
            }).collect();
            match &after[..] {
                [Ok(a), Ok(b)] => {
                    let at = a.iter().zip(b).position(|(x, y)| x != y);
                    assert!(at.is_none() && a.len() == b.len(), "{what}, instruction {op}: the accounts differ from byte {at:?} on");
                    Some(a.clone())
                }
                [Err(_), Err(_)] => None,
                _ => panic!("{what}, instruction {op}: {:?}", after.iter().map(|a| a.as_ref().map(|_| ())).collect::<Vec<_>>()),
            }
        }

        /// The leg by both, in calls of `units`: its claims at the end, if they take it. `pool` is the data of the pool's leg, for a trade.
        fn leg(&mut self, what: &str, leg: &OnL1, begin: &[u8], stages: &[Vec<u8>], pool: Option<&[u8]>, mut units: impl FnMut() -> u32) -> Option<Root> {
            let mut w = claims(leg.space());
            let (h, m) = claim_run::split(slice(&mut w)).unwrap();
            for (at, b) in leg.writes() {
                claim_run::write(h, m, MESSAGE + at, b).unwrap();
            }
            h.payer = claim_run::dg(&self.payer.pubkey().to_bytes());
            self.put(CLAIMS, VAULT_PROGRAM, slice(&mut w));
            self.send(what, CLAIMS_NOTES, begin, false)?;
            for (i, s) in stages.iter().enumerate() {
                self.put(STAGE, Address::new_from_array(VERIFIER), s);
                self.send(what, CLAIMS_SPENT, &[i as u8], true)?;
            }
            for _ in 0..400 {
                let mut d: Vec<u64> = self.send(what, CLAIMS_NOTES_GO, &units().to_le_bytes(), false)?.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
                let (phase, claims) = { let h = claim_run::split(slice(&mut d)).unwrap().0; (h.phase, h.claims) };
                match phase {
                    claim_run::IDLE => return Some(claims),
                    claim_run::ORDERED => {
                        let mut d: Vec<u64> = self.send(what, CLAIMS_POOL, pool.expect("a trade"), false)?.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
                        return Some(claim_run::split(slice(&mut d)).unwrap().0.claims);
                    }
                    _ => {}
                }
            }
            panic!("{what}: it does not end")
        }
    }

    /// The pool's leg of a trade: as [`super::super::step::l1_claims`] writes it.
    fn pools_leg(ask: Ask, paid: u64) -> Vec<u8> {
        let mut after = POOL;
        assert_eq!(after.take(&TERMS, &ask).expect("a pool that fills it").0, paid);
        let moved = [after.holds()[0].wrapping_sub(POOL.holds()[0]), after.holds()[1].wrapping_sub(POOL.holds()[1])];
        let n = |l: &[u64]| l.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        [n(&after.commitment()), n(&[moved[0], moved[1], 5, 60]), vec![0xB0; 48], n(&[TERMS.fee.parts, TERMS.fee.cap, 0, 0]), n(&[POOL.lamports, POOL.tokens, POOL.fees, POOL.withheld])].concat()
    }

    /// The vault that Lean writes and the Rust one take the same legs of an account of notes, by the same account of claims after every transaction, in calls of any size; and neither takes a leg of
    /// which a bit was changed that the other refuses.
    #[test]
    fn both_vaults_follow_an_account_of_notes() {
        // CLAIMS_NOTES through CLAIMS_POOL (101–104) belong to Shown.handled in the full vault.
        let mut both = Vaults::new(("LEAN_VAULT_SO", "dsig-v2/crates/crossing-counter-sbf/artifacts/vault_handlers.so"));
        let (mut kinds, mut refused, mut taken) = ([0; 4], 0, 0);
        legs(l1_key(4), 45, &mut XofRng::bound([4; 32], b"both-vaults", &[], &[]), |turn, kind, leg, st, asked, rng| {
            kinds[kind] += 1;
            let what = format!("turn {turn}, kind {kind}");
            let stages: Vec<Vec<u8>> = leg.proofs.iter().map(checked_stage).collect();
            let (begin, pool) = (begun(st, leg), asked.map(|(ask, paid)| pools_leg(ask, paid)));
            let whole = both.leg(&what, leg, &begin, &stages, pool.as_deref(), || 1_300_000).unwrap_or_else(|| panic!("{what}: refused by both"));
            if kind != 3 {
                assert_eq!(whole, claim(&l1_key(4), st), "{what}");
            }
            if turn % 5 == 0 {
                let sizes = [500_000, 700_000, 1_000_000];
                assert_eq!(both.leg(&what, leg, &begin, &stages, pool.as_deref(), || sizes[(rng.next_u64() % 3) as usize]), Some(whole), "{what}");
            }
            for part in 0..7 {
                let (mut bent, mut begin, mut stages, mut pool) = (leg.clone(), begin.clone(), stages.clone(), pool.clone());
                let b = match part {
                    0 => &mut bent.account,
                    1 => &mut bent.active,
                    2 => &mut bent.op,
                    3 => &mut bent.witness,
                    4 => &mut begin,
                    5 if !stages.is_empty() => { let i = (rng.next_u64() % stages.len() as u64) as usize; &mut stages[i] }
                    6 if pool.is_some() => pool.as_mut().unwrap(),
                    _ => continue,
                };
                if b.is_empty() { continue }
                let at = (rng.next_u64() % b.len() as u64) as usize;
                b[at] ^= 1 << (rng.next_u64() % 8);
                match both.leg(&format!("{what}, part {part}, byte {at}"), &bent, &begin, &stages, pool.as_deref(), || 1_300_000) {
                    None => refused += 1,
                    Some(_) => taken += 1,
                }
            }
        });
        println!("{kinds:?} payments in, out, inside and trades; of the changed, {refused} refused and {taken} taken by both; at most {:?} units a call", both.most);
        assert!(kinds.iter().all(|n| *n > 3) && refused > 60);
    }

    /// The vault that Lean writes and the Rust one read a spend out of a frozen vault alike: what the ledger is made of, for a vault that has its instance, a name of it, or nothing but an address of its
    /// code; the account's record and key; its state, and every block of its nullifiers. The run is the same bytes after each call, and neither takes a changed bit that the other refuses.
    #[test]
    fn both_vaults_read_a_note_out() {
        use crate::solana_squared::step::{Batch, account as vk_account};
        use dsig_solana_wire::bridge_vault::{V_EXECUTION, V_FROZEN, V_INBOX, V_NAMESPACE, V_STATE, VAULT_SEED, VAULT_SPACE};
        use dsig_solana_wire::claim_run::Reader;
        use dsig_solana_wire::ledger_name::{Parts, namespace};
        use dsig_solana_wire::semvm::settle;
        // The note-out image extends the full handlers with Shown.Notes.Leaving (90–93).
        let mut both = Vaults::new(("LEAN_NOTE_OUT_VAULT_SO", "dsig-v2/crates/crossing-counter-sbf/artifacts/vault_note_out.so"));
        let mut rng = XofRng::bound([5; 32], b"note-out", &[], &[]);
        let long = |n: usize| [&(n as u32).to_le_bytes()[..], &vec![n as u8; n]].concat();
        let programs = [&[1][..], &long(70), &long(0), &long(150), &[0x3A; 32], &[0x3B; 17]].concat();
        let (none, floors) = (vec![0], [&[1][..], &[0x3C; 50]].concat());
        let (at, payer) = (Address::new_from_array(VAULT), both.payer.pubkey());
        let (mut refused, mut taken) = (0, 0);
        for turn in 0..6u64 {
            let parts = [&[0x3D; 48][..], &[1], if turn % 2 == 0 { &none } else { &programs }, if turn % 3 == 0 { &none } else { &floors }].concat();
            let ledger = Parts::read(&mut Reader(&parts)).unwrap();
            let inst = ledger.instance(&VAULT);
            let mut v = vec![0u8; VAULT_SPACE];
            let (keys, named): (Vec<u8>, [u8; 32]) = match turn % 3 {
                0 => (vec![0], *claim_run::bytes(&inst)),
                1 => ([&[2][..], &[0x3E; 64]].concat(), settle::name(&HostKeccak256, &inst, &[0x3E; 64])),
                _ => (vec![0], [0; 32]),
            };
            // An account with notes spent in four epochs, the last of them its current one.
            let shared = turn == 0;
            let address = if shared { [1231, 0, 0, 0] } else { [5, 6, 7, 8] };
            let mut s = Shielded::new(account().key, inst, address, 0);
            for (i, slot) in [0, 3, 6, 23 + 40 * turn].into_iter().enumerate() {
                s = spent(&s, &[[0x11 + i as u8; 32], [0x21 + i as u8; 32]], slot);
                Arc::make_mut(&mut s.view).add([[0x60 + i as u8; 32]]).unwrap();
                Arc::make_mut(&mut s.view).close();
            }
            let (state, record) = if shared {
                // The second deposit splits the first leaf. Read both trees back from the settled ledger.
                let acc = vk_account(&short(&s.key.digest()), &s.commitment());
                let mut batch = Batch::new(inst, &Ledger::genesis(vec![(address, acc)], &[]).unwrap());
                batch.deposit(address, 500).unwrap();
                batch.deposit([37303, 0, 0, 0], 1).unwrap();
                batch.deposit(address, 500).unwrap();
                let ledger = batch.ledger();
                let opening = ledger.opening(&address).unwrap();
                assert_eq!(&opening[9 * 32..9 * 32 + 8], &2u64.to_le_bytes());
                (wide(&ledger.root()), opening)
            } else {
                settled(&s, 1_000)
            };
            v[..8].copy_from_slice(VAULT_SEED);
            v[V_NAMESPACE..V_NAMESPACE + 32].copy_from_slice(&namespace([9; 8], &ledger.code()));
            v[V_STATE..V_STATE + 50].copy_from_slice(&state);
            v[V_INBOX..V_INBOX + 8].copy_from_slice(&3u64.to_le_bytes());
            v[V_EXECUTION..V_EXECUTION + 32].copy_from_slice(&named);
            v[V_FROZEN] = 1;
            both.put(at, VAULT_PROGRAM, &v);
            let fresh: [Hash; 2] = [[0x41; 32], [0x42; 32]];
            let begun = [&keys[..], &parts, &TO, &400u64.to_le_bytes(), s.anchors().last().unwrap(), fresh.as_flattened(), &[0x31; 96], &s.key_shown(), &record].concat();
            let items = s.shown_unspent(&fresh).unwrap();
            let run_at = |salt: u64| Address::find_program_address(&[note_out::RUN_SEED, &VAULT, payer.as_ref(), &salt.to_le_bytes()], &VAULT_PROGRAM).0;
            let mut salt = 1_000 * turn;
            // Open a run, and read the items: how far it came, by both.
            let mut read = |both: &mut Vaults, what: &str, begun: &[u8], items: &[Vec<u8>]| -> Option<Vec<u8>> {
                salt += 1;
                let run = run_at(salt);
                let accounts = vec![AccountMeta::new(payer, true), AccountMeta::new_readonly(at, false), AccountMeta::new(run, false), AccountMeta::new_readonly(Address::default(), false)];
                let mut now = both.call(what, note_out::OPEN, &[&salt.to_le_bytes()[..], begun].concat(), accounts, run)?;
                for (n, i) in items.iter().enumerate() {
                    let mut accounts = vec![AccountMeta::new(payer, true), AccountMeta::new(run, false)];
                    let data = if i.len() <= 3_000 && n % 2 == 0 {
                        [&[0][..], i].concat()
                    } else {
                        both.put(STAGE, Address::default(), &[&[0xEE; 5][..], i, &[0xEE; 3]].concat());
                        accounts.push(AccountMeta::new_readonly(STAGE, false));
                        [&[1][..], &5u32.to_le_bytes(), &(i.len() as u32).to_le_bytes()].concat()
                    };
                    now = both.call(&format!("{what}, item {n}"), note_out::ITEMS, &data, accounts, run)?;
                }
                Some(now)
            };
            let whole = read(&mut both, &format!("turn {turn}"), &begun, &items).unwrap_or_else(|| panic!("turn {turn}: refused by both"));
            assert!(NoteOut::read(whole.as_slice().try_into().unwrap()).unwrap().whole(), "turn {turn}");
            if shared {
                let count = begun.len() - record.len() + 9 * 32;
                for at in [count, count + 8, count + 8 + 32 * 32] {
                    let mut bad = begun.clone();
                    bad[at] ^= 1;
                    assert!(read(&mut both, "changed opening", &bad, &[]).is_none());
                }
            }
            for n in 0..40 {
                let (mut begun, mut items) = (begun.clone(), items.clone());
                let b = if n < 16 { &mut begun } else { let i = (rng.next_u64() % items.len() as u64) as usize; &mut items[i] };
                let byte = (rng.next_u64() % b.len() as u64) as usize;
                b[byte] ^= 1 << (rng.next_u64() % 8);
                match read(&mut both, &format!("turn {turn}, change {n} at byte {byte}"), &begun, &items) {
                    None => refused += 1,
                    Some(_) => taken += 1,
                }
            }
        }
        println!("of the changed, {refused} refused and {taken} taken by both; at most {:?} units a call", both.most);
        assert!(refused > 150);
    }

    /// A spend and a clearing proved for L1 are what the verifier's own code accepts, of their statements and no others.
    #[test]
    fn proofs_for_l1_are_what_its_verifier_accepts() {
        let profile = BinZkProfile::Everyday80;
        let key = l1_key(4);
        let owned = [note(NATIVE, 5_000_000, 1), note(NATIVE, 7_000_000, 2)];
        let s = Shielded::new(key, INST, NOTES, 9).shield(owned.iter().map(|o| o.note).collect(), 0, Opening { exits: vec![], keys: vec![NOTES] }, 9).unwrap().after;
        let mut took = Vec::new();
        let mut timed = |what: &'static str, t: std::time::Instant| took.push((what, t.elapsed().as_millis()));
        let intents: Vec<Intent> = owned.iter().enumerate().map(|(i, o)| {
            let offer = Offer { sell: false, amount: o.note.amount, least: 1, owner: o.note.owner_root, salt_in: [i as u8; 24], salt_out: [9; 24] };
            let t = std::time::Instant::now();
            let x = s.intend(o, offer, [3; 24], 20, profile, [i as u8; 32]).unwrap();
            timed("a spend proved", t);
            x
        }).collect();
        let pool = Pool { lamports: 1 << 40, tokens: 1 << 40, fees: 0, withheld: 0 };
        let terms = fission::Terms { fee: fission::Rate { parts: 30, cap: LIMIT }, transfer: fission::Rate { parts: 0, cap: 0 } };
        let c = clear(&key, &PoolKey { terms, asset: 7 }, &pool, &intents.iter().map(|x| x.offer).collect::<Vec<_>>(), 5_000).unwrap();
        let (after, moved) = s.swapped(&intents, &c, 10).unwrap();
        let mut st = LegStatement {
            tx: wide(&[6; 4]), key: wide(&NOTES), nonce: 3, slot: 10, before: wide(&s.commitment()), after: wide(&after.commitment()),
            deltas: vec![Delta { asset: NATIVE, delta: moved[0] }, Delta { asset: 7, delta: moved[1] }],
        };
        let t = std::time::Instant::now();
        let made = s.swap(&st, intents, &c, profile, [9; 32]).unwrap();
        timed("a clearing proved", t);
        let t = std::time::Instant::now();
        made.leg.verify(&INST, &st, &Book::default(), profile).unwrap();
        timed("the leg checked", t);
        println!("{took:?} ms; {:?} bytes", proof_bytes(&made.leg.op));
        let leg = made.leg.on_l1(&INST, &st, profile).unwrap();
        assert_eq!(leg.proofs.iter().map(|p| p.vk_digest).collect::<Vec<_>>(), [SPEND_KEY_SBF, SPEND_KEY_SBF, CLEAR_KEY_SBF]);
        on_chain(&leg, &st, 1_300_000).unwrap();
        // The clearing is of what the leg moves.
        let Op::Swap(swap) = &made.leg.op else { panic!("a swap") };
        let mut other = made.leg.clone();
        other.op = Op::Swap(Box::new(Swap { back: [1; 32], ..(**swap).clone() }));
        assert!(other.verify(&INST, &st, &Book::default(), profile).is_err());
        st.nonce += 1;
        assert!(on_chain(&leg, &st, 1_300_000).is_ok(), "the number of an update is in the claim that L1 writes down, and is nobody's to prove");
    }

    /// Start from an authenticated waiting table. Check collection with a real
    /// owner proof, then compare the host claim reader against the engine.
    #[test]
    fn l1_collects_one_waiting_escrow_and_preserves_the_rest() {
        use super::super::flow_curve::FlowOrderSpec;
        use super::super::flow_keeper::{FlowLadder, FlowPayee, GRAINS};
        let profile = BinZkProfile::Everyday80;
        let key = l1_key(4);
        let venue = flow_venue(&key);
        let ladder = FlowLadder { base: 10, step: 1, size: 7 };
        let clear = FlowClear::new(&ladder, 60, GRAINS / 2, GRAINS).unwrap();
        let owner = note(NATIVE, 500000, 11).note.owner_root;
        let col = ladder.collateral(FlowSide::Buy, 70).unwrap();
        let cap = KeeperFillCap {
            venue_id: venue,
            spec: FlowOrderSpec { side: FlowSide::Buy, lot_qty: 2, limit_tick: 70 },
            collateral_per_lot: col,
            amount: 2 * col,
            owner,
            salt: [0x30; 24],
            to: FlowPayee { money_owner: owner, goods_owner: owner, salt: [0x20; 24] },
        };
        let terms = SelfTerms { venue, money: note_asset(NATIVE), goods: note_asset(7), clear };
        let mut s = Shielded::new(key, INST, NOTES, 9);
        let binding = flow_self_settle_binding(&s.scope());
        let ([escrow_cm, m, g], amounts, proof) = terms.prove_for(&cap, &binding, profile, [3; 32], true).unwrap();
        let request = FlowSelfSettle { escrow_cm, notes: [m, g], amounts, proof, salt: [4; 4] };
        let req = FlowSelfSettle::from_bytes(&request.to_bytes()).unwrap();
        assert!(escrow_cm[0] > 0 && escrow_cm[0] < 255);
        for (left, right) in [(0u32, 0u32), (0, 1), (7, 0), (13, 300)] {
            let mut waiting = BTreeMap::from([(escrow_cm, clear)]);
            for (n, first) in [(left, 0), (right, 255)] {
                for i in 1..=n {
                    let mut cm = [first; 32];
                    cm[28..].copy_from_slice(&i.to_be_bytes());
                    waiting.insert(cm, clear);
                }
            }
            s.restore_pending(waiting.clone());
            assert!(s.view.pending_shown(&escrow_cm).is_some());
            let made = s.self_settled(req.clone(), 17).unwrap();
            let st = state(&made, s.commitment(), 17);
            made.leg.verify(&INST, &st, &Book::default(), profile).unwrap();
            assert_replay(&s, &made, 17);
            waiting.remove(&escrow_cm);
            assert_eq!(made.after.pending(), &waiting);
            assert!(made.after.view.pending_shown(&escrow_cm).is_none());
            assert!(made.after.self_settled(req.clone(), 18).is_err());
            let leg = made.leg.on_l1(&INST, &st, profile).unwrap();
            assert_eq!(leg.proofs[0].vk_digest, on_l1::SELF_KEY_SBF);
            let (mut w, calls) = on_chain(&leg, &st, 1_300_000).unwrap();
            let h = claim_run::split(slice(&mut w)).unwrap().0;
            assert_eq!(h.claims, claim(&key, &st));
            assert_eq!(h.phase, claim_run::IDLE);
            eprintln!("collection left={left} right={right} op={} space={} host_calls={calls}", leg.op.len(), leg.space());
            if right == 300 {
                assert!(calls > 1);
            }
            let mut stale = st.clone();
            stale.before = st.after;
            assert!(on_chain(&leg, &stale, 1_300_000).is_err());
            if left == 0 && right == 0 {
                // Full waiting tree, removing the very last entry. Its prefix
                // consists of 24 complete subtrees. Compute both roots by the
                // ordinary rightmost path, without allocating 16M leaves.
                use dsig_field::keccak::hash_node;
                use super::super::shielded_note::{PENDING_DEPTH, pending_leaf};
                let mut full = leg.clone();
                full.op.truncate(full.op.len() - 4);
                full.op.extend(((1u32 << PENDING_DEPTH) - 1).to_le_bytes());
                let mut before = pending_leaf(&escrow_cm, &clear.to_bytes());
                let mut after = [0; 50];
                for level in 0..PENDING_DEPTH {
                    let left = [level as u8 + 1; 50];
                    full.op.extend(left);
                    before = hash_node(&left, &before);
                    after = hash_node(&left, &after);
                }
                let with = |v: &View, root: &Digest| {
                    let growing = digest50(b"solana-squared.flow-pending/v2", &[&v.flow_pending_base(), root]);
                    wide(&short(&digest50(b"solana-squared.shielded/v3", &[&growing, v.anchors.as_flattened(), &v.nullifiers.commitment()])))
                };
                let mut last = st.clone();
                last.before = with(&s.view, &before);
                last.after = with(&made.after.view, &after);
                let (mut w, _) = on_chain(&full, &last, 700_000).unwrap();
                assert_eq!(claim_run::split(slice(&mut w)).unwrap().0.claims, claim(&key, &last));
                full.op.extend([1; 50]);
                assert!(on_chain(&full, &last, 700_000).is_err());
            }
            let mut bad = leg.clone();
            bad.proofs[0].vk_digest[0] ^= 1;
            assert!(on_chain(&bad, &st, 1_300_000).is_err());
            let at = dsig_solana_wire::note_out::KEY + 1;
            for i in [at, at + 32, at + 64, at + 96, at + 128, at + 161, leg.op.len() - 1] {
                let mut bad = leg.clone();
                bad.op[i] ^= 1;
                assert!(on_chain(&bad, &st, 1_300_000).is_err(), "accepted change at {i}");
            }
            let mut padded = leg.clone();
            padded.op.extend([0; 50]);
            assert!(on_chain(&padded, &st, 1_300_000).is_err());
            let other = s.shield(vec![note(NATIVE, 200, 41).note], 3, Opening { exits: vec![], keys: vec![NOTES] }, 10).unwrap();
            let st = state(&other, s.commitment(), 10);
            let mut carried = other.leg.on_l1(&INST, &st, profile).unwrap();
            on_chain(&carried, &st, 1_300_000).unwrap();
            *carried.op.last_mut().unwrap() ^= 1;
            assert!(on_chain(&carried, &st, 1_300_000).is_err());
        }
    }

    /// A flow-curve leg proved for L1 (both exact internal cross and residual pool cross) is accepted by the engine and by `claim_run::shielded`, producing the same claim digest; tampered proofs, amounts, or keys are refused.
    #[test]
    fn l1_follows_a_flow_leg_as_the_engine_does() {
        use super::super::flow_curve::FlowOrderSpec;
        use super::super::flow_keeper::{FlowLadder, FlowPayee, GRAINS};

        let profile = BinZkProfile::Everyday80;
        let key = l1_key(4);
        let venue = flow_venue(&key);
        let ladder = FlowLadder { base: 10, step: 1, size: 7 };
        let (money_id, goods_id) = (note_asset(NATIVE), note_asset(7));

        use FlowSide::{Buy, Sell};
        let run_case = |specs: &[(FlowSide, u64)], expect_pool: bool| {
            let buy_lots = |orders: &[(FlowSide, u64)]| orders.iter().filter(|o| o.0 == Buy).map(|o| o.1).sum::<u64>();
            let sell_lots = specs.iter().filter(|o| o.0 == Sell).map(|o| o.1).sum::<u64>();
            let owned: Vec<_> = specs.iter().enumerate().map(|(i, &(side, _))| {
                note(if side == Buy { NATIVE } else { 7 }, 1_000_000, 11 + i as u64)
            }).collect();
            let s = Shielded::new(key, INST, NOTES, 9)
                .shield(owned.iter().map(|o| o.note).collect(), 0, Opening { exits: vec![], keys: vec![NOTES] }, 9)
                .unwrap()
                .after;
            let (caps, orders): (Vec<_>, Vec<_>) = specs.iter().enumerate().map(|(i, &(side, lot_qty))| {
                let limit_tick = if side == Buy { 70 } else { 50 };
                let col = ladder.collateral(side, limit_tick).unwrap();
                let amount = lot_qty * col;
                let o = &owned[i];
                let payee = FlowPayee { money_owner: o.note.owner_root, goods_owner: o.note.owner_root, salt: [0x20 + i as u8; 24] };
                let cap = KeeperFillCap {
                    venue_id: venue,
                    spec: FlowOrderSpec { side, lot_qty, limit_tick },
                    collateral_per_lot: col,
                    amount,
                    owner: o.note.owner_root,
                    salt: [0x30 + i as u8; 24],
                    to: payee,
                };
                let escrow = cap.escrow(&money_id, &goods_id);
                let fee = cap.fee_note(&escrow).unwrap();
                let change = DrgPool5Note::standard(o.note.asset_id, o.note.amount - amount - fee.amount, o.note.owner_root, [0x40 + i as u8; 24]);
                let ct_digest = [0x90 + i as u8; 32];
                let fs = s.escrow(o, [escrow, change, fee], 20, ct_digest, profile, [0x50 + i as u8; 32]).unwrap();
                (cap, fs)
            }).unzip();
            let clear = FlowClear::new(&ladder, 60, GRAINS, GRAINS).unwrap();
            let bought = buy_lots(specs) * GRAINS;
            let sold = sell_lots * GRAINS;
            let ask = flow_ask(&clear, bought.into(), sold.into()).unwrap();
            assert_eq!(ask.is_some(), expect_pool);
            let pool_paid = ask.map(|a| {
                let mut pool = POOL;
                pool.take(&TERMS, &a).expect("pool fills residual").0
            });
            let paid = FlowPaid::prove(&key, &s.scope(), clear, &caps, pool_paid, profile, [0x61; 32]).unwrap();
            let fees: Vec<_> = specs.chunks(FLOW_RUN_L1).map(|run| buy_lots(run) * super::super::flow_keeper::CLEARING_FEE).collect();
            assert_eq!(paid.runs.iter().map(|r| r.2).collect::<Vec<_>>(), fees);
            assert!(paid.runs.iter().all(|r| matches!(r.1, Proven::OnL1(_))));
            // Wire round-trip preserves L1 FlowPaid.
            let rt = FlowPaid::from_bytes(&paid.to_bytes()).expect("FlowPaid round-trips");
            assert_eq!((&rt.clear, &rt.notes, &rt.pool_paid, rt.runs.len()), (&paid.clear, &paid.notes, &paid.pool_paid, fees.len()));
            let batch = FlowBatch { orders, waiting: Vec::new(), paid };
            let fee = fees.iter().sum::<u64>();
            assert_eq!(batch.paid.charged().unwrap(), fee);
            assert_eq!(rt.charged().unwrap(), fee);
            let fee_cm = batch.orders[0].spend.made[2];
            let mut changed = batch.clone();
            changed.orders[0].spend.made[2][0] ^= 1;
            assert!(changed.check(&key, &s.scope(), profile, None).is_err());
            let mut underpaid = batch.clone();
            underpaid.paid.runs[0].2 = 0;
            assert!(underpaid.check(&key, &s.scope(), profile, None).is_err());
            let mut deferred = batch.clone();
            let waiting = deferred.orders.remove(0);
            deferred.paid.waiting_escrows.push(waiting.spend.made[0]);
            deferred.waiting.push(waiting);
            deferred.paid.notes.remove(0);
            deferred.paid.amounts.remove(0);
            deferred.paid.runs.truncate(deferred.orders.len().div_ceil(FLOW_RUN_L1));
            // A deferred buy cannot lose its third output while the fee goes uncollected.
            assert_eq!(deferred.check(&key, &s.scope(), profile, None).unwrap_err(),
                "Solana follows this account's legs, and reads no order that waits");
            let made = s.flowed(batch, 10, None).unwrap();
            assert_replay(&s, &made, 10);
            let st = LegStatement {
                tx: wide(&[6; 4]),
                key: wide(&NOTES),
                nonce: 3,
                slot: 10,
                before: wide(&s.commitment()),
                after: wide(&made.after.commitment()),
                deltas: vec![Delta { asset: NATIVE, delta: made.moved[0] }, Delta { asset: 7, delta: made.moved[1] }],
            };
            made.leg.verify(&INST, &st, &Book::default(), profile).unwrap();
            let leg = made.leg.on_l1(&INST, &st, profile).unwrap();
            assert_eq!(leg.proofs.len(), specs.len() + fees.len());
            let (spends, runs) = leg.proofs.split_at(specs.len());
            assert!(spends.iter().all(|p| p.vk_digest == SPEND_KEY_SBF));
            assert!(runs.iter().all(|p| p.vk_digest == FLOW_KEY_SBF));
            let (mut w, _calls) = on_chain(&leg, &st, 1_300_000).unwrap();
            let h = claim_run::split(slice(&mut w)).unwrap().0;
            assert_eq!(h.claims, claim(&key, &st));
            if let Some((a, p)) = ask.zip(pool_paid) {
                assert_eq!(h.phase, claim_run::ORDERED);
                let paired = on_l1::residual_tx(short(&key.pool), NOTES, key.asset, st.slot, st.nonce);
                let home = on_l1::residual_home(short(&key.pool), key.asset);
                assert_eq!(paired, tx_of(&on_l1::residual_salt(st.slot, st.nonce), &[], [NOTES, home].into_iter()));
                for (tx, phase) in [(paired, claim_run::IDLE),
                    (on_l1::residual_tx(short(&key.pool), NOTES, key.asset, st.slot + 1, st.nonce), claim_run::ORDERED),
                    (on_l1::residual_tx(short(&key.pool), NOTES, key.asset, st.slot, st.nonce + 1), claim_run::ORDERED)] {
                    let linked = LegStatement { tx: wide(&tx), ..st.clone() };
                    let call = made.leg.on_l1(&INST, &linked, profile).unwrap();
                    let (mut data, _) = on_chain(&call, &linked, 1_300_000).unwrap();
                    let head = claim_run::split(slice(&mut data)).unwrap().0;
                    assert_eq!(head.claims, claim(&key, &linked));
                    assert_eq!(head.phase, phase);
                }
                on_l1::pool(h, &pools_leg(a, p)).unwrap();
            }
            assert_eq!(h.phase, claim_run::IDLE);

            // Hold the verified stages fixed. The vault must rebuild
            // their public inputs from the spend and the run on the wire.
            let mut changed = leg.clone();
            let pos = changed.op.windows(32).position(|w| w == fee_cm).unwrap();
            changed.op[pos] ^= 1;
            assert!(on_chain(&changed, &st, 1_300_000).is_err());
            let mut changed = leg.clone();
            let last = changed.op.len() - 8;
            assert_eq!(&changed.op[last..], &fees.last().unwrap().to_le_bytes());
            changed.op[last] ^= 1;
            assert!(on_chain(&changed, &st, 1_300_000).is_err());

            // Tampered settlement VK digest or tampered delta is refused by L1.
            let mut bad_vk = leg.clone();
            bad_vk.proofs[specs.len()].vk_digest[0] ^= 1;
            assert!(on_chain(&bad_vk, &st, 1_300_000).is_err());
            let mut bad_st = st.clone();
            bad_st.deltas[0].delta += 1;
            assert!(on_chain(&leg, &bad_st, 1_300_000).is_err());
        };

        // Balanced match (no pool order) and imbalanced match (residual crossed against CPMM pool).
        run_case(&[(Buy, 2), (Sell, 2)], false);
        run_case(&[(Buy, 3), (Sell, 2)], true);
        // Two distinct charges. The check on the last eight bytes must hit the second run.
        run_case(&[(Buy, 1), (Sell, 2), (Buy, 1), (Sell, 3), (Buy, 3)], false);
    }

    /// An `8-to-1` `Op::Consolidate` leg merges 3 diversified notes (distinct guardian roots, shared spend key)
    /// into 1 fresh standard note with zero balance leaving the pool, rejects tampered output commitments,
    /// and rejects double-spending any of the 3 burned nullifiers.
    #[test]
    fn consolidate_leg_merges_diversified_notes_and_rejects_replay() {
        let profile = BinZkProfile::Everyday80;
        let key = ShieldedKey { asset: 7, pool: wide(&[4, 4, 4, 4]), slack: [1 << 12; 2], floor: 1_000, epoch_slots: 4, out: None };
        let sk = [0x44; 32];
        let mk = |amount: u64, g: u8, s: u8| {
            let guard = [g; 32];
            Owned {
                note: DrgPool5Note::standard(note_asset(NATIVE), amount, owner_of(&sk, &guard), [s; 24]),
                key: sk,
                guard,
            }
        };
        let owned = [mk(300_000, 0x11, 1), mk(450_000, 0x22, 2), mk(250_000, 0x33, 3)];
        let s = Shielded::new(key, INST, NOTES, 9)
            .shield(owned.iter().map(|o| o.note).collect(), 0, Opening { exits: vec![], keys: vec![NOTES] }, 9)
            .unwrap()
            .after;
        let out_guard = [0x99; 32];
        let out_salt = [0xAA; 24];
        let salt = [7, 8, 9, 10];
        let made = s.consolidate(&[&owned[0], &owned[1], &owned[2]], out_guard, out_salt, salt, 10, profile, [0x55; 32]).unwrap();
        assert_replay(&s, &made, 10);
        assert_eq!(made.moved, [0, 0]);
        let st = state(&made, s.commitment(), 10);
        made.leg.verify(&INST, &st, &Book::default(), profile).unwrap();

        let expected_out = DrgPool5Note::standard(note_asset(NATIVE), 1_000_000, owner_of(&sk, &out_guard), out_salt);
        assert!(made.after.find(&expected_out.commitment()).is_some());
        // Tampering with out_cm fails proof verification.
        let Op::Consolidate { consolidation, salt: c_salt } = &made.leg.op else { panic!("expected Op::Consolidate") };
        let mut tampered = (**consolidation).clone();
        tampered.out_cm[0] ^= 1;
        let mut bad_leg = made.leg.clone();
        bad_leg.op = Op::Consolidate { consolidation: Box::new(tampered), salt: *c_salt };
        assert!(bad_leg.verify(&INST, &st, &Book::default(), profile).is_err());

        // Replaying the consolidation on `made.after` fails because all 3 nullifiers are spent.
        assert!(made.after.consolidated((**consolidation).clone(), [11, 12, 13, 14], 11).is_err());
    }

    /// Fault 8 regression + 10-year / quiet-network / depth-doubling measurement:
    /// - A note spent at year 10 (after 400,000 completely quiet epochs) takes the exact same
    ///   Solana claims bytes, `CLAIMS_WRITE` calls, `CLAIMS_NOTES_GO` calls, and frozen-vault
    ///   `NoteOut` bytes as on day 1, with `leg.ended == 0` (zero quiet-network catchup).
    /// - Filling the depth-16 tree to capacity (`next = 65,536`) and spending one more note
    ///   triggers an automatic `O(1)` `depth 16 -> 17` growth inside `Shielded`, `claim_run::shielded`,
    ///   and `note_out::NoteOut`, with both Rust and Lean SBF vaults agreeing on every call.
    #[test]
    fn global_nullifiers_live_ten_years_and_double_depth_on_l1() {
        let key = ShieldedKey { epoch_slots: 2_048, ..l1_key(2_048) };
        let profile = BinZkProfile::Everyday80;
        let base = Shielded::new(key, INST, NOTES, 0);
        let mk_note = |amount: u64, n: u64| {
            let (k, g) = (bytes(&[n, 1, 2, 3]), bytes(&[n, 4, 5, 6]));
            let salt = bytes(&[n, 7, 8, 9])[..24].try_into().unwrap();
            Owned { note: DrgPool5Note::standard(note_asset(NATIVE), amount, owner_of(&k, &g), salt), key: k, guard: g }
        };
        let n0 = mk_note(10_000_000, 1);
        let n1 = mk_note(10_000_000, 2);
        let n2 = mk_note(10_000_000, 3);
        let s0 = base.shield(vec![n0.note, n1.note, n2.note], 1, Opening { exits: vec![], keys: vec![[9; 4], NOTES] }, 0).unwrap().after;

        let fake_spend = |s: &Shielded, o: &Owned, tag: u8| {
            let nf0 = s.nullifier(o).unwrap();
            let nf1 = owner_of(&nf0, &[tag; 32]);
            Spend { anchor: *s.anchors().last().unwrap(), nullifiers: [nf0, nf1], made: [[tag; 32], [tag + 1; 32], [tag + 2; 32]], proof: Proven::OnL1(b"SLAB".to_vec()) }
        };
        let write_calls = |leg: &OnL1| leg.writes().iter().map(|(_, b)| b.len().div_ceil(3_400)).sum::<usize>();

        // 1. Day 1 (epoch 0, depth 16)
        let sp0 = fake_spend(&s0, &n0, 1);
        let ex0 = s0.exited(sp0, [7; 4], 1_000_000, 1_000, [5; 4], 0).unwrap();
        let st0 = state(&ex0, s0.commitment(), 0);
        let l0 = ex0.leg.on_l1(&INST, &st0, profile).unwrap();
        let (_, go0) = on_chain(&l0, &st0, 1_300_000).unwrap();
        let space0 = claim_run::space(0, 0, l0.space(), 0);
        let writes0 = write_calls(&l0);
        let clear0 = s0.l1_clearing_bytes(0).unwrap();
        let note_out0: usize = s0.shown_unspent(&fake_spend(&s0, &n0, 1).nullifiers).unwrap().iter().map(Vec::len).sum();
        assert_eq!(l0.ended, 0);

        // 2. Year 10 after 400,000 completely quiet epochs (slot = 400_000 * 2_048)
        let slot_10y = 400_000u64 * 2_048;
        let quiet_shield = s0.shield(vec![mk_note(1_000_000, 4).note], 2, Opening { exits: vec![], keys: vec![[9; 4], NOTES] }, slot_10y).unwrap();
        let quiet_st = state(&quiet_shield, s0.commitment(), slot_10y);
        let quiet_l1 = quiet_shield.leg.on_l1(&INST, &quiet_st, profile).unwrap();
        assert_eq!(quiet_l1.ended, 0, "400,000 quiet epochs must add 0 catchup bytes");
        let (_, go_quiet) = on_chain(&quiet_l1, &quiet_st, 1_300_000).unwrap();

        let sp10 = fake_spend(&s0, &n0, 1);
        let ex10 = s0.exited(sp10.clone(), [7; 4], 1_000_000, 1_000, [5; 4], slot_10y).unwrap();
        let st10 = state(&ex10, s0.commitment(), slot_10y);
        let l10 = ex10.leg.on_l1(&INST, &st10, profile).unwrap();
        let (_, go10) = on_chain(&l10, &st10, 1_300_000).unwrap();
        let space10 = claim_run::space(0, 0, l10.space(), 0);
        let writes10 = write_calls(&l10);
        let clear10 = s0.l1_clearing_bytes(slot_10y).unwrap();
        let note_out10: usize = s0.shown_unspent(&sp10.nullifiers).unwrap().iter().map(Vec::len).sum();

        assert_eq!((space10, writes10, go10, l10.ended), (space0, writes0, go0, 0));
        assert_eq!(clear10, clear0);
        assert_eq!(note_out10, note_out0);
        // Replay after 10 years is rejected.
        assert!(ex10.after.exited(sp10, [7; 4], 1_000_000, 1_000, [6; 4], slot_10y + 1).is_err());

        // 3. Real depth 16 -> 17 auto-doubling at next == 65,536 on L1 claims + NoteOut,
        //    plus planted defect check: wrongly growing via hash_node(root, root) is refused on L1!
        let mut full = s0.clone();
        full.archival.as_mut().unwrap().archive = global_nullifiers::GlobalArchive::from_count_for_test(16, NULLIFIER_MAX_DEPTH, 1u64 << 16);
        {
            let root = full.archive().root();
            let v = Arc::make_mut(&mut full.view);
            v.nullifiers = global_nullifiers::GlobalVerifier::from_bytes(&[
                &(16u64).to_le_bytes()[..],
                &root,
                &(1u64 << 16).to_le_bytes(),
            ].concat()).unwrap();
        }
        assert_eq!((full.nullifiers().depth(), full.nullifiers().next()), (16, 65_536));
        let sp_grow = fake_spend(&full, &n1, 10);
        let ex_grow = full.exited(sp_grow.clone(), [7; 4], 1_000_000, 1_000, [8; 4], slot_10y).unwrap();
        assert_eq!((ex_grow.after.nullifiers().depth(), ex_grow.after.nullifiers().next()), (17, 65_538));
        let st_grow = state(&ex_grow, full.commitment(), slot_10y);
        let l_grow = ex_grow.leg.on_l1(&INST, &st_grow, profile).unwrap();
        let (mut w_grow, go_grow) = on_chain(&l_grow, &st_grow, 1_300_000).unwrap();
        assert_eq!(claim_run::split(slice(&mut w_grow)).unwrap().0.claims, claim(&key, &st_grow));

        // Planted defect on L1 claim_run::shielded: replace pre-state with a wrongly-grown
        // (depth=17, root=hash_node(pre_root, pre_root), next=65536) and verify L1 refuses the honest witness!
        let mut bad_full = full.clone();
        let wrong_root = dsig_field::keccak::hash_node(&full.archive().root(), &full.archive().root());
        {
            let v = Arc::make_mut(&mut bad_full.view);
            v.nullifiers = global_nullifiers::GlobalVerifier::from_bytes(&[
                &(17u64).to_le_bytes()[..],
                &wrong_root,
                &(1u64 << 16).to_le_bytes(),
            ].concat()).unwrap();
        }
        let bad_st = LegStatement { before: wide(&bad_full.commitment()), ..st_grow.clone() };
        let mut bad_l1 = l_grow.clone();
        bad_l1.account = bad_full.view.l1_image().0;
        assert!(on_chain(&bad_l1, &bad_st, 1_300_000).is_err(), "L1 must refuse wrongly-grown hash(root, root) state");

        // Verify BOTH Rust SBF (`solana_squared_sbf.so`) AND Lean SBF (`vault_handlers.so`) accept
        // honest `depth 16 -> 17` growth identically AND refuse the planted `hash(root, root)` defect.
        let mut both = Vaults::new(("LEAN_VAULT_SO", "dsig-v2/crates/crossing-counter-sbf/artifacts/vault_handlers.so"));
        let stages_grow: Vec<Vec<u8>> = l_grow.proofs.iter().map(checked_stage).collect();
        let got_grow = both
            .leg("grow 16->17", &l_grow, &begun(&st_grow, &l_grow), &stages_grow, None, || 1_300_000)
            .expect("both Rust and Lean SBF vaults must accept honest 16->17 depth doubling");
        assert_eq!(got_grow, claim(&key, &st_grow));
        let grow_cu = both.most;
        assert!(
            both.leg("planted hash(root,root) grow", &bad_l1, &begun(&bad_st, &bad_l1), &stages_grow, None, || 1_300_000).is_none(),
            "both Rust and Lean SBF vaults must refuse planted hash(root, root) growth",
        );

        // Verify frozen NoteOut works at depth 17 on the grown tree for n2 (unspent) and rejects n1 (spent).
        let items_d17 = ex_grow.after.shown_unspent(&fake_spend(&ex_grow.after, &n2, 20).nullifiers).unwrap();
        assert_eq!(items_d17.len(), 2);
        assert_eq!(items_d17[0].len(), 52 + 32 * ex_grow.after.anchors().len() + 66);
        assert!(items_d17[0].len() <= note_out::STATE_LEN);
        assert_eq!(items_d17[1].len(), 2 * (8 + 100 + 50 * 17));
        assert!(ex_grow.after.shown_unspent(&sp_grow.nullifiers).is_err());

        println!(
            "GLOBAL NULLIFIER L1 MEASUREMENTS:\n  \
             day1 (ep=0, d=16):        exit space={space0} B, writes={writes0}, go={go0}, clear={clear0:?}, note_out={note_out0} B\n  \
             10y quiet (ep=400k, d=16): shield space={} B (ended={}), go={go_quiet}; exit space={space10} B, writes={writes10}, go={go10}, note_out={note_out10} B\n  \
             grow (next=65536, d=16->17): exit space={} B, writes={}, go={go_grow}, max_cu(rust,lean)={grow_cu:?}, note_out_d17={} B",
            claim_run::space(0, 0, quiet_l1.space(), 0),
            quiet_l1.ended,
            claim_run::space(0, 0, l_grow.space(), 0),
            write_calls(&l_grow),
            items_d17.iter().map(Vec::len).sum::<usize>(),
        );
    }

    /// M2 regression + benchmark: `exited()` with the old `Shielded` state held alive does NOT
    /// copy the nullifier tree (`O(depth)` persistent copy-on-write at 1k, 65,536, and 1,000,000).
    #[test]
    fn exited_does_not_copy_nullifier_tree_at_1k_65536_and_1m() {
        let key = ShieldedKey { epoch_slots: 2_048, ..l1_key(2_048) };
        let base = Shielded::new(key, INST, NOTES, 0);
        let mk_note = |amount: u64, n: u64| {
            let (k, g) = (bytes(&[n, 1, 2, 3]), bytes(&[n, 4, 5, 6]));
            let salt = bytes(&[n, 7, 8, 9])[..24].try_into().unwrap();
            Owned { note: DrgPool5Note::standard(note_asset(NATIVE), amount, owner_of(&k, &g), salt), key: k, guard: g }
        };
        let n0 = mk_note(10_000_000, 1);
        let s0 = base.shield(vec![n0.note], 1, Opening { exits: vec![], keys: vec![[9; 4], NOTES] }, 0).unwrap().after;
        let nf0 = s0.nullifier(&n0).unwrap();
        let nf1 = owner_of(&nf0, &[0x99; 32]);
        let sp = Spend { anchor: *s0.anchors().last().unwrap(), nullifiers: [nf0, nf1], made: [[1; 32], [2; 32], [3; 32]], proof: Proven::OnL1(b"SLAB".to_vec()) };

        let rss_kib = || -> Option<u64> {
            let s = std::fs::read_to_string("/proc/self/status").ok()?;
            s.lines()
                .find(|l| l.starts_with("VmRSS:"))
                .and_then(|l| l.split_whitespace().nth(1))
                .and_then(|n| n.parse::<u64>().ok())
        };
        for &(label, depth, count) in &[
            ("1,000", 16usize, 1_000u64),
            ("65,536 (16->17 grow)", 16usize, 65_536u64),
            ("1,000,000", 20usize, 1_000_000u64),
        ] {
            let t_build = std::time::Instant::now();
            let mut held_old = s0.clone();
            held_old.archival.as_mut().unwrap().archive = global_nullifiers::GlobalArchive::from_count_for_test(depth, NULLIFIER_MAX_DEPTH, count);
            {
                let root = held_old.archive().root();
                let v = Arc::make_mut(&mut held_old.view);
                v.nullifiers = global_nullifiers::GlobalVerifier::from_bytes(&[
                    &(depth as u64).to_le_bytes()[..],
                    &root,
                    &count.to_le_bytes(),
                ].concat()).unwrap();
            }
            let build_ms = t_build.elapsed().as_millis();

            // Hold `held_old` alive across `exited()` to force copy-on-write (not in-place mutation).
            let rss_before = rss_kib();
            let t0 = std::time::Instant::now();
            let made = held_old.exited(sp.clone(), [7; 4], 1_000_000, 1_000, [5; 4], 100).unwrap();
            let elapsed = t0.elapsed();
            let rss_after = rss_kib();
            let rss_delta = rss_before.zip(rss_after).map(|(b, a)| a.saturating_sub(b));
            assert_eq!(held_old.nullifiers().next(), count, "old state must stay untouched");
            assert_eq!(made.after.nullifiers().next(), count + 2);
            let expected_depth = if count == (1u64 << depth) { depth + 1 } else { depth };
            assert_eq!(made.after.nullifiers().depth(), expected_depth);
            println!(
                "M2 persistent tree exited() @ next={label:20} (depth={depth}->{expected_depth}): {:?} (build {build_ms} ms, rss_delta_kib={rss_delta:?})",
                elapsed,
            );
            assert!(elapsed.as_millis() < 250, "exited() at {label} took {:?} — tree was copied?", elapsed);
            #[cfg(target_os = "linux")]
            {
                let delta = rss_delta.expect("Linux /proc/self/status must report VmRSS");
                // Copying a 1M-leaf dense tree + AVL index adds >100 MiB of RSS; persistent CoW
                // allocates O(depth) path nodes (a few KiB, well under 8 MiB even with slab growth).
                assert!(
                    delta < 8 * 1024,
                    "exited() at {label} grew VmRSS by {delta} KiB — persistent CoW should not copy the tree",
                );
            }
        }
    }

    /// Focused coverage for `Shielded::extend_history`: replays commitments, anchors, and spends
    /// across arbitrary quiet epoch jumps and across a real `16 -> 17` tree growth boundary,
    /// matches live `Shielded` commitments identically, and rejects backwards epochs, duplicates,
    /// or oversized anchor windows.
    #[test]
    fn extend_history_replays_quiet_epochs_growth_and_rejects_backwards_epochs() {
        let key = ShieldedKey { epoch_slots: 2_048, ..l1_key(2_048) };
        let n0 = note(NATIVE, 10_000_000, 101);
        let n1 = note(NATIVE, 20_000_000, 102);

        // 1. Live shield + spend across a 10-year quiet epoch jump (slot 0 -> epoch 400_000).
        let live0 = Shielded::new(key, INST, NOTES, 0)
            .shield(vec![n0.note], 1, Opening { exits: vec![], keys: vec![[9; 4], NOTES] }, 0)
            .unwrap()
            .after;
        let nf0 = live0.nullifier(&n0).unwrap();
        let nf1 = owner_of(&nf0, &[0x71; 32]);
        let sp0 = Spend { anchor: *live0.anchors().last().unwrap(), nullifiers: [nf0, nf1], made: [[1; 32], [2; 32], [3; 32]], proof: Proven::OnL1(b"SLAB".to_vec()) };
        let quiet_slot = 400_000u64 * key.epoch_slots;
        let live1 = live0.exited(sp0, [7; 4], 1_000_000, 1_000, [5; 4], quiet_slot).unwrap().after;

        let replayed1 = Shielded::restore(
            key,
            INST,
            NOTES,
            0,
            &[n0.note.commitment(), [1; 32], [2; 32], [3; 32]],
            live1.anchors().to_vec(),
            &[(nf0, 400_000), (nf1, 400_000)],
            400_000,
        ).unwrap();
        assert_eq!(replayed1.commitment(), live1.commitment());
        assert_eq!(replayed1.first_epoch(), 0);
        assert_eq!(replayed1.epoch(), 400_000);
        assert_eq!(replayed1.nullifiers().depth(), NULLIFIER_START_DEPTH);
        assert_eq!(replayed1.nullifiers().next(), 3);

        // 2. Incremental extend_history across another quiet gap (400_000 -> 400_050) with new note + spend.
        let live2 = live1
            .shield(vec![n1.note], 1, Opening { exits: vec![], keys: vec![[9; 4], NOTES] }, quiet_slot + 10 * key.epoch_slots)
            .unwrap()
            .after;
        let nf2 = live2.nullifier(&n1).unwrap();
        let nf3 = owner_of(&nf2, &[0x72; 32]);
        let sp1 = Spend { anchor: *live2.anchors().last().unwrap(), nullifiers: [nf2, nf3], made: [[4; 32], [5; 32], [6; 32]], proof: Proven::OnL1(b"SLAB".to_vec()) };
        let live3 = live2.exited(sp1, [8; 4], 2_000_000, 1_000, [6; 4], quiet_slot + 50 * key.epoch_slots).unwrap().after;

        let replayed3 = replayed1.clone().extend_history(
            &[n1.note.commitment(), [4; 32], [5; 32], [6; 32]],
            live3.anchors().to_vec(),
            &[(nf2, 400_050), (nf3, 400_050)],
            400_050,
        ).unwrap();
        assert_eq!(replayed3.commitment(), live3.commitment());
        assert_eq!(replayed3.epoch(), 400_050);
        assert_eq!(replayed3.nullifiers().next(), 5);
        let fresh = [0xEF; 32];
        let open = replayed3.archive().open(&fresh).unwrap();
        live3.nullifiers().accept_opened(&fresh, &open).unwrap();

        // 3. Growth across the 2^16 boundary via extend_history.
        let mut at_boundary = live0.clone();
        at_boundary.archival.as_mut().unwrap().archive = global_nullifiers::GlobalArchive::from_count_for_test(16, NULLIFIER_MAX_DEPTH, 65_536);
        {
            let root = at_boundary.archive().root();
            let v = Arc::make_mut(&mut at_boundary.view);
            v.nullifiers = global_nullifiers::GlobalVerifier::from_bytes(&[
                &16u64.to_le_bytes()[..],
                &root,
                &65_536u64.to_le_bytes(),
            ].concat()).unwrap();
        }
        let grow_nf0 = [0xD1; 32];
        let grow_nf1 = [0xD2; 32];
        let grown = at_boundary.clone().extend_history(
            &[],
            at_boundary.anchors().to_vec(),
            &[(grow_nf0, 12), (grow_nf1, 12)],
            25,
        ).unwrap();
        assert_eq!(grown.nullifiers().depth(), 17);
        assert_eq!(grown.nullifiers().next(), 65_538);
        assert_eq!(grown.epoch(), 25);
        let open17 = grown.archive().open(&fresh).unwrap();
        assert_eq!(open17.siblings.len(), 17);
        grown.nullifiers().accept_opened(&fresh, &open17).unwrap();

        // 4. Negative guards: backwards spend epoch, final epoch < cur_epoch, duplicate nullifier, excess anchors.
        let err_back_spend = replayed3.clone().extend_history(&[], live3.anchors().to_vec(), &[([0xC1; 32], 400_049)], 400_050).unwrap_err();
        assert!(err_back_spend.contains("non-decreasing"), "got: {err_back_spend}");
        let err_back_final = replayed3.clone().extend_history(&[], live3.anchors().to_vec(), &[], 400_049).unwrap_err();
        assert!(err_back_final.contains("precedes"), "got: {err_back_final}");
        assert!(replayed3.clone().extend_history(&[], live3.anchors().to_vec(), &[(nf0, 400_050)], 400_050).is_err());
        let too_many_anchors = vec![[0u8; 32]; ANCHORS + 1];
        assert!(replayed3.extend_history(&[], too_many_anchors, &[], 400_050).is_err());
    }

    /// M3 regression: under the global tree, a dishonest server can shift a nullifier across an
    /// epoch border without changing the global commitment; when an honest server later answers
    /// from `closed_epoch`, cached `absorb` fails, the wallet drops its cache and re-syncs from
    /// `first_epoch`, recovering cleanly.
    #[test]
    fn a_wallet_recovers_after_a_server_shifts_an_epoch_border() {
        let mut s = account();
        let mut honest_epochs: Vec<Vec<Hash>> = Vec::new();
        for e in 0..4u64 {
            let nfs: Vec<Hash> = (0..2).map(|k| [0x60 + (2 * e + k) as u8; 32]).collect();
            s = spent(&s, &nfs, e * 2);
            honest_epochs.push(nfs);
        }
        let state_e3 = View::nullifiers_of(&s.shown(), &s.commitment()).unwrap();

        let mut shifted = honest_epochs.clone();
        let moved = shifted[2].pop().unwrap();
        shifted[3].insert(0, moved);

        let mut wallet = global_nullifiers::GlobalSync::starting(0);
        wallet.absorb(&shifted, &state_e3).unwrap();
        assert_eq!(wallet.from(), 3);

        let nf_e4 = [0x99u8; 32];
        s = spent(&s, &[nf_e4], 4 * 2);
        honest_epochs.push(vec![nf_e4]);
        let state_e4 = View::nullifiers_of(&s.shown(), &s.commitment()).unwrap();

        assert!(wallet.absorb(&honest_epochs[3..], &state_e4).is_err());

        let mut recovered = global_nullifiers::GlobalSync::starting(0);
        recovered.absorb(&honest_epochs, &state_e4).unwrap();
        assert_eq!(recovered.from(), 4);
        assert!(honest_epochs.iter().flatten().all(|nf| !recovered.has_history_for_key(nf)));
        let fresh = [0xAA; 32];
        assert!(recovered.has_history_for_key(&fresh));
        let open = recovered.history(&fresh).unwrap();
        s.nullifiers().accept_opened(&fresh, &open).unwrap();
    }

    /// Two-input `Op::Renew` (`Shielded::merge_two`) merges fragmented notes over the existing L1
    /// `Body::Renew` (`SPEND_KEY_SBF`, opcode 2) verifier with zero L1 change, supports cascading
    /// merges, rejects replay and tampering, while raw 8-to-1 `consolidate` is explicitly refused on L1.
    #[test]
    fn renew_merge_two_settles_on_l1_and_rejects_replay_and_invalid() {
        let profile = BinZkProfile::Everyday80;
        let key = l1_key(4);
        let sk = [0x44; 32];
        let mk = |asset: Asset, amount: u64, g: u8, s: u8| {
            let guard = [g; 32];
            Owned {
                note: DrgPool5Note::standard(note_asset(asset), amount, owner_of(&sk, &guard), [s; 24]),
                key: sk,
                guard,
            }
        };
        let owned = [mk(NATIVE, 300_000, 0x11, 1), mk(NATIVE, 450_000, 0x22, 2), mk(NATIVE, 250_000, 0x33, 3)];
        let other_asset = mk(7, 100_000, 0x44, 4);
        let s = Shielded::new(key, INST, NOTES, 9)
            .shield(
                owned.iter().chain([&other_asset]).map(|o| o.note).collect(),
                0,
                Opening { exits: vec![], keys: vec![NOTES] },
                9,
            )
            .unwrap()
            .after;

        // Raw 8-to-1 consolidation is explicitly refused on L1 proof vaults.
        let err = s
            .consolidate(&[&owned[0], &owned[1]], [0x99; 32], [0xAA; 24], [7, 8, 9, 10], 10, profile, [0x55; 32])
            .err()
            .expect("8-to-1 consolidate must be refused on L1");
        assert!(err.contains("L1 shielded legs do not yet support 8-to-1 consolidation"), "{err}");

        // Invalid 2-in merges are refused before proving.
        let mut non_standard = owned[1];
        non_standard.note.app_tag[0] = 1;
        assert!(s.merge_two(&owned[0], &non_standard, (owned[0].note.owner_root, [10; 24]), (owned[0].note.owner_root, [11; 24]), [1; 4], 10, profile, [1; 32]).is_err());
        assert!(s.merge_two(&owned[0], &owned[0], (owned[0].note.owner_root, [10; 24]), (owned[0].note.owner_root, [11; 24]), [1; 4], 10, profile, [1; 32]).is_err());
        assert!(s.merge_two(&owned[0], &other_asset, (owned[0].note.owner_root, [10; 24]), (owned[0].note.owner_root, [11; 24]), [1; 4], 10, profile, [1; 32]).is_err());

        // Step 1: merge owned[0] + owned[1] = 750_000 on L1 via 2-in Op::Renew.
        let mid_guard = [0x88; 32];
        let mid_owner = owner_of(&sk, &mid_guard);
        let mid_salt = [0xA1; 24];
        let made1 = s
            .merge_two(&owned[0], &owned[1], (mid_owner, mid_salt), (mid_owner, [0xB1; 24]), [7, 8, 9, 10], 10, profile, [0x55; 32])
            .unwrap();
        assert_replay(&s, &made1, 10);
        assert_eq!(made1.moved, [0, 0]);
        let st1 = state(&made1, s.commitment(), 10);
        made1.leg.verify(&INST, &st1, &Book::default(), profile).unwrap();
        let l1_leg1 = made1.leg.on_l1(&INST, &st1, profile).unwrap();
        assert_eq!(l1_leg1.proofs.iter().map(|p| p.vk_digest).collect::<Vec<_>>(), [SPEND_KEY_SBF]);
        let (mut w, _calls) = on_chain(&l1_leg1, &st1, 1_300_000).unwrap();
        let h = claim_run::split(slice(&mut w)).unwrap().0;
        assert_eq!(h.claims, claim(&key, &st1));
        assert_eq!(h.phase, claim_run::IDLE);

        // Tampered statement delta is refused by L1.
        let mut bad_st = st1.clone();
        bad_st.deltas[0].delta = 1;
        assert!(on_chain(&l1_leg1, &bad_st, 1_300_000).is_err());

        // Replay of the 2-in spend on made1.after is refused (both nullifiers spent).
        let Op::Renew { spend: spend1, .. } = &made1.leg.op else { panic!("expected Op::Renew") };
        assert_ne!(spend1.nullifiers[0], [0; 32]);
        assert_ne!(spend1.nullifiers[1], [0; 32]);
        assert!(made1.after.renewed((**spend1).clone(), [11, 12, 13, 14], 11).is_err());

        // Step 2: cascade merged mid note + owned[2] = 1_000_000 on L1.
        let mid = Owned { note: DrgPool5Note::standard(note_asset(NATIVE), 750_000, mid_owner, mid_salt), key: sk, guard: mid_guard };
        assert!(made1.after.find(&mid.note.commitment()).is_some());
        let final_guard = [0x99; 32];
        let final_owner = owner_of(&sk, &final_guard);
        let final_salt = [0xA2; 24];
        let made2 = made1
            .after
            .merge_two(&mid, &owned[2], (final_owner, final_salt), (final_owner, [0xB2; 24]), [15, 16, 17, 18], 11, profile, [0x66; 32])
            .unwrap();
        assert_replay(&made1.after, &made2, 11);
        let st2 = state(&made2, made1.after.commitment(), 11);
        made2.leg.verify(&INST, &st2, &Book::default(), profile).unwrap();
        let l1_leg2 = made2.leg.on_l1(&INST, &st2, profile).unwrap();
        let (mut w2, _) = on_chain(&l1_leg2, &st2, 1_300_000).unwrap();
        let h2 = claim_run::split(slice(&mut w2)).unwrap().0;
        assert_eq!(h2.claims, claim(&key, &st2));
        assert_eq!(h2.phase, claim_run::IDLE);

        let expected_final = DrgPool5Note::standard(note_asset(NATIVE), 1_000_000, final_owner, final_salt);
        assert!(made2.after.find(&expected_final.commitment()).is_some());
    }

    /// A shielded `Op::Pay` leg (both NATIVE lamports and the pool's bearer asset, including multi-account
    /// transactions and token exits) settles through `claim_run::shielded` (`Body::Pay`, opcode 7),
    /// matching the engine's claim digest, and rejects tampered assets, amounts, openings, non-token exits, or proofs.
    #[test]
    fn l1_follows_a_pay_leg_as_the_engine_does() {
        use dsig_solana_wire::ledger_run::token_kind;

        let profile = BinZkProfile::Everyday80;
        let key = l1_key(4);
        let other = [9, 9, 9, 9];
        let payer = [7, 7, 7, 7];
        let lam_note = note(NATIVE, 50_000, 11);
        let tok_note = note(7, 40_000, 12);
        let s = Shielded::new(key, INST, NOTES, 9)
            .shield(vec![lam_note.note, tok_note.note], 0, Opening { exits: vec![], keys: vec![NOTES] }, 9)
            .unwrap()
            .after;

        // 1. NATIVE lamports payment in a 3-account transaction.
        let salt = [0xAA, 0xBB, 0xCC, 0xDD];
        let opening = Opening { exits: vec![], keys: vec![payer, other, NOTES] };
        let tx = tx_of(&salt, &opening.exits, opening.keys.iter().copied());
        let spend = s.pay_out(&lam_note, 530, &tx, [0x33; 24], profile, [0x41; 32]).unwrap();
        let made = s.paid(spend.clone(), 530, salt, opening.clone(), 10).unwrap();
        assert_replay(&s, &made, 10);
        let st = state(&made, s.commitment(), 10);
        made.leg.verify(&INST, &st, &Book::default(), profile).unwrap();
        let leg = made.leg.on_l1(&INST, &st, profile).unwrap();
        assert_eq!(leg.proofs.len(), 1);
        assert_eq!(leg.proofs[0].vk_digest, SPEND_KEY_SBF);
        let (mut w, _calls) = on_chain(&leg, &st, 1_300_000).unwrap();
        let h = claim_run::split(slice(&mut w)).unwrap().0;
        assert_eq!((h.claims, h.phase), (claim(&key, &st), claim_run::IDLE));

        // Tampered statement amount, tx, or proof VK digest is refused by L1 with the exact reason.
        let mut bad_amt = st.clone();
        bad_amt.deltas[0].delta -= 1;
        assert_eq!(on_chain(&leg, &bad_amt, 1_300_000).unwrap_err(), claim_run::Refused::Amount);
        let mut bad_tx = st.clone();
        bad_tx.tx[0] ^= 1;
        assert_eq!(on_chain(&leg, &bad_tx, 1_300_000).unwrap_err(), claim_run::Refused::Signature);
        let mut bad_vk = leg.clone();
        bad_vk.proofs[0].vk_digest[0] ^= 1;
        assert_eq!(on_chain(&bad_vk, &st, 1_300_000).unwrap_err(), claim_run::Refused::Signature);

        // Cross-asset forgery: a true lamport spend proof presented with token=1 and bearer moves must fail statement verification.
        let mut forged_as_token = leg.clone();
        assert_eq!(forged_as_token.op[dsig_solana_wire::note_out::KEY], on_l1::PAY);
        assert_eq!(forged_as_token.op[dsig_solana_wire::note_out::KEY + 1], 0);
        forged_as_token.op[dsig_solana_wire::note_out::KEY + 1] = 1;
        let mut forged_as_token_st = st.clone();
        forged_as_token_st.deltas = vec![Delta { asset: NATIVE, delta: 0 }, Delta { asset: 7, delta: -530 }];
        assert_eq!(on_chain(&forged_as_token, &forged_as_token_st, 1_300_000).unwrap_err(), claim_run::Refused::Signature);

        // 2. Bearer token payment with a token exit.
        let tok_salt = [0x11, 0x22, 0x33, 0x44];
        let tok_exit = Crossing { to: [3; 4], n: 1_250, kind: token_kind(6), data: [5; 4] };
        assert!(tok_exit.is_token());
        let tok_opening = Opening { exits: vec![tok_exit], keys: vec![other, NOTES] };
        let tok_tx = tx_of(&tok_salt, &tok_opening.exits, tok_opening.keys.iter().copied());
        let tok_spend = made.after.pay_right(&tok_note, 1_250, &tok_tx, [0x44; 24], profile, [0x52; 32]).unwrap();
        let tok_made = made.after.paid_right(tok_spend, 1_250, tok_salt, tok_opening, 11).unwrap();
        assert_replay(&made.after, &tok_made, 11);
        let tok_st = state(&tok_made, made.after.commitment(), 11);
        tok_made.leg.verify(&INST, &tok_st, &Book::default(), profile).unwrap();
        let tok_leg = tok_made.leg.on_l1(&INST, &tok_st, profile).unwrap();
        assert_eq!(tok_leg.proofs.len(), 1);
        let (mut w2, _) = on_chain(&tok_leg, &tok_st, 1_300_000).unwrap();
        let h2 = claim_run::split(slice(&mut w2)).unwrap().0;
        assert_eq!((h2.claims, h2.phase), (claim(&key, &tok_st), claim_run::IDLE));

        // Reverse cross-asset forgery: a true bearer-token spend proof presented with token=0 and lamport moves must fail statement verification.
        let mut forged_as_lam = tok_leg.clone();
        assert_eq!(forged_as_lam.op[dsig_solana_wire::note_out::KEY + 1], 1);
        forged_as_lam.op[dsig_solana_wire::note_out::KEY + 1] = 0;
        let mut forged_as_lam_st = tok_st.clone();
        forged_as_lam_st.deltas = vec![Delta { asset: NATIVE, delta: -1_250 }, Delta { asset: 7, delta: 0 }];
        assert_eq!(on_chain(&forged_as_lam, &forged_as_lam_st, 1_300_000).unwrap_err(), claim_run::Refused::Signature);

        // Non-token (value) exit in Body::Pay is refused by L1 as Refused::Rule even if the spend proof matches tx.
        let val_exit = Crossing::value([3; 4], 530);
        let bad_opening = Opening { exits: vec![val_exit], keys: vec![NOTES] };
        let bad_tx_root = tx_of(&salt, &bad_opening.exits, bad_opening.keys.iter().copied());
        let bad_spend = s.pay_out(&lam_note, 530, &bad_tx_root, [0x55; 24], profile, [0x63; 32]).unwrap();
        let bad_made = s.paid(bad_spend, 530, salt, bad_opening, 10).unwrap();
        let bad_st = state(&bad_made, s.commitment(), 10);
        let bad_leg = bad_made.leg.on_l1(&INST, &bad_st, profile).unwrap();
        assert_eq!(on_chain(&bad_leg, &bad_st, 1_300_000).unwrap_err(), claim_run::Refused::Rule);

        // Missing NOTES from keys is refused by L1 as Refused::Rule.
        let no_notes_opening = Opening { exits: vec![], keys: vec![payer, other] };
        let no_notes_tx = tx_of(&salt, &[], no_notes_opening.keys.iter().copied());
        let no_notes_spend = s.pay_out(&lam_note, 530, &no_notes_tx, [0x66; 24], profile, [0x74; 32]).unwrap();
        let no_notes_made = s.paid(no_notes_spend, 530, salt, no_notes_opening, 10).unwrap();
        let no_notes_st = state(&no_notes_made, s.commitment(), 10);
        let no_notes_leg = no_notes_made.leg.on_l1(&INST, &no_notes_st, profile).unwrap();
        assert_eq!(on_chain(&no_notes_leg, &no_notes_st, 1_300_000).unwrap_err(), claim_run::Refused::Rule);
    }

    /// The nullifiers' tree of the account that a leg begins with has a depth that there is, and as many leaves as fit.
    #[test]
    fn l1_begins_with_a_tree_of_a_depth_that_there_is() {
        let s = Shielded::new(l1_key(4), INST, NOTES, 9);
        let made = s.shield(vec![note(NATIVE, 5_000_000, 1).note], 0, Opening { exits: vec![], keys: vec![NOTES] }, 9).unwrap();
        let st = state(&made, s.commitment(), 9);
        let leg = made.leg.on_l1(&INST, &st, BinZkProfile::Everyday80).unwrap();
        // Of the claims' account alone: the digest of what is written is compared later.
        let begins = |depth: usize, next: u64| {
            let mut leg = leg.clone();
            let end = leg.account.len();
            leg.account[end - 72..end - 64].copy_from_slice(&(depth as u64).to_le_bytes());
            leg.account[end - 8..].copy_from_slice(&next.to_le_bytes());
            let mut w = claims(leg.space());
            let (h, m) = claim_run::split(slice(&mut w)).unwrap();
            for (at, b) in leg.writes() {
                claim_run::write(h, m, MESSAGE + at, b).unwrap();
            }
            on_l1::begin(h, m, &begun(&st, &leg))
        };
        let (least, most) = (NULLIFIER_START_DEPTH, NULLIFIER_MAX_DEPTH);
        for (depth, next) in [(least, 1), (least, 1 << least), (most, 1 << most)] {
            assert_eq!(begins(depth, next), Ok(()), "{depth} {next}");
        }
        for (depth, next) in [(least, 0), (least, (1 << least) + 1), (least - 1, 1), (most, (1 << most) + 1), (most + 1, 1)] {
            assert_eq!(begins(depth, next), Err(claim_run::Refused::Account), "{depth} {next}");
        }
    }

    /// A tree with no leaf left grows by a level, and at the greatest depth it takes no more nullifiers.
    #[test]
    fn a_full_tree_at_the_greatest_depth_takes_no_nullifier_on_l1() {
        let owned = note(NATIVE, 5_000_000, 1);
        let s = Shielded::new(l1_key(4), INST, NOTES, 9)
            .shield(vec![owned.note], 0, Opening { exits: vec![], keys: vec![NOTES] }, 9)
            .unwrap()
            .after;
        let spend = unproved(&s, &owned, [2, 3, 4].map(|n| note(NATIVE, 0, n).note.commitment()));
        let made = s.renewed(spend, [1, 2, 0, 0], 9).unwrap();
        // The account with its nullifiers' tree full at `depth`, and the first nullifier's witness for that depth, which no tree has.
        let full = |depth: usize| {
            let mut v = (*s.view).clone();
            let root = *v.nullifiers.root();
            v.nullifiers = GlobalVerifier::from_bytes(&[&(depth as u64).to_le_bytes()[..], &root, &(1u64 << depth).to_le_bytes()].concat()).unwrap();
            let st = state(&made, v.commitment(), 9);
            let mut leg = made.leg.on_l1(&INST, &st, BinZkProfile::Everyday80).unwrap();
            (leg.account, leg.active) = v.l1_image();
            leg.witness = vec![0; 2 * (108 + 100 * (depth + 1))];
            let mut w = claims(leg.space());
            let (h, m) = claim_run::split(slice(&mut w)).unwrap();
            let refused = leg.run(h, m, MESSAGE, &begun(&st, &leg), &VERIFIER, 1_300_000).unwrap_err();
            let at = MESSAGE + on_l1::places(leg.room, leg.op.len())[0] + leg.account.len() - 72;
            (refused, u64::from_le_bytes(m[at..at + 8].try_into().unwrap()) as usize)
        };
        let most = NULLIFIER_MAX_DEPTH;
        assert_eq!(full(most - 1), (claim_run::Refused::Rule, most), "it grows, and then the witness is not one");
        assert_eq!(full(most), (claim_run::Refused::Rule, most));
    }
}

#[cfg(test)]
mod dynamic_frontier_tests {
    use super::*;

    #[test]
    fn quad_capacity_and_codec() {
        for cap in [POOL5_QUAD_START_CAP, 1u64 << 32, POOL5_QUAD_CAP] {
            for free in [4u64,3,2] {
                let mut v = View::new();
                v.notes.next = cap - free;
                // Synthetic prefix of equal leaves, with independently computed full subtrees.
                let mut full = [17;32];
                for level in 0..POOL5_QUAD_MAX_DEPTH {
                    for i in 0..v.notes.digit(level) { v.notes.left[level][i] = full; }
                    if 1u64 << (2*level) < cap { full = quad_node_hash(&[full;4]); }
                }
                let bytes = v.to_bytes();
                let before = View::from_bytes(&bytes).unwrap();
                assert_eq!(before.commitment(), v.commitment());
                assert_eq!(before.to_bytes(), bytes);
                for _ in 0..free { v.notes.push(&[17;32]).unwrap(); }
                let level = cap.trailing_zeros() as usize / 2;
                for l in level..POOL5_QUAD_MAX_DEPTH {
                    let e = POOL5_QUAD_ZERO_HASHES[l];
                    full = quad_node_hash(&[full,e,e,e]);
                }
                assert_eq!(v.notes.root(),full);
                let image = v.to_bytes();
                assert_eq!(View::from_bytes(&image).unwrap().notes, v.notes);
                assert_eq!(v.notes.push(&[17;32]).is_some(), cap < POOL5_QUAD_CAP);
                let mut bad = image;
                bad[4..12].copy_from_slice(&(POOL5_QUAD_CAP+1).to_le_bytes());
                assert!(View::from_bytes(&bad).is_none());
                bad[4..12].copy_from_slice(&(POOL5_QUAD_START_CAP-1).to_le_bytes());
                assert!(View::from_bytes(&bad).is_none());
            }
        }
    }

    /// The producer and the ledger's check of a leg both stop an account with a way out one note before depth 12 is full. One without grows.
    #[test]
    fn an_account_with_a_way_out_stays_at_depth_12() {
        let bare = ShieldedKey { asset: 7, pool: [0; 50], slack: [0, 0], floor: 1, epoch_slots: 1, out: None };
        let way = super::super::shielded_note::WayOut::by([0x77; 32], 1);
        let (inst, addr) = ([5; 4], [8, 1, 1, 1]);
        let note = DrgPool5Note::standard(note_asset(NATIVE), 10, owner_of(&[1; 32], &[2; 32]), [3; 24]);
        let opening = || Opening { exits: vec![], keys: vec![addr] };
        for (out, grows) in [(None, true), (Some(way), false), (Some(way.for_legs()), false)] {
            let at = |count| Shielded::from_uniform_prefix_for_test(ShieldedKey { out, ..bare }, inst, addr, 0, count, [17; 32]);
            assert!(at(POOL5_QUAD_START_CAP - 2).shield(vec![note], 0, opening(), 1).is_ok());
            let full = at(POOL5_QUAD_START_CAP - 1);
            assert_eq!(full.shield(vec![note], 0, opening(), 1).is_ok(), grows);
            // The same leg by itself, as a verifier takes it: no producer was asked.
            let st = LegStatement {
                tx: wide(&super::super::step::tx_of(&shield_salt(&[note], 0), &[], [addr].into_iter())),
                key: wide(&addr), nonce: 0, slot: 1, before: wide(&full.commitment()), after: wide(&full.commitment()), deltas: vec![],
            };
            let mut view = (*full.view).clone();
            let op = Op::Shield { notes: vec![note], nonce: 0, opening: opening() };
            let done = op.apply(&full.key, &mut view, &[], &full.scope(), &st, &Book::default(), SpendReceiver::Account(BinZkProfile::Everyday80));
            match done {
                Ok(moved) => assert!(grows && moved == [Delta { asset: NATIVE, delta: 10 }]),
                Err(e) => assert!(!grows && e.contains("way out"), "{e}"),
            }
        }
    }

    #[test]
    fn live_shielded_tree_and_extend_history_cross_depth12_to_depth20() {
        let key = ShieldedKey { asset: 7, pool: [0; 50], slack: [0, 0], floor: 1, epoch_slots: 1, out: None };
        let (inst, addr) = ([11, 22, 33, 44], [55, 66, 77, 88]);
        let (sk, guard) = ([1u8; 32], [2u8; 32]);
        let owner = owner_of(&sk, &guard);
        let note = |amount, salt| DrgPool5Note::standard(note_asset(NATIVE), amount, owner, [salt; 24]);
        let filler = note(10, 1).commitment();
        let n_old = Owned { key: sk, guard, note: note(1000, 2) };
        let n_edge = Owned { key: sk, guard, note: note(1000, 3) };
        let n_post = Owned { key: sk, guard, note: note(1000, 4) };

        let mut s = Shielded::from_uniform_prefix_for_test(key, inst, addr, 0, POOL5_QUAD_START_CAP - 2, filler);
        assert_eq!(s.note_depth(), POOL5_QUAD_DEPTH);
        assert_eq!(s.notes(), POOL5_QUAD_START_CAP - 2);
        // Append two live notes: first stays at depth 12, second hits 4^12 and promotes both tree and frontier.
        s.add_notes(&[n_old.note.commitment()]).unwrap();
        assert_eq!(s.note_depth(), POOL5_QUAD_DEPTH);
        assert_eq!(s.find_pos(&n_old.note.commitment()), Some(POOL5_QUAD_START_CAP - 2));
        Arc::make_mut(&mut s.view).close();
        let d12_anchor = s.note_root();
        let d12_prefix = s.notes();
        let old_nf_before = s.nullifier(&n_old).unwrap();

        let snap = s.clone();
        // Now cross 4^12 via extend_history (appending n_edge at 4^12-1 and n_post at 4^12).
        let mut expected_anchors = snap.anchors().to_vec();
        let new_leaves = [n_edge.note.commitment(), n_post.note.commitment()];
        let mut s2 = snap.clone();
        s2.add_notes(&new_leaves).unwrap();
        assert_eq!(s2.note_depth(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(s2.notes(), POOL5_QUAD_START_CAP + 1);
        assert_eq!(s2.tree().unwrap().root(), s2.view().notes.root());
        expected_anchors.push(s2.note_root());
        let extended = snap.extend_history(&new_leaves, expected_anchors, &[], 0).unwrap();
        assert_eq!(extended.commitment(), {
            let mut v = s2.view().clone();
            v.close();
            v.commitment()
        });
        assert_eq!(extended.note_depth(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(extended.find_pos(&n_old.note.commitment()), Some(POOL5_QUAD_START_CAP - 2));
        assert_eq!(extended.find_pos(&n_edge.note.commitment()), Some(POOL5_QUAD_START_CAP - 1));
        assert_eq!(extended.find_pos(&n_post.note.commitment()), Some(POOL5_QUAD_START_CAP));
        // Nullifier and retained depth-12 opening are preserved after growth.
        assert_eq!(extended.nullifier(&n_old).unwrap(), old_nf_before);
        let sp_old_d12 = extended.spending_at_prefix(&n_old, d12_prefix, [note(1000, 10), note(0, 11), note(0, 12)], 0, [9; 32]).unwrap();
        assert_eq!(sp_old_d12.path.len(), POOL5_QUAD_DEPTH);
        assert_eq!(sp_old_d12.root, d12_anchor);
        let sp_old_d20 = extended.spending(&n_old, [note(1000, 10), note(0, 11), note(0, 12)], 0, [9; 32]).unwrap();
        assert_eq!(sp_old_d20.path.len(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(sp_old_d20.root, extended.note_root());
        let sp_post_d20 = extended.spending(&n_post, [note(1000, 13), note(0, 14), note(0, 15)], 0, [9; 32]).unwrap();
        assert_eq!(sp_post_d20.path.len(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(sp_post_d20.at, POOL5_QUAD_START_CAP);
        assert_eq!(sp_post_d20.root, extended.note_root());
        // Serialized View round-trips across 4^12 cleanly.
        let raw = extended.view().to_bytes();
        let decoded = View::from_bytes(&raw).unwrap();
        assert_eq!(decoded.commitment(), extended.commitment());
    }
}
