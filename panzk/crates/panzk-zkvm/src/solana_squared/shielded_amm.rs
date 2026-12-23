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
//! * [`Op::Bought`] makes the notes that a private child's orders bought ([`super::private_l3`]);
//! * [`Op::Exit`] spends a note to an address above.
//!
//! **A swap.** An owner proves with its own spend key that it makes one of its notes an *intent note* ([`intend`]): the terms are in
//! the note's tag, so whoever clears it can pay nobody else and no less ([`Offer`]). The proof is a `Pool5Spend` proof bound to
//! this account, the pool and a last slot. Whoever clears a batch learns the offers, and no key. It nets them ([`clear`]): what goes one way
//! is paid with what comes the other way, and the rest is one order to the public pool. One proof shows that every intent note
//! has its payout note at one rate, which is the ratio of the two amounts the account moves.
//!
//! **What an observer sees** of a swap is the order the account gave the pool and what it was paid, the fee, how many owners
//! there were, their nullifiers and the new notes' commitments. No amount, direction, limit or owner of any of them is in a
//! leg. An owner that is alone in a batch trades the batch's amount: what is hidden is who among the owners traded what.
//!
//! **Nullifiers** are horizon-routed ([`super::routed_nullifiers`], Lean `PanZk.Pool.RoutedNullifiers` and its `Step`): time is
//! cut into epochs of [`ShieldedKey::epoch_slots`] slots, and a spend's nullifier `nf` routes the value
//! `routed_nullifier(nf, l, e >> l)` into one block of each level `l` of a ladder. The account keeps the values of its two active
//! epochs, one root per open block and a map of closed blocks' roots, not every nullifier there ever was. A leg that spends shows
//! each nullifier unspent since the account's first epoch by at most `2 m` interval openings against closed roots, for an account
//! younger than `2^m` epochs ([`Routed`]). Every spend names that first epoch as its note's birth: it is a lower bound of every
//! note's (Lean `bornOk`), so a spend cannot skip the block where its note was spent before (Lean `late_born_double_spend`), and
//! all spends at one epoch open the same blocks, which says nothing of a note's age.

use dsig_solana_wire::ledger_run::Crossing;
use std::collections::BTreeMap;
use std::sync::OnceLock;

use dreggference_wire::pool_spend::quad_node_hash;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, POOL5_QUAD_ZERO_HASHES, SparsePool5Tree, pool5_nullifier};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_sheetpan::sorted_gap_nft::BatchInsertWitness;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

use super::fission::{self, Ask, Book, Order, Pool, PoolKey};
use super::fission_clmm::{self, ClmmKey, ClmmPool};
use super::fission_lob::{self, LobKey, Orderbook};
use super::routed_nullifiers::{Block, Refusal, RoutedArchive, RoutedParams, RoutedVerifier, SpendTx, closing, cover};
use super::shielded_note::{LADDER_DEPTH, LADDER_LEVELS, TERMS_TAG, exit_binding, exit_notes, intent_notes, swap_binding};
pub use super::shielded_note::{
    Hash, NoteRecord, Offer, Owned, ShieldedKey, Spending, bytes, note_asset, owner_of, pay_to, receive, scope, words,
};
pub use super::shielded_spend::{Spend, spend_circuit};
use super::step::{LIMIT, Ledger, Root, short, tx_of, wide};
use super::tape::Tape;
use super::{Asset, Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;

/// The intents one proof clears.
pub const SLOTS: usize = 8;
/// The nullifiers' ladder ([`super::shielded_note::LADDER_LEVELS`], [`super::shielded_note::LADDER_DEPTH`]).
pub const LADDER: RoutedParams = RoutedParams { levels: LADDER_LEVELS, depth: LADDER_DEPTH };
/// Roots a note may be spent under: the last ones.
pub const ANCHORS: usize = 32;
const NOTE_TAG: &[u8] = b"DRGPN5\x01";

fn salt_words(s: &[u8; 24]) -> [u64; 3] {
    std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

// --- Circuits ---

/// Lean `SwapClear.clearKey 8`: `clearCircuit 8` without the words that are linear in others.
fn clear_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../artifacts/private_defi/swap_clear_8.slbc")).expect("the clearing circuit loads")
    })
}

/// The trace of [`clear_circuit`] that a trace of Lean `clearCircuit 8` gives (`clearKey_complete`): its words, read at the kept ones.
fn kept_words(flat: &[u64]) -> Vec<u64> {
    let kept = include_bytes!("../../artifacts/private_defi/swap_clear_8.kept").as_chunks::<4>().0;
    kept.iter().map(|k| flat[u32::from_le_bytes(*k) as usize]).collect()
}

// --- The key and the commitment ---

impl ShieldedKey {
    pub fn digest(&self) -> Digest {
        self.digest_of([spend_circuit().digest50(), clear_circuit().digest50()])
    }
}

/// The note tree as whoever only adds to it holds it: how many notes, and on the path of the next one the full nodes to its left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frontier {
    next: u32,
    left: [[Hash; 3]; POOL5_QUAD_DEPTH],
}

impl Default for Frontier {
    fn default() -> Self {
        Frontier { next: 0, left: [[[0; 32]; 3]; POOL5_QUAD_DEPTH] }
    }
}

impl Frontier {
    fn digit(&self, level: usize) -> usize {
        (self.next >> (2 * level)) as usize & 3
    }

    pub fn root(&self) -> Hash {
        (0..POOL5_QUAD_DEPTH).fold(POOL5_QUAD_ZERO_HASHES[0], |x, l| {
            let d = self.digit(l);
            quad_node_hash(&std::array::from_fn(|i| if i < d { self.left[l][i] } else if i == d { x } else { POOL5_QUAD_ZERO_HASHES[l] }))
        })
    }

    /// Add a note. `None` when the tree is full, or for the commitment that stands for no note.
    pub fn push(&mut self, cm: &Hash) -> Option<()> {
        if self.next >> (2 * POOL5_QUAD_DEPTH) != 0 || *cm == POOL5_QUAD_ZERO_HASHES[0] {
            return None;
        }
        let mut x = *cm;
        for l in 0..POOL5_QUAD_DEPTH {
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

/// What shows one nullifier unspent and records it: its history at the leg's epoch (`tx.nk` is the nullifier), and the insertions
/// of its routed values into the open blocks of levels `0..=L`.
#[derive(Clone, Debug)]
pub struct Routed {
    pub tx: SpendTx,
    pub inserts: Vec<BatchInsertWitness>,
}

impl Routed {
    /// Bytes of the openings, roots and insertion witnesses.
    pub fn witness_bytes(&self) -> usize {
        let insert = |w: &BatchInsertWitness| {
            16 + 50 * 2 + w.runs.iter().map(|r| 8 + 100 + 50 * r.nullifiers.len()).sum::<usize>()
                + w.updates.iter().map(|u| 8 + 200 + 50 * u.siblings.len()).sum::<usize>()
        };
        self.tx.witness_bytes() + self.inserts.iter().map(insert).sum::<usize>()
    }
}

/// A shielded account's state as its receiver needs it: of the closed nullifier blocks, the part a leg asks about. The nullifiers'
/// first epoch is the account's: no note of it is older, and every spend names it as its note's birth.
#[derive(Clone, Debug)]
pub struct View {
    pub notes: Frontier,
    /// The last roots, newest last.
    pub anchors: Vec<Hash>,
    pub nullifiers: RoutedVerifier,
}

impl View {
    /// The state of an account with no notes, whose first nullifier epoch is `born`.
    pub fn new(born: u64) -> Self {
        View { notes: Frontier::default(), anchors: Vec::new(), nullifiers: RoutedVerifier::starting(LADDER, born) }
    }

    pub fn commitment(&self) -> Root {
        let left: Vec<u8> = (0..POOL5_QUAD_DEPTH).flat_map(|l| self.notes.left[l][..self.notes.digit(l)].concat()).collect();
        let parts: [&[u8]; 4] = [&self.notes.next.to_le_bytes(), &left, self.anchors.as_flattened(), &self.nullifiers.commitment()];
        short(&digest50(b"solana-squared.shielded/v2", &parts))
    }

    /// Close every nullifier epoch before `epoch`.
    fn advance(&mut self, epoch: u64) -> Result<(), String> {
        self.nullifiers.advance_to(epoch).map_err(|e| format!("a rollover of the nullifiers: {e:?}"))
    }

    /// Spend `nfs`, each with its history (`routed`, in order): accepted against the state (Lean `bornOk` and `acceptsB`), then
    /// recorded by verified insertions.
    fn spend(&mut self, nfs: &[Hash], routed: &[Routed]) -> Result<(), String> {
        if nfs.len() != routed.len() {
            return Err("a nullifier without its history, or a history without its nullifier".into());
        }
        for (nf, r) in nfs.iter().zip(routed) {
            if r.tx.nk != *nf {
                return Err("a history of another nullifier".into());
            }
            self.nullifiers.accept(&r.tx).map_err(|e| match e {
                Refusal::Born => "a birth epoch other than the account's".to_string(),
                e => format!("a note spent before, or its history: {e:?}"),
            })?;
            self.nullifiers.commit(&r.tx, &r.inserts).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
        }
        Ok(())
    }

    fn add(&mut self, cms: impl IntoIterator<Item = Hash>) -> Result<(), String> {
        cms.into_iter().try_for_each(|c| self.notes.push(&c).ok_or("a note the tree does not take".into()))
    }

    /// The root after a leg may be spent under from now on.
    fn close(&mut self) {
        self.anchors.push(self.notes.root());
        let old = self.anchors.len().saturating_sub(ANCHORS);
        self.anchors.drain(..old);
    }
}

/// What a batch of offers comes to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clearing {
    /// The one order to the public pool.
    pub ask: Ask,
    /// What the pool pays for it.
    pub paid: u64,
    pub fee: u64,
    /// What each offer is paid.
    pub payouts: Vec<u64>,
    /// The lamports and tokens rounding leaves.
    pub rest: [u64; 2],
}

/// What a shielded account moves when its order `ask` was paid `paid`.
fn moves(key: &ShieldedKey, ask: &Ask, paid: u64, fee: u64) -> Option<[i64; 2]> {
    if paid == 0 {
        return None;
    }
    let m = Order { pool: key.pool, asset: key.asset, ask: *ask, fee, until: 0 }.moves(paid)?;
    // Lamports and tokens go opposite ways, or there is no rate.
    (m.iter().all(|n| n.unsigned_abs() >= key.floor.max(1)) && (m[0] > 0) != (m[1] > 0)).then_some(m)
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
pub fn clear(key: &ShieldedKey, amm: &PoolKey, pool: &Pool, offers: &[Offer], fee: u64) -> Result<Clearing, Vec<usize>> {
    clear_on(key, PublicVenue::Pool(amm, pool), offers, fee)
}

/// [`clear_on`] a concentrated-liquidity pool.
pub fn clear_clmm(key: &ShieldedKey, amm: &ClmmKey, pool: &ClmmPool, offers: &[Offer], fee: u64) -> Result<Clearing, Vec<usize>> {
    clear_on(key, PublicVenue::Clmm(amm, pool), offers, fee)
}

/// [`clear_on`] an order book.
pub fn clear_lob(key: &ShieldedKey, lob: &LobKey, book: &Orderbook, offers: &[Offer], fee: u64) -> Result<Clearing, Vec<usize>> {
    clear_on(key, PublicVenue::Orderbook(lob, book), offers, fee)
}

/// Net `offers` against `venue`: every offer is paid at the venue's price for the net order, `fee` included. `Err` has the offers whose
/// limit that price does not meet; none when there is no net order at all, or the venue is not deep enough for it.
pub fn clear_on(key: &ShieldedKey, venue: PublicVenue<'_>, offers: &[Offer], fee: u64) -> Result<Clearing, Vec<usize>> {
    let total = |sell| offers.iter().filter(|o| o.sell == sell).map(|o| o.amount as i128).sum::<i128>();
    let given = [total(false), total(true)];
    // The rests at a net order of `amount`, and what it is paid.
    let at = |sell: bool, amount: u64| -> Option<(u64, [i64; 2], [i128; 2])> {
        let ask = Ask { sell, amount, least: 1 };
        let paid = venue.paid(ask)?;
        let m = moves(key, &ask, paid, fee)?;
        let mut rest = [given[0] + m[0] as i128, given[1] + m[1] as i128];
        for o in offers {
            rest[!o.sell as usize] -= o.paid(m)? as i128;
        }
        Some((paid, m, rest))
    };
    for sell in [false, true] {
        // The side that is short at a small order is the one the pool pays: it has enough from some order on.
        let short_of = !sell as usize;
        let enough = |n: u64| at(sell, n).is_some_and(|r| r.2[short_of] >= 0);
        // Under the floor the account does not trade.
        let (mut lo, mut hi) = (0, venue.deepest(sell, given[sell as usize].min(LIMIT as i128 - 1) as u64));
        if hi == 0 || !enough(hi) {
            continue;
        }
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if enough(mid) { hi = mid } else { lo = mid }
        }
        let Some((paid, m, rest)) = at(sell, hi) else { continue };
        if rest.iter().zip(key.slack).any(|(r, s)| *r < 0 || *r > s as i128) {
            continue;
        }
        let payouts: Vec<u64> = offers.iter().filter_map(|o| o.paid(m)).collect();
        let low: Vec<usize> = (0..offers.len()).filter(|&i| payouts[i] < offers[i].least).collect();
        if !low.is_empty() {
            return Err(low);
        }
        return Ok(Clearing { ask: Ask { sell, amount: hi, least: paid }, paid, fee, payouts, rest: rest.map(|r| r as u64) });
    }
    Err(Vec::new())
}

/// The public words of a clearing (Lean `publics`): what the account moves, and the notes.
fn clear_words(key: &ShieldedKey, m: [i64; 2], slots: &[(Hash, Hash)]) -> Vec<u64> {
    let [a, b] = m;
    let side = |d: i64, slack: u64| [d.max(0) as u64, d.min(0).unsigned_abs(), slack];
    let mut p = [words(&note_asset(NATIVE)), words(&note_asset(key.asset))].concat();
    p.extend([a.unsigned_abs(), b.unsigned_abs()]);
    p.extend(side(a, key.slack[0]));
    p.extend(side(b, key.slack[1]));
    for i in 0..SLOTS {
        let (x, y) = slots.get(i).copied().unwrap_or(([0; 32], [0; 32]));
        p.extend([words(&x), words(&y)].concat());
    }
    p
}

/// The witness of a clearing: the words Lean `clearM` allocates, but for those [`kept_words`] leaves out.
fn clear_witness(key: &ShieldedKey, m: [i64; 2], offers: &[Offer], public: &[u64]) -> Option<Vec<u64>> {
    let mut t = Tape(public.to_vec());
    let (a, b) = (words(&note_asset(NATIVE)), words(&note_asset(key.asset)));
    let [ra, rb] = m.map(i64::unsigned_abs);
    let (zero, none) = (t.word(0), t.words([0; 4]));
    t.nonzero(ra);
    t.nonzero(rb);
    // Gave lamports, gave tokens, got lamports, got tokens.
    let mut sums = [zero; 4];
    for i in 0..SLOTS {
        let o = offers.get(i);
        t.word(if o.is_some() { u64::MAX } else { 0 });
        let o = o.copied().unwrap_or(Offer { sell: false, amount: 0, least: 0, owner: [0; 32], salt_in: [0; 24], salt_out: [0; 24] });
        t.word(if o.sell { u64::MAX } else { 0 });
        t.words([o.amount, o.least]);
        let owner = t.words(words(&o.owner));
        let (salt_in, salt_out) = (t.words(salt_words(&o.salt_in)), t.words(salt_words(&o.salt_out)));
        let [num] = t.select(o.sell, [ra], [rb]);
        let [den] = t.select(o.sell, [rb], [ra]);
        let paid = t.divide(o.amount, num, den)?;
        t.at_most(o.least, paid);
        let (give, want) = (t.select(o.sell, b, a), t.select(o.sell, a, b));
        let tag = t.sponge(TERMS_TAG, &[&owner[..], &[o.least], &salt_out, &want].concat());
        t.sponge(NOTE_TAG, &[&give[..], &[o.amount], &owner, &tag, &salt_in].concat());
        t.sponge(NOTE_TAG, &[&want[..], &[paid], &owner, &none, &salt_out].concat());
        let moved = [t.select(o.sell, [0], [o.amount]), t.select(o.sell, [o.amount], [0]), t.select(o.sell, [paid], [0]), t.select(o.sell, [0], [paid])];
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
    Some(kept_words(&t.0))
}

// --- Legs ---

/// A private child's order for tokens of the public pool: its exit's recipient is this order's digest ([`Self::digest`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Buy {
    pub pool: Key,
    pub asset: Asset,
    pub lamports: u64,
    pub least: u64,
    /// Lamports for the proposer.
    pub fee: u64,
    pub until: u64,
    pub owner: Hash,
    pub salt: [u8; 24],
    /// The shielded account that makes the note.
    pub shielded: Root,
}

impl Buy {
    /// The recipient of the child's exit of [`Self::spends`] lamports.
    pub fn digest(&self) -> Root {
        let w: Vec<u8> = [self.asset, self.lamports, self.least, self.fee, self.until].iter().flat_map(|w| w.to_le_bytes()).collect();
        short(&digest50(b"solana-squared.child-order/v2", &[&self.pool, &w, &self.owner, &self.salt, &bytes(&self.shielded)]))
    }

    pub fn spends(&self) -> Option<u64> {
        self.lamports.checked_add(self.fee)
    }

    pub fn ask(&self) -> Ask {
        Ask { sell: false, amount: self.lamports, least: self.least }
    }

    fn note(&self, paid: u64) -> DrgPool5Note {
        DrgPool5Note::standard(note_asset(self.asset), paid, self.owner, self.salt)
    }
}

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

/// The salt of a transaction that makes `notes`: whoever pays for them signs its digest.
pub fn shield_salt(notes: &[DrgPool5Note], nonce: u64) -> Root {
    let cms: Vec<Hash> = notes.iter().map(DrgPool5Note::commitment).collect();
    short(&digest50(b"solana-squared.shield/v1", &[cms.as_flattened(), &nonce.to_le_bytes()]))
}

#[derive(Clone, Debug)]
pub struct Swap {
    pub until: u64,
    pub ask: Ask,
    pub paid: u64,
    pub fee: u64,
    pub intents: Vec<Spend>,
    /// The payout note of each intent.
    pub payouts: Vec<Hash>,
    pub proof: SlabCircuitProof,
}

#[derive(Clone, Debug)]
pub enum Op {
    /// Notes in the clear, paid for by the transaction's other accounts.
    Shield { notes: Vec<DrgPool5Note>, nonce: u64, opening: Opening },
    Swap(Box<Swap>),
    /// Children's orders, and what the pool paid for each.
    Bought(Vec<(Buy, u64)>),
    /// Lamports to an address above, and a fee.
    Exit { spend: Box<Spend>, to: Root, lamports: u64, fee: u64, salt: Root },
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

impl Op {
    /// Carry it out on `view`, with its proofs checked: what the account moves.
    #[allow(clippy::too_many_arguments)]
    fn apply(
        &self,
        key: &ShieldedKey,
        view: &mut View,
        routed: &[Routed],
        scope: &Hash,
        st: &LegStatement,
        book: &Book,
        profile: BinZkProfile,
    ) -> Result<[i64; 2], String> {
        // A floor no swap can meet would keep every token the account takes in (`Order::moves` stays under `LIMIT`).
        if key.floor == 0 || key.floor >= LIMIT {
            return Err("a key whose floor no swap can meet".into());
        }
        view.advance(key.epoch(st.slot))?;
        let moved = match self {
            Op::Shield { notes, nonce, opening } => {
                if !opening.opens(&st.tx, &shield_salt(notes, *nonce)) {
                    return Err("notes the transaction does not name".into());
                }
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
                sum
            }
            Op::Swap(s) => {
                let n = s.intents.len();
                if n == 0 || n > SLOTS || s.payouts.len() != n {
                    return Err("a swap of too many intents, or without a payout for each".into());
                }
                if st.slot > s.until {
                    return Err("intents past their last slot".into());
                }
                let m = moves(key, &s.ask, s.paid, s.fee).ok_or("a swap that moves nothing")?;
                let binding = swap_binding(scope, &key.digest(), s.until);
                if s.intents.iter().any(|x| !view.anchors.contains(&x.anchor)) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let slots: Vec<_> = s.intents.iter().map(|x| x.made[0]).zip(s.payouts.iter().copied()).collect();
                let public = clear_words(key, m, &slots);
                // The proofs are apart from each other.
                std::thread::scope(|sc| {
                    let spends: Vec<_> = s.intents.iter().map(|x| sc.spawn(|| x.check(scope, 0, &binding, profile))).collect();
                    verify_slab_circuit(clear_circuit(), &public, &st.digest(), profile, Destination::Offchain, &s.proof)
                        .map_err(|e| format!("the clearing: {e:?}"))?;
                    spends.into_iter().try_for_each(|h| h.join().map_err(|_| "a spend's verifier".to_string())?)
                })?;
                let nfs: Vec<Hash> = s.intents.iter().flat_map(|x| x.nullifiers).collect();
                view.spend(&nfs, routed)?;
                view.add(s.payouts.iter().copied().chain(s.intents.iter().flat_map(|x| [x.made[1], x.made[2]])))?;
                book.order(st.tx, key.pool, key.asset, &s.ask, s.paid);
                m
            }
            Op::Bought(buys) => {
                let mut got = 0i64;
                for (b, paid) in buys {
                    // The order names the account that makes its notes, or a proposer could deliver it into any account of the pool.
                    if b.shielded != short(&st.key) {
                        return Err("an order for another shielded account".into());
                    }
                    if (b.pool, b.asset) != (key.pool, key.asset) || st.slot > b.until || *paid == 0 || *paid < b.least {
                        return Err("an order of another pool, past its last slot, or not filled".into());
                    }
                    got = i64::try_from(*paid).ok().and_then(|p| got.checked_add(p)).ok_or("an amount")?;
                    book.order(st.tx, key.pool, key.asset, &b.ask(), *paid);
                    book.delivered(st.tx, b.digest(), b.spends().ok_or("an amount")?);
                }
                view.spend(&[], routed)?;
                view.add(buys.iter().map(|(b, paid)| b.note(*paid).commitment()))?;
                [0, got]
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
                spend.check(scope, out, &exit_binding(scope, to, *lamports, *fee), profile)?;
                view.spend(&spend.nullifiers, routed)?;
                view.add(spend.made)?;
                [-(out as i64), 0]
            }
        };
        view.close();
        Ok(moved)
    }
}

impl ShieldedLeg {
    /// Check the leg that `st` states in the ledger `inst`, but for its orders and deliveries, which `book` settles. The account's
    /// key is compared by the caller.
    pub(super) fn verify(&self, inst: &Root, st: &LegStatement, book: &Book, profile: BinZkProfile) -> Result<(), String> {
        let mut view = self.before.clone();
        if wide(&view.commitment()) != st.before {
            return Err("not the shielded account's state".into());
        }
        let moved = self.op.apply(&self.key, &mut view, &self.routed, &scope(inst, &short(&st.key)), st, book, profile)?;
        if wide(&view.commitment()) != st.after {
            return Err("the shielded account's state after".into());
        }
        if fission::moved(st, self.key.asset)? != moved {
            return Err("the leg does not move what the notes do".into());
        }
        Ok(())
    }
}

// --- The operator's side ---

/// A shielded account as its operator holds it. Every note's commitment is public, so anyone can.
#[derive(Clone, Debug)]
pub struct Shielded {
    pub key: ShieldedKey,
    inst: Root,
    address: Root,
    tree: SparsePool5Tree,
    /// The notes' commitments, in the tree's order.
    leaves: Vec<Hash>,
    view: View,
    /// Every nullifier block's full tree, for the openings and insertions of legs.
    archive: RoutedArchive,
}

/// A leg made, with the account after it.
pub struct Made {
    pub leg: ShieldedLeg,
    pub after: Shielded,
    pub moved: [i64; 2],
}

/// What an owner hands to whoever clears: the proof, and what it asks.
#[derive(Clone, Debug)]
pub struct Intent {
    pub offer: Offer,
    pub until: u64,
    pub spend: Spend,
}

impl Shielded {
    /// The account made at `slot`: its first nullifier epoch is that slot's.
    pub fn new(key: ShieldedKey, inst: Root, address: Root, slot: u64) -> Self {
        let born = key.epoch(slot);
        let mut view = View::new(born);
        view.close();
        let tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).expect("the pool's depth");
        Shielded { key, inst, address, tree, leaves: Vec::new(), view, archive: RoutedArchive::starting(LADDER, born) }
    }

    /// The account's nullifier state in full.
    pub fn nullifiers(&self) -> &RoutedVerifier {
        &self.view.nullifiers
    }

    /// The account from its public history: every note's commitment in order, the roots it keeps, and the nullifiers spent, in order and
    /// each with its epoch; its nullifiers are then rolled over to `epoch`. Whoever is given these compares [`Self::commitment`] with
    /// the ledger's.
    #[allow(clippy::too_many_arguments)]
    pub fn restore(
        key: ShieldedKey, inst: Root, address: Root, slot: u64, leaves: &[Hash], anchors: Vec<Hash>, spent: &[(Hash, u64)], epoch: u64,
    ) -> Result<Self, String> {
        if anchors.len() > ANCHORS {
            return Err("more roots than the account keeps".into());
        }
        let mut s = Self::new(key, inst, address, slot);
        s.view.add(leaves.iter().copied())?;
        leaves.iter().try_for_each(|c| s.tree.insert(*c).map(|_| ()).ok_or("a note the tree does not take"))?;
        s.leaves = leaves.to_vec();
        s.view.anchors = anchors;
        let born = s.view.nullifiers.start();
        for (nf, at) in spent {
            s.view.advance(*at)?;
            s.archive.advance_to(*at);
            let tx = s.archive.spend(nf, born, *at).ok_or("a note spent before")?;
            let inserts = s.archive.insert(&tx).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            s.view.spend(&[*nf], &[Routed { inserts, tx }])?;
        }
        s.view.advance(epoch)?;
        s.archive.advance_to(epoch);
        Ok(s)
    }

    /// Every nullifier block's full tree.
    pub fn archive(&self) -> &RoutedArchive {
        &self.archive
    }

    /// The roots notes may be spent under, newest last.
    pub fn anchors(&self) -> &[Hash] {
        &self.view.anchors
    }

    pub fn commitment(&self) -> Root {
        self.view.commitment()
    }

    pub fn scope(&self) -> Hash {
        scope(&self.inst, &self.address)
    }

    /// Notes made so far.
    pub fn notes(&self) -> u32 {
        self.tree.len()
    }

    /// Where the note with this commitment is.
    pub fn find(&self, cm: &Hash) -> Option<u32> {
        self.leaves.iter().position(|l| l == cm).map(|i| i as u32)
    }

    /// Prove that `owned`, a note of this account, becomes `made` and `out` lamports.
    fn spend(&self, owned: &Owned, made: [DrgPool5Note; 3], out: u64, binding: Hash, profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let at = self.find(&owned.note.commitment()).ok_or("no such note")?;
        Spending::new(self.scope(), binding, owned, at, &self.tree, made, out).ok_or("no such note")?.prove(profile, seed)
    }

    /// The owner's part of a swap: `owned` becomes an intent note of `offer` and change, spendable in this account's swaps until the
    /// slot `until`. Made by the owner, who keeps its key.
    pub fn intend(&self, owned: &Owned, offer: Offer, change_salt: [u8; 24], until: u64, profile: BinZkProfile, seed: [u8; 32]) -> Result<Intent, String> {
        let made = intent_notes(self.key.asset, owned, &offer, (owned.note.owner_root, change_salt)).ok_or("more than the note has, or another asset")?;
        let spend = self.spend(owned, made, 0, swap_binding(&self.scope(), &self.key.digest(), until), profile, seed)?;
        Ok(Intent { offer, until, spend })
    }

    /// The part of the state that answers for the closed nullifier blocks `blocks`.
    fn part(&self, blocks: &[Block]) -> View {
        View { nullifiers: self.view.nullifiers.prune(blocks), ..self.view.clone() }
    }

    /// Close every nullifier epoch before the one of `slot`.
    fn advance(&mut self, slot: u64) -> Result<(), String> {
        let epoch = self.key.epoch(slot);
        self.view.advance(epoch)?;
        self.archive.advance_to(epoch);
        Ok(())
    }

    /// The history of each of `nfs` in a leg at `slot`, and the closed blocks that leg reads or writes: those of the rollover to
    /// its epoch and the covers. `Err` if a note was spent before.
    fn history(&self, nfs: &[Hash], slot: u64) -> Result<(Vec<Routed>, Vec<Block>), String> {
        let mut a = self.clone();
        let mut blocks = closing(LADDER.levels, self.view.nullifiers.epoch(), self.key.epoch(slot));
        a.advance(slot)?;
        let (born, now) = (a.view.nullifiers.start(), a.view.nullifiers.epoch());
        let mut out = Vec::new();
        for nf in nfs {
            let tx = a.archive.spend(nf, born, now).ok_or("a note spent before")?;
            blocks.extend(cover(LADDER.levels, tx.born, tx.horizon));
            a.view.nullifiers.accept(&tx).map_err(|e| format!("a note spent before, or its history: {e:?}"))?;
            let inserts = a.archive.insert(&tx).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            let r = Routed { inserts, tx };
            a.view.spend(&[*nf], core::slice::from_ref(&r))?;
            out.push(r);
        }
        Ok((out, blocks))
    }

    /// Follow a leg the ledger took at `slot`: what every operator does with a leg it reads.
    pub fn follow(&self, op: &Op, routed: &[Routed], slot: u64) -> Result<Shielded, String> {
        let mut next = self.clone();
        next.advance(slot)?;
        let (nfs, cms): (Vec<Hash>, Vec<Hash>) = match op {
            Op::Shield { notes, .. } => (vec![], notes.iter().map(DrgPool5Note::commitment).collect()),
            Op::Swap(s) => (
                s.intents.iter().flat_map(|x| x.nullifiers).collect(),
                s.payouts.iter().copied().chain(s.intents.iter().flat_map(|x| [x.made[1], x.made[2]])).collect(),
            ),
            Op::Bought(buys) => (vec![], buys.iter().map(|(b, paid)| b.note(*paid).commitment()).collect()),
            Op::Exit { spend, .. } => (spend.nullifiers.to_vec(), spend.made.to_vec()),
        };
        next.view.spend(&nfs, routed)?;
        for r in routed {
            next.archive.insert(&r.tx).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
        }
        next.view.add(cms.iter().copied())?;
        cms.iter().try_for_each(|c| next.tree.insert(*c).map(|_| ()).ok_or("a note the tree does not take"))?;
        next.leaves.extend(cms);
        next.view.close();
        debug_assert_eq!(next.tree.root(), next.view.notes.root());
        Ok(next)
    }

    fn made(&self, op: Op, nfs: &[Hash], moved: [i64; 2], slot: u64) -> Result<Made, String> {
        let (routed, blocks) = self.history(nfs, slot)?;
        let after = self.follow(&op, &routed, slot)?;
        Ok(Made { after, leg: ShieldedLeg { key: self.key, before: self.part(&blocks), op, routed }, moved })
    }

    /// Make `notes` in the transaction that `opening` opens with the salt [`shield_salt`], at `slot`.
    pub fn shield(&self, notes: Vec<DrgPool5Note>, nonce: u64, opening: Opening, slot: u64) -> Result<Made, String> {
        let sum = |a| notes.iter().filter(|n| n.asset_id == note_asset(a)).map(|n| n.amount as i64).sum::<i64>();
        let moved = [sum(NATIVE), sum(self.key.asset)];
        self.made(Op::Shield { notes, nonce, opening }, &[], moved, slot)
    }

    /// The notes of children's orders, each with what it was paid, at `slot`.
    pub fn bought(&self, buys: Vec<(Buy, u64)>, slot: u64) -> Result<Made, String> {
        let got = buys.iter().map(|b| b.1 as i64).sum();
        self.made(Op::Bought(buys), &[], [0, got], slot)
    }

    /// The account after a swap of `intents` cleared as `c` at `slot`, before anything is proved: the leg's commitment.
    pub fn swapped(&self, intents: &[Intent], c: &Clearing, slot: u64) -> Result<(Root, [i64; 2]), String> {
        let nfs: Vec<Hash> = intents.iter().flat_map(|x| x.spend.nullifiers).collect();
        let (routed, _) = self.history(&nfs, slot)?;
        let mut next = self.clone();
        next.advance(slot)?;
        next.view.spend(&nfs, &routed)?;
        next.view.add(self.payouts(intents, c).into_iter().chain(intents.iter().flat_map(|x| [x.spend.made[1], x.spend.made[2]])))?;
        next.view.close();
        Ok((next.view.commitment(), moves(&self.key, &c.ask, c.paid, c.fee).ok_or("a swap that moves nothing")?))
    }

    fn payouts(&self, intents: &[Intent], c: &Clearing) -> Vec<Hash> {
        intents.iter().zip(&c.payouts).map(|(x, p)| x.offer.payout(self.key.asset, *p).commitment()).collect()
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

    /// Prove a swap of `intents` cleared as `c`, for the leg `st`.
    pub fn swap(&self, st: &LegStatement, intents: Vec<Intent>, c: &Clearing, profile: BinZkProfile, seed: [u8; 32]) -> Result<Made, String> {
        let m = moves(&self.key, &c.ask, c.paid, c.fee).ok_or("a swap that moves nothing")?;
        let until = intents.first().ok_or("no intents")?.until;
        if intents.len() > SLOTS || intents.iter().any(|i| i.until != until) {
            return Err("too many intents, or of different last slots".into());
        }
        let payouts = self.payouts(&intents, c);
        let slots: Vec<_> = intents.iter().map(|x| x.spend.made[0]).zip(payouts.iter().copied()).collect();
        let public = clear_words(&self.key, m, &slots);
        let offers: Vec<Offer> = intents.iter().map(|x| x.offer).collect();
        let w = clear_witness(&self.key, m, &offers, &public).ok_or("offers this clearing does not pay")?;
        let mut rng = XofRng::bound(seed, b"solana-squared/swap-clear/v1", &[&st.digest()], &[&w]);
        let proof = prove_slab_circuit(clear_circuit(), &public, &w, &st.digest(), profile, Destination::Offchain, &mut rng)
            .map_err(|e| format!("the clearing: {e:?}"))?;
        let nfs: Vec<Hash> = intents.iter().flat_map(|x| x.spend.nullifiers).collect();
        let spends = intents.into_iter().map(|x| x.spend).collect();
        self.made(Op::Swap(Box::new(Swap { until, ask: c.ask, paid: c.paid, fee: c.fee, intents: spends, payouts, proof })), &nfs, m, st.slot)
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
        let nfs = spend.nullifiers;
        self.made(Op::Exit { spend: Box::new(spend), to, lamports, fee, salt }, &nfs, [-(out as i64), 0], slot)
    }

    /// The nullifier `owned` is spent under, for its owner to know whether it was.
    pub fn nullifier(&self, owned: &Owned) -> Option<Hash> {
        let cm = owned.note.commitment();
        Some(pool5_nullifier(&owned.key, &cm, self.find(&cm)?.into(), &self.scope()))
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
        Op::Exit { spend, .. } => {
            m.insert("spends", spend.proof.byte_len());
        }
        Op::Shield { .. } | Op::Bought(_) => {}
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    fn account() -> Shielded {
        let key = ShieldedKey { asset: 7, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2 };
        Shielded::new(key, [1, 2, 3, 4], [5, 6, 7, 8], 0)
    }

    /// What an operator does with a leg that spends `nfs` at `slot`.
    fn spent(s: &Shielded, nfs: &[Hash], slot: u64) -> Shielded {
        let (routed, blocks) = s.history(nfs, slot).unwrap();
        let mut part = s.part(&blocks);
        part.advance(s.key.epoch(slot)).unwrap();
        part.spend(nfs, &routed).unwrap();
        let mut next = s.clone();
        next.advance(slot).unwrap();
        next.view.spend(nfs, &routed).unwrap();
        routed.iter().for_each(|r| drop(next.archive.insert(&r.tx).unwrap()));
        assert_eq!(part.nullifiers.commitment(), next.view.nullifiers.commitment(), "the leg's part ends where the account does");
        next
    }

    /// The receiver refuses a second spend of a nullifier in the active window and in the closed past, a stale history, another
    /// nullifier's history, and a birth epoch after the account's: the plain routed check would take that one (Lean
    /// `late_born_double_spend`), the account's binding does not.
    #[test]
    fn a_spent_note_stays_spent_across_epochs() {
        let s = account();
        let (a, b, fresh) = ([0x11; 32], [0x22; 32], [0x33; 32]);
        let s = spent(&s, &[a, b], 0);
        // the same epoch: the active set has it
        assert!(s.history(&[a], 1).unwrap_err().contains("a note spent before"));
        // epoch 1: the closed block of epoch 0 has it
        let s1 = spent(&s, &[fresh], 3);
        assert!(s1.history(&[b], 3).unwrap_err().contains("a note spent before"));
        // epoch 3: the epoch-0 set is gone; the closed block of epoch 0 has it, and the archive has no opening
        let mut s3 = s1.clone();
        s3.advance(6).unwrap();
        assert_eq!((s3.view.nullifiers.epoch(), s3.view.nullifiers.footprint().active_values), (3, 0));
        assert!(s3.history(&[a], 6).unwrap_err().contains("a note spent before"));
        let mut v = s3.view.clone();
        // another note's openings under this nullifier
        let (mut forged, _) = s3.history(&[[0x44; 32]], 6).unwrap();
        forged[0].tx.nk = a;
        assert!(v.clone().spend(&[a], &forged).unwrap_err().contains("a note spent before, or its history"));
        // the history it had at epoch 0
        let (stale, _) = s.history(&[[0x55; 32]], 0).unwrap();
        let mut stale = stale;
        stale[0].tx.nk = a;
        assert!(v.clone().spend(&[a], &stale).unwrap_err().contains("Horizon"));
        // born at epoch 1: the cover of [1, 3) misses epoch 0, so the archive opens it and the routed check accepts it.
        // (Here the open block of the top level still holds epoch 0, so its insertion would fail too; a spend older than
        // that block meets nothing but the cover.)
        let tx = s3.archive.spend(&a, 1, 3).expect("a cover that skips epoch 0");
        assert!(v.nullifiers.accept_born_attested(&tx).is_ok());
        let late = Routed { inserts: Vec::new(), tx };
        assert!(v.spend(&[a], &[late]).unwrap_err().contains("a birth epoch other than the account's"));
    }
}
