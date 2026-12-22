// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shielded cash in a step ledger, and swaps of it against a public pool (Lean `PanZk.Zkvm.ShieldedPublicLiquidity`,
//! `PanZk.Pool.SwapClear`).
//!
//! An account under a [`ShieldedKey`] holds `DRGPOOL5` notes: its port has the lamports and the tokens of all of them, and its
//! commitment is of the tree of their commitments, the roots notes may be spent under, and the nullifiers ([`View`]). A leg of it
//! is one [`Op`]:
//!
//! * [`Op::Shield`] makes notes of what another account of the transaction pays in;
//! * [`Op::Swap`] trades many owners' notes with the ledger's public pool ([`super::fission`]), at once;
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

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dreggference_wire::pool_spend::{QuadStep, quad_node_hash};
use dreggference_wire::pool5::{
    DrgPool5Note, POOL5_QUAD_DEPTH, POOL5_QUAD_ZERO_HASHES, Pool5InputWitness, Pool5SpendPublic, Pool5SpendWitness, SparsePool5Tree,
    pool5_nullifier, pool5_owner_root, pool5_pk_prf,
};
use dreggference_wire::pool5_banked::{BankedCircuit, bank_map, banked_slbc};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

use super::fission::{self, Ask, Book, Order, Pool, PoolKey};
use super::step::{LIMIT, Ledger, Root, short, tx_of, wide};
use super::tape::Tape;
use super::tree::Trie;
use super::{Asset, Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;

pub type Hash = [u8; 32];

/// The intents one proof clears.
pub const SLOTS: usize = 8;
/// Roots a note may be spent under: the last ones.
pub const ANCHORS: usize = 32;
/// `"DRGSWAP/1"` (Lean `termsTagBytes`).
const TERMS_TAG: &[u8] = b"DRGSWAP/1";
const NOTE_TAG: &[u8] = b"DRGPN5\x01";

pub fn words(b: &Hash) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

pub fn bytes(w: &Root) -> Hash {
    wide(w)[..32].try_into().expect("32 bytes")
}

fn hash32(tag: &[u8], parts: &[&[u8]]) -> Hash {
    digest50(tag, parts)[..32].try_into().expect("32 bytes")
}

fn salt_words(s: &[u8; 24]) -> [u64; 3] {
    std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The id of an asset inside a note.
pub fn note_asset(a: Asset) -> Hash {
    bytes(&[a, 0, 0, 0])
}

// --- Circuits ---

/// Lean `Pool5Spend.pool5SpendCircuit 12`, its Keccak calls in one bank.
fn spend_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        let slbc = banked_slbc(BankedCircuit::Spend, POOL5_QUAD_DEPTH).expect("the spend circuit is emitted at this depth");
        LoadedSlabCircuit::from_slbc_bytes(slbc).expect("the spend circuit loads")
    })
}

/// Lean `SwapClear.clearCircuit 8`.
fn clear_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../artifacts/private_defi/swap_clear_8.slbc")).expect("the clearing circuit loads")
    })
}

// --- The key and the commitment ---

/// What a shielded account is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedKey {
    /// The one asset beside lamports.
    pub asset: Asset,
    /// The account of the public pool it trades with.
    pub pool: Key,
    /// What rounding may leave of lamports and of the asset in one swap. It stays in the account's port and is nobody's.
    pub slack: [u64; 2],
    /// The least lamports and the least tokens a swap moves: the price of a few units is all rounding (Lean
    /// `tooth_price_of_a_dust_order`).
    pub floor: u64,
}

impl ShieldedKey {
    pub fn digest(&self) -> Digest {
        let w: Vec<u8> = [self.asset, self.slack[0], self.slack[1], self.floor].iter().flat_map(|w| w.to_le_bytes()).collect();
        digest50(b"solana-squared.vk.shielded/v1", &[spend_circuit().digest50(), clear_circuit().digest50(), &self.pool, &w])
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

/// A shielded account's state as its receiver needs it: of the nullifiers, the part a leg asks about.
#[derive(Clone, Debug, Default)]
pub struct View {
    pub notes: Frontier,
    /// The last roots, newest last.
    pub anchors: Vec<Hash>,
    pub spent: Trie,
}

impl View {
    pub fn commitment(&self) -> Root {
        let left: Vec<u8> = (0..POOL5_QUAD_DEPTH).flat_map(|l| self.notes.left[l][..self.notes.digit(l)].concat()).collect();
        let parts: [&[u8]; 4] = [&self.notes.next.to_le_bytes(), &left, self.anchors.as_flattened(), &self.spent.root()];
        short(&digest50(b"solana-squared.shielded/v1", &parts))
    }

    fn spend(&mut self, nf: &Hash) -> Result<(), String> {
        let k = wide(&words(nf));
        match self.spent.get(&k) {
            Some(None) => self.spent.put(&k, [1; 32]).ok_or("a nullifier's place".into()),
            Some(Some(_)) => Err("a note spent before".into()),
            None => Err("a nullifier the state's part does not answer for".into()),
        }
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

// --- Spending a note ---

/// A spend as a receiver sees it: which note, it does not learn.
#[derive(Clone, Debug)]
pub struct Spend {
    pub anchor: Hash,
    pub nullifiers: [Hash; 2],
    /// The notes it makes. The first of an intent is the intent note.
    pub made: [Hash; 3],
    pub proof: SlabCircuitProof,
}

/// A note and what spends it.
#[derive(Clone, Copy, Debug)]
pub struct Owned {
    pub note: DrgPool5Note,
    pub key: Hash,
    /// The root of the owner's guardian policy.
    pub guard: Hash,
}

/// Who owns the notes that `key` spends.
pub fn owner_of(key: &Hash, guard: &Hash) -> Hash {
    pool5_owner_root(&pool5_pk_prf(key), guard)
}

/// The statement of a spend that takes `out` lamports out of the notes.
fn spend_words(scope: &Hash, s: &Spend, out: u64, binding: &Hash) -> Vec<u64> {
    let public = Pool5SpendPublic {
        pool_root: s.anchor,
        pool_scope: *scope,
        nf0: s.nullifiers[0],
        nf1: s.nullifiers[1],
        cm_out: s.made,
        pub_asset: [0; 32],
        pub_out: out,
        binding: *binding,
    };
    public.public_words().to_vec()
}

fn check_spend(scope: &Hash, s: &Spend, out: u64, binding: &Hash, profile: BinZkProfile) -> Result<(), String> {
    verify_slab_circuit(spend_circuit(), &spend_words(scope, s, out, binding), binding, profile, Destination::Offchain, &s.proof)
        .map_err(|e| format!("a spend: {e:?}"))
}

/// What a swap's intents are bound to.
fn swap_binding(scope: &Hash, key: &ShieldedKey, until: u64) -> Hash {
    hash32(b"solana-squared.intent/v1", &[scope, &key.digest(), &until.to_le_bytes()])
}

fn exit_binding(scope: &Hash, to: &Root, lamports: u64, fee: u64) -> Hash {
    hash32(b"solana-squared.shielded-exit/v1", &[scope, &bytes(to), &lamports.to_le_bytes(), &fee.to_le_bytes()])
}

// --- Offers ---

/// What an owner asks: `amount` of one asset for at least `least` of the other. Whoever clears a batch is told it; a receiver is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Offer {
    /// Gives tokens for lamports; otherwise lamports for tokens.
    pub sell: bool,
    pub amount: u64,
    pub least: u64,
    /// Who the payout note is of.
    pub owner: Hash,
    pub salt_in: [u8; 24],
    pub salt_out: [u8; 24],
}

impl Offer {
    fn assets(&self, asset: Asset) -> [Hash; 2] {
        let mut a = [NATIVE, asset].map(note_asset);
        if self.sell {
            a.reverse();
        }
        a
    }

    /// The intent note (Lean `Intent.note`).
    pub fn note(&self, asset: Asset) -> DrgPool5Note {
        let [give, want] = self.assets(asset);
        let terms = [&words(&self.owner)[..], &[self.least], &salt_words(&self.salt_out), &words(&want)].concat();
        let tag = Tape::default().sponge(TERMS_TAG, &terms);
        DrgPool5Note { asset_id: give, amount: self.amount, owner_root: self.owner, app_tag: bytes(&tag), salt: self.salt_in }
    }

    /// The note `paid` is paid by (Lean `Intent.payout`). Its owner knows it from the rate, which is public.
    pub fn payout(&self, asset: Asset, paid: u64) -> DrgPool5Note {
        DrgPool5Note::standard(self.assets(asset)[1], paid, self.owner, self.salt_out)
    }

    /// What it is paid when the account moves `moved` (Lean `Rate.pays`).
    pub fn paid(&self, moved: [i64; 2]) -> Option<u64> {
        let [a, b] = moved.map(|n| n.unsigned_abs() as u128);
        let (n, d) = if self.sell { (a, b) } else { (b, a) };
        u64::try_from((self.amount as u128 * n).checked_div(d)?).ok()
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

/// Net `offers` against `pool`: every offer is paid at the pool's price for the net order, `fee` included. `Err` has the offers whose
/// limit that price does not meet; none when there is no net order at all.
pub fn clear(key: &ShieldedKey, amm: &PoolKey, pool: &Pool, offers: &[Offer], fee: u64) -> Result<Clearing, Vec<usize>> {
    let total = |sell| offers.iter().filter(|o| o.sell == sell).map(|o| o.amount as i128).sum::<i128>();
    let given = [total(false), total(true)];
    // The rests at a net order of `amount`, and what it is paid.
    let at = |sell: bool, amount: u64| -> Option<(u64, [i64; 2], [i128; 2])> {
        let ask = Ask { sell, amount, least: 1 };
        let paid = fission::replay(amm, pool, &[ask])?.1[0];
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
        let (mut lo, mut hi) = (0, given[sell as usize].min(LIMIT as i128 - 1) as u64);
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

/// The witness of a clearing, as Lean `clearM` allocates it.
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
    Some(t.0)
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
}

impl Buy {
    /// The recipient of the child's exit of [`Self::spends`] lamports.
    pub fn digest(&self) -> Root {
        let w: Vec<u8> = [self.asset, self.lamports, self.least, self.fee, self.until].iter().flat_map(|w| w.to_le_bytes()).collect();
        short(&digest50(b"solana-squared.child-order/v1", &[&self.pool, &w, &self.owner, &self.salt]))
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
    pub exits: Vec<(Root, u64)>,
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
}

/// What an account's notes are scoped to: the ledger and the account.
pub fn scope(inst: &Root, address: &Root) -> Hash {
    hash32(b"solana-squared.shielded-scope/v1", &[&bytes(inst), &bytes(address)])
}

impl Op {
    /// Carry it out on `view`, with its proofs checked: what the account moves.
    fn apply(&self, key: &ShieldedKey, view: &mut View, scope: &Hash, st: &LegStatement, book: &Book, profile: BinZkProfile) -> Result<[i64; 2], String> {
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
                let binding = swap_binding(scope, key, s.until);
                if s.intents.iter().any(|x| !view.anchors.contains(&x.anchor)) {
                    return Err("a spend under a root the account does not keep".into());
                }
                let slots: Vec<_> = s.intents.iter().map(|x| x.made[0]).zip(s.payouts.iter().copied()).collect();
                let public = clear_words(key, m, &slots);
                // The proofs are apart from each other.
                std::thread::scope(|sc| {
                    let spends: Vec<_> = s.intents.iter().map(|x| sc.spawn(|| check_spend(scope, x, 0, &binding, profile))).collect();
                    verify_slab_circuit(clear_circuit(), &public, &st.digest(), profile, Destination::Offchain, &s.proof)
                        .map_err(|e| format!("the clearing: {e:?}"))?;
                    spends.into_iter().try_for_each(|h| h.join().map_err(|_| "a spend's verifier".to_string())?)
                })?;
                s.intents.iter().flat_map(|x| &x.nullifiers).try_for_each(|nf| view.spend(nf))?;
                view.add(s.payouts.iter().copied().chain(s.intents.iter().flat_map(|x| [x.made[1], x.made[2]])))?;
                book.order(st.tx, key.pool, key.asset, &s.ask, s.paid);
                m
            }
            Op::Bought(buys) => {
                let mut got = 0i64;
                for (b, paid) in buys {
                    if (b.pool, b.asset) != (key.pool, key.asset) || st.slot > b.until || *paid == 0 || *paid < b.least {
                        return Err("an order of another pool, past its last slot, or not filled".into());
                    }
                    got = i64::try_from(*paid).ok().and_then(|p| got.checked_add(p)).ok_or("an amount")?;
                    book.order(st.tx, key.pool, key.asset, &b.ask(), *paid);
                    book.delivered(st.tx, b.digest(), b.spends().ok_or("an amount")?);
                }
                view.add(buys.iter().map(|(b, paid)| b.note(*paid).commitment()))?;
                [0, got]
            }
            Op::Exit { spend, to, lamports, fee, salt } => {
                let only = Opening { exits: vec![(*to, *lamports)], keys: vec![short(&st.key)] };
                if !only.opens(&st.tx, salt) {
                    return Err("the transaction pays somebody else".into());
                }
                let out = lamports.checked_add(*fee).filter(|n| *n < LIMIT && *n != 0).ok_or("an amount")?;
                if !view.anchors.contains(&spend.anchor) {
                    return Err("a spend under a root the account does not keep".into());
                }
                check_spend(scope, spend, out, &exit_binding(scope, to, *lamports, *fee), profile)?;
                spend.nullifiers.iter().try_for_each(|nf| view.spend(nf))?;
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
        let moved = self.op.apply(&self.key, &mut view, &scope(inst, &short(&st.key)), st, book, profile)?;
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
    pub fn new(key: ShieldedKey, inst: Root, address: Root) -> Self {
        let mut view = View::default();
        view.close();
        Shielded { key, inst, address, tree: SparsePool5Tree::new(POOL5_QUAD_DEPTH).expect("the pool's depth"), leaves: Vec::new(), view }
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
    fn spend(&self, owned: &Owned, asset: Asset, made: [DrgPool5Note; 3], out: u64, binding: Hash, profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let at = self.find(&owned.note.commitment()).ok_or("no such note")?;
        let (path, root) = self.tree.opening(at).ok_or("no such note")?;
        let mut rng = XofRng::bound(seed, b"solana-squared/shielded-spend/v1", &[&binding], &[&words(&owned.key)]);
        let mut fresh = || bytes(&std::array::from_fn(|_| rng.next_u64()));
        // The second input is of nothing.
        let (key, guard) = (fresh(), fresh());
        let dummy = DrgPool5Note::standard(note_asset(asset), 0, owner_of(&key, &guard), fresh()[..24].try_into().expect("24 bytes"));
        let empty = QuadStep { position: 0, siblings: [[0; 32]; 3] };
        let w = Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root: root,
            pool_scope: self.scope(),
            tx_asset_id: note_asset(asset),
            in_notes: [
                Pool5InputWitness { note: owned.note, is_dummy: false, leaf_idx: at.into(), sk_spend: owned.key, guardian_policy_root: owned.guard, path },
                Pool5InputWitness { note: dummy, is_dummy: true, leaf_idx: 0, sk_spend: key, guardian_policy_root: guard, path: vec![empty; POOL5_QUAD_DEPTH] },
            ],
            out_notes: made,
            pub_out: out,
            reveal_pub_asset_when_zero: false,
            binding,
        };
        let (st, flat) = w.build_statement_and_trace().map_err(|e| format!("{e:?}"))?;
        let trace = bank_map(BankedCircuit::Spend, POOL5_QUAD_DEPTH).and_then(|m| m.bank(&flat)).ok_or("the spend's trace")?;
        let proof = prove_slab_circuit(spend_circuit(), &st.public_words(), &trace, &binding, profile, Destination::Offchain, &mut rng)
            .map_err(|e| format!("a spend: {e:?}"))?;
        Ok(Spend { anchor: root, nullifiers: [st.nf0, st.nf1], made: st.cm_out, proof })
    }

    /// The owner's part of a swap: `owned` becomes an intent note of `offer` and change, spendable in this account's swaps until the
    /// slot `until`. Made by the owner, who keeps its key.
    pub fn intend(&self, owned: &Owned, offer: Offer, change_salt: [u8; 24], until: u64, profile: BinZkProfile, seed: [u8; 32]) -> Result<Intent, String> {
        let give = if offer.sell { self.key.asset } else { NATIVE };
        let left = owned.note.amount.checked_sub(offer.amount).ok_or("more than the note has")?;
        let mut none = change_salt;
        none[0] ^= 1;
        let made = [
            offer.note(self.key.asset),
            DrgPool5Note::standard(note_asset(give), left, owned.note.owner_root, change_salt),
            DrgPool5Note::standard(note_asset(give), 0, owned.note.owner_root, none),
        ];
        let spend = self.spend(owned, give, made, 0, swap_binding(&self.scope(), &self.key, until), profile, seed)?;
        Ok(Intent { offer, until, spend })
    }

    /// The part of the state that answers for `nfs`.
    fn part(&self, nfs: &[Hash]) -> View {
        let keys: Vec<Digest> = nfs.iter().map(|n| wide(&words(n))).collect();
        View { spent: self.view.spent.prune(&keys), ..self.view.clone() }
    }

    /// Follow a leg the ledger took: what every operator does with a leg it reads.
    pub fn follow(&self, op: &Op) -> Result<Shielded, String> {
        let mut next = self.clone();
        let (nfs, cms): (Vec<Hash>, Vec<Hash>) = match op {
            Op::Shield { notes, .. } => (vec![], notes.iter().map(DrgPool5Note::commitment).collect()),
            Op::Swap(s) => (
                s.intents.iter().flat_map(|x| x.nullifiers).collect(),
                s.payouts.iter().copied().chain(s.intents.iter().flat_map(|x| [x.made[1], x.made[2]])).collect(),
            ),
            Op::Bought(buys) => (vec![], buys.iter().map(|(b, paid)| b.note(*paid).commitment()).collect()),
            Op::Exit { spend, .. } => (spend.nullifiers.to_vec(), spend.made.to_vec()),
        };
        nfs.iter().try_for_each(|nf| next.view.spend(nf))?;
        next.view.add(cms.iter().copied())?;
        cms.iter().try_for_each(|c| next.tree.insert(*c).map(|_| ()).ok_or("a note the tree does not take"))?;
        next.leaves.extend(cms);
        next.view.close();
        debug_assert_eq!(next.tree.root(), next.view.notes.root());
        Ok(next)
    }

    fn made(&self, op: Op, nfs: &[Hash], moved: [i64; 2]) -> Result<Made, String> {
        Ok(Made { after: self.follow(&op)?, leg: ShieldedLeg { key: self.key, before: self.part(nfs), op }, moved })
    }

    /// Make `notes` in the transaction that `opening` opens with the salt [`shield_salt`].
    pub fn shield(&self, notes: Vec<DrgPool5Note>, nonce: u64, opening: Opening) -> Result<Made, String> {
        let sum = |a| notes.iter().filter(|n| n.asset_id == note_asset(a)).map(|n| n.amount as i64).sum::<i64>();
        let moved = [sum(NATIVE), sum(self.key.asset)];
        self.made(Op::Shield { notes, nonce, opening }, &[], moved)
    }

    /// The notes of children's orders, each with what it was paid.
    pub fn bought(&self, buys: Vec<(Buy, u64)>) -> Result<Made, String> {
        let got = buys.iter().map(|b| b.1 as i64).sum();
        self.made(Op::Bought(buys), &[], [0, got])
    }

    /// The account after a swap of `intents` cleared as `c`, before anything is proved: the leg's commitment.
    pub fn swapped(&self, intents: &[Intent], c: &Clearing) -> Result<(Root, [i64; 2]), String> {
        let mut view = self.view.clone();
        intents.iter().flat_map(|x| &x.spend.nullifiers).try_for_each(|nf| view.spend(nf))?;
        view.add(self.payouts(intents, c).into_iter().chain(intents.iter().flat_map(|x| [x.spend.made[1], x.spend.made[2]])))?;
        view.close();
        Ok((view.commitment(), moves(&self.key, &c.ask, c.paid, c.fee).ok_or("a swap that moves nothing")?))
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
        self.made(Op::Swap(Box::new(Swap { until, ask: c.ask, paid: c.paid, fee: c.fee, intents: spends, payouts, proof })), &nfs, m)
    }

    /// Spend `owned` to the address `to` above, in the transaction of this account alone with the salt `salt`.
    #[allow(clippy::too_many_arguments)]
    pub fn exit(&self, owned: &Owned, to: Root, lamports: u64, fee: u64, salt: Root, change_salt: [u8; 24], profile: BinZkProfile, seed: [u8; 32]) -> Result<Made, String> {
        let out = lamports.checked_add(fee).ok_or("an amount")?;
        let left = owned.note.amount.checked_sub(out).ok_or("more than the note has")?;
        let made = std::array::from_fn(|i| {
            let mut s = change_salt;
            s[0] ^= i as u8;
            DrgPool5Note::standard(note_asset(NATIVE), if i == 0 { left } else { 0 }, owned.note.owner_root, s)
        });
        let spend = self.spend(owned, NATIVE, made, out, exit_binding(&self.scope(), &to, lamports, fee), profile, seed)?;
        let nfs = spend.nullifiers;
        self.made(Op::Exit { spend: Box::new(spend), to, lamports, fee, salt }, &nfs, [-(out as i64), 0])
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
