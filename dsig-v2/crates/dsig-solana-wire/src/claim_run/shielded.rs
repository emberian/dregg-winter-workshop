// SPDX-License-Identifier: AGPL-3.0-or-later
//! A leg of an account of private notes, and of the pool that its owners trade with, established here.
//!
//! Such an account holds `DRGPOOL5` notes. Its commitment is of the tree of the notes' commitments, the roots that notes may be spent under, and the
//! nullifiers (`panzk_zkvm::solana_squared::shielded_amm::View`). A leg makes notes of what another account pays in, spends one to an address above, to
//! other accounts of a transaction, or into others, or trades many owners' notes at one price. Off chain a receiver checks it with `ShieldedLeg::verify`; here the same is done in as many calls as it
//! takes. Whoever shows a leg writes three things into the memory ([`super::write`]), and [`begin`] says how long they are:
//!
//! * the account before, whose digest has to be the commitment that the step's proof names;
//! * the op, with the account's key ([`Op`]);
//! * for each nullifier, the openings that show it unspent and the paths by which it is recorded, and for each epoch that ended the paths of its closed blocks.
//!
//! [`go`] then carries the leg out on the account in the memory: it ends the epochs, records the nullifiers, adds the notes, and compares the digest with the
//! commitment after. **The proofs of the spends are not read here.** The program of the slab verifier checks each in an account of its own, and [`spent`] takes
//! its word for one statement, which is computed from the op. Which program that is, and which circuits, is in the account's key, which the leg's claim names by
//! its digest: whoever opened the account chose them, and nobody who shows a leg does.
//!
//! A trade has two legs. The account's names the order it gave the pool and what that was paid, and until the pool's leg of the same transaction has shown the
//! same ([`pool`]) no other claim is taken and no batch settles by the account of claims.
//!
//! **What Lean has of this.** The nullifiers' step is `PanZk.Pool.RoutedNullifiersStep.{stepInsert, stepAdvance}`, the two statements that are proved are
//! `Pool5Spend.pool5SpendCircuit` and `SwapClear.clearCircuit`, the rate is `SwapPub.Priced`, the pool is `PanZk.Zkvm.ProofFission`. To `SolanaSquaredBook/L1Claims` a leg
//! established here is one that `Native.proves` finds under its key. Still to be proved is what that stands for: that a leg which [`go`] ends is, but for a collision of the
//! hashes, a step of those definitions from the account before to the account after. Until then the engine's own check of the same leg is what this is compared with, in tests.
//!
//! What a leg says is public, as off chain: which note a spend is of, its amount and its owner are in neither the op nor the proof.

use dsig_field::keccak::{RC12, Sponge, cmp_digest50, digest50_framed, hash_leaf, hash_node, keccak_p12, round, turboshake256};

use core::cmp::Ordering;

use super::{BLOCK, Dg, Head, IDLE, Key, MESSAGE, Reader, Refused, Res, bytes, bytes50, dg, short, words50};
use crate::keccak::Keccak256Oracle;
use crate::ledger_run::{Crossing, LIMIT, ZERO, compress, owe};
use crate::note_out::{ANCHORS, KEY, WAIT_DEPTH};
use crate::pcs::{TIER_EVERYDAY80, TIER_STANDARD128};
use crate::wire::{PHASE_VERIFIED, STAGE_BATCH_COUNT, STAGE_KIND, STAGE_KIND_SLAB, STAGE_MAGIC, STAGE_PHASE, STAGE_STATEMENTS_ROOT, STAGE_STATE_OFF, STAGE_TIER, STAGE_VK_DIGEST};

type D50 = [u8; 50];

/// Levels of the ladder of nullifier blocks above the first, and of a block's tree; levels of the notes' tree, of four children each.
pub const LEVELS: usize = 8;
pub const DEPTH: usize = 16;
pub const QUADS: usize = 12;
/// Intents that one clearing names here, those it fills and those it passes over: the circuit of eight has more words than the verifier takes.
pub const SLOTS: usize = 6;
/// Orders that one L1 flow-curve settlement proof (`FlowKeeperSettle.chargedKey`) settles at most.
pub const FLOW_RUN: usize = 4;
/// Most orders of a flow curve settled in one leg: `n + ceil(n / FLOW_RUN) <= 60 < 64` fits in the `u64` proof mask.
pub const MAX_FLOW_ORDERS: usize = 48;
/// Grains per lot and tick count of a flow curve (`PanZk.Pool.FlowKeeperSettle`).
const FLOW_GRAINS: u64 = 256;
const FLOW_TICKS: u8 = 128;
/// The digest that the slab verifier on Solana seals `FlowKeeperSettle.chargedKey` under.
/// Held against `flow_charged.slbc` by `panzk_zkvm::solana_squared::flow_settle::l1_flow_key`.
pub const FLOW_KEY_SBF: [u8; 32] = [
    0xac, 0xf2, 0x0a, 0x30, 0x6c, 0xba, 0x4b, 0x89, 0x74, 0xdc, 0x24, 0x58, 0xed, 0x31, 0x2d, 0xf0,
    0x70, 0x9f, 0x17, 0xf6, 0x53, 0x5e, 0x29, 0x62, 0x4b, 0x96, 0x51, 0xa7, 0x57, 0x8d, 0x11, 0x82,
];
/// Notes that one leg makes of a payment.
pub const MOST_NOTES: usize = 8;
/// Words of a key that are the same for every account (`shielded_note::{NEAR, SPREAD}`).
pub const NEAR: u64 = 1 << 12;
pub const SPREAD: u64 = 300;
const PARTS: u128 = 10_000;
const RATE_LIMIT: u64 = 1 << 50;

const NODE_TAG: u64 = u64::from_le_bytes(*b"DRGPQN1\0");
const NOTE_TAG: u64 = u64::from_le_bytes(*b"DRGPN5\x01\0");

/// The state that absorbed seven bytes of a tag and sixteen words, which fill a block with the padding.
const fn full_block(tag: u64, w: &[u64; 16]) -> [u64; 25] {
    let mut s = [0; 25];
    s[0] = tag | w[0] << 56;
    let mut i = 1;
    while i < 16 {
        s[i] = w[i - 1] >> 8 | w[i] << 56;
        i += 1;
    }
    s[16] = w[15] >> 8 | 0x9F << 56;
    s
}

fn hashed(tag: u64, w: &[u64; 16]) -> Dg {
    let mut s = full_block(tag, w);
    keccak_p12(&mut s);
    [s[0], s[1], s[2], s[3]]
}

/// Four children, as the words of their node's block.
fn children(c: [&Dg; 4]) -> [u64; 16] {
    core::array::from_fn(|i| c[i / 4][i % 4])
}

/// The roots of trees without notes, by their height.
const EMPTY: [Dg; QUADS + 1] = {
    let mut all = [ZERO; QUADS + 1];
    let mut l = 0;
    while l < QUADS {
        let x = all[l];
        let w = [x[0], x[1], x[2], x[3], x[0], x[1], x[2], x[3], x[0], x[1], x[2], x[3], x[0], x[1], x[2], x[3]];
        let mut s = full_block(NODE_TAG, &w);
        let mut r = 0;
        while r < RC12.len() {
            round(&mut s, RC12[r]);
            r += 1;
        }
        all[l + 1] = [s[0], s[1], s[2], s[3]];
        l += 1;
    }
    all
};

/// The open block of a level: its number, the root of its nullifiers and the next free leaf.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Open {
    pub run: u64,
    pub root: [u64; 7],
    pub next: u64,
}

/// The account, but for the nullifiers of its two active epochs, which follow it in the memory, 50 bytes each: first those of the epoch before.
#[repr(C)]
pub struct View {
    /// Notes so far, and on the path of the next one the full nodes to its left.
    pub next: u64,
    pub left: [[Dg; 3]; QUADS],
    pub n_anchors: u64,
    pub anchors: [Dg; ANCHORS + 1],
    pub start: u64,
    pub cur: u64,
    /// The root of the map of closed blocks.
    pub closed: Dg,
    pub open: [Open; LEVELS + 1],
    pub before: u64,
    pub now: u64,
}

pub const VIEW: usize = size_of::<View>();

// What the run does next.
const BEFORE: u64 = 0;
const ADVANCE: u64 = 1;
const READ: u64 = 2;
const SPEND: u64 = 3;
const ADD: u64 = 4;
const AFTER: u64 = 5;

/// The run of a leg. The account, the active nullifiers, the op and the witness follow it.
#[repr(C)]
pub struct Run {
    stage: u64,
    /// The claim's blocks.
    of: [Dg; 8],
    room: u64,
    op: u64,
    wit: u64,
    /// Bytes of the witness that are used, which of the parts of a stage is next, and within it.
    used: u64,
    part: u64,
    sub: u64,
    /// The proofs that the leg takes, and a bit for each that is shown.
    proofs: u64,
    shown: u64,
    /// A digest under way: the sponge, how much of its input is in it, and those of the two active lists that are done.
    state: [u64; 25],
    fed: u64,
    lists: u64,
    list: [[u64; 7]; 2],
}

pub const RUN: usize = size_of::<Run>();

/// Bytes of memory that a leg takes, with room for `room` active nullifiers.
pub const fn space(room: usize, op: usize, wit: usize) -> usize {
    RUN + VIEW + (50 * room + op + wit).next_multiple_of(8)
}

/// Where in a leg's memory the account is written, and then the nullifiers of its active epochs, the op and the witness.
pub const fn places(room: usize, op: usize) -> [usize; 4] {
    let sets = RUN + VIEW;
    [RUN, sets, sets + 50 * room, sets + 50 * room + op]
}

struct Parts<'a> {
    run: &'a mut Run,
    view: &'a mut View,
    sets: &'a mut [u8],
    op: &'a [u8],
    wit: &'a [u8],
}

fn at(h: &Head) -> usize {
    MESSAGE + h.stack as usize + h.heap as usize
}

fn parts<'a>(h: &Head, m: &'a mut [u8]) -> Res<Parts<'a>> {
    let m = m.get_mut(at(h)..).filter(|m| m.len() >= RUN + VIEW && m.as_ptr() as usize % 8 == 0).ok_or(Refused::Memory)?;
    let (run, m) = m.split_at_mut(RUN);
    let (view, m) = m.split_at_mut(VIEW);
    // SAFETY: aligned and of their sizes, and any bytes are words.
    let (run, view) = unsafe { (&mut *run.as_mut_ptr().cast::<Run>(), &mut *view.as_mut_ptr().cast::<View>()) };
    let (room, op, wit) = (run.room as usize, run.op as usize, run.wit as usize);
    let (sets, rest) = m.split_at_mut_checked(room.checked_mul(50).ok_or(Refused::Memory)?).ok_or(Refused::Memory)?;
    let (op, rest) = rest.split_at_checked(op).ok_or(Refused::Memory)?;
    Ok(Parts { run, view, sets, op, wit: rest.get(..wit).ok_or(Refused::Memory)? })
}

// --- The op ---

/// A key of an account of notes (`shielded_note::ShieldedKey`), read from an op.
struct Terms<'a> {
    asset: u64,
    slack: [u64; 2],
    floor: u64,
    epoch_slots: u64,
    pool: &'a D50,
    /// The digests that the verifier's program seals the keys of the circuits of a spend and of a clearing under, its address, and the least tier of a proof.
    spend: &'a [u8],
    clear: &'a [u8],
    verifier: &'a [u8],
    tier: u8,
    /// The bytes that the key's digest is of (`shielded_note::ShieldedKey::parts`, [`crate::note_out::KEY`]).
    all: &'a [u8],
}

/// Bytes of a spend in an op: the root it is under, its two nullifiers and the three notes it makes.
const SPENT: usize = 192;

/// Digest sealed over FlowSelfSettle.selfKey. Compared with the emitted key in the engine.
pub const SELF_KEY_SBF: Key = [
    0x48, 0xa8, 0x17, 0xb8, 0x9d, 0x04, 0x2e, 0x62, 0xfc, 0xe7, 0xfe, 0x97, 0x02, 0xa2, 0x66, 0xc1,
    0x8c, 0xa0, 0x80, 0x29, 0x1a, 0x0c, 0x5f, 0x0a, 0xcd, 0x1f, 0x98, 0x03, 0x8f, 0x03, 0x1c, 0xd1,
];

/// Spare 50-byte cells beyond the active nullifiers while folding a claim.
pub const COLLECTION_ROOM: usize = WAIT_DEPTH;
pub const COLLECT: u8 = 6;
/// A shielded note paying other accounts of a multi-leg transaction (`shielded_amm::Op::Pay`).
pub const PAY: u8 = 7;
/// Maximum account keys or token exits opened by one L1 `Body::Pay` leg (keeps `read` bounded).
pub const MAX_PAY_OPENING: usize = 16;

/// Owner collection. The statement has the venue, the two assets, the
/// clearing and the three commitments. Only the escrow and clearing enter
/// the waiting leaf. See Lean `ShieldedFlowDeferred.claim_of_trace`.
struct Collection<'a> {
    salt: Dg,
    slot: &'a [u8],
    clear: &'a [u8],
    index: usize,
    prefix: &'a [D50],
    suffix: &'a [D50],
}

impl<'a> Collection<'a> {
    fn read(r: &mut Reader<'a>) -> Res<Self> {
        let salt = r.dg()?;
        let slot = r.take(96)?;
        let clear = r.take(crate::note_out::CLEAR)?;
        let index = r.u32()? as usize;
        let (hashes, rest) = r.take(r.0.len())?.as_chunks::<50>();
        let (prefix, suffix) = hashes.split_at_checked(index.count_ones() as usize).ok_or(Refused::Shape)?;
        if !rest.is_empty() || index + suffix.len() >= 1 << WAIT_DEPTH
            || slot.chunks_exact(32).any(|x| x == [0; 32])
            || clear[0] >= FLOW_TICKS || word(clear, 0) == 0 || word(clear, 1) == 0
            || word(clear, 2) > FLOW_GRAINS || word(clear, 3) > FLOW_GRAINS {
            return Err(Refused::Shape);
        }
        Ok(Self { salt, slot, clear, index, prefix, suffix })
    }

    /// Fold the old sorted leaves and then the very same leaves except the
    /// claimed one. In a packed tree every leaf to its right shifts left by
    /// one, so a single Merkle path cannot authenticate the new root.
    ///
    /// The prefix is identical on both passes. Its complete subtrees, one
    /// per set bit of index, are given in increasing height. No initial
    /// value in scratch is trusted. The suffix is a list of leaf hashes.
    /// Reject padding in it, including after the last real leaf, so that
    /// removal of the last escrow always restores the bare frontier.
    #[inline(never)]
    fn fold(&self, run: &mut Run, scratch: &mut [u8], left: &mut Budget) -> Res<Option<Option<D50>>> {
        let keep = usize::from(run.stage == BEFORE);
        let count = self.index + keep + self.suffix.len();
        if count == 0 {
            return Ok(Some(None));
        }
        let stack = scratch.as_chunks_mut::<50>().0;
        if run.sub == 0 {
            let mut roots = self.prefix.iter();
            for (level, slot) in stack.iter_mut().take(WAIT_DEPTH).enumerate() {
                if self.index & (1 << level) != 0 {
                    *slot = *roots.next().ok_or(Refused::Shape)?;
                }
            }
            run.part = self.index as u64;
            run.sub = 1;
        }
        while (run.part as usize) < count {
            let n = run.part as usize;
            let height = n.trailing_ones() as usize;
            if !pay(left, height + 2) { return Ok(None); }
            let mut node = if keep == 1 && n == self.index {
                digest50_framed(b"solana-squared.flow-waiting/v1", &[&self.slot[..32], self.clear])
            } else {
                self.suffix[n - self.index - keep]
            };
            if node == [0; 50] {
                return Err(Refused::Rule);
            }
            for lo in &stack[..height] {
                node = hash_node(lo, &node);
            }
            if height == WAIT_DEPTH {
                // Exactly 2^depth leaves. This final carry is already the root.
                // It has no low count bits and needs no further padding.
                stack[0] = node;
                run.sub = 2;
            } else {
                stack[height] = node;
            }
            run.part += 1;
        }
        if run.sub == 1 {
            if !pay(left, 2 * WAIT_DEPTH) { return Ok(None); }
            let mut empty = [0; 50];
            let mut node = empty;
            for (level, lo) in stack.iter().take(WAIT_DEPTH).enumerate() {
                node = if count & (1 << level) != 0 { hash_node(lo, &node) } else { hash_node(&node, &empty) };
                empty = hash_node(&empty, &empty);
            }
            stack[0] = node;
            run.sub = 2;
        }
        Ok(Some(Some(stack[0])))
    }
}

fn word(clear: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(clear[1 + 8 * i..9 + 8 * i].try_into().expect("clearing word"))
}

enum Body<'a> {
    /// Notes in the clear, each its asset (0 for lamports), amount, owner and salt, that other accounts of the transaction pay for.
    Shield { nonce: u64, exits: &'a [u8], keys: &'a [u8], notes: &'a [u8] },
    Exit { salt: Dg, to: Dg, lamports: u64, fee: u64, spend: &'a [u8] },
    Renew { salt: Dg, spend: &'a [u8] },
    Swap(Trade<'a>),
    Flow(Flow<'a>),
    Collect(Collection<'a>),
    /// Spend one or two notes to pay other accounts (and optional token exits) in the same transaction.
    Pay { token: bool, salt: Dg, out: u64, spend: &'a [u8], keys: &'a [u8], exits: &'a [u8] },
}

struct Flow<'a> {
    tick: u8,
    has_pool_paid: bool,
    price: u64,
    size: u64,
    k_buy: u64,
    k_sell: u64,
    pool_paid: u64,
    /// Last slot and ciphertext digest of each order, its escrow spend, its two payout notes, and per-run `[into, out]` grains.
    until: &'a [u8],
    ciphertexts: &'a [u8],
    spends: &'a [u8],
    notes: &'a [u8],
    runs: &'a [u8],
}

impl Flow<'_> {
    fn n(&self) -> usize {
        self.spends.len() / SPENT
    }

    fn runs_n(&self) -> usize {
        self.runs.len() / 24
    }

    fn run_crossed(&self, r: usize) -> [u64; 2] {
        let b = &self.runs[24 * r..24 * r + 16];
        [u64::from_le_bytes(b[..8].try_into().expect("8 bytes")), u64::from_le_bytes(b[8..].try_into().expect("8 bytes"))]
    }

    fn run_fee(&self, r: usize) -> u64 {
        u64::from_le_bytes(self.runs[24 * r + 16..24 * (r + 1)].try_into().expect("8 bytes"))
    }

    /// Residual order to the pool (`flow_ask`), what it paid, and what the account moves (`FlowPaid::moves`).
    fn ask_and_moves(&self) -> Res<(Option<(Ask, u64)>, [i64; 2])> {
        let (mut into, mut out) = (0u128, 0u128);
        for r in 0..self.runs_n() {
            let [i, o] = self.run_crossed(r);
            into += u128::from(i);
            out += u128::from(o);
        }
        let n = u64::try_from(into.abs_diff(out)).map_err(|_| Refused::Amount)?;
        let money = n.checked_mul(self.price).filter(|x| *x < LIMIT).ok_or(Refused::Amount)?;
        let goods = n.checked_mul(self.size).filter(|x| *x < LIMIT).ok_or(Refused::Amount)?;
        let fee = (0..self.runs_n()).try_fold(0u64, |sum, r| sum.checked_add(self.run_fee(r)))
            .filter(|n| *n < LIMIT).ok_or(Refused::Amount)?;
        let (ask, mut m) = match into.cmp(&out) {
            Ordering::Equal => {
                if self.has_pool_paid || self.pool_paid != 0 {
                    return Err(Refused::Amount);
                }
                (None, [0, 0])
            }
            Ordering::Greater => {
                if !self.has_pool_paid || self.pool_paid < goods || self.pool_paid >= LIMIT {
                    return Err(Refused::Amount);
                }
                (Some((Ask { sell: 0, amount: money, least: goods }, self.pool_paid)), [-(money as i64), self.pool_paid as i64])
            }
            Ordering::Less => {
                if !self.has_pool_paid || self.pool_paid < money || self.pool_paid >= LIMIT {
                    return Err(Refused::Amount);
                }
                (Some((Ask { sell: 1, amount: goods, least: money }, self.pool_paid)), [self.pool_paid as i64, -(goods as i64)])
            }
        };
        m[0] = m[0].checked_sub(fee as i64).filter(|v| v.unsigned_abs() < LIMIT).ok_or(Refused::Amount)?;
        Ok((ask, m))
    }
}

struct Trade<'a> {
    ask: Ask,
    paid: u64,
    fee: u64,
    rate: [u64; 4],
    /// The last slot of each intent that is filled, its spend and its payout note.
    until: &'a [u8],
    spends: &'a [u8],
    payouts: &'a [u8],
    back: Dg,
    passed: &'a [u8],
}

/// An order for a public pool.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(C)]
pub struct Ask {
    pub sell: u64,
    pub amount: u64,
    pub least: u64,
}

const NOTE: usize = 72;

pub struct Op<'a> {
    of: Terms<'a>,
    body: Body<'a>,
    // A leg that leaves the waiting table untouched carries its root once.
    pending: Option<&'a D50>,
}

fn d50<'a>(r: &mut Reader<'a>) -> Res<&'a D50> {
    Ok(r.take(50)?.try_into().expect("50 bytes"))
}

fn root_at(b: &[u8], i: usize) -> Dg {
    dg(&b[32 * i..32 * i + 32])
}

impl<'a> Op<'a> {
    #[inline(never)]
    fn read(b: &'a [u8]) -> Res<Self> {
        let mut r = Reader(b);
        let all = r.take(KEY)?;
        let mut k = Reader(all);
        let (spend, clear, pool) = (k.take(50)?, k.take(50)?, d50(&mut k)?);
        let mut w = [0; 9];
        for w in &mut w {
            *w = k.u64()?;
        }
        let (verifier, sealed, tier) = (k.take(32)?, k.take(32)?, k.u8()?);
        // The circuits are those that the verifier's program has: of a key whose circuits are others, members of a committee check the legs.
        let of_l1 = spend[..32] == *sealed && spend[32..] == [0; 18] && clear[32..] == [0; 18];
        if !of_l1 || w[5..] != [LEVELS as u64, DEPTH as u64, NEAR, SPREAD] {
            return Err(Refused::Rule);
        }
        let of = Terms { asset: w[0], slack: [w[1], w[2]], floor: w[3], epoch_slots: w[4], pool, spend: sealed, clear: &clear[..32], verifier, tier, all };
        let body = match r.u8()? {
            0 => {
                let nonce = r.u64()?;
                let (n, k, x) = (r.u8()? as usize, r.u8()? as usize, r.u8()? as usize);
                if n == 0 || n > MOST_NOTES {
                    return Err(Refused::Shape);
                }
                Body::Shield { nonce, notes: r.take(NOTE * n)?, keys: r.take(32 * k)?, exits: r.take(80 * x)? }
            }
            1 => Body::Exit { salt: r.dg()?, to: r.dg()?, lamports: r.u64()?, fee: r.u64()?, spend: r.take(SPENT)? },
            2 => Body::Renew { salt: r.dg()?, spend: r.take(SPENT)? },
            3 => {
                let ask = Ask { sell: r.u8()? as u64, amount: r.u64()?, least: r.u64()? };
                let (paid, fee, rate) = (r.u64()?, r.u64()?, [r.u64()?, r.u64()?, r.u64()?, r.u64()?]);
                let (n, p) = (r.u8()? as usize, r.u8()? as usize);
                if ask.sell > 1 || n == 0 || n + p > SLOTS {
                    return Err(Refused::Shape);
                }
                Body::Swap(Trade { ask, paid, fee, rate, until: r.take(8 * n)?, spends: r.take(SPENT * n)?, payouts: r.take(32 * n)?, back: r.dg()?, passed: r.take(32 * p)? })
            }
            4 => {
                let (tick, has_pool_paid, n, runs_n) = (r.u8()?, r.u8()?, r.u8()? as usize, r.u8()? as usize);
                let (price, size, k_buy, k_sell, pool_paid) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?);
                if tick >= FLOW_TICKS
                    || has_pool_paid > 1
                    || n == 0
                    || n > MAX_FLOW_ORDERS
                    || runs_n != n.div_ceil(FLOW_RUN)
                    || price == 0
                    || size == 0
                    || k_buy > FLOW_GRAINS
                    || k_sell > FLOW_GRAINS
                    || (has_pool_paid == 0 && pool_paid != 0)
                {
                    return Err(Refused::Shape);
                }
                Body::Flow(Flow {
                    tick,
                    has_pool_paid: has_pool_paid == 1,
                    price,
                    size,
                    k_buy,
                    k_sell,
                    pool_paid,
                    until: r.take(8 * n)?,
                    ciphertexts: r.take(32 * n)?,
                    spends: r.take(SPENT * n)?,
                    notes: r.take(64 * n)?,
                    runs: r.take(24 * runs_n)?,
                })
            }
            COLLECT => Body::Collect(Collection::read(&mut r)?),
            PAY => {
                let token = r.u8()?;
                let salt = r.dg()?;
                let out = r.u64()?;
                let (k, x) = (r.u8()? as usize, r.u8()? as usize);
                if token > 1 || k == 0 || k > MAX_PAY_OPENING || x > MAX_PAY_OPENING {
                    return Err(Refused::Shape);
                }
                Body::Pay { token: token == 1, salt, out, spend: r.take(SPENT)?, keys: r.take(32 * k)?, exits: r.take(80 * x)? }
            }
            _ => return Err(Refused::Shape),
        };
        let pending = if r.0.is_empty() { None } else { Some(d50(&mut r)?) };
        if r.0.is_empty() { Ok(Op { of, body, pending }) } else { Err(Refused::Shape) }
    }

    /// The digest that the account's key goes by (`ShieldedKey::digest`).
    #[inline(never)]
    fn vk(&self) -> D50 {
        let k = self.of.all;
        digest50_framed(b"solana-squared.vk.shielded/v4", &[&k[..50], &k[50..100], &k[100..150], &k[150..222], &k[222..]])
    }

    fn spends(&self) -> &'a [u8] {
        match &self.body {
            Body::Shield { .. } | Body::Collect(_) => &[],
            Body::Exit { spend, .. } | Body::Renew { spend, .. } | Body::Pay { spend, .. } => spend,
            Body::Swap(t) => t.spends,
            Body::Flow(f) => f.spends,
        }
    }

    /// Its nullifiers, two a spend.
    fn nullifiers(&self) -> usize {
        self.spends().len() / SPENT * 2
    }

    fn nullifier(&self, i: usize) -> &'a [u8] {
        let at = i / 2 * SPENT + 32 + i % 2 * 32;
        &self.spends()[at..at + 32]
    }

    fn proofs(&self) -> usize {
        match &self.body {
            Body::Flow(f) => f.n() + f.runs_n(),
            Body::Collect(_) => 1,
            _ => self.spends().len() / SPENT + matches!(self.body, Body::Swap(_)) as usize,
        }
    }

    /// How many notes it makes, and which, in the tree's order.
    fn notes(&self) -> usize {
        match &self.body {
            Body::Shield { notes, .. } => notes.len() / NOTE,
            Body::Exit { .. } | Body::Renew { .. } | Body::Pay { .. } => 3,
            Body::Swap(t) => 3 * t.payouts.len() / 32 + 1,
            Body::Flow(f) => 3 * f.n(),
            Body::Collect(_) => 2,
        }
    }

    fn note(&self, i: usize) -> Dg {
        match &self.body {
            Body::Collect(c) => root_at(c.slot, 1 + i),
            Body::Shield { notes, .. } => {
                let mut r = Reader(&notes[NOTE * i..NOTE * (i + 1)]);
                let mut w = [0; 16];
                (w[0], w[4]) = (r.u64().expect("8 bytes"), r.u64().expect("8 bytes"));
                w[5..9].copy_from_slice(&r.dg().expect("32 bytes"));
                (0..3).for_each(|k| w[13 + k] = r.u64().expect("8 bytes"));
                hashed(NOTE_TAG, &w)
            }
            Body::Exit { spend, .. } | Body::Renew { spend, .. } | Body::Pay { spend, .. } => root_at(spend, 3 + i),
            Body::Swap(t) => {
                let n = t.payouts.len() / 32;
                match i.checked_sub(n) {
                    None => root_at(t.payouts, i),
                    Some(0) => t.back,
                    // The change of each: the second and third notes of its spend.
                    Some(k) => root_at(&t.spends[(k - 1) / 2 * SPENT..], 4 + (k - 1) % 2),
                }
            }
            Body::Flow(f) => {
                let two_n = 2 * f.n();
                match i.checked_sub(two_n) {
                    None => root_at(f.notes, i),
                    Some(k) => root_at(&f.spends[k * SPENT..], 4),
                }
            }
        }
    }

    /// The statement of the proof number `i`, by the digest under which the verifier has it.
    #[inline(never)]
    fn statement(&self, k: &impl Keccak256Oracle, of: &[Dg; 8], i: usize) -> [u8; 32] {
        let scope = self.scope(of);
        let mut p = Public::new();
        let n_spends = self.spends().len() / SPENT;
        if let Body::Collect(c) = &self.body {
            p.dg(&dg(&self.of.pool[..32]));
            p.dg(&ZERO);
            p.dg(&[self.of.asset, 0, 0, 0]);
            p.word(c.clear[0] as u64);
            (0..4).for_each(|i| p.word(word(c.clear, i)));
            (0..3).for_each(|i| p.dg(&root_at(c.slot, i)));
        } else if let (Body::Swap(t), true) = (&self.body, i == n_spends) {
            let moves = [of[3][0] as i64, of[3][2] as i64];
            p.dg(&ZERO);
            p.dg(&[self.of.asset, 0, 0, 0]);
            t.rate.iter().for_each(|w| p.word(*w));
            for (d, slack) in moves.into_iter().zip(self.of.slack) {
                p.word(d.max(0) as u64);
                p.word(d.min(0).unsigned_abs());
                p.word(slack);
            }
            p.word(NEAR);
            p.dg(&t.back);
            let (n, q) = (t.payouts.len() / 32, t.passed.len() / 32);
            for j in 0..SLOTS {
                let (x, y) = if j < n { (root_at(&t.spends[j * SPENT..], 3), root_at(t.payouts, j)) } else if j < n + q { (root_at(t.passed, j - n), ZERO) } else { (ZERO, ZERO) };
                p.dg(&x);
                p.dg(&y);
            }
        } else if let (Body::Flow(f), true) = (&self.body, i >= n_spends) {
            let r = i - n_spends;
            let [into, out] = f.run_crossed(r);
            p.dg(&dg(&self.of.pool[..32]));
            p.dg(&ZERO);
            p.dg(&[self.of.asset, 0, 0, 0]);
            for w in [u64::from(f.tick), f.price, f.size, f.k_buy, f.k_sell, into, out] {
                p.word(w);
            }
            for j in 0..FLOW_RUN {
                let idx = r * FLOW_RUN + j;
                if idx < n_spends {
                    p.dg(&root_at(&f.spends[idx * SPENT..], 3));
                    p.dg(&root_at(f.notes, 2 * idx));
                    p.dg(&root_at(f.notes, 2 * idx + 1));
                } else {
                    p.dg(&ZERO);
                    p.dg(&ZERO);
                    p.dg(&ZERO);
                }
            }
            for j in 0..FLOW_RUN {
                let idx = r * FLOW_RUN + j;
                if idx < n_spends {
                    p.dg(&root_at(&f.spends[idx * SPENT..], 5));
                } else {
                    p.dg(&ZERO);
                }
            }
            p.word(f.run_fee(r));
        } else {
            let s = &self.spends()[i * SPENT..(i + 1) * SPENT];
            let (asset, out, binding) = match &self.body {
                // Whether the sum is in range is `read`'s to say.
                Body::Exit { to, lamports, fee, .. } => (
                    ZERO,
                    lamports.wrapping_add(*fee),
                    hash32(b"solana-squared.shielded-exit/v1", &[bytes(&scope), bytes(to), &lamports.to_le_bytes(), &fee.to_le_bytes()]),
                ),
                Body::Pay { token, out, .. } => (
                    if *token { [self.of.asset, 0, 0, 0] } else { ZERO },
                    *out,
                    hash32(b"solana-squared.shielded-pay/v1", &[bytes(&scope), bytes(&of[0]), &out.to_le_bytes()]),
                ),
                Body::Swap(t) => (ZERO, 0, hash32(b"solana-squared.intent/v1", &[bytes(&scope), &self.vk(), &t.until[8 * i..8 * i + 8]])),
                Body::Flow(f) => (
                    ZERO,
                    0,
                    hash32(
                        b"solana-squared.flow-order/v2",
                        &[bytes(&scope), &self.of.pool[..32], &f.until[8 * i..8 * i + 8], &f.ciphertexts[32 * i..32 * i + 32]],
                    ),
                ),
                _ => (ZERO, 0, hash32(b"solana-squared.shielded-renew/v1", &[bytes(&scope)])),
            };
            p.dg(&root_at(s, 0));
            p.dg(&scope);
            (1..6).for_each(|j| p.dg(&root_at(s, j)));
            p.dg(&asset);
            p.word(out);
            p.dg(&binding);
        }
        p.root(k)
    }

    /// What the account's notes are scoped to: the ledger and the account (`shielded_note::scope`).
    fn scope(&self, of: &[Dg; 8]) -> Dg {
        hash32(b"solana-squared.shielded-scope/v1", &[bytes(&of[6]), bytes(&of[1])])
    }
}

fn hash32(tag: &[u8], parts: &[&[u8]]) -> Dg {
    short(&digest50_framed(tag, parts))
}

/// Public words of a circuit whose first words they are, as the verifier's statement has them.
struct Public {
    b: [u8; 2 + 10 * PUBLIC],
    n: usize,
}

const PUBLIC: usize = 20 + 16 * FLOW_RUN;
const _: () = assert!(PUBLIC >= 23 + 8 * SLOTS);

impl Public {
    fn new() -> Self {
        Public { b: [0; 2 + 10 * PUBLIC], n: 0 }
    }

    fn word(&mut self, w: u64) {
        let at = 2 + 10 * self.n;
        self.b[at..at + 2].copy_from_slice(&(self.n as u16).to_le_bytes());
        self.b[at + 2..at + 10].copy_from_slice(&w.to_le_bytes());
        self.n += 1;
    }

    fn dg(&mut self, x: &Dg) {
        x.iter().for_each(|w| self.word(*w));
    }

    fn root(mut self, k: &impl Keccak256Oracle) -> [u8; 32] {
        self.b[..2].copy_from_slice(&(self.n as u16).to_le_bytes());
        let one = k.keccak256(&self.b[..2 + 10 * self.n]);
        k.keccak256_slices(&[&1u16.to_le_bytes(), &one])
    }
}

// --- The nullifiers' blocks ---

/// The block that is number `j` of the cover of `[born, h)` (`routed_nullifiers::cover`): its level and its number there.
fn cover(born: u64, h: u64, j: usize) -> Option<(u32, u64)> {
    let mut left = j;
    let mut is = |b| {
        let hit = left == 0;
        left = left.wrapping_sub(1);
        hit.then_some(b)
    };
    let (mut n, mut l, mut q) = (LEVELS as u32, 0u32, born);
    let (mut i, mut p, mut r) = loop {
        let start = q << l;
        if n == 0 {
            let m = (h - start) >> l;
            if (left as u64) < m {
                return Some((l, q + left as u64));
            }
            left -= m as usize;
            break (l, q + m, h - ((q + m) << l));
        }
        if h < start + (1 << l) {
            break (l, q, h - start);
        }
        if q % 2 == 1 {
            if let Some(b) = is((l, q)) {
                return Some(b);
            }
            q = (q + 1) / 2;
        } else {
            q /= 2;
        }
        l += 1;
        n -= 1;
    };
    while i > 0 {
        i -= 1;
        if 1 << i <= r {
            if left == 0 {
                return Some((i, 2 * p));
            }
            left -= 1;
            p = 2 * p + 1;
            r -= 1 << i;
        } else {
            p *= 2;
        }
    }
    None
}

/// The value a nullifier has in a block (`routed_nullifiers::routed_nullifier`).
fn routed(nf: &[u8], level: u32, run: u64) -> D50 {
    let mut msg = [0; 54];
    msg[..10].copy_from_slice(b"DRG-RNF/v1");
    msg[10..42].copy_from_slice(nf);
    msg[42..46].copy_from_slice(&level.to_le_bytes());
    msg[46..].copy_from_slice(&run.to_le_bytes());
    let mut out = [0; 50];
    turboshake256(&msg, 0x1F, &mut out);
    out[49] = 1 + out[49] % 254;
    out
}

fn leaf(lo: &D50, hi: &D50) -> D50 {
    let mut b = [0; 100];
    b[..50].copy_from_slice(lo);
    b[50..].copy_from_slice(hi);
    hash_leaf(&b)
}

/// The root over `x` at leaf `i` by its siblings, from the lowest.
#[inline(never)]
fn root_over(mut x: D50, i: u64, path: &[u8]) -> D50 {
    for (l, s) in path.chunks_exact(50).enumerate() {
        let s = s.try_into().expect("50 bytes");
        x = if i >> l & 1 == 1 { hash_node(s, &x) } else { hash_node(&x, s) };
    }
    x
}

const PATH: usize = 50 * DEPTH;

/// The map of closed blocks (`tree::Trie`) is under BLAKE3: what it hashes, by a tag of eight bytes.
fn map_hash(tag: &[u8; 8], a: &[u8], b: &[u8]) -> Dg {
    dg(&crate::blake3::hash(&[tag, a, b]).expect("at most a chunk"))
}

/// A block's place in the map, whose bits lead to it.
fn place(level: u32, run: u64) -> Dg {
    let mut k = [0; 50];
    k[..8].copy_from_slice(b"DRG-RNB1");
    k[8..12].copy_from_slice(&level.to_le_bytes());
    k[12..20].copy_from_slice(&run.to_le_bytes());
    map_hash(b"SSQPLACE", &k, &[])
}

fn value(root: &D50) -> Dg {
    map_hash(b"SSQVALUE", root, &[])
}

fn entry(place: &Dg, value: &Dg) -> Dg {
    map_hash(b"SSQLEAF1", bytes(place), bytes(value))
}

fn bit(p: &Dg, i: usize) -> bool {
    bytes(p)[i / 8] >> (7 - i % 8) & 1 == 1
}

fn branch(p: &Dg, depth: usize, x: &Dg, other: &Dg) -> Dg {
    let (l, r) = if bit(p, depth) { (other, x) } else { (x, other) };
    map_hash(b"SSQNODE1", bytes(l), bytes(r))
}

/// The map's root with `x` at the end of the path to `p`, given what is beside the path, from the root down.
fn map_root(p: &Dg, mut x: Dg, beside: &[u8]) -> Dg {
    for i in (0..beside.len() / 32).rev() {
        x = branch(p, i, &x, &root_at(beside, i));
    }
    x
}

/// The path to a place in the map, from a witness: what is beside it.
fn beside<'a>(r: &mut Reader<'a>) -> Res<&'a [u8]> {
    let n = r.u8()? as usize;
    r.take(32 * n)
}

/// The map's root after `v` is put at `p`, where nothing is yet. What the path ends in is nothing, or another entry's leaf.
#[inline(never)]
fn put(root: &Dg, p: &Dg, v: &Dg, r: &mut Reader<'_>) -> Res<Dg> {
    let beside = beside(r)?;
    let n = beside.len() / 32;
    let mut new = entry(p, v);
    let old = if r.u8()? == 0 {
        ZERO
    } else {
        let (q, w) = (r.dg()?, r.dg()?);
        let old = entry(&q, &w);
        // They part at some later bit, and above it nothing is beside them.
        let part = (n..256).find(|i| bit(p, *i) != bit(&q, *i)).ok_or(Refused::Rule)?;
        new = branch(p, part, &new, &old);
        for i in (n..part).rev() {
            new = branch(p, i, &new, &ZERO);
        }
        old
    };
    if map_root(p, old, beside) != *root {
        return Err(Refused::Account);
    }
    Ok(map_root(p, new, beside))
}

// --- The run ---

/// Begin a leg. Data: the transaction, the account, its commitment after, lamports, asset and amount moved in, the commitment before, the nonce, the slot; then how
/// many active nullifiers there is room for, and the bytes of the op and of the witness (`u32` each).
#[inline(never)]
pub fn begin(h: &mut Head, m: &mut [u8], data: &[u8]) -> Res {
    h.idle()?;
    let mut r = Reader(data);
    let (tx, account, com) = (r.dg()?, r.dg()?, r.dg()?);
    let moves = [r.u64()?, r.u64()?, r.u64()?, 0];
    let (before, nonce, slot) = (r.dg()?, r.u64()?, r.u64()?);
    let (room, op, wit) = (r.u32()?, r.u32()?, r.u32()?);
    if !r.0.is_empty() {
        return Err(Refused::Shape);
    }
    let run = m.get_mut(at(h)..).and_then(|m| m.get_mut(..RUN)).filter(|m| m.as_ptr() as usize % 8 == 0).ok_or(Refused::Memory)?;
    // Whatever was written there, nothing of it is taken for work done.
    run.fill(0);
    // SAFETY: aligned and of its size, and zeros are one.
    let run = unsafe { &mut *run.as_mut_ptr().cast::<Run>() };
    (run.room, run.op, run.wit) = (room as u64, op as u64, wit as u64);
    run.of = [tx, account, com, moves, before, ZERO, h.inst, [1, nonce, slot, 0]];
    let p = parts(h, m)?;
    let o = Op::read(p.op)?;
    p.run.of[5] = short(&o.vk());
    p.run.proofs = (1 << o.proofs()) - 1;
    let v = &p.view;
    let extra = if matches!(o.body, Body::Collect(_)) { COLLECTION_ROOM } else { o.nullifiers() };
    let most = v.before.checked_add(v.now).and_then(|n| n.checked_add(extra as u64));
    if v.next >> (2 * QUADS) != 0 || v.n_anchors as usize > ANCHORS || most.is_none_or(|n| n > p.run.room) {
        return Err(Refused::Account);
    }
    h.phase = super::SHIELDED;
    Ok(())
}

/// Take the word of the verifier's program `owner` for one of the leg's proofs: that of a stage which has finished a check.
#[inline(never)]
pub fn spent(h: &Head, m: &mut [u8], k: &impl Keccak256Oracle, owner: &Key, stage: &[u8], i: u8) -> Res {
    if h.magic != super::MAGIC || h.phase != super::SHIELDED {
        return Err(Refused::State);
    }
    let p = parts(h, m)?;
    let o = Op::read(p.op)?;
    if i as usize >= o.proofs() || stage.len() < STAGE_STATE_OFF || owner[..] != *o.of.verifier {
        return Err(Refused::Signature);
    }
    let n_spends = o.spends().len() / SPENT;
    let of: &[u8] = if (i as usize) < n_spends {
        o.of.spend
    } else if matches!(o.body, Body::Flow(_)) {
        &FLOW_KEY_SBF
    } else if matches!(o.body, Body::Collect(_)) {
        &SELF_KEY_SBF
    } else {
        o.of.clear
    };
    let done = stage[..8] == STAGE_MAGIC[..]
        && stage[STAGE_PHASE] == PHASE_VERIFIED
        && stage[STAGE_KIND] == STAGE_KIND_SLAB
        && matches!(stage[STAGE_TIER], TIER_EVERYDAY80 | TIER_STANDARD128)
        && stage[STAGE_TIER] >= o.of.tier
        && stage[STAGE_BATCH_COUNT..STAGE_BATCH_COUNT + 2] == [1, 0]
        && stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT] == of[..]
        && stage[STAGE_STATEMENTS_ROOT..STAGE_TIER] == o.statement(k, &p.run.of, i as usize);
    if !done {
        return Err(Refused::Signature);
    }
    p.run.shown |= 1 << i;
    Ok(())
}

/// Blocks of the sponge that may still be paid for.
struct Budget(u64);

impl Budget {
    fn pay(&mut self, blocks: u64) -> bool {
        let ok = self.0 >= blocks;
        if ok {
            self.0 -= blocks;
        }
        ok
    }
}

/// Carry the leg on for `units`: whether it is done. Then its claim holds.
pub fn go(h: &mut Head, m: &mut [u8], units: u64) -> Res<bool> {
    if h.magic != super::MAGIC || h.phase != super::SHIELDED {
        return Err(Refused::State);
    }
    let mut p = parts(h, m)?;
    let mut left = Budget(units.saturating_sub(super::price::CALL) / BLOCK);
    loop {
        let on = match p.run.stage {
            BEFORE => digest(&mut p, &mut left)?.map(|d| if d == p.run.of[4] { Ok(ADVANCE) } else { Err(Refused::Account) }).transpose()?,
            ADVANCE => advance(&mut p, &mut left)?.then_some(READ),
            READ => left.pay(60).then(|| read(&p)).transpose()?.map(|()| SPEND),
            SPEND => spend(&mut p, &mut left)?.then_some(ADD),
            ADD => add(&mut p, &mut left)?.then_some(AFTER),
            _ => {
                let Some(d) = digest(&mut p, &mut left)? else { return Ok(false) };
                if d != p.run.of[2] {
                    return Err(Refused::Account);
                }
                if p.run.shown != p.run.proofs {
                    return Err(Refused::Signature);
                }
                let of = p.run.of;
                h.phase = IDLE;
                let o = Op::read(p.op)?;
                match o.body {
                    Body::Swap(t) => {
                        h.order = Order { tx: of[0], pool: dg(&o.of.pool[..32]), asset: o.of.asset, ask: t.ask, paid: t.paid };
                        h.phase = super::ORDERED;
                    }
                    Body::Flow(f) => {
                        if let Some((ask, paid)) = f.ask_and_moves()?.0 {
                            h.order = Order { tx: of[0], pool: dg(&o.of.pool[..32]), asset: o.of.asset, ask, paid };
                            h.phase = super::ORDERED;
                        }
                    }
                    _ => {}
                }
                h.foreign += 1;
                h.holds(&of);
                return Ok(true);
            }
        };
        let Some(next) = on else { return Ok(false) };
        (p.run.stage, p.run.part, p.run.sub) = (next, 0, 0);
    }
}

fn pay(left: &mut Budget, blocks: usize) -> bool {
    left.pay(blocks as u64)
}

/// The commitment of the account in the memory (`View::commitment`), in as many calls as it takes. Those of its parts that grow with what was spent, the values of the two
/// active epochs, have digests of their own.
#[inline(never)]
fn digest(p: &mut Parts<'_>, left: &mut Budget) -> Res<Option<Dg>> {
    const LABEL: &[u8; 31] = b"solana-squared.routed-active/v1";
    let v = &*p.view;
    let (a, b) = (50 * v.before as usize, 50 * v.now as usize);
    while p.run.lists < 2 {
        let list = if p.run.lists == 0 { &p.sets[..a] } else { &p.sets[a..a + b] };
        // As `digest50_framed` lays out the label, how many there are, and each.
        let mut head = [0; 8 + 31 + 8 + 8 + 8];
        head[..8].copy_from_slice(&31u64.to_le_bytes());
        head[8..39].copy_from_slice(LABEL);
        for (i, w) in [8, list.len() as u64 / 50, list.len() as u64].iter().enumerate() {
            head[39 + 8 * i..47 + 8 * i].copy_from_slice(&w.to_le_bytes());
        }
        let total = head.len() + list.len();
        let mut s = Sponge::from_raw_parts(p.run.state, 0, 12).ok_or(Refused::State)?;
        loop {
            let from = p.run.fed as usize;
            let to = (from + super::RATE).min(total);
            if !left.pay(1) {
                p.run.state = s.raw_parts().0;
                return Ok(None);
            }
            let mut start = 0;
            for x in [&head[..], list] {
                let (a, b) = (from.max(start), to.min(start + x.len()));
                if a < b {
                    s.absorb(&x[a - start..b - start]);
                }
                start += x.len();
            }
            p.run.fed = to as u64;
            if to - from < super::RATE {
                break;
            }
        }
        let mut d = [0; 50];
        s.finalize_into(0x1F, &mut d);
        p.run.list[p.run.lists as usize] = words50(&d);
        (p.run.state, p.run.fed) = ([0; 25], 0);
        p.run.lists += 1;
    }
    let op = Op::read(p.op)?;
    let pending = if let Body::Collect(c) = &op.body {
        let end = p.sets.len().checked_sub(50 * COLLECTION_ROOM).ok_or(Refused::Memory)?;
        let Some(root) = c.fold(p.run, &mut p.sets[end..], left)? else { return Ok(None) };
        root
    } else {
        op.pending.copied()
    };
    if pending.is_some() && !left.pay(2) {
        return Ok(None);
    }
    // The open blocks and the notes' tree are some thirty blocks at most, and the roots come to them.
    if !left.pay(32 + (32 * v.n_anchors).div_ceil(super::RATE as u64)) {
        return Ok(None);
    }
    p.run.lists = 0;
    Ok(Some(commitment(v, &p.run.list, pending.as_ref())))
}

fn digit(next: u64, l: usize) -> usize {
    (next >> (2 * l)) as usize & 3
}

/// [`digest`], given those of the two active lists.
#[inline(never)]
fn commitment(v: &View, lists: &[[u64; 7]; 2], pending: Option<&D50>) -> Dg {
    let mut open = [0; 66 * (LEVELS + 1)];
    for (o, b) in v.open.iter().zip(open.chunks_exact_mut(66)) {
        b[..8].copy_from_slice(&o.run.to_le_bytes());
        b[8..58].copy_from_slice(&bytes50(&o.root));
        b[58..].copy_from_slice(&o.next.to_le_bytes());
    }
    let mut head = [0; 32];
    for (w, b) in [LEVELS as u64, DEPTH as u64, v.start, v.cur].iter().zip(head.chunks_exact_mut(8)) {
        b.copy_from_slice(&w.to_le_bytes());
    }
    let nullifiers = digest50_framed(b"solana-squared.routed-nullifiers/v2", &[&head, &bytes50(&lists[0]), &bytes50(&lists[1]), &open, bytes(&v.closed)]);
    let mut s = Sponge::new(12);
    let label = b"solana-squared.shielded-notes/v1";
    s.absorb_u64(label.len() as u64);
    s.absorb(label);
    s.absorb_u64(4);
    s.absorb(&(v.next as u32).to_le_bytes());
    s.absorb_u64((0..QUADS).map(|l| 32 * digit(v.next, l) as u64).sum());
    (0..QUADS).for_each(|l| v.left[l][..digit(v.next, l)].iter().for_each(|x| { s.absorb(bytes(x)); }));
    let mut growing = [0; 50];
    s.finalize_into(0x1F, &mut growing);
    if let Some(root) = pending {
        growing = digest50_framed(b"solana-squared.flow-pending/v2", &[&growing, root]);
    }
    // SAFETY: words are bytes.
    let anchors = unsafe { core::slice::from_raw_parts(v.anchors.as_ptr().cast::<u8>(), 32 * v.n_anchors as usize) };
    short(&digest50_framed(b"solana-squared.shielded/v3", &[&growing, anchors, &nullifiers]))
}

/// The witness from where it is used up to.
fn witness<'a>(p: &Parts<'a>) -> Reader<'a> {
    Reader(&p.wit[p.run.used as usize..])
}

/// End the epochs before the leg's (`RoutedVerifier::advance_to`).
#[inline(never)]
fn advance(p: &mut Parts<'_>, left: &mut Budget) -> Res<bool> {
    let epoch = p.run.of[7][2] / Op::read(p.op)?.of.epoch_slots.max(1);
    // What a new block's tree is, once a call.
    if p.view.cur < epoch && !pay(left, 2 * DEPTH + 2) {
        return Ok(false);
    }
    let empty = if p.view.cur < epoch { words50(&genesis()) } else { [0; 7] };
    while p.view.cur < epoch {
        let c = p.view.cur;
        while p.run.sub as usize <= LEVELS && (c + 1) % (1 << p.run.sub) == 0 {
            // Both roots of a path in the map, which has two entries an epoch: a path of twenty is of a million of them.
            if !pay(left, 46) {
                return Ok(false);
            }
            let l = p.run.sub as usize;
            let mut r = witness(p);
            let root = bytes50(&p.view.open[l].root);
            p.view.closed = put(&p.view.closed, &place(l as u32, c >> l), &value(&root), &mut r)?;
            p.run.used = (p.wit.len() - r.0.len()) as u64;
            p.view.open[l] = Open { run: (c + 1) >> l, root: empty, next: 1 };
            p.run.sub += 1;
        }
        let (a, b) = (50 * p.view.before as usize, 50 * p.view.now as usize);
        p.sets.copy_within(a..a + b, 0);
        (p.view.before, p.view.now, p.view.cur, p.run.sub) = (p.view.now, 0, c + 1, 0);
    }
    Ok(true)
}

/// The root of a block's tree without nullifiers: the gap from the least value to the greatest, and empty leaves.
#[inline(never)]
fn genesis() -> D50 {
    let (mut x, mut e) = (leaf(&[0; 50], &[0xFF; 50]), leaf(&[0; 50], &[0; 50]));
    for _ in 0..DEPTH {
        x = hash_node(&x, &e);
        e = hash_node(&e, &e);
    }
    x
}

/// What a trade moves into the account (`shielded_amm::moves`), for a pool that is another account.
fn traded(k: &Terms<'_>, t: &Trade<'_>) -> Option<[i64; 2]> {
    let [amount, paid, fee] = [t.ask.amount, t.paid, t.fee].map(|n| i64::try_from(n).ok().filter(|n| *n < LIMIT as i64));
    let (amount, paid, fee) = (amount?, paid?, fee?);
    let m = if t.ask.sell == 1 { [paid - fee, -amount] } else { [-amount - fee, paid] };
    let whole = paid != 0 && m.iter().all(|n| n.unsigned_abs() >= k.floor.max(1) && n.unsigned_abs() < LIMIT) && (m[0] > 0) != (m[1] > 0);
    whole.then_some(m)
}

/// Whether an account that moves `m` may pay its owners `rate` (Lean `SwapPub.Priced`).
fn priced(m: [i64; 2], rate: &[u64; 4]) -> bool {
    if rate.iter().any(|w| *w == 0 || *w >= RATE_LIMIT) {
        return false;
    }
    let ([l, t], [a, b, c, d]) = (m.map(|n| u128::from(n.unsigned_abs())), rate.map(u128::from));
    let as_good = |off: u64, gave: u128, gotten: u128, x: u128, y: u128| gotten * x * (PARTS - u128::from(off)) <= y * gave * PARTS;
    let (lamports, tokens) = if m[0] < 0 { (1, SPREAD) } else { (SPREAD, 1) };
    as_good(lamports, l, t, a, b) && as_good(tokens, t, l, d, c) && b * c <= a * d
}

/// Whether the op is one that the account's key takes, in this transaction, and moves what the leg does (`shielded_amm::Op::apply`).
#[inline(never)]
fn read(p: &Parts<'_>) -> Res {
    let (o, of) = (Op::read(p.op)?, &p.run.of);
    let (k, slot) = (&o.of, of[7][2]);
    if k.floor == 0 || k.floor >= LIMIT || k.asset == 0 {
        return Err(Refused::Rule);
    }
    // The digest of a transaction: its salt, what it pays above, and its accounts in order.
    let tx = |salt: &Dg, owed: &Dg, keys: &[u8]| (0..keys.len() / 32).fold(compress(&ZERO, &compress(salt, owed)), |x, i| compress(&x, &root_at(keys, i)));
    let known = |s: &[u8]| s.chunks_exact(SPENT).all(|s| p.view.anchors[..p.view.n_anchors as usize].contains(&root_at(s, 0)));
    let (named, moved) = match &o.body {
        Body::Shield { nonce, exits, keys, notes } => {
            let mut cms = [ZERO; MOST_NOTES];
            let (n, mut sum) = (o.notes(), [0i64; 2]);
            for (i, note) in notes.chunks_exact(NOTE).enumerate() {
                let mut r = Reader(note);
                let (asset, amount) = (r.u64()?, i64::try_from(r.u64()?).map_err(|_| Refused::Amount)?);
                let side = if asset == 0 { 0 } else if asset == k.asset { 1 } else { return Err(Refused::Rule) };
                sum[side] = sum[side].checked_add(amount).ok_or(Refused::Amount)?;
                cms[i] = o.note(i);
            }
            // SAFETY: words are bytes.
            let cms = unsafe { core::slice::from_raw_parts(cms.as_ptr().cast::<u8>(), 32 * n) };
            let salt = hash32(b"solana-squared.shield/v1", &[cms, &nonce.to_le_bytes()]);
            let owed = exits.chunks_exact(80).rev().fold(ZERO, |rest, x| {
                let mut r = Reader(x);
                let mut w = || r.u64().expect("8 bytes");
                let to = [w(), w(), w(), w()];
                owe(&Crossing { to, n: w(), kind: w(), data: [w(), w(), w(), w()] }, &rest)
            });
            (tx(&salt, &owed, keys), sum)
        }
        Body::Exit { salt, to, lamports, fee, spend } => {
            let out = lamports.checked_add(*fee).filter(|n| *n < LIMIT && *n != 0).ok_or(Refused::Amount)?;
            if !known(spend) {
                return Err(Refused::Rule);
            }
            (tx(salt, &owe(&Crossing::value(*to, *lamports), &ZERO), bytes(&of[1])), [-(out as i64), 0])
        }
        Body::Collect(c) => (tx(&c.salt, &ZERO, bytes(&of[1])), [0, 0]),
        Body::Pay { token, salt, out, spend, keys, exits } => {
            let out = Some(*out).filter(|n| *n < LIMIT && *n != 0).ok_or(Refused::Amount)?;
            if !known(spend) || !(0..keys.len() / 32).any(|i| root_at(keys, i) == of[1]) {
                return Err(Refused::Rule);
            }
            let mut owed = ZERO;
            for x in exits.chunks_exact(80).rev() {
                let mut r = Reader(x);
                let mut w = || r.u64().expect("8 bytes");
                let to = [w(), w(), w(), w()];
                let c = Crossing { to, n: w(), kind: w(), data: [w(), w(), w(), w()] };
                if !c.is_token() {
                    return Err(Refused::Rule);
                }
                owed = owe(&c, &owed);
            }
            let moved = if *token { [0, -(out as i64)] } else { [-(out as i64), 0] };
            (tx(salt, &owed, keys), moved)
        }
        Body::Renew { salt, spend } => {
            if !known(spend) {
                return Err(Refused::Rule);
            }
            (tx(salt, &ZERO, bytes(&of[1])), [0, 0])
        }
        Body::Swap(t) => {
            let late = t.until.chunks_exact(8).any(|u| slot > u64::from_le_bytes(u.try_into().expect("8 bytes")));
            let m = traded(k, t).ok_or(Refused::Amount)?;
            if late || !priced(m, &t.rate) || !known(t.spends) || t.passed.chunks_exact(32).any(|x| x == [0; 32]) {
                return Err(Refused::Rule);
            }
            // The pool's leg says that it is this transaction's.
            (of[0], m)
        }
        Body::Flow(f) => {
            let late = f.until.chunks_exact(8).any(|u| slot > u64::from_le_bytes(u.try_into().expect("8 bytes")));
            let zero_escrow = f.spends.chunks_exact(SPENT).any(|s| root_at(s, 3) == ZERO || root_at(s, 5) == ZERO);
            let zero_note = f.notes.chunks_exact(32).any(|x| x == [0; 32]);
            if late || !known(f.spends) || zero_escrow || zero_note {
                return Err(Refused::Rule);
            }
            let (_, m) = f.ask_and_moves()?;
            (of[0], m)
        }
    };
    let asked = of[3][1] == k.asset || of[3][1..3] == [0, 0];
    if named != of[0] || !asked || of[3][0] != moved[0] as u64 || of[3][2] != moved[1] as u64 {
        return Err(Refused::Amount);
    }
    Ok(())
}

/// Record the leg's nullifiers, each shown unspent since the account's first epoch (`RoutedVerifier::{accept, commit}`).
#[inline(never)]
fn spend(p: &mut Parts<'_>, left: &mut Budget) -> Res<bool> {
    let o = Op::read(p.op)?;
    while (p.run.part as usize) < o.nullifiers() {
        let nf = o.nullifier(p.run.part as usize);
        // The first word of a nullifier's witness is the end of what its openings show, and the rest of it follows.
        if !history(p, nf, left)? {
            return Ok(false);
        }
        (p.run.part, p.run.sub) = (p.run.part + 1, 0);
    }
    Ok(true)
}

/// The next parts of a nullifier's witness: 0 is where its horizon is, then its openings, then its insertions. `sub` counts them, and the horizon is read again
/// from the start of the witness of this nullifier, which `state[0]` has meanwhile: no digest is under way.
#[inline(never)]
fn history(p: &mut Parts<'_>, nf: &[u8], left: &mut Budget) -> Res<bool> {
    let (start, cur) = (p.view.start, p.view.cur);
    if p.run.sub == 0 {
        if !pay(left, 4) {
            return Ok(false);
        }
        let mut r = witness(p);
        let until = r.u64()?;
        if !(start <= until && until <= cur && cur - until <= 1) {
            return Err(Refused::Rule);
        }
        for e in until..=cur {
            let x = routed(nf, 0, e);
            let (a, b) = (50 * p.view.before as usize, 50 * p.view.now as usize);
            let of = if e == cur { &p.sets[a..a + b] } else { &p.sets[..a] };
            if of.chunks_exact(50).any(|y| y == x) {
                return Err(Refused::Rule);
            }
        }
        (p.run.state[0], p.run.used, p.run.sub) = (until, (p.wit.len() - r.0.len()) as u64, 1);
    }
    while let Some((level, run)) = cover(start, p.run.state[0], p.run.sub as usize - 1) {
        if !pay(left, DEPTH + 60) {
            return Ok(false);
        }
        let mut r = witness(p);
        opened(&p.view.closed, &routed(nf, level, run), level, run, &mut r)?;
        (p.run.used, p.run.sub) = ((p.wit.len() - r.0.len()) as u64, p.run.sub + 1);
    }
    // Which level is next is told by what is left of the cover: it is over.
    let past = (0..).find(|j| cover(start, p.run.state[0], *j).is_none()).unwrap_or(0) as u64 + 1;
    while p.run.sub - past <= LEVELS as u64 {
        if !pay(left, 4 * DEPTH + 6) {
            return Ok(false);
        }
        let l = (p.run.sub - past) as usize;
        let (x, mut r) = (routed(nf, l as u32, cur >> l), witness(p));
        insert(&mut p.view.open[l], &x, &mut r)?;
        if l == 0 {
            // Among the epoch's, in order.
            let (from, n) = (50 * p.view.before as usize, p.view.now as usize);
            let set = p.sets.get_mut(from..from + 50 * (n + 1)).ok_or(Refused::Memory)?;
            let at = (0..n).find(|i| cmp_digest50(set[50 * i..50 * i + 50].try_into().expect("50 bytes"), &x) != Ordering::Less).unwrap_or(n);
            set.copy_within(50 * at..50 * n, 50 * at + 50);
            set[50 * at..50 * at + 50].copy_from_slice(&x);
            p.view.now += 1;
        }
        (p.run.used, p.run.sub) = ((p.wit.len() - r.0.len()) as u64, p.run.sub + 1);
    }
    p.run.state[0] = 0;
    Ok(true)
}

/// Whether the closed block has no `x`: its root is in the map, and `x` is inside a gap of its tree. Read are the root, the path in the map, the gap's place and ends,
/// and the path in the tree.
#[inline(never)]
fn opened(closed: &Dg, x: &D50, level: u32, run: u64, r: &mut Reader<'_>) -> Res {
    let root = d50(r)?;
    let p = place(level, run);
    if map_root(&p, entry(&p, &value(root)), beside(r)?) != *closed {
        return Err(Refused::Account);
    }
    let (i, lo, hi, path) = (r.u64()?, d50(r)?, d50(r)?, r.take(PATH)?);
    let inside = cmp_digest50(lo, x) == Ordering::Less && cmp_digest50(x, hi) == Ordering::Less;
    if i >> DEPTH != 0 || !inside || root_over(leaf(lo, hi), i, path) != *root {
        return Err(Refused::Rule);
    }
    Ok(())
}

/// Put `x` into an open block: the gap it is in is cut there, and the part after it is the next leaf (`routed_nullifiers::verify_insert` of one value). Read are the
/// gap's place and ends, its path, and the path of the next leaf once the gap is cut.
#[inline(never)]
fn insert(o: &mut Open, x: &D50, r: &mut Reader<'_>) -> Res {
    let (i, lo, hi) = (r.u64()?, d50(r)?, d50(r)?);
    let (own, next) = (r.take(PATH)?, r.take(PATH)?);
    let inside = cmp_digest50(lo, x) == Ordering::Less && cmp_digest50(x, hi) == Ordering::Less;
    if !inside || i >= o.next || o.next >> DEPTH != 0 || words50(&root_over(leaf(lo, hi), i, own)) != o.root {
        return Err(Refused::Rule);
    }
    let cut = root_over(leaf(lo, x), i, own);
    if root_over(leaf(&[0; 50], &[0; 50]), o.next, next) != cut {
        return Err(Refused::Rule);
    }
    (o.root, o.next) = (words50(&root_over(leaf(x, hi), o.next, next)), o.next + 1);
    Ok(())
}

/// Add the leg's notes to the tree, and keep the root after them.
#[inline(never)]
fn add(p: &mut Parts<'_>, left: &mut Budget) -> Res<bool> {
    let o = Op::read(p.op)?;
    let v = &mut *p.view;
    while (p.run.part as usize) < o.notes() {
        if !pay(left, QUADS + 1) {
            return Ok(false);
        }
        let mut x = o.note(p.run.part as usize);
        if v.next >> (2 * QUADS) != 0 || x == ZERO {
            return Err(Refused::Rule);
        }
        for l in 0..QUADS {
            let d = digit(v.next, l);
            if d < 3 {
                v.left[l][d] = x;
                break;
            }
            let [a, b, c] = &v.left[l];
            x = hashed(NODE_TAG, &children([a, b, c, &x]));
        }
        v.next += 1;
        p.run.part += 1;
    }
    if !pay(left, QUADS) {
        return Ok(false);
    }
    let root = (0..QUADS).fold(ZERO, |x, l| {
        let d = digit(v.next, l);
        let of = |i: usize| if i < d { &v.left[l][i] } else if i == d { &x } else { &EMPTY[l] };
        hashed(NODE_TAG, &children([of(0), of(1), of(2), of(3)]))
    });
    let n = v.n_anchors as usize;
    v.anchors[n] = root;
    if n == ANCHORS { v.anchors.copy_within(1.., 0) } else { v.n_anchors += 1 }
    Ok(true)
}

// --- The pool ---

/// An order that a leg gave a pool, until the pool's leg has shown it.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Order {
    tx: Dg,
    pool: Dg,
    asset: u64,
    ask: Ask,
    paid: u64,
}

const POOL_TAG: Dg = [u64::from_le_bytes(*b"cpm-pool"), 0, 0, 0];

/// A constant-product pool (`fission::Pool`): its reserves, what its fees came to and what its token kept of transfers.
#[derive(Clone, Copy)]
struct Pool {
    lamports: u64,
    tokens: u64,
    fees: u64,
    withheld: u64,
}

impl Pool {
    fn commitment(&self) -> Dg {
        compress(&[self.lamports, self.tokens, self.fees, self.withheld], &POOL_TAG)
    }

    fn holds(&self) -> Option<[u64; 2]> {
        let h = [self.lamports.checked_add(self.fees)?, self.tokens.checked_add(self.withheld)?];
        h.iter().all(|n| *n < LIMIT).then_some(h)
    }

    /// Take `ask` (Lean `fill`, `fission::Pool::take`): what it is paid. `None` for one that it does not fill, which no trade of notes is.
    fn take(&mut self, fee: [u64; 4], ask: &Ask) -> Option<u64> {
        let fee_of = |parts: u64, cap: u64, amount: u64| ((amount as u128 * parts as u128).div_ceil(PARTS) as u64).min(cap);
        let (mut a, mut b) = ((self.lamports, self.fees), (self.tokens, self.withheld));
        let (mut into, mut out_of) = ([fee[0], fee[1]], [fee[2], fee[3]]);
        if ask.sell == 1 {
            core::mem::swap(&mut a, &mut b);
            core::mem::swap(&mut into, &mut out_of);
        }
        if ask.amount >= LIMIT {
            return None;
        }
        let fee_in = fee_of(into[0], into[1], ask.amount);
        let net = ask.amount - fee_in;
        let grown = a.0 + net;
        let quote = (b.0 as u128 * net as u128).checked_div(grown as u128)? as u64;
        let fee_out = fee_of(out_of[0], out_of[1], quote);
        let out = quote - fee_out;
        if grown + a.1 + fee_in >= LIMIT || ask.least > out || out == 0 {
            return None;
        }
        (a, b) = ((grown, a.1 + fee_in), (b.0 - quote, b.1 + fee_out));
        if ask.sell == 1 {
            core::mem::swap(&mut a, &mut b);
        }
        *self = Pool { lamports: a.0, fees: a.1, tokens: b.0, withheld: b.1 };
        Some(out)
    }
}

/// The leg of the pool that the last leg gave its order: the order is run here, as the pool's program does (Lean `PanZk.Zkvm.ProofFission`). Data: the account's
/// commitment after, lamports and tokens moved in, the nonce, the slot; the digest of the book in its key, the pool's fees (four words), and the pool before.
#[inline(never)]
pub fn pool(h: &mut Head, data: &[u8]) -> Res {
    if h.magic != super::MAGIC || h.phase != super::ORDERED {
        return Err(Refused::State);
    }
    let o = h.order;
    let mut r = Reader(data);
    let (com, lamports, tokens, nonce, slot) = (r.dg()?, r.u64()?, r.u64()?, r.u64()?, r.u64()?);
    let (book, fees) = (r.take(super::BOOK)?, r.take(32)?);
    let mut p = Pool { lamports: r.u64()?, tokens: r.u64()?, fees: r.u64()?, withheld: r.u64()? };
    let fee = dg(fees);
    if !r.0.is_empty() || fee[0] as u128 > PARTS || fee[2] as u128 > PARTS {
        return Err(Refused::Shape);
    }
    let mut words = [0; 40];
    words[..32].copy_from_slice(fees);
    words[32..].copy_from_slice(&o.asset.to_le_bytes());
    let vk = short(&digest50_framed(b"solana-squared.vk.fissioned-pool/v1", &[book, &words]));
    let (before, was) = (p.commitment(), p.holds().ok_or(Refused::Amount)?);
    if p.take(fee, &o.ask) != Some(o.paid) {
        return Err(Refused::Program);
    }
    let is = p.holds().ok_or(Refused::Amount)?;
    if p.commitment() != com || [lamports, tokens] != [is[0].wrapping_sub(was[0]), is[1].wrapping_sub(was[1])] {
        return Err(Refused::Amount);
    }
    h.phase = IDLE;
    h.foreign += 1;
    h.holds(&[o.tx, o.pool, com, [lamports, o.asset, tokens, 0], before, vk, h.inst, [1, nonce, slot, 0]]);
    Ok(())
}
