// SPDX-License-Identifier: AGPL-3.0-or-later
//! A leg of an account of private notes, and of the pool that its owners trade with, established here.
//!
//! Such an account holds `DRGPOOL5` notes. Its commitment is of the tree of the notes' commitments, the roots that notes may be spent under, and the
//! global dynamic-depth sorted-gap nullifier tree (`panzk_zkvm::solana_squared::shielded_amm::View`, Lean `PanZk.Pool.GlobalNullifiers`). A leg makes
//! notes of what another account pays in, spends one to an address above, to other accounts of a transaction, or into others, or trades many owners'
//! notes at one price. Off chain a receiver checks it with `ShieldedLeg::verify`; here the same is done in as many calls as it takes. Whoever shows
//! a leg writes three things into the memory ([`super::write`]), and [`begin`] says how long they are:
//!
//! * the account before, whose digest has to be the commitment that the step's proof names;
//! * the op, with the account's key ([`Op`]);
//! * for each nullifier, the gap-split and tail-append Merkle paths by which it is proved unspent and recorded into the global tree.
//!
//! [`go`] then carries the leg out on the account in the memory: it records each nullifier (doubling tree depth in `O(1)` when `next == 2^depth`
//! up to [`MAX_DEPTH`]), adds the notes, and compares the digest with the commitment after. **The proofs of the spends are not read here.** The program
//! of the slab verifier checks each in an account of its own, and [`spent`] takes its word for one statement, which is computed from the op. Which
//! program that is, and which circuits, is in the account's key, which the leg's claim names by its digest: whoever opened the account chose them, and
//! nobody who shows a leg does.
//!
//! A trade has two legs. The account's names the order it gave the pool and what that was paid, and until the pool's leg of the same transaction has shown the
//! same ([`pool`]) no other claim is taken and no batch settles by the account of claims.
//!
//! **What Lean has of this.** The nullifiers' step is `PanZk.Pool.GlobalNullifiers.{stepGrow, stepInsertOne, stepBatch}`, the two statements that are proved are
//! `Pool5Spend.pool5SpendCircuit` and `SwapClear.clearCircuit`, the rate is `SwapPub.Priced`, the pool is `PanZk.Zkvm.ProofFission`. To `SolanaSquaredBook/L1Claims` a leg
//! established here is one that `Native.proves` finds under its key. Still to be proved is what that stands for: that a leg which [`go`] ends is, but for a collision of the
//! hashes, a step of those definitions from the account before to the account after. Until then the engine's own check of the same leg is what this is compared with, in tests.
//!
//! What a leg says is public, as off chain: which note a spend is of, its amount and its owner are in neither the op nor the proof.

use dsig_field::keccak::{RC12, Sponge, cmp_digest50, digest50_framed, hash_leaf, hash_node, keccak_p12, round};

use core::cmp::Ordering;

use super::{BLOCK, Dg, Head, IDLE, Key, MESSAGE, Reader, Refused, Res, bytes, bytes50, dg, short, words50};
use crate::keccak::Keccak256Oracle;
use crate::ledger_run::{Crossing, LIMIT, ZERO, compress, owe};
use crate::note_out::{ANCHORS, KEY, MAX_DEPTH, START_DEPTH, WAIT_DEPTH, global_nullifier};
use crate::pcs::{TIER_EVERYDAY80, TIER_STANDARD128};
use crate::wire::{PHASE_VERIFIED, STAGE_BATCH_COUNT, STAGE_KIND, STAGE_KIND_SLAB, STAGE_MAGIC, STAGE_PHASE, STAGE_STATEMENTS_ROOT, STAGE_STATE_OFF, STAGE_TIER, STAGE_VK_DIGEST};

type D50 = [u8; 50];

/// Initial and maximum depth of the global nullifier tree; levels of the notes' tree (4 children each).
pub const NULLIFIER_START_DEPTH: usize = START_DEPTH;
pub const NULLIFIER_MAX_DEPTH: usize = MAX_DEPTH;
pub const QUADS: usize = 12;
/// Intents that one clearing names here, those it fills and those it passes over: the circuit of eight has more words than the verifier takes.
pub const SLOTS: usize = 6;
/// Orders that one L1 flow-curve settlement proof (`FlowKeeperSettle.chargedKey`) settles at most.
pub const FLOW_RUN: usize = 4;

/// One dedicated genesis account per notes pool and token. Only the
/// LP book with the registered descriptor is enrolled at this address.
pub fn residual_home(pool: Dg, asset: u64) -> Dg {
    crate::ledger_run::chain_from([0x4c50464c4f5731, asset, 0, 0], &[pool, crate::wind_out::rights::LP_SHAPE])
}

pub fn residual_salt(slot: u64, nonce: u64) -> Dg { [slot, 0x4c50464c4f5731, nonce, 0] }

/// As step::tx_of, with no exits and precisely [notes, registered LP].
/// This alternative applies only to the fully paid residual of a Flow.
/// A swap or an ordinary order still requires the following pool claim.
pub fn residual_tx(pool: Dg, notes: Dg, asset: u64, slot: u64, nonce: u64) -> Dg {
    let start = compress(&residual_salt(slot, nonce), &ZERO);
    crate::ledger_run::chain_from(ZERO, &[start, notes, residual_home(pool, asset)])
}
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

/// The account state in memory: notes tree frontier, anchors, and global dynamic-depth sorted-gap nullifier state.
#[repr(C)]
pub struct View {
    /// Notes so far, and on the path of the next one the full nodes to its left.
    pub next: u64,
    pub left: [[Dg; 3]; QUADS],
    pub n_anchors: u64,
    pub anchors: [Dg; ANCHORS + 1],
    /// Global nullifier tree depth (`START_DEPTH..=MAX_DEPTH`), root (50 bytes in 7 u64 words), and next free leaf (`1..=2^depth`).
    pub depth: u64,
    pub root: [u64; 7],
    pub next_nf: u64,
}

pub const VIEW: usize = size_of::<View>();

// What the run does next.
const BEFORE: u64 = 0;
const READ: u64 = 1;
const SPEND: u64 = 2;
const ADD: u64 = 3;
const AFTER: u64 = 4;

/// The run of a leg. The account, optional `Body::Collect` scratch cells, the op, and the witness follow it.
#[repr(C)]
pub struct Run {
    stage: u64,
    /// The claim's blocks.
    of: [Dg; 8],
    /// 50-byte scratch cells reserved after `View` (`COLLECTION_ROOM` for `Body::Collect`, `0` otherwise).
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
}

pub const RUN: usize = size_of::<Run>();

/// Bytes of memory that a leg takes, with `room` 50-byte scratch cells (`COLLECTION_ROOM` for `Body::Collect`, `0` otherwise).
pub const fn space(room: usize, op: usize, wit: usize) -> usize {
    RUN + VIEW + (50 * room + op + wit).next_multiple_of(8)
}

/// Where in a leg's memory the account is written, and then the scratch cells, the op and the witness.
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

/// A DRGPAYW/v1 close consumes one channel and appends its nonempty outputs.
pub const PAYWORD: u8 = 9;
/// The registered D12/S16 banked settlement circuit.
pub const PAYWORD_KEY_SBF: Key = [
    0x1a, 0x5c, 0x9d, 0x79, 0x50, 0x8f, 0x27, 0xd3, 0xc6, 0x18, 0xcc, 0x9a, 0xce, 0xf5, 0xea, 0x80,
    0xd0, 0xaf, 0x17, 0xa3, 0x10, 0x69, 0x97, 0xea, 0x57, 0xb4, 0xd2, 0xa7, 0x26, 0x0b, 0x08, 0x47,
];

/// Spare 50-byte scratch cells reserved while folding a `Body::Collect` claim.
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
    PayWord { salt: Dg, head: &'a [u8], expiry: u64, mode: u64 },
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
        // The circuits are those that the verifier's program has: of a key whose circuits are others, members of a committee check the leg.
        let of_l1 = spend[..32] == *sealed && spend[32..] == [0; 18] && clear[32..] == [0; 18];
        if !of_l1 || w[5..] != [START_DEPTH as u64, MAX_DEPTH as u64, NEAR, SPREAD] {
            return Err(Refused::Rule);
        }
        let of = Terms { asset: w[0], slack: [w[1], w[2]], floor: w[3], pool, spend: sealed, clear: &clear[..32], verifier, tier, all };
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
            PAYWORD => Body::PayWord { salt: r.dg()?, head: r.take(128)?, expiry: r.u64()?, mode: r.u64()? },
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
        // A leg that leaves the waiting table untouched carries its root once.
        let pending = if r.0.is_empty() { None } else { Some(d50(&mut r)?) };
        if r.0.is_empty() { Ok(Op { of, body, pending }) } else { Err(Refused::Shape) }
    }

    /// The digest that the account's key goes by (`ShieldedKey::digest`).
    #[inline(never)]
    fn vk(&self) -> D50 {
        let k = self.of.all;
        digest50_framed(b"solana-squared.vk.shielded/v5", &[&k[..50], &k[50..100], &k[100..150], &k[150..222], &k[222..]])
    }

    fn spends(&self) -> &'a [u8] {
        match &self.body {
            Body::Shield { .. } | Body::Collect(_) | Body::PayWord { .. } => &[],
            Body::Exit { spend, .. } | Body::Renew { spend, .. } | Body::Pay { spend, .. } => spend,
            Body::Swap(t) => t.spends,
            Body::Flow(f) => f.spends,
        }
    }

    /// Its nullifiers, two a spend.
    fn nullifiers(&self) -> usize {
        if matches!(self.body, Body::PayWord { .. }) { 1 } else { self.spends().len() / SPENT * 2 }
    }

    fn nullifier(&self, i: usize) -> &'a Key {
        if let Body::PayWord { head, .. } = &self.body {
            return head[32..64].try_into().expect("32 bytes");
        }
        let at = i / 2 * SPENT + 32 + i % 2 * 32;
        self.spends()[at..at + 32].try_into().expect("32 bytes")
    }

    fn proofs(&self) -> usize {
        match &self.body {
            Body::Flow(f) => f.n() + f.runs_n(),
            Body::Collect(_) | Body::PayWord { .. } => 1,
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
            Body::PayWord { head, .. } => (2..4).filter(|&i| root_at(head, i) != ZERO).count(),
            Body::Collect(_) => 2,
        }
    }

    fn note(&self, i: usize) -> Dg {
        match &self.body {
            Body::PayWord { head, .. } => root_at(head, 2 + i + usize::from(root_at(head, 2) == ZERO)),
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
        if let Body::PayWord { head, expiry, mode, .. } = &self.body {
            // Pool5PayWordSettlePublic::public_words. Derive the scope and binding here.
            p.dg(&root_at(head, 0));
            p.dg(&scope);
            for j in 1..4 {
                p.dg(&root_at(head, j));
            }
            p.word(*expiry);
            p.word(*mode);
            p.dg(&hash32(b"solana-squared.shielded-payword/v1", &[bytes(&scope)]));
        } else if let Body::Collect(c) = &self.body {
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

// --- The global nullifier tree ---

fn leaf(lo: &D50, hi: &D50) -> D50 {
    let mut b = [0; 100];
    b[..50].copy_from_slice(lo);
    b[50..].copy_from_slice(hi);
    hash_leaf(&b)
}

/// Root of an empty subtree of height `depth` (all leaves `GapLeaf::EMPTY`).
#[inline(never)]
fn empty_subtree(depth: usize) -> D50 {
    let mut e = leaf(&[0; 50], &[0; 50]);
    for _ in 0..depth {
        e = hash_node(&e, &e);
    }
    e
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

// --- The run ---

/// Begin a leg. Data: the transaction, the account, its commitment after, lamports, asset and amount moved in, the commitment before, the nonce, the slot;
/// then how many 50-byte scratch cells there is room for (`COLLECTION_ROOM` for `Body::Collect`, `0` otherwise), and the bytes of the op and of the witness (`u32` each).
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
    let need_room = if matches!(o.body, Body::Collect(_)) { COLLECTION_ROOM as u64 } else { 0 };
    let depth_ok = (START_DEPTH as u64..=MAX_DEPTH as u64).contains(&v.depth);
    let next_ok = depth_ok && v.next_nf >= 1 && v.next_nf <= (1u64 << v.depth);
    if v.next >> (2 * QUADS) != 0 || v.n_anchors as usize > ANCHORS || !next_ok || p.run.room < need_room {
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
    } else if matches!(o.body, Body::PayWord { .. }) {
        &PAYWORD_KEY_SBF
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
            BEFORE => digest(&mut p, &mut left)?.map(|d| if d == p.run.of[4] { Ok(READ) } else { Err(Refused::Account) }).transpose()?,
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
                            let pool = dg(&o.of.pool[..32]);
                            // ask_and_moves checked the actual note-side price,
                            // fee and both deltas. The step proof binds both
                            // accounts. Lane 18 checks the other leg at this
                            // same place, including the after-state and gains.
                            if of[0] != residual_tx(pool, of[1], o.of.asset, of[7][2], of[7][1]) {
                                h.order = Order { tx: of[0], pool, asset: o.of.asset, ask, paid };
                                h.phase = super::ORDERED;
                            }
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

/// The commitment of the account in memory (`View::commitment`), folding any `Body::Collect` pending root first.
#[inline(never)]
fn digest(p: &mut Parts<'_>, left: &mut Budget) -> Res<Option<Dg>> {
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
    if !left.pay(16 + (32 * p.view.n_anchors).div_ceil(super::RATE as u64)) {
        return Ok(None);
    }
    Ok(Some(commitment(p.view, pending.as_ref())))
}

fn digit(next: u64, l: usize) -> usize {
    (next >> (2 * l)) as usize & 3
}

/// [`digest`]: global nullifiers (`solana-squared.global-nullifiers/v1`), notes frontier, and anchors under `solana-squared.shielded/v3`.
#[inline(never)]
fn commitment(v: &View, pending: Option<&D50>) -> Dg {
    let nullifiers = digest50_framed(
        b"solana-squared.global-nullifiers/v1",
        &[&v.depth.to_le_bytes(), &bytes50(&v.root), &v.next_nf.to_le_bytes()],
    );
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
        Body::PayWord { salt, head, expiry, mode } => {
            let pays = root_at(head, 2) != ZERO;
            let valid = match *mode {
                0 => pays,
                1 => slot >= *expiry && !pays && root_at(head, 3) != ZERO,
                _ => false,
            };
            if !valid || root_at(head, 1) == ZERO || !p.view.anchors[..p.view.n_anchors as usize].contains(&root_at(head, 0)) {
                return Err(Refused::Rule);
            }
            (tx(salt, &ZERO, bytes(&of[1])), [0, 0])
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

/// Record the leg's nullifiers sequentially into the global sorted-gap tree (`PanZk.Pool.GlobalNullifiers.stepBatch`),
/// automatically doubling depth in `O(1)` when `next_nf == 2^depth` and `depth < MAX_DEPTH`.
#[inline(never)]
fn spend(p: &mut Parts<'_>, left: &mut Budget) -> Res<bool> {
    let o = Op::read(p.op)?;
    while (p.run.part as usize) < o.nullifiers() {
        let d = p.view.depth as usize;
        if !(START_DEPTH..=MAX_DEPTH).contains(&d) {
            return Err(Refused::Account);
        }
        // Automatic O(1) depth doubling when full (resumable if budget runs out before insert).
        if p.view.next_nf == (1u64 << d) {
            if d >= MAX_DEPTH {
                return Err(Refused::Rule);
            }
            if !pay(left, d + 2) {
                return Ok(false);
            }
            let e = empty_subtree(d);
            let cur = bytes50(&p.view.root);
            p.view.root = words50(&hash_node(&cur, &e));
            p.view.depth += 1;
        }
        let d = p.view.depth as usize;
        if !pay(left, 4 * d + 6) {
            return Ok(false);
        }
        let x = global_nullifier(o.nullifier(p.run.part as usize));
        let mut r = witness(p);
        insert(p.view, d, &x, &mut r)?;
        p.run.used = (p.wit.len() - r.0.len()) as u64;
        p.run.part += 1;
    }
    Ok(true)
}

/// Put `x` into the global sorted-gap tree at depth `d`: the live gap `(lo, hi)` at `i < next_nf`
/// is split into `(lo, x)` at `i` and `(x, hi)` at `next_nf` (replacing empty `(0, 0)`).
#[inline(never)]
fn insert(v: &mut View, d: usize, x: &D50, r: &mut Reader<'_>) -> Res {
    let path_len = 50 * d;
    let (i, lo, hi) = (r.u64()?, d50(r)?, d50(r)?);
    let (own, next) = (r.take(path_len)?, r.take(path_len)?);
    let inside = cmp_digest50(lo, x) == Ordering::Less && cmp_digest50(x, hi) == Ordering::Less;
    if !inside || i >= v.next_nf || v.next_nf >> d != 0 || root_over(leaf(lo, hi), i, own) != bytes50(&v.root) {
        return Err(Refused::Rule);
    }
    let cut = root_over(leaf(lo, x), i, own);
    if root_over(leaf(&[0; 50], &[0; 50]), v.next_nf, next) != cut {
        return Err(Refused::Rule);
    }
    (v.root, v.next_nf) = (words50(&root_over(leaf(x, hi), v.next_nf, next)), v.next_nf + 1);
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

/// The leg of the pool that the last leg gave its order: the order is run here, as the pool's program does (Lean `PanZk.Zkvm.ProofFission`).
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

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    const LO: D50 = [0; 50];
    const HI: D50 = [0xFF; 50];

    /// The node at height `h` and place `i` over these leaves, which are empty but for the ones named.
    fn node(leaves: &[(u64, D50)], h: usize, i: u64) -> D50 {
        if !leaves.iter().any(|l| l.0 >> h == i) {
            return empty_subtree(h);
        }
        match h {
            0 => leaves.iter().find(|l| l.0 == i).unwrap().1,
            _ => hash_node(&node(leaves, h - 1, 2 * i), &node(leaves, h - 1, 2 * i + 1)),
        }
    }

    fn path(leaves: &[(u64, D50)], i: u64) -> Vec<u8> {
        (0..START_DEPTH).flat_map(|h| node(leaves, h, i >> h ^ 1)).collect()
    }

    /// Split the whole gap at `slot` for `x` where `next` is the next leaf, by the paths of a tree with these leaves. `beside` is xored into the first
    /// sibling of the leaf that is appended.
    fn split(leaves: &[u64], slot: u64, next: u64, beside: u8) -> Res<(D50, u64)> {
        let x = global_nullifier(&[9; 32]);
        let mut of: Vec<_> = leaves.iter().map(|i| (*i, leaf(&LO, &HI))).collect();
        let (root, own) = (node(&of, START_DEPTH, 0), path(&of, slot));
        of.iter_mut().find(|l| l.0 == slot).unwrap().1 = leaf(&LO, &x);
        let mut after = path(&of, next);
        after[0] ^= beside;
        let shown = [&slot.to_le_bytes()[..], &LO, &HI, &own, &after].concat();
        let mut v = View { next: 0, left: [[ZERO; 3]; QUADS], n_anchors: 0, anchors: [ZERO; ANCHORS + 1], depth: START_DEPTH as u64, root: words50(&root), next_nf: next };
        insert(&mut v, START_DEPTH, &x, &mut Reader(&shown))?;
        of.push((next, leaf(&x, &HI)));
        assert_eq!(bytes50(&v.root), node(&of, START_DEPTH, 0));
        Ok((bytes50(&v.root), v.next_nf))
    }

    #[test]
    fn an_insertion_splits_a_live_gap_and_appends_at_an_empty_leaf() {
        assert_eq!(split(&[0], 0, 1, 0).unwrap().1, 2);
        // A gap at a slot that was not given out yet.
        assert_eq!(split(&[2], 2, 3, 0).unwrap().1, 4);
        assert_eq!(split(&[2], 2, 1, 0), Err(Refused::Rule));
        // The leaf after the last is taken, or its path is another tree's: the root after would be whatever the witness says.
        assert_eq!(split(&[0, 1], 0, 1, 0), Err(Refused::Rule));
        assert_eq!(split(&[0], 0, 1, 1), Err(Refused::Rule));
    }
}
