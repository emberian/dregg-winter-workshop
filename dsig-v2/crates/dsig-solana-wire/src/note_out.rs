// SPDX-License-Identifier: AGPL-3.0-or-later
//! A shielded note leaves a frozen vault (Lean `PanZk.Zkvm.ShieldedFrozenExit`).
//!
//! An account under a shielded key holds notes. Its port has the lamports of all of them, and its commitment is of the roots a note may be
//! spent under and of the nullifiers that were spent. When the vault is frozen that state stays as the last settled batch left it. The owner
//! of a note shows a spend of it, proved as every spend is, and the vault takes it (Lean `takes`) when
//!
//! * the spend's root is one that the settled state keeps;
//! * neither of its two nullifiers was spent when the state was settled: for each block of the nullifiers' ladder that covers the account's
//!   epochs, the value the nullifier would have there lies inside a gap of the block's tree ([`cover`], [`routed`]);
//! * neither left since the freeze: the vault makes a record for each, at `[MARK_SEED, vault, the account, the nullifier]` (Lean `shown`);
//! * the port has the lamports the spend moves out, with all that left the account before ([`Went`]).
//!
//! The proof is checked by the slab verifier program that the account's key names, under the digest of the spend circuit's key that it
//! names, and the vault takes that program's receipt for the spend's statement ([`NoteOut::takes`]). The statement says who is paid and
//! how much. Nothing of a note is in it. The three notes a spend makes go into no tree: an owner leaves with all of its note.
//!
//! This is more hashing than one transaction has units for, so it is a run, an account of [`RUN_LEN`] bytes: opened with the spend, the
//! account's record and its key ([`NoteOut::open`]), then given the notes' state and one block after another ([`NoteOut::items`]).
//!
//! **An order that a batch cleared and nobody settled** leaves as well: the money that it is owed (Lean `PanZk.Zkvm.ShieldedFlowFrozenExit.a_pending_order_leaves_with_its_fill`). Its run begins with the
//! escrow, what that cleared at and a proof by the owner's key ([`NoteOut::open_leg`]), reads the same state, and then the path to the escrow among those that wait. It leaves once, by two records of its own.

use core::cmp::Ordering;

use dsig_field::keccak::{cmp_digest50, digest50_framed, hash_leaf, hash_node, turboshake256};

use crate::claim_run::{Key, Reader, bytes, dg};
use crate::keccak::Keccak256Oracle;
use crate::ledger_run::{Dg, LIMIT};
use crate::pcs::{TIER_EVERYDAY80, TIER_STANDARD128};
use crate::wind_out::{self, Went};
use crate::wire::{RECEIPT_BATCH_COUNT, RECEIPT_BYTES, RECEIPT_MAGIC, RECEIPT_RESERVED, RECEIPT_STATEMENTS_ROOT, RECEIPT_TIER, RECEIPT_VK_DIGEST};

pub type D50 = [u8; 50];

/// The top level of the nullifiers' ladder and the depth of a block's tree (the engine's `LADDER_LEVELS`, `LADDER_DEPTH`).
pub const LEVELS: u32 = 8;
pub const TREE: usize = 16;
/// Roots a note may be spent under: the account keeps the last ones, one a leg, and an offer that waits is good while its root is kept. The engine keeps as many.
pub const ANCHORS: usize = 256;
/// Bytes of the notes' state with every root, as [`NoteOut::items`] reads it. More than a transaction has: an account brings them.
pub const STATE_LEN: usize = 50 + 2 + 32 * ANCHORS + 32 + 2 * 50 + 66 * (LEVELS as usize + 1) + 32;
const _: () = assert!(ANCHORS <= u16::MAX as usize && STATE_LEN <= crate::crossing::MAX_DATA);

/// Begin a run ([`NoteOut::open`]). Data: a salt of eight bytes, what the vault's ledger is made of ([`crate::ledger_name::instance`]), then `open`'s. Accounts: payer (signer), the frozen vault, the run, system program.
pub const OPEN: u8 = 90;
/// Add to a run ([`NoteOut::items`]). Data: a 0 and the items, or a 1 and where they begin in an account and how many bytes, each four bytes. Accounts: the run's
/// payer (signer), the run, and that account.
pub const ITEMS: u8 = 91;
/// Pay a note out by a run that is whole ([`NoteOut::takes`]). Accounts: who wrote the proof's stage (signer), the vault, the run, the record of what left the
/// account ([`crate::bridge_vault::WENT_SEED`]), who is paid, the records of the two nullifiers, system program, the verifier program, the stage.
pub const OUT: u8 = 92;
/// Close a run, for its payer. Accounts: the payer (signer), the run.
pub const CLOSE: u8 = 93;
/// Begin a run for an order that waits ([`NoteOut::open_leg`]). The data before `open_leg`'s and the accounts are [`OPEN`]'s.
pub const OPEN_LEG: u8 = 95;

/// Bytes of an order's way out before the key: whom it pays, how much, the escrow, and what that cleared at.
pub const LEG: usize = 32 + 8 + 32 + CLEAR;
/// What a batch cleared at (`FlowClear::to_bytes`): the tick, the price, the size, the two rations.
pub const CLEAR: usize = 33;
/// Levels of the tree of escrows that wait (`shielded_note::PENDING_DEPTH`).
pub const WAIT_DEPTH: usize = 24;
/// Bytes that show an escrow among them: what they are folded over, the leaf's place, the siblings.
pub const WAITS: usize = 50 + 8 + 50 * WAIT_DEPTH;
/// The digest that the verifier's program seals the circuit of a leg's way out under (Lean `PanZk.Pool.FrozenEscape.legKey`). The account's key names the verifier and the spends' circuit; this one is the
/// vault's to know. The engine checks it against the circuit (`frozen_escape::leg_key`).
pub const LEG_KEY_SBF: Key = [
    0x3b, 0xa9, 0xa0, 0x8d, 0x96, 0xcd, 0x62, 0x5e, 0xd1, 0x97, 0xe4, 0xa0, 0xa1, 0xf7, 0x9b, 0x60, 0x0c, 0xec, 0xa9, 0xd7, 0x5d, 0xa1, 0xf9, 0x78,
    0xe5, 0x75, 0x26, 0xc0, 0x87, 0xde, 0xc9, 0x33,
];

/// That a nullifier of an account left a frozen vault (Lean `shown`), at `[MARK_SEED, vault, the account, the nullifier]`. The record has no data but
/// its name, and is made once: nothing is shown twice (Lean `no_note_leaves_twice`).
pub const MARK_SEED: &[u8; 8] = b"SSQNFOUT";
/// A run, at `[RUN_SEED, vault, payer, salt]`.
pub const RUN_SEED: &[u8; 8] = b"SSQNOTE1";

/// Bytes of the key as [`NoteOut::open`] reads it: the digests of the spend circuit and of the clearing circuit, the public pool's account,
/// nine words, and the way out: the verifier program, the digest it seals the spend circuit's key under, and the least tier.
pub const KEY: usize = 3 * 50 + 9 * 8 + 32 + 32 + 1;
/// Bytes of a spend before the key: whom it pays, how much, its root, its two nullifiers and the three notes it makes.
pub const SPEND: usize = 32 + 8 + 6 * 32;
/// Bytes of one opening of a block's tree: the slot, the gap, the siblings from the leaf up.
pub const OPENING: usize = 8 + 100 + 50 * TREE;

/// Why a note does not leave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Refused {
    /// Data cut short, or more than is read.
    Shape = 360,
    /// Not the record of an account of a key under the settled state.
    Account,
    /// Not the key the account is under, or one of another ladder or tier.
    Key,
    /// Not the notes' state the account is at.
    State,
    /// A root the settled state does not keep.
    Anchor,
    /// A root of a closed block that the settled state does not have for it.
    Block,
    /// The nullifier is in a block, or the opening does not show that it is not.
    Spent,
    /// No lamports, more than an amount may be, or more than the port has left.
    Amount,
    /// Not what the run reads next, or not this run's vault or recipient.
    Order,
    /// Not the verifier's receipt for this spend under the key's digest.
    Receipt,
    /// A spend whose two nullifiers are one.
    Twice,
    /// Not what the vault's ledger is made of.
    Ledger,
}

type Res<T = ()> = Result<T, Refused>;

fn shape<T>(r: Result<T, crate::claim_run::Refused>) -> Res<T> {
    r.map_err(|_| Refused::Shape)
}

fn key_at(r: &mut Reader<'_>) -> Res<Key> {
    Ok(shape(r.take(32))?.try_into().expect("32 bytes"))
}

fn short(d: &D50) -> Key {
    d[..32].try_into().expect("32 bytes")
}

/// BLAKE3 of some parts, one after another. The map of closed blocks is under it.
pub trait Blake3 {
    fn blake3(&self, parts: &[&[u8]]) -> Key;
}

/// The program's own ([`crate::blake3`]). Everything the map hashes is at most 72 bytes.
#[derive(Clone, Copy, Debug, Default)]
pub struct OneChunk;

impl Blake3 for OneChunk {
    fn blake3(&self, parts: &[&[u8]]) -> Key {
        crate::blake3::hash(parts).expect("at most a chunk")
    }
}

// --- The ladder ---

/// Block `(level, run)` of the ladder: the epochs `[run 2^level, (run + 1) 2^level)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub level: u32,
    pub run: u64,
}

/// `many` blocks of one level from `run` on are next: the one numbered `at` is kept if it is among them.
struct Tiling {
    at: u64,
    seen: u64,
    found: Option<Block>,
}

impl Tiling {
    fn put(&mut self, level: u32, run: u64, many: u64) {
        if self.found.is_none() && self.at - self.seen < many {
            self.found = Some(Block { level, run: run + (self.at - self.seen) });
        }
        self.seen += many;
    }

    /// Lean `down`: the epochs `[q 2^i, q 2^i + r)`, `r < 2^i`, by blocks of the levels below `i`.
    fn down(&mut self, mut i: u32, mut q: u64, mut r: u64) {
        while i > 0 {
            i -= 1;
            if 1 << i <= r {
                self.put(i, 2 * q, 1);
                q = 2 * q + 1;
                r -= 1 << i;
            } else {
                q *= 2;
            }
        }
    }
}

/// The blocks whose trees show a nullifier unspent in the epochs `[born, h)`, left to right (Lean `cover levels born h`, the engine's
/// `routed_nullifiers::cover`): how many, and the one numbered `at`. For `born <= h < 2^62`.
pub fn cover(levels: u32, born: u64, h: u64, at: u64) -> (u64, Option<Block>) {
    let mut t = Tiling { at, seen: 0, found: None };
    let (mut l, mut q) = (0, born);
    loop {
        let start = q << l;
        if l == levels {
            // The top level has as many blocks as it takes.
            let m = (h - start) >> l;
            t.put(l, q, m);
            t.down(l, q + m, h - ((q + m) << l));
            break;
        }
        if h < start + (1 << l) {
            t.down(l, q, h - start);
            break;
        }
        if q % 2 == 1 {
            t.put(l, q, 1);
        }
        q = q.div_ceil(2);
        l += 1;
    }
    (t.seen, t.found)
}

/// What a nullifier is in block `(level, run)` (the engine's `routed_nullifier`): strictly inside the least and the greatest key.
pub fn routed(nf: &Key, level: u32, run: u64) -> D50 {
    let mut m = [0; 10 + 32 + 4 + 8];
    m[..10].copy_from_slice(b"DRG-RNF/v1");
    m[10..42].copy_from_slice(nf);
    m[42..46].copy_from_slice(&level.to_le_bytes());
    m[46..].copy_from_slice(&run.to_le_bytes());
    let mut out = [0; 50];
    turboshake256(&m, 0x1F, &mut out);
    out[49] = 1 + out[49] % 254;
    out
}

/// `x` lies inside a gap of the tree under `root` (Lean `Opening.check`). Data: [`OPENING`] bytes.
fn opened(r: &mut Reader<'_>, root: &D50, x: &D50) -> Res {
    let idx = shape(r.u64())?;
    let gap = shape(r.take(100))?;
    let (lo, hi): (&D50, &D50) = (gap[..50].try_into().expect("50 bytes"), gap[50..].try_into().expect("50 bytes"));
    let mut v = hash_leaf(gap);
    for l in 0..TREE {
        let s: &D50 = shape(r.take(50))?.try_into().expect("50 bytes");
        v = if idx >> l & 1 == 1 { hash_node(s, &v) } else { hash_node(&v, s) };
    }
    if idx >> TREE == 0 && cmp_digest50(lo, x) == Ordering::Less && cmp_digest50(x, hi) == Ordering::Less && v == *root { Ok(()) } else { Err(Refused::Spent) }
}

/// The map of closed blocks under `closed` has `root` for the block `b` (the engine's `Trie`). Data: how many branches are above the block's
/// leaf (one byte), and the other side of each, from the leaf up.
fn closed_as(h: &impl Blake3, r: &mut Reader<'_>, closed: &Key, b: &Block, root: &D50) -> Res {
    let mut k = [0; 50];
    k[..8].copy_from_slice(b"DRG-RNB1");
    k[8..12].copy_from_slice(&b.level.to_le_bytes());
    k[12..20].copy_from_slice(&b.run.to_le_bytes());
    let place = h.blake3(&[b"SSQPLACE", &k]);
    let mut v = h.blake3(&[b"SSQLEAF1", &place, &h.blake3(&[b"SSQVALUE", root])]);
    for i in (0..shape(r.u8())? as usize).rev() {
        let s = shape(r.take(32))?;
        v = if place[i / 8] >> (7 - i % 8) & 1 == 1 { h.blake3(&[b"SSQNODE1", s, &v]) } else { h.blake3(&[b"SSQNODE1", &v, s]) };
    }
    if v == *closed { Ok(()) } else { Err(Refused::Block) }
}

// --- What a spend states ---

/// The token of the account whose key is at the beginning of `b`: the first of the key's words.
fn asset_of(b: &[u8]) -> Res<u64> {
    let k = shape(Reader(b).take(KEY))?;
    Ok(u64::from_le_bytes(k[150..158].try_into().expect("8 bytes")))
}

/// What an account's notes are scoped to: the ledger's instance and the account (the engine's `shielded_note::scope`).
pub fn scope(inst: &Dg, account: &Dg) -> Key {
    short(&digest50_framed(b"solana-squared.shielded-scope/v1", &[bytes(inst), bytes(account)]))
}

/// What a spend that has `to` paid `out` lamports is bound to (the engine's `exit_binding`, without a fee).
pub fn binding(scope: &Key, to: &Key, out: u64) -> Key {
    short(&digest50_framed(b"solana-squared.shielded-exit/v1", &[scope, to, &out.to_le_bytes(), &[0; 8]]))
}

/// The root of the one statement of these public words, a circuit's first, that a receipt of the slab verifier is for.
pub fn statement_root<const N: usize>(h: &impl Keccak256Oracle, words: &[u64; N]) -> Key {
    let mut cells = [[0u8; 10]; N];
    for (i, (c, w)) in cells.iter_mut().zip(words).enumerate() {
        c[..2].copy_from_slice(&(i as u16).to_le_bytes());
        c[2..].copy_from_slice(&w.to_le_bytes());
    }
    h.keccak256_slices(&[&1u16.to_le_bytes(), &h.keccak256_slices(&[&(N as u16).to_le_bytes(), cells.as_flattened()])])
}

/// What the proof of an item that leaves is bound to (the engine's `frozen_escape::binding`).
pub fn escape_binding(scope: &Key, to: &Key, out: u64) -> Key {
    short(&digest50_framed(b"solana-squared.frozen-escape/v1", &[scope, to, &out.to_le_bytes()]))
}

/// The public words of the money of an escrow (Lean `PanZk.Pool.FrozenEscape.legPublics`): the pool's address, lamports, the token, the clearing, the escrow, that it is the money, how much, and the binding.
pub fn leg_words(pool: &Key, token: u64, clear: &[u8; CLEAR], escrow: &Key, out: u64, binding: &Key) -> [u64; 27] {
    let mut w = [0u64; 27];
    let key = |k: &Key, i: usize| u64::from_le_bytes(k[8 * i..8 * i + 8].try_into().expect("8 bytes"));
    for i in 0..4 {
        w[i] = key(pool, i);
        w[13 + i] = u64::from_le_bytes(clear[1 + 8 * i..9 + 8 * i].try_into().expect("8 bytes"));
        w[17 + i] = key(escrow, i);
        w[23 + i] = key(binding, i);
    }
    (w[8], w[12], w[22]) = (token, clear[0].into(), out);
    w
}

/// The id that the money of an escrow leaves by, and a second that is made with it, as a spend has two nullifiers.
pub fn leg_ids(h: &impl Keccak256Oracle, escrow: &Key) -> [Key; 2] {
    [h.keccak256_slices(&[b"SSQEPNDM", escrow]), h.keccak256_slices(&[b"SSQEPNDN", escrow])]
}

/// The leaf of an escrow that waits and what it cleared at (the engine's `shielded_note::pending_leaf`).
fn waiting_leaf(escrow: &Key, clear: &[u8]) -> D50 {
    digest50_framed(b"solana-squared.flow-waiting/v1", &[escrow, clear])
}

/// The root of the one statement that the slab verifier's receipt is for: of the public words of Lean `Pool5Spend.pool5SpendCircuit` (Lean
/// `exitWords`): the root, the scope, the nullifiers, the notes made, lamports as the asset, how many leave, and the binding.
pub fn statement(h: &impl Keccak256Oracle, anchor: &Key, scope: &Key, nfs: &[Key; 2], made: &[Key; 3], out: u64, binding: &Key) -> Key {
    asset_statement(h, anchor, scope, nfs, made, &[0; 32], out, binding)
}

/// A bearer spend cannot be submitted as a cash payment or to another vault.
pub fn right_binding(vault: &Key, scope: &Key, to: &Key, asset: u64, units: u64) -> Key {
    short(&digest50_framed(b"solana-squared.frozen-right/v1", &[vault, scope, to, &asset.to_le_bytes(), &units.to_le_bytes()]))
}

#[allow(clippy::too_many_arguments)]
fn asset_statement(h: &impl Keccak256Oracle, anchor: &Key, scope: &Key, nfs: &[Key; 2], made: &[Key; 3], asset: &Key, out: u64, binding: &Key) -> Key {
    const WORDS: usize = 37;
    let mut io = [0; 2 + 10 * WORDS];
    io[..2].copy_from_slice(&(WORDS as u16).to_le_bytes());
    let parts: [&Key; 9] = [anchor, scope, &nfs[0], &nfs[1], &made[0], &made[1], &made[2], asset, binding];
    let mut put = |i: usize, w: &[u8]| {
        io[2 + 10 * i..4 + 10 * i].copy_from_slice(&(i as u16).to_le_bytes());
        io[4 + 10 * i..12 + 10 * i].copy_from_slice(w);
    };
    for (p, part) in parts.iter().enumerate() {
        // The amount is the word after the asset's four.
        let at = if p == 8 { 33 } else { 4 * p };
        part.chunks_exact(8).enumerate().for_each(|(j, w)| put(at + j, w));
    }
    put(32, &out.to_le_bytes());
    h.keccak256_slices(&[&1u16.to_le_bytes(), &h.keccak256(&io)])
}

// --- The run ---

/// The notes' state comes next.
const STATE: u64 = 1;
/// Blocks come next.
const BLOCKS: u64 = 2;
/// Every block is read.
const WHOLE: u64 = 3;
/// Of an order that waits: the notes' state comes next, and then the path to its escrow.
const WAITING: u64 = 4;
const PATH: u64 = 5;

pub const RUN_LEN: usize = 8 + 12 * 32 + 56 + 8 * 8;

/// A spend on its way out of a frozen vault, between two calls.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoteOut {
    /// Who may add to it.
    pub payer: Key,
    pub vault: Key,
    /// The account's address in the ledger.
    pub account: Key,
    /// Who is paid.
    pub to: Key,
    /// The program whose receipt is taken, and the digest it seals the spend circuit's key under.
    pub verifier: Key,
    pub vk: Key,
    /// The statements root the receipt is for.
    pub statement: Key,
    pub nfs: [Key; 2],
    anchor: Key,
    /// The commitment of the account in the settled state.
    commitment: Key,
    /// The root of the map of closed blocks, and of the tree of the open block of level 0.
    closed: Key,
    open: D50,
    /// The settled native balance (< LIMIT), or, only for a right
    /// burn, the asset id (high bit set). Cash exits reject the latter.
    pub port: u64,
    pub out: u64,
    /// The least tier of a proof.
    pub tier: u64,
    /// The account's first nullifier epoch, and the one the state was settled in.
    start: u64,
    cur: u64,
    /// Blocks of the cover, and how many are read, the open one after them.
    blocks: u64,
    done: u64,
    phase: u64,
}

/// A finished spend for redemption. Only burn() constructs this after
/// checking the vault, recipient, unspent paths and verifier receipt.
pub struct Burn {
    pub(crate) account: Key,
    pub(crate) asset: u64,
    pub(crate) units: u64,
}

impl NoteOut {
    /// Begin, for the state `state` of the frozen `vault`, which took in `inbox` entries and whose ledger is the instance `inst`: not what the vault has in its place
    /// ([`crate::ledger_name`]), for under another scope a note that was spent has a nullifier that no block has. Data: [`SPEND`] bytes of the
    /// spend, [`KEY`] bytes of the account's key, and what [`wind_out::account`] reads of the account's record.
    pub fn open(h: &impl Keccak256Oracle, payer: &Key, vault: &Key, state: &[u8], inbox: u64, inst: &Dg, data: &[u8]) -> Res<Self> {
        Self::begin(h, payer, vault, state, inbox, inst, data, false)
    }

    pub fn open_right(h: &impl Keccak256Oracle, payer: &Key, vault: &Key, state: &[u8], inbox: u64, inst: &Dg, data: &[u8]) -> Res<Self> {
        Self::begin(h, payer, vault, state, inbox, inst, data, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn begin(h: &impl Keccak256Oracle, payer: &Key, vault: &Key, state: &[u8], inbox: u64, inst: &Dg, data: &[u8], right: bool) -> Res<Self> {
        let mut r = Reader(data);
        let (to, out) = (key_at(&mut r)?, shape(r.u64())?);
        let (anchor, nfs) = (key_at(&mut r)?, [key_at(&mut r)?, key_at(&mut r)?]);
        let made = [key_at(&mut r)?, key_at(&mut r)?, key_at(&mut r)?];
        let asset = asset_of(r.0)?;
        let run = Self::begun(payer, vault, state, inbox, inst, to, out, r, right)?;
        // Lean `Moves.note` asks that the two differ (since 816f89df9): the circuit forbids equal ones, and the vault does not lean on that alone.
        if nfs[0] == nfs[1] {
            return Err(Refused::Twice);
        }
        let scope = run.anchor;
        let (port, statement) = if right {
            let bind = right_binding(vault, &scope, &to, asset, out);
            (asset, asset_statement(h, &anchor, &scope, &nfs, &made, bytes(&[asset, 0, 0, 0]), out, &bind))
        } else {
            (run.port, statement(h, &anchor, &scope, &nfs, &made, out, &binding(&scope, &to, out)))
        };
        Ok(NoteOut { statement, nfs, anchor, port, ..run })
    }

    /// Begin for an order that a batch cleared and nobody settled: the money that it is owed. Data: [`LEG`] bytes of it, then as [`Self::open`]'s after the spend.
    pub fn open_leg(h: &impl Keccak256Oracle, payer: &Key, vault: &Key, state: &[u8], inbox: u64, inst: &Dg, data: &[u8]) -> Res<Self> {
        let mut r = Reader(data);
        let (to, out, escrow) = (key_at(&mut r)?, shape(r.u64())?, key_at(&mut r)?);
        let clear: &[u8; CLEAR] = shape(r.take(CLEAR))?.try_into().expect("33 bytes");
        let (token, pool) = (asset_of(r.0)?, r.0[100..132].try_into().expect("32 bytes"));
        let run = Self::begun(payer, vault, state, inbox, inst, to, out, r, false)?;
        let words = leg_words(pool, token, clear, &escrow, out, &escape_binding(&run.anchor, &to, out));
        Ok(NoteOut { statement: statement_root(h, &words), nfs: leg_ids(h, &escrow), vk: LEG_KEY_SBF, open: waiting_leaf(&escrow, clear), phase: WAITING, ..run })
    }

    /// A run of the account whose key and record `r` has, with nothing said of what leaves it but whom that pays and how much. Its scope is where the root of a spend will be.
    #[allow(clippy::too_many_arguments)]
    fn begun(payer: &Key, vault: &Key, state: &[u8], inbox: u64, inst: &Dg, to: Key, out: u64, mut r: Reader<'_>, right: bool) -> Res<Self> {
        let k = shape(r.take(KEY))?;
        let [account, x, m, _, commitment, pt] = wind_out::account(state, inbox, &mut r).map_err(|e| match e {
            crate::claim_run::Refused::Shape => Refused::Shape,
            _ => Refused::Account,
        })?;
        if !r.0.is_empty() {
            return Err(Refused::Shape);
        }
        if !matches!(m[0], 5 | 6) {
            return Err(Refused::Account);
        }
        // The key's parts, as its digest frames them. The ladder is among its words.
        let (words, way) = (&k[150..222], &k[222..]);
        let word = |i: usize| u64::from_le_bytes(words[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        let tier = way[64];
        if dg(&digest50_framed(b"solana-squared.vk.shielded/v4", &[&k[..50], &k[50..100], &k[100..150], words, way])[..32]) != x
            || word(5) != LEVELS as u64
            || word(6) != TREE as u64
            || !matches!(tier, TIER_EVERYDAY80 | TIER_STANDARD128)
        {
            return Err(Refused::Key);
        }
        let port = if pt[0] == 0 { 0 } else { pt[1] };
        // A spend that moves nothing out need not be of lamports (Lean `exit_opens`).
        if out == 0 || out >= LIMIT || port >= LIMIT || (!right && out > port) || (right && word(0) >> 63 != 1) {
            return Err(Refused::Amount);
        }
        Ok(NoteOut {
            payer: *payer,
            vault: *vault,
            account: *bytes(&account),
            to,
            verifier: way[..32].try_into().expect("32 bytes"),
            vk: way[32..64].try_into().expect("32 bytes"),
            statement: [0; 32],
            nfs: [[0; 32]; 2],
            anchor: scope(inst, &account),
            commitment: *bytes(&commitment),
            closed: [0; 32],
            open: [0; 50],
            port,
            out,
            tier: tier as u64,
            start: 0,
            cur: 0,
            blocks: 0,
            done: 0,
            phase: STATE,
        })
    }

    /// Whether every block is read: neither nullifier was spent when the state was settled, and the spend's root is one it keeps.
    pub fn whole(&self) -> bool {
        self.phase == WHOLE
    }

    /// What the run reads next, all of `data`: first the notes' state ([`Self::state`]), then the blocks, one after another ([`Self::block`]).
    pub fn items(&mut self, h: &impl Blake3, data: &[u8]) -> Res {
        let mut r = Reader(data);
        if matches!(self.phase, STATE | WAITING) {
            self.state(&mut r)?;
        }
        if self.phase == PATH && !r.0.is_empty() {
            return self.path(&mut r);
        }
        while !r.0.is_empty() {
            self.block(h, &mut r)?;
        }
        Ok(())
    }

    /// The notes' state, which is what the account's commitment is of (the engine's `View::commitment`). Data: the digest of the notes' tree as
    /// it grows; how many roots a note may be spent under (two bytes), and each; of the nullifiers (the engine's `RoutedVerifier::commitment`)
    /// the ladder's levels and its trees' depth, the first epoch and the current one, the digests of the two active epochs' values, the open
    /// block of each level (its number, root and next free slot), and the root of the map of closed blocks.
    fn state(&mut self, r: &mut Reader<'_>) -> Res {
        let notes = shape(r.take(50))?;
        let n = u16::from_le_bytes(shape(r.take(2))?.try_into().expect("2 bytes")) as usize;
        if n > ANCHORS {
            return Err(Refused::Shape);
        }
        let anchors = shape(r.take(32 * n))?;
        let head = shape(r.take(32))?;
        let (prev, current) = (shape(r.take(50))?, shape(r.take(50))?);
        let open = shape(r.take(66 * (LEVELS as usize + 1)))?;
        let closed = shape(r.take(32))?;
        let nullifiers = digest50_framed(b"solana-squared.routed-nullifiers/v2", &[head, prev, current, open, closed]);
        if short(&digest50_framed(b"solana-squared.shielded/v3", &[notes, anchors, &nullifiers])) != self.commitment {
            return Err(Refused::State);
        }
        let word = |b: &[u8], i: usize| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        let (start, cur) = (word(head, 2), word(head, 3));
        // The open block of level 0 is the current epoch's.
        if word(head, 0) != LEVELS as u64 || word(head, 1) != TREE as u64 || start > cur || cur >= LIMIT || word(open, 0) != cur {
            return Err(Refused::State);
        }
        if self.phase == WAITING {
            // The digest that the escrows are folded in is kept where a spend has its root and the map's.
            self.anchor.copy_from_slice(&notes[..32]);
            self.closed[..18].copy_from_slice(&notes[32..]);
            self.phase = PATH;
            return Ok(());
        }
        if !anchors.chunks_exact(32).any(|a| a == self.anchor) {
            return Err(Refused::Anchor);
        }
        self.closed.copy_from_slice(closed);
        self.open.copy_from_slice(&open[8..58]);
        (self.start, self.cur, self.blocks, self.phase) = (start, cur, cover(LEVELS, start, cur, 0).0, BLOCKS);
        Ok(())
    }

    /// That the escrow waits in the state, with this clearing: what those that wait are folded over, the leaf's place, and its siblings from the lowest.
    fn path(&mut self, r: &mut Reader<'_>) -> Res {
        let (base, at) = (shape(r.take(50))?, shape(r.u64())?);
        let siblings = shape(r.take(50 * WAIT_DEPTH))?;
        if !r.0.is_empty() || at >> WAIT_DEPTH != 0 {
            return Err(Refused::Shape);
        }
        let root = siblings.as_chunks::<50>().0.iter().enumerate().fold(self.open, |x, (l, s)| if at >> l & 1 == 1 { hash_node(s, &x) } else { hash_node(&x, s) });
        let growing = digest50_framed(b"solana-squared.flow-pending/v2", &[base, &root]);
        if growing[..32] != self.anchor || growing[32..] != self.closed[..18] {
            return Err(Refused::Block);
        }
        self.phase = WHOLE;
        Ok(())
    }

    /// One block: neither nullifier is in it (Lean `acceptsB` at the horizon of the current epoch, with the account's first epoch for every
    /// note's birth). The closed blocks of the cover come first, left to right. Data of each: the root of its tree, what [`closed_as`] reads,
    /// and an opening for each nullifier ([`OPENING`]). The open block of level 0 is last: the two openings.
    fn block(&mut self, h: &impl Blake3, r: &mut Reader<'_>) -> Res {
        if self.phase != BLOCKS {
            return Err(Refused::Order);
        }
        let (root, b) = if self.done < self.blocks {
            let b = cover(LEVELS, self.start, self.cur, self.done).1.ok_or(Refused::Order)?;
            let root: D50 = shape(r.take(50))?.try_into().expect("50 bytes");
            closed_as(h, r, &self.closed, &b, &root)?;
            (root, b)
        } else {
            (self.open, Block { level: 0, run: self.cur })
        };
        for nf in &self.nfs {
            opened(r, &root, &routed(nf, b.level, b.run))?;
        }
        self.done += 1;
        if self.done > self.blocks {
            self.phase = WHOLE;
        }
        Ok(())
    }

    /// Lean `takes` and `Moves.note`, but for the nullifiers' own records, which the caller makes, each for the first time: the lamports `to`
    /// is paid out of the frozen `vault`, and what has left the account then, with two more shown of it. `went` is what left it before,
    /// and it stands where it was settled. `receipt` is what the program `verifier` returned.
    pub fn takes(&self, vault: &Key, to: &Key, went: Went, verifier: &Key, receipt: &[u8]) -> Res<(u64, Went)> {
        if self.port >= LIMIT { return Err(Refused::Amount); }
        self.verify(vault, to, went, verifier, receipt)?;
        let after = went.less(self.out, self.port).map_err(|_| Refused::Amount)?;
        Ok((self.out, Went { shown: after.shown.wrapping_add(2), ..after }))
    }

    pub fn burn(&self, vault: &Key, to: &Key, went: Went, verifier: &Key, receipt: &[u8]) -> Res<Burn> {
        if self.port >> 63 != 1 { return Err(Refused::Amount); }
        self.verify(vault, to, went, verifier, receipt)?;
        Ok(Burn { account: self.account, asset: self.port, units: self.out })
    }

    fn verify(&self, vault: &Key, to: &Key, went: Went, verifier: &Key, receipt: &[u8]) -> Res {
        if !self.whole() || self.vault != *vault || self.to != *to {
            return Err(Refused::Order);
        }
        let settled = dg(&self.commitment);
        if went.stands(&settled) != settled {
            return Err(Refused::State);
        }
        let r = receipt;
        if *verifier != self.verifier
            || r.len() != RECEIPT_BYTES
            || r[..8] != *RECEIPT_MAGIC
            || r[RECEIPT_VK_DIGEST..RECEIPT_STATEMENTS_ROOT] != self.vk
            || r[RECEIPT_STATEMENTS_ROOT..RECEIPT_BATCH_COUNT] != self.statement
            || r[RECEIPT_BATCH_COUNT..RECEIPT_TIER] != 1u16.to_le_bytes()
            || !matches!(r[RECEIPT_TIER], TIER_EVERYDAY80 | TIER_STANDARD128)
            || (r[RECEIPT_TIER] as u64) < self.tier
            || r[RECEIPT_RESERVED] != 0
        {
            return Err(Refused::Receipt);
        }
        Ok(())
    }

    pub fn write(&self, out: &mut [u8; RUN_LEN]) {
        out[..8].copy_from_slice(RUN_SEED);
        let keys = [&self.payer, &self.vault, &self.account, &self.to, &self.verifier, &self.vk, &self.statement, &self.nfs[0], &self.nfs[1], &self.anchor, &self.commitment, &self.closed];
        out[8..].chunks_exact_mut(32).zip(keys).for_each(|(o, k)| o.copy_from_slice(k));
        let at = 8 + 32 * 12;
        // The six bytes after the root stay zero.
        out[at..at + 50].copy_from_slice(&self.open);
        let words = [self.port, self.out, self.tier, self.start, self.cur, self.blocks, self.done, self.phase];
        out[at + 56..].chunks_exact_mut(8).zip(words).for_each(|(o, w)| o.copy_from_slice(&w.to_le_bytes()));
    }

    pub fn read(b: &[u8; RUN_LEN]) -> Option<Self> {
        let key = |i: usize| -> Key { b[8 + 32 * i..40 + 32 * i].try_into().expect("32 bytes") };
        let at = 8 + 32 * 12;
        let word = |i: usize| u64::from_le_bytes(b[at + 56 + 8 * i..at + 64 + 8 * i].try_into().expect("8 bytes"));
        (&b[..8] == RUN_SEED).then(|| NoteOut {
            payer: key(0),
            vault: key(1),
            account: key(2),
            to: key(3),
            verifier: key(4),
            vk: key(5),
            statement: key(6),
            nfs: [key(7), key(8)],
            anchor: key(9),
            commitment: key(10),
            closed: key(11),
            open: b[at..at + 50].try_into().expect("50 bytes"),
            port: word(0),
            out: word(1),
            tier: word(2),
            start: word(3),
            cur: word(4),
            blocks: word(5),
            done: word(6),
            phase: word(7),
        })
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256;
    use crate::ledger_run::{ZERO, chain_from, wide};
    use crate::places::{EMPTY, digit, lone, place};
    use alloc::vec;
    use alloc::vec::Vec;

    /// A hash in BLAKE3's place: what is read of a map is the same under any.
    struct Stand;

    impl Blake3 for Stand {
        fn blake3(&self, parts: &[&[u8]]) -> Key {
            let mut out = [0; 32];
            turboshake256(&parts.concat(), 0x1F, &mut out);
            out
        }
    }

    #[test]
    fn a_cover_tiles_its_epochs_left_to_right() {
        for levels in [0, 1, 3, 8] {
            for born in 0..40u64 {
                for h in born..born + 150 {
                    let (n, _) = cover(levels, born, h, 0);
                    let mut at = born;
                    for i in 0..n {
                        let b = cover(levels, born, h, i).1.expect("a block for each number");
                        assert!(b.level <= levels && b.run << b.level == at, "cover({levels}, {born}, {h}) at {i}: {b:?}");
                        at = (b.run + 1) << b.level;
                    }
                    assert_eq!((at, cover(levels, born, h, n)), (h, (n, None)));
                    let age = h - born;
                    if levels == 8 && age != 0 && age < 256 {
                        assert!(n <= 2 * (64 - age.leading_zeros()) as u64);
                    }
                }
            }
        }
        // An old account: the top level has many blocks, and none is walked to be counted.
        let (n, last) = cover(8, 3, (1 << 61) + 77, (1 << 53) + 2);
        assert!(n > 1 << 53 && last.is_some());
    }

    /// A tree of depth [`TREE`] with the gaps `leaves` from slot 0 on: its root, and each slot's siblings.
    fn tree(leaves: &[(D50, D50)]) -> (D50, Vec<Vec<D50>>) {
        let empty = hash_leaf(&[0; 100]);
        let mut level: Vec<D50> = leaves.iter().map(|(lo, hi)| hash_leaf(&[&lo[..], hi].concat())).collect();
        let (mut zero, mut paths) = (empty, vec![Vec::new(); leaves.len()]);
        for l in 0..TREE {
            for (i, p) in paths.iter_mut().enumerate() {
                p.push(level.get((i >> l) ^ 1).copied().unwrap_or(zero));
            }
            level = level.chunks(2).map(|c| hash_node(&c[0], c.get(1).unwrap_or(&zero))).collect();
            zero = hash_node(&zero, &zero);
        }
        (level[0], paths)
    }

    /// The tree that holds `values`, sorted: gaps from the least key to the greatest.
    fn gaps(values: &[D50]) -> Vec<(D50, D50)> {
        let mut v = values.to_vec();
        v.sort_by(cmp_digest50);
        let bounds: Vec<D50> = [[0; 50]].into_iter().chain(v).chain([[0xFF; 50]]).collect();
        bounds.windows(2).map(|w| (w[0], w[1])).collect()
    }

    /// The opening of `x` in the tree of `values`, by the gap it lies in or, when it is a value, the one that ends at it; or by the gap
    /// `past` after that one.
    fn opening_past(values: &[D50], x: &D50, past: usize) -> Vec<u8> {
        let g = gaps(values);
        let i = (g.iter().position(|(_, hi)| cmp_digest50(x, hi) != Ordering::Greater).unwrap() + past) % g.len();
        let (_, paths) = tree(&g);
        [&(i as u64).to_le_bytes()[..], &g[i].0, &g[i].1, paths[i].as_flattened()].concat()
    }

    fn opening(values: &[D50], x: &D50) -> Vec<u8> {
        opening_past(values, x, 0)
    }

    struct World {
        state: [u8; 50],
        /// The record's data, and the key's.
        account: Vec<u8>,
        key: Vec<u8>,
        /// Values of the closed epoch 0 and of the open epoch 1.
        epochs: [Vec<D50>; 2],
        anchors: Vec<Key>,
    }

    const INST: Dg = [11, 12, 13, 14];
    const ACCOUNT: Dg = [9, 1, 1, 1];
    const PAYER: Key = [1; 32];
    const VAULT: Key = [8; 32];
    const TO: Key = [7; 32];
    const VERIFIER: Key = [5; 32];
    const VK: Key = [6; 32];

    impl World {
        /// The state part of the items: the digest of the notes' tree, the roots, and the nullifiers at epoch 1 of an account that began at 0.
        fn notes(&self) -> Vec<u8> {
            let head: Vec<u8> = [LEVELS as u64, TREE as u64, 0, 1].iter().flat_map(|w| w.to_le_bytes()).collect();
            let fresh = tree(&gaps(&[])).0;
            let open: Vec<u8> = (0..=LEVELS).flat_map(|l| {
                let (run, root) = if l == 0 { (1u64, tree(&gaps(&self.epochs[1])).0) } else { (0, fresh) };
                [&run.to_le_bytes()[..], &root, &2u64.to_le_bytes()].concat()
            }).collect();
            [&[3; 50][..], &(self.anchors.len() as u16).to_le_bytes(), self.anchors.as_flattened(), &head, &[4; 50], &[5; 50], &open, &self.closed().0].concat()
        }

        /// The map of closed blocks, with the block of epoch 0 below two branches: its root, and what shows the block in it.
        fn closed(&self) -> (Key, Vec<u8>) {
            let mut k = [0; 50];
            k[..8].copy_from_slice(b"DRG-RNB1");
            let place = Stand.blake3(&[b"SSQPLACE", &k]);
            let root = tree(&gaps(&self.epochs[0])).0;
            let mut v = Stand.blake3(&[b"SSQLEAF1", &place, &Stand.blake3(&[b"SSQVALUE", &root])]);
            let others = [[0x21; 32], [0x22; 32]];
            for i in (0..2).rev() {
                v = if place[0] >> (7 - i) & 1 == 1 { Stand.blake3(&[b"SSQNODE1", &others[i], &v]) } else { Stand.blake3(&[b"SSQNODE1", &v, &others[i]]) };
            }
            (v, [&[2][..], &others[1], &others[0]].concat())
        }

        fn new(port: u64, epochs: [Vec<D50>; 2], anchors: Vec<Key>) -> Self {
            let words: Vec<u8> = [7u64, 0, 0, 1, 2, LEVELS as u64, TREE as u64, 1 << 12, 300].iter().flat_map(|w| w.to_le_bytes()).collect();
            let key = [&[1; 50][..], &[2; 50], &[3; 50], &words, &VERIFIER, &VK, &[TIER_EVERYDAY80]].concat();
            let x = dg(&digest50_framed(b"solana-squared.vk.shielded/v4", &[&key[..50], &key[50..100], &key[100..150], &words, &key[222..]])[..32]);
            let mut w = World { state: [0; 50], account: Vec::new(), key, epochs, anchors };
            let nullifiers = { let n = w.notes(); digest50_framed(b"solana-squared.routed-nullifiers/v2", &[&n[n.len() - 758..][..32], &[4; 50], &[5; 50], &n[n.len() - 626..][..594], &w.closed().0]) };
            let cm = dg(&digest50_framed(b"solana-squared.shielded/v3", &[&[3; 50], w.anchors.as_flattened(), &nullifiers])[..32]);
            let rec = [ACCOUNT, x, [5, 0, 0, 0], ZERO, cm, [1, port, 0, 0]];
            let mut v = chain_from(ZERO, &rec);
            v = lone(digit(&place(&ACCOUNT), 0), v);
            let a = chain_from(ZERO, &[v, [7; 4], [2, 3, 0, 0]]);
            w.state = wide(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]]));
            let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
            w.account = blocks.iter().flat_map(|w| w.to_le_bytes()).collect();
            w
        }

        /// The same, with `nf` spent in epoch `e`.
        fn spent(mut self, e: usize, nf: &Key) -> Self {
            self.epochs[e].push(routed(nf, 0, e as u64));
            World::new(1_000, self.epochs, self.anchors)
        }

        fn spend(&self, out: u64, anchor: &Key, nfs: &[Key; 2]) -> Vec<u8> {
            [&TO[..], &out.to_le_bytes(), anchor, &nfs[0], &nfs[1], &[0x31; 32], &[0x32; 32], &[0x33; 32], &self.key, &self.account].concat()
        }

        fn open(&self, out: u64, anchor: &Key, nfs: &[Key; 2]) -> Res<NoteOut> {
            NoteOut::open(&HostKeccak256, &PAYER, &VAULT, &self.state, 3, &INST, &self.spend(out, anchor, nfs))
        }

        /// The closed block of epoch 0 and the open one of epoch 1, each with an opening for both nullifiers.
        fn blocks(&self, nfs: &[Key; 2]) -> [Vec<u8>; 2] {
            let both = |e: usize| [opening(&self.epochs[e], &routed(&nfs[0], 0, e as u64)), opening(&self.epochs[e], &routed(&nfs[1], 0, e as u64))].concat();
            [[&tree(&gaps(&self.epochs[0])).0[..], &self.closed().1, &both(0)].concat(), both(1)]
        }
    }

    const NFS: [Key; 2] = [[0x41; 32], [0x42; 32]];

    fn world() -> World {
        // Others' nullifiers in both epochs.
        let other = |i: u8, e: u64| routed(&[i; 32], 0, e);
        World::new(1_000, [vec![other(1, 0), other(2, 0), other(3, 0)], vec![other(4, 1), other(5, 1)]], vec![[0x51; 32], [0x52; 32], [0x53; 32]])
    }

    #[test]
    fn an_unspent_note_is_read_whole_and_paid_once_the_receipt_is_its_own() {
        let w = world();
        let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
        assert_eq!((run.port, run.out, run.verifier, run.vk, run.tier), (1_000, 400, VERIFIER, VK, TIER_EVERYDAY80 as u64));
        let [closed, open] = w.blocks(&NFS);
        // In three calls, the account written between them.
        for part in [&w.notes(), &closed, &open] {
            assert!(!run.whole());
            let mut b = [0; RUN_LEN];
            run.write(&mut b);
            run = NoteOut::read(&b).unwrap();
            run.items(&Stand, part).unwrap();
        }
        assert!(run.whole());
        assert_eq!(run.items(&Stand, &open), Err(Refused::Order));
        // All at once is the same run.
        let mut once = w.open(400, &[0x52; 32], &NFS).unwrap();
        once.items(&Stand, &[w.notes(), closed.clone(), open.clone()].concat()).unwrap();
        assert_eq!(once, run);

        let receipt = |vk: &Key, statement: &Key, count: u16, tier: u8| [&RECEIPT_MAGIC[..], vk, statement, &count.to_le_bytes(), &[tier, 0], &[9; 4]].concat();
        let good = receipt(&VK, &run.statement, 1, TIER_STANDARD128);
        let before = Went { paid: 600, shown: 4, ..Went::default() };
        assert_eq!(run.takes(&VAULT, &TO, before, &VERIFIER, &good), Ok((400, Went { paid: 1_000, shown: 6, ..before })));
        // One lamport more left before; another program's word; another key's, statement's, a batch's, or a lesser tier's receipt.
        assert_eq!(run.takes(&VAULT, &TO, Went { paid: 601, ..before }, &VERIFIER, &good), Err(Refused::Amount));
        assert_eq!(run.takes(&VAULT, &TO, before, &VK, &good), Err(Refused::Receipt));
        for bad in [receipt(&VERIFIER, &run.statement, 1, 1), receipt(&VK, &run.vk, 1, 1), receipt(&VK, &run.statement, 2, 1), receipt(&VK, &run.statement, 1, 3)] {
            assert_eq!(run.takes(&VAULT, &TO, before, &VERIFIER, &bad), Err(Refused::Receipt));
        }
        let mut strict = run.clone();
        strict.tier = TIER_STANDARD128 as u64;
        assert_eq!(strict.takes(&VAULT, &TO, before, &VERIFIER, &receipt(&VK, &run.statement, 1, TIER_EVERYDAY80)), Err(Refused::Receipt));
        assert!(strict.takes(&VAULT, &TO, before, &VERIFIER, &good).is_ok());
        // Another vault, another recipient, and a run that is not whole.
        assert_eq!(run.takes(&TO, &TO, before, &VERIFIER, &good), Err(Refused::Order));
        assert_eq!(run.takes(&VAULT, &VAULT, before, &VERIFIER, &good), Err(Refused::Order));
        assert_eq!(w.open(400, &[0x52; 32], &NFS).unwrap().takes(&VAULT, &TO, before, &VERIFIER, &good), Err(Refused::Order));
        // An account that a proof moved on since is at another state.
        assert_eq!(run.takes(&VAULT, &TO, Went { legs: 1, commitment: [1; 4], ..before }, &VERIFIER, &good), Err(Refused::State));
    }

    /// The statement is of who is paid, how much, the root, each nullifier and each note made, the account and the ledger.
    #[test]
    fn each_part_of_a_spend_is_in_its_statement() {
        let w = world();
        let st = |d: &[u8], inst: &Dg| NoteOut::open(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, inst, d).unwrap().statement;
        let d = w.spend(400, &[0x52; 32], &NFS);
        let same = st(&d, &INST);
        for at in (0..SPEND).step_by(8) {
            let mut other = d.clone();
            other[at] ^= 2;
            assert_ne!(st(&other, &INST), same, "byte {at}");
        }
        assert_ne!(st(&d, &[11, 12, 13, 15]), same);
    }

    #[test]
    fn what_the_settled_state_does_not_say_is_refused() {
        let w = world();
        let no = |d: Vec<u8>| NoteOut::open(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, &d).unwrap_err();
        let d = w.spend(400, &[0x52; 32], &NFS);
        // Nothing, more than the port, one nullifier twice, another key, another way out of the same key, another record, bytes over.
        assert_eq!((w.open(0, &[0x52; 32], &NFS).unwrap_err(), w.open(1_001, &[0x52; 32], &NFS).unwrap_err()), (Refused::Amount, Refused::Amount));
        assert_eq!(w.open(400, &[0x52; 32], &[NFS[0]; 2]).unwrap_err(), Refused::Twice);
        for at in [SPEND, SPEND + 150, SPEND + 222, SPEND + 254, SPEND + 286] {
            let mut other = d.clone();
            other[at] ^= 1;
            assert_eq!(no(other), Refused::Key, "byte {at} of the key");
        }
        let mut other = d.clone();
        other[SPEND + KEY + 96 + 4 * 32 + 1] ^= 1;
        assert_eq!(no(other), Refused::Account);
        assert_eq!((no([&d[..], &[0]].concat()), no(d[..d.len() - 1].to_vec())), (Refused::Shape, Refused::Shape));
        assert_eq!(NoteOut::open(&HostKeccak256, &PAYER, &VAULT, &w.state, 4, &INST, &d).unwrap_err(), Refused::Account);

        // A root the state does not keep; a state the account is not at, in each of its parts.
        let notes = w.notes();
        assert_eq!(w.open(400, &[0x54; 32], &NFS).unwrap().items(&Stand, &notes), Err(Refused::Anchor));
        for at in [0, 52, 53, 52 + 96, 52 + 96 + 16, 52 + 96 + 24, 52 + 96 + 32, 52 + 96 + 82, 52 + 96 + 132, 52 + 96 + 140, notes.len() - 1] {
            let mut other = notes.clone();
            other[at] ^= 1;
            assert_eq!(w.open(400, &[0x52; 32], &NFS).unwrap().items(&Stand, &other), Err(Refused::State), "byte {at} of the state");
        }
        let mut fewer = notes.clone();
        fewer[50] = 2;
        fewer.drain(52 + 64..52 + 96);
        assert_eq!(w.open(400, &[0x52; 32], &NFS).unwrap().items(&Stand, &fewer), Err(Refused::State));
    }

    /// An account that keeps all the roots it may is read, under its oldest and its newest; one with a root more is not.
    #[test]
    fn every_root_an_account_may_keep_is_read() {
        let of = |n: usize| World::new(1_000, [vec![], vec![]], (0..n as u32).map(|i| { let mut a = [0x51; 32]; a[..4].copy_from_slice(&i.to_le_bytes()); a }).collect());
        let w = of(ANCHORS);
        assert_eq!(w.notes().len(), STATE_LEN);
        for a in [&w.anchors[0], &w.anchors[ANCHORS - 1]] {
            w.open(400, a, &NFS).unwrap().items(&Stand, &w.notes()).unwrap();
        }
        let more = of(ANCHORS + 1);
        assert_eq!(more.open(400, &more.anchors[1], &NFS).unwrap().items(&Stand, &more.notes()), Err(Refused::Shape));
    }

    #[test]
    fn a_nullifier_that_a_block_has_is_refused() {
        // The first nullifier was spent in epoch 0, or the second in epoch 1.
        for (e, nf) in [(0, 0), (1, 1), (0, 1), (1, 0)] {
            let w = world().spent(e, &NFS[nf]);
            let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
            run.items(&Stand, &w.notes()).unwrap();
            let [closed, open] = w.blocks(&NFS);
            let r = run.items(&Stand, &closed).and_then(|()| run.items(&Stand, &open));
            assert_eq!((r, run.whole()), (Err(Refused::Spent), false), "spent in epoch {e}");
        }
        // Openings of a tree without it, for a block that has it.
        let (clean, w) = (world(), world().spent(0, &NFS[0]));
        let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
        run.items(&Stand, &w.notes()).unwrap();
        let [closed, _] = clean.blocks(&NFS);
        assert_eq!(run.items(&Stand, &closed), Err(Refused::Block));
        // Another gap's opening, a slot past the tree, a block out of its place, and one cut short.
        let w = world();
        let begun = || {
            let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
            run.items(&Stand, &w.notes()).unwrap();
            run
        };
        let [closed, open] = w.blocks(&NFS);
        let at = closed.len() - 2 * OPENING;
        let beside = [&closed[..at], &opening_past(&w.epochs[0], &routed(&NFS[0], 0, 0), 1), &closed[at + OPENING..]].concat();
        assert_eq!(begun().items(&Stand, &beside), Err(Refused::Spent));
        let mut far = closed.clone();
        far[at + 2] ^= 1;
        assert_eq!(begun().items(&Stand, &far), Err(Refused::Spent));
        assert_eq!(begun().items(&Stand, &open), Err(Refused::Shape));
        assert_eq!(begun().items(&Stand, &closed[..closed.len() - 1]), Err(Refused::Shape));
        let mut sibling = closed.clone();
        sibling[51] ^= 1;
        assert_eq!(begun().items(&Stand, &sibling), Err(Refused::Block));
    }
}
