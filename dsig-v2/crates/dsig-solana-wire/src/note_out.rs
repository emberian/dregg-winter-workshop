// SPDX-License-Identifier: AGPL-3.0-or-later
//! A shielded note leaves a frozen vault (Lean `PanZk.Zkvm.ShieldedFrozenExit`, `PanZk.Pool.GlobalNullifiers`).
//!
//! An account under a shielded key holds notes. Its port has the lamports of all of them, and its commitment is of the roots a note may be
//! spent under and of the global dynamic-depth sorted-gap nullifier tree. When the vault is frozen that state stays as the last settled batch
//! left it. The owner of a note shows a spend of it, proved as every spend is, and the vault takes it (Lean `takes`) when
//!
//! * the spend's root is one that the settled state keeps;
//! * neither of its two nullifiers was spent when the state was settled: each mapped nullifier ([`global_nullifier`]) lies strictly inside a
//!   live gap of the single global tree under `(depth, root)` (Lean `GlobalNullifiers.frozenAccepts`);
//! * neither left since the freeze: the vault makes a record for each, at `[MARK_SEED, vault, the account, the nullifier]` (Lean `shown`);
//! * the port has the lamports the spend moves out, with all that left the account before ([`Went`]).
//!
//! The proof is checked by the slab verifier program that the account's key names, under the digest of the spend circuit's key that it
//! names, and the vault takes that program's receipt for the spend's statement ([`NoteOut::takes`]). The statement says who is paid and
//! how much. Nothing of a note is in it. The three notes a spend makes go into no tree: an owner leaves with all of its note.
//!
//! A run is an account of [`RUN_LEN`] bytes: opened with the spend, the account's record and its key ([`NoteOut::open`]), then given the
//! notes' state and the two global-tree openings ([`NoteOut::items`]), independent of network age.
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

/// Initial and maximum depth of the global dynamic-depth sorted-gap nullifier tree.
pub const START_DEPTH: usize = 16;
pub const MAX_DEPTH: usize = 40;
/// Roots a note may be spent under: the account keeps the last ones, one a leg, and an offer that waits is good while its root is kept. The engine keeps as many.
pub const ANCHORS: usize = 256;
/// Bytes of the notes' state with every root, as [`NoteOut::items`] reads it: growing (50) + n_anchors (2) + anchors (32 * 256) + depth (8) + root (50) + next (8).
pub const STATE_LEN: usize = 50 + 2 + 32 * ANCHORS + 8 + 50 + 8;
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

/// Bytes of one opening of a global tree of depth `depth`: slot (8) + gap (100) + siblings (50 * depth).
pub const fn opening_len(depth: usize) -> usize {
    8 + 100 + 50 * depth
}

/// Why a note does not leave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Refused {
    /// Data cut short, or more than is read.
    Shape = 360,
    /// Not the record of an account of a key under the settled state.
    Account,
    /// Not the key the account is under, or one of another nullifier depth range or tier.
    Key,
    /// Not the notes' state the account is at.
    State,
    /// A root the settled state does not keep.
    Anchor,
    /// A waiting-escrow path that does not match the settled state.
    Block,
    /// The nullifier is spent, or the opening does not show that it is not.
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

// --- The global tree ---

/// Map a 32-byte nullifier into the global sorted-gap tree's 400-bit key domain (`DRG-GNF/v1`):
/// strictly inside `(KEY_MIN, KEY_MAX)` by clamping MSB `out[49]` into `1..=254`.
pub fn global_nullifier(nf: &Key) -> D50 {
    let mut m = [0u8; 42];
    m[..10].copy_from_slice(b"DRG-GNF/v1");
    m[10..].copy_from_slice(nf);
    let mut out = [0u8; 50];
    turboshake256(&m, 0x1F, &mut out);
    out[49] = 1 + out[49] % 254;
    out
}

/// `x` lies inside a live gap (`idx < next`) of the global tree of depth `depth` under `root` (Lean `GlobalNullifiers.frozenAccepts`).
/// Data: `opening_len(depth)` bytes (`slot: u64`, `lo: D50`, `hi: D50`, `siblings: [D50; depth]`).
fn opened(r: &mut Reader<'_>, depth: usize, next: u64, root: &D50, x: &D50) -> Res {
    let idx = shape(r.u64())?;
    let gap = shape(r.take(100))?;
    let (lo, hi): (&D50, &D50) = (gap[..50].try_into().expect("50 bytes"), gap[50..].try_into().expect("50 bytes"));
    let mut v = hash_leaf(gap);
    for l in 0..depth {
        let s: &D50 = shape(r.take(50))?.try_into().expect("50 bytes");
        v = if idx >> l & 1 == 1 { hash_node(s, &v) } else { hash_node(&v, s) };
    }
    if idx < next && idx >> depth == 0 && cmp_digest50(lo, x) == Ordering::Less && cmp_digest50(x, hi) == Ordering::Less && v == *root {
        Ok(())
    } else {
        Err(Refused::Spent)
    }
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

/// Domain-separated binding for a non-native asset leaving a frozen Unified MASP vault.
/// Matches `panzk_notes::solana_squared::shielded_note::masp_exit_binding`.
pub fn masp_exit_binding(vault: &Key, scope: &Key, to: &Key, asset: u64, out: u64) -> Key {
    short(&digest50_framed(
        b"solana-squared.masp-frozen-exit/v1",
        &[vault, scope, to, &asset.to_le_bytes(), &out.to_le_bytes()],
    ))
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
/// The two nullifier openings come next.
const OPENINGS: u64 = 2;
/// Checked and ready to pay.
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
    /// Upper 18 bytes of `growing` while `phase == PATH`; zero for note exits.
    extra: Key,
    /// The global nullifier tree's root (or the waiting escrow leaf for `open_leg`).
    open: D50,
    /// The settled native balance (< LIMIT), or, only for a right
    /// burn, the asset id (high bit set). Cash exits reject the latter.
    pub port: u64,
    pub out: u64,
    /// The least tier of a proof.
    pub tier: u64,
    /// Settled global nullifier tree depth (`START_DEPTH..=MAX_DEPTH`) and leaf count (`1..=2^depth`).
    depth: u64,
    next: u64,
    /// Asset ID for Unified MASP runs (`0` for native SOL and all legacy `open`/`open_leg`/`open_right` runs;
    /// nonzero `Asset` for non-native MASP exits, blocking native [`Self::takes`] structurally).
    pub asset: u64,
    /// Reserved zero word (keeps `RUN_LEN == 512` aligned with `SolanaLift.Shown.EscapeItem`).
    reserved1: u64,
    phase: u64,
}

/// Authenticated non-native MASP asset payout produced by [`NoteOut::takes_asset`] (when the
/// settled per-asset balance was authenticated directly from the frozen state's account record `pt`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssetPayout {
    pub account: Key,
    pub asset: u64,
    pub to: Key,
    pub units: u64,
    pub nfs: [Key; 2],
}

/// Proof-of-burn receipt produced by [`NoteOut::burn_masp`] for a non-native MASP asset whose
/// reserve balance is tracked in an external multi-asset `State` / `OwingPort` settlement program.
/// Never carries a native SOL payout; downstream settlement MUST independently check `units`
/// against an authenticated settled per-asset balance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaspBurn {
    pub account: Key,
    pub asset: u64,
    pub to: Key,
    pub units: u64,
    pub nfs: [Key; 2],
}

/// A finished spend for redemption. Only burn() constructs this after
/// checking the vault, recipient, unspent paths and verifier receipt.
pub struct Burn {
    pub(crate) account: Key,
    pub(crate) asset: u64,
    pub(crate) units: u64,
}

impl NoteOut {
    /// Begin, for the state `state` of the frozen `vault`, which took in `inbox` entries and whose ledger is the instance `inst`.
    /// Data: [`SPEND`] bytes of the spend, [`KEY`] bytes of the account's key, and what [`wind_out::account`] reads of the account's record.
    pub fn open(h: &impl Keccak256Oracle, payer: &Key, vault: &Key, state: &[u8], inbox: u64, inst: &Dg, data: &[u8]) -> Res<Self> {
        Self::begin(h, payer, vault, state, inbox, inst, data, false)
    }

    pub fn open_right(h: &impl Keccak256Oracle, payer: &Key, vault: &Key, state: &[u8], inbox: u64, inst: &Dg, data: &[u8]) -> Res<Self> {
        Self::begin(h, payer, vault, state, inbox, inst, data, true)
    }

    /// Begin a frozen-vault exit run from a Unified MASP account (`solana-squared.vk.shielded-masp/v1`,
    /// `word(0) == 0`) with **zero caller-trusted balance arguments**:
    /// - For native SOL (`asset == 0`): authenticates `port` directly from `pt[1]` in `wind_out::account`
    ///   and enforces `out <= port`; paid ONLY via [`Self::takes`].
    /// - For an in-record non-native asset (`asset != 0` held in `pt[0] == 2 && pt[2] == asset`):
    ///   authenticates `port` directly from `pt[3]` in `wind_out::account` and enforces `out <= port`;
    ///   blocked from native [`Self::takes`] (`self.asset != 0`) and paid ONLY via [`Self::takes_asset`].
    ///
    /// For additional non-native MASP assets whose balances live in a multi-asset `State` / `OwingPort`
    /// cell outside the single-slot `pt`, use [`Self::open_masp_burn`] + [`Self::burn_masp`].
    #[allow(clippy::too_many_arguments)]
    pub fn open_masp(
        h: &impl Keccak256Oracle,
        payer: &Key,
        vault: &Key,
        state: &[u8],
        inbox: u64,
        inst: &Dg,
        asset: u64,
        data: &[u8],
    ) -> Res<Self> {
        Self::begin_masp(h, payer, vault, state, inbox, inst, asset, data, false)
    }

    /// Begin a proof-of-burn run for a non-native asset (`asset != 0`) from a Unified MASP account
    /// (`solana-squared.vk.shielded-masp/v1`, `word(0) == 0`) whose reserve lives in a multi-asset
    /// `State` / `OwingPort` settlement layer outside the single-slot `pt`. Sets `port = u64::MAX`
    /// (`>= LIMIT`) so BOTH [`Self::takes`] and [`Self::takes_asset`] structurally refuse it;
    /// callers obtain a [`MaspBurn`] via [`Self::burn_masp`] and enforce per-asset reserve conservation
    /// against the authenticated settled multi-asset state.
    #[allow(clippy::too_many_arguments)]
    pub fn open_masp_burn(
        h: &impl Keccak256Oracle,
        payer: &Key,
        vault: &Key,
        state: &[u8],
        inbox: u64,
        inst: &Dg,
        asset: u64,
        data: &[u8],
    ) -> Res<Self> {
        if asset == 0 {
            return Err(Refused::Amount);
        }
        Self::begin_masp(h, payer, vault, state, inbox, inst, asset, data, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn begin_masp(
        h: &impl Keccak256Oracle,
        payer: &Key,
        vault: &Key,
        state: &[u8],
        inbox: u64,
        inst: &Dg,
        asset: u64,
        data: &[u8],
        burn_only: bool,
    ) -> Res<Self> {
        let mut r = Reader(data);
        let (to, out) = (key_at(&mut r)?, shape(r.u64())?);
        let (anchor, nfs) = (key_at(&mut r)?, [key_at(&mut r)?, key_at(&mut r)?]);
        let made = [key_at(&mut r)?, key_at(&mut r)?, key_at(&mut r)?];
        let key_asset = asset_of(r.0)?;
        if key_asset != 0 {
            return Err(Refused::Key);
        }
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
        let (words, way) = (&k[150..222], &k[222..]);
        let word = |i: usize| u64::from_le_bytes(words[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        let tier = way[64];
        if dg(&digest50_framed(b"solana-squared.vk.shielded-masp/v1", &[&k[..50], &k[50..100], &k[100..150], words, way])[..32]) != x
            || word(5) != START_DEPTH as u64
            || word(6) != MAX_DEPTH as u64
            || !matches!(tier, TIER_EVERYDAY80 | TIER_STANDARD128)
        {
            return Err(Refused::Key);
        }
        if out == 0 || out >= LIMIT {
            return Err(Refused::Amount);
        }
        let port = if burn_only {
            u64::MAX
        } else if asset == 0 {
            let native_bal = if pt[0] == 0 { 0 } else { pt[1] };
            if native_bal >= LIMIT || out > native_bal {
                return Err(Refused::Amount);
            }
            native_bal
        } else {
            if pt[0] != 2 || pt[2] != asset {
                return Err(Refused::Amount);
            }
            let tok_bal = pt[3];
            if tok_bal >= LIMIT || out > tok_bal {
                return Err(Refused::Amount);
            }
            tok_bal
        };
        if nfs[0] == nfs[1] {
            return Err(Refused::Twice);
        }
        let sc = scope(inst, &account);
        let bind = masp_exit_binding(vault, &sc, &to, asset, out);
        let statement = asset_statement(h, &anchor, &sc, &nfs, &made, bytes(&[asset, 0, 0, 0]), out, &bind);
        Ok(NoteOut {
            payer: *payer,
            vault: *vault,
            account: *bytes(&account),
            to,
            verifier: way[..32].try_into().expect("32 bytes"),
            vk: way[32..64].try_into().expect("32 bytes"),
            statement,
            nfs,
            anchor,
            commitment: *bytes(&commitment),
            extra: [0; 32],
            open: [0; 50],
            port,
            out,
            tier: tier as u64,
            depth: 0,
            next: 0,
            asset,
            reserved1: 0,
            phase: STATE,
        })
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
        let (words, way) = (&k[150..222], &k[222..]);
        let word = |i: usize| u64::from_le_bytes(words[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        let tier = way[64];
        if dg(&digest50_framed(b"solana-squared.vk.shielded/v5", &[&k[..50], &k[50..100], &k[100..150], words, way])[..32]) != x
            || word(0) == 0
            || word(5) != START_DEPTH as u64
            || word(6) != MAX_DEPTH as u64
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
            extra: [0; 32],
            open: [0; 50],
            port,
            out,
            tier: tier as u64,
            depth: 0,
            next: 0,
            asset: 0,
            reserved1: 0,
            phase: STATE,
        })
    }

    /// Whether the state and both nullifier openings (or the waiting-escrow path) have been checked.
    pub fn whole(&self) -> bool {
        self.phase == WHOLE
    }

    /// What the run reads next, all of `data`: first the notes' state ([`Self::state`]), then the two global-tree openings ([`Self::openings`])
    /// or waiting-escrow path ([`Self::path`]).
    pub fn items(&mut self, data: &[u8]) -> Res {
        let mut r = Reader(data);
        if matches!(self.phase, STATE | WAITING) {
            self.state(&mut r)?;
        }
        if self.phase == PATH && !r.0.is_empty() {
            return self.path(&mut r);
        }
        if !r.0.is_empty() {
            self.openings(&mut r)?;
            if !r.0.is_empty() {
                return Err(Refused::Order);
            }
        }
        Ok(())
    }

    /// The notes' state, which is what the account's commitment is of (`View::shown`): the digest of the notes' tree as it grows (50 B),
    /// anchor count (u16) + anchors (32*n B), and the global nullifier state (`depth: u64`, `root: D50`, `next: u64`, 66 B).
    fn state(&mut self, r: &mut Reader<'_>) -> Res {
        let notes = shape(r.take(50))?;
        let n = u16::from_le_bytes(shape(r.take(2))?.try_into().expect("2 bytes")) as usize;
        if n > ANCHORS {
            return Err(Refused::Shape);
        }
        let anchors = shape(r.take(32 * n))?;
        let depth_b = shape(r.take(8))?;
        let root = shape(r.take(50))?;
        let next_b = shape(r.take(8))?;
        let nullifiers = digest50_framed(b"solana-squared.global-nullifiers/v1", &[depth_b, root, next_b]);
        if short(&digest50_framed(b"solana-squared.shielded/v3", &[notes, anchors, &nullifiers])) != self.commitment {
            return Err(Refused::State);
        }
        let depth = u64::from_le_bytes(depth_b.try_into().expect("8 bytes"));
        let next = u64::from_le_bytes(next_b.try_into().expect("8 bytes"));
        if !(START_DEPTH as u64 <= depth && depth <= MAX_DEPTH as u64 && next >= 1 && next <= (1u64 << depth)) {
            return Err(Refused::State);
        }
        if self.phase == WAITING {
            // The digest that the escrows are folded in is kept where a spend has its root and `extra`.
            self.anchor.copy_from_slice(&notes[..32]);
            self.extra[..18].copy_from_slice(&notes[32..]);
            self.phase = PATH;
            return Ok(());
        }
        if !anchors.chunks_exact(32).any(|a| a == self.anchor) {
            return Err(Refused::Anchor);
        }
        self.open.copy_from_slice(root);
        (self.depth, self.next, self.phase) = (depth, next, OPENINGS);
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
        if growing[..32] != self.anchor || growing[32..] != self.extra[..18] {
            return Err(Refused::Block);
        }
        self.phase = WHOLE;
        Ok(())
    }

    /// Both nullifiers lie strictly inside live gaps of the settled global tree `(self.depth, self.open)` (Lean `GlobalNullifiers.frozenAccepts`).
    fn openings(&mut self, r: &mut Reader<'_>) -> Res {
        if self.phase != OPENINGS {
            return Err(Refused::Order);
        }
        let depth = self.depth as usize;
        if !(START_DEPTH..=MAX_DEPTH).contains(&depth) || self.next == 0 || self.next > (1u64 << depth) {
            return Err(Refused::State);
        }
        for nf in &self.nfs {
            opened(r, depth, self.next, &self.open, &global_nullifier(nf))?;
        }
        self.phase = WHOLE;
        Ok(())
    }

    /// Lean `takes` and `Moves.note`, for **native SOL exits ONLY** (`self.asset == 0`, `self.port < LIMIT`).
    /// Structurally refuses any non-native MASP exit (`self.asset != 0`) and any burn-only run.
    pub fn takes(&self, vault: &Key, to: &Key, went: Went, verifier: &Key, receipt: &[u8]) -> Res<(u64, Went)> {
        if self.asset != 0 || self.port >= LIMIT { return Err(Refused::Amount); }
        self.verify(vault, to, went, verifier, receipt)?;
        let after = went.less(self.out, self.port).map_err(|_| Refused::Amount)?;
        Ok((self.out, Went { shown: after.shown.wrapping_add(2), ..after }))
    }

    /// Pay out a non-native MASP asset (`expected_asset != 0`) whose reserve balance was authenticated
    /// directly from the frozen state's account record (`pt[0] == 2 && pt[2] == expected_asset`).
    /// Uses an independent per-asset `went_asset` counter and rejects native SOL or mismatched assets.
    pub fn takes_asset(
        &self,
        vault: &Key,
        to: &Key,
        expected_asset: u64,
        went_asset: Went,
        verifier: &Key,
        receipt: &[u8],
    ) -> Res<(AssetPayout, Went)> {
        if expected_asset == 0 || self.asset != expected_asset || self.port >= LIMIT {
            return Err(Refused::Amount);
        }
        self.verify(vault, to, went_asset, verifier, receipt)?;
        let after = went_asset.less(self.out, self.port).map_err(|_| Refused::Amount)?;
        Ok((
            AssetPayout { account: self.account, asset: self.asset, to: self.to, units: self.out, nfs: self.nfs },
            Went { shown: after.shown.wrapping_add(2), ..after },
        ))
    }

    /// Emit a [`MaspBurn`] proof-of-burn receipt for a non-native MASP asset (`expected_asset != 0`)
    /// opened via [`Self::open_masp_burn`]. Never draws native lamports; downstream multi-asset
    /// settlement MUST enforce `units` against its own authenticated per-asset reserve balance.
    pub fn burn_masp(
        &self,
        vault: &Key,
        to: &Key,
        expected_asset: u64,
        went: Went,
        verifier: &Key,
        receipt: &[u8],
    ) -> Res<MaspBurn> {
        if expected_asset == 0 || self.asset != expected_asset || self.port != u64::MAX {
            return Err(Refused::Amount);
        }
        self.verify(vault, to, went, verifier, receipt)?;
        Ok(MaspBurn { account: self.account, asset: self.asset, to: self.to, units: self.out, nfs: self.nfs })
    }

    pub fn burn(&self, vault: &Key, to: &Key, went: Went, verifier: &Key, receipt: &[u8]) -> Res<Burn> {
        if self.asset != 0 || self.port >> 63 != 1 { return Err(Refused::Amount); }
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
        let keys = [&self.payer, &self.vault, &self.account, &self.to, &self.verifier, &self.vk, &self.statement, &self.nfs[0], &self.nfs[1], &self.anchor, &self.commitment, &self.extra];
        out[8..].chunks_exact_mut(32).zip(keys).for_each(|(o, k)| o.copy_from_slice(k));
        let at = 8 + 32 * 12;
        // The six bytes after the root stay zero.
        out[at..at + 50].copy_from_slice(&self.open);
        let words = [self.port, self.out, self.tier, self.depth, self.next, self.asset, self.reserved1, self.phase];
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
            extra: key(11),
            open: b[at..at + 50].try_into().expect("50 bytes"),
            port: word(0),
            out: word(1),
            tier: word(2),
            depth: word(3),
            next: word(4),
            asset: word(5),
            reserved1: word(6),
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

    /// A tree of depth `depth` with the gaps `leaves` from slot 0 on: its root, and each slot's siblings.
    fn tree(depth: usize, leaves: &[(D50, D50)]) -> (D50, Vec<Vec<D50>>) {
        let empty = hash_leaf(&[0; 100]);
        let mut level: Vec<D50> = leaves.iter().map(|(lo, hi)| hash_leaf(&[&lo[..], hi].concat())).collect();
        let (mut zero, mut paths) = (empty, vec![Vec::new(); leaves.len()]);
        for l in 0..depth {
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

    fn opening_past(depth: usize, values: &[D50], x: &D50, past: usize) -> Vec<u8> {
        let g = gaps(values);
        let i = (g.iter().position(|(_, hi)| cmp_digest50(x, hi) != Ordering::Greater).unwrap() + past) % g.len();
        let (_, paths) = tree(depth, &g);
        [&(i as u64).to_le_bytes()[..], &g[i].0, &g[i].1, paths[i].as_flattened()].concat()
    }

    fn opening(depth: usize, values: &[D50], x: &D50) -> Vec<u8> {
        opening_past(depth, values, x, 0)
    }

    struct World {
        state: [u8; 50],
        account: Vec<u8>,
        key: Vec<u8>,
        depth: usize,
        spent_vals: Vec<D50>,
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
        fn notes(&self) -> Vec<u8> {
            let g = gaps(&self.spent_vals);
            let root = tree(self.depth, &g).0;
            let next = g.len() as u64;
            [
                &[3; 50][..],
                &(self.anchors.len() as u16).to_le_bytes(),
                self.anchors.as_flattened(),
                &(self.depth as u64).to_le_bytes(),
                &root,
                &next.to_le_bytes(),
            ]
            .concat()
        }

        fn new_at(depth: usize, port: u64, spent_vals: Vec<D50>, anchors: Vec<Key>) -> Self {
            Self::keyed([START_DEPTH, MAX_DEPTH], depth, port, spent_vals, anchors)
        }

        /// The account's key says that its nullifiers' tree has these depths, the least and the greatest.
        fn keyed(depths: [usize; 2], depth: usize, port: u64, spent_vals: Vec<D50>, anchors: Vec<Key>) -> Self {
            let words: Vec<u8> = [7u64, 0, 0, 1, 2, depths[0] as u64, depths[1] as u64, 1 << 12, 300]
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect();
            let key = [&[1; 50][..], &[2; 50], &[3; 50], &words, &VERIFIER, &VK, &[TIER_EVERYDAY80]].concat();
            let x = dg(&digest50_framed(b"solana-squared.vk.shielded/v5", &[&key[..50], &key[50..100], &key[100..150], &words, &key[222..]])[..32]);
            let mut w = World { state: [0; 50], account: Vec::new(), key, depth, spent_vals, anchors };
            let n = w.notes();
            let tail = &n[n.len() - 66..];
            let nullifiers = digest50_framed(b"solana-squared.global-nullifiers/v1", &[&tail[0..8], &tail[8..58], &tail[58..66]]);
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

        fn new(port: u64, spent_vals: Vec<D50>, anchors: Vec<Key>) -> Self {
            Self::new_at(START_DEPTH, port, spent_vals, anchors)
        }

        fn spent(mut self, nf: &Key) -> Self {
            self.spent_vals.push(global_nullifier(nf));
            World::new_at(self.depth, 1_000, self.spent_vals, self.anchors)
        }

        fn spend(&self, out: u64, anchor: &Key, nfs: &[Key; 2]) -> Vec<u8> {
            [&TO[..], &out.to_le_bytes(), anchor, &nfs[0], &nfs[1], &[0x31; 32], &[0x32; 32], &[0x33; 32], &self.key, &self.account].concat()
        }

        fn open(&self, out: u64, anchor: &Key, nfs: &[Key; 2]) -> Res<NoteOut> {
            NoteOut::open(&HostKeccak256, &PAYER, &VAULT, &self.state, 3, &INST, &self.spend(out, anchor, nfs))
        }

        fn openings(&self, nfs: &[Key; 2]) -> Vec<u8> {
            [
                opening(self.depth, &self.spent_vals, &global_nullifier(&nfs[0])),
                opening(self.depth, &self.spent_vals, &global_nullifier(&nfs[1])),
            ]
            .concat()
        }
    }

    const NFS: [Key; 2] = [[0x41; 32], [0x42; 32]];

    fn world() -> World {
        let other = |i: u8| global_nullifier(&[i; 32]);
        World::new(1_000, vec![other(1), other(2), other(3), other(4), other(5)], vec![[0x51; 32], [0x52; 32], [0x53; 32]])
    }

    #[test]
    fn an_unspent_note_is_read_whole_and_paid_once_the_receipt_is_its_own() {
        for depth in [START_DEPTH, 20, 24] {
            let other = |i: u8| global_nullifier(&[i; 32]);
            let w = World::new_at(depth, 1_000, vec![other(1), other(2), other(3)], vec![[0x51; 32], [0x52; 32]]);
            let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
            assert_eq!((run.port, run.out, run.verifier, run.vk, run.tier), (1_000, 400, VERIFIER, VK, TIER_EVERYDAY80 as u64));
            let opens = w.openings(&NFS);
            assert_eq!(opens.len(), 2 * opening_len(depth));
            // In two calls (state, then both openings), the account serialized between them.
            for part in [&w.notes(), &opens] {
                assert!(!run.whole());
                let mut b = [0; RUN_LEN];
                run.write(&mut b);
                run = NoteOut::read(&b).unwrap();
                run.items(part).unwrap();
            }
            assert!(run.whole());
            assert_eq!(run.items(&opens), Err(Refused::Order));
            // All at once produces the exact same run.
            let mut once = w.open(400, &[0x52; 32], &NFS).unwrap();
            once.items(&[w.notes(), opens.clone()].concat()).unwrap();
            assert_eq!(once, run);

            let receipt = |vk: &Key, statement: &Key, count: u16, tier: u8| [&RECEIPT_MAGIC[..], vk, statement, &count.to_le_bytes(), &[tier, 0], &[9; 4]].concat();
            let good = receipt(&VK, &run.statement, 1, TIER_STANDARD128);
            let before = Went { paid: 600, shown: 4, ..Went::default() };
            assert_eq!(run.takes(&VAULT, &TO, before, &VERIFIER, &good), Ok((400, Went { paid: 1_000, shown: 6, ..before })));
            assert_eq!(run.takes(&VAULT, &TO, Went { paid: 601, ..before }, &VERIFIER, &good), Err(Refused::Amount));
            assert_eq!(run.takes(&VAULT, &TO, before, &VK, &good), Err(Refused::Receipt));
            for bad in [receipt(&VERIFIER, &run.statement, 1, 1), receipt(&VK, &run.vk, 1, 1), receipt(&VK, &run.statement, 2, 1), receipt(&VK, &run.statement, 1, 3)] {
                assert_eq!(run.takes(&VAULT, &TO, before, &VERIFIER, &bad), Err(Refused::Receipt));
            }
            let mut strict = run.clone();
            strict.tier = TIER_STANDARD128 as u64;
            assert_eq!(strict.takes(&VAULT, &TO, before, &VERIFIER, &receipt(&VK, &run.statement, 1, TIER_EVERYDAY80)), Err(Refused::Receipt));
            assert!(strict.takes(&VAULT, &TO, before, &VERIFIER, &good).is_ok());
            assert_eq!(run.takes(&TO, &TO, before, &VERIFIER, &good), Err(Refused::Order));
            assert_eq!(run.takes(&VAULT, &VAULT, before, &VERIFIER, &good), Err(Refused::Order));
            assert_eq!(w.open(400, &[0x52; 32], &NFS).unwrap().takes(&VAULT, &TO, before, &VERIFIER, &good), Err(Refused::Order));
            assert_eq!(run.takes(&VAULT, &TO, Went { legs: 1, commitment: [1; 4], ..before }, &VERIFIER, &good), Err(Refused::State));
        }
    }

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

        let notes = w.notes();
        assert_eq!(w.open(400, &[0x54; 32], &NFS).unwrap().items(&notes), Err(Refused::Anchor));
        for at in [0, 52, 53, 52 + 96, 52 + 96 + 8, 52 + 96 + 58, notes.len() - 1] {
            let mut other = notes.clone();
            other[at] ^= 1;
            assert_eq!(w.open(400, &[0x52; 32], &NFS).unwrap().items(&other), Err(Refused::State), "byte {at} of the state");
        }
        let mut fewer = notes.clone();
        fewer[50] = 2;
        fewer.drain(52 + 64..52 + 96);
        assert_eq!(w.open(400, &[0x52; 32], &NFS).unwrap().items(&fewer), Err(Refused::State));
        // Out-of-range depth in a committed state (e.g. depth < START_DEPTH or depth > MAX_DEPTH) is refused before any shift.
        for bad_depth in [START_DEPTH - 1, MAX_DEPTH + 1] {
            let w_bad = World::new_at(bad_depth, 1_000, vec![], vec![[0x52; 32]]);
            assert_eq!(w_bad.open(400, &[0x52; 32], &NFS).unwrap().items(&w_bad.notes()), Err(Refused::State));
        }
    }

    #[test]
    fn every_root_an_account_may_keep_is_read() {
        let of = |n: usize| World::new(1_000, vec![], (0..n as u32).map(|i| { let mut a = [0x51; 32]; a[..4].copy_from_slice(&i.to_le_bytes()); a }).collect());
        let w = of(ANCHORS);
        assert_eq!(w.notes().len(), STATE_LEN);
        for a in [&w.anchors[0], &w.anchors[ANCHORS - 1]] {
            w.open(400, a, &NFS).unwrap().items(&w.notes()).unwrap();
        }
        let more = of(ANCHORS + 1);
        assert_eq!(more.open(400, &more.anchors[1], &NFS).unwrap().items(&more.notes()), Err(Refused::Shape));
    }

    #[test]
    fn a_spent_nullifier_is_refused() {
        for nf in [0, 1] {
            let w = world().spent(&NFS[nf]);
            let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
            run.items(&w.notes()).unwrap();
            let opens = w.openings(&NFS);
            assert_eq!((run.items(&opens), run.whole()), (Err(Refused::Spent), false));
        }
        let (clean, w) = (world(), world().spent(&NFS[0]));
        let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
        run.items(&w.notes()).unwrap();
        assert_eq!(run.items(&clean.openings(&NFS)), Err(Refused::Spent));

        let w = world();
        let begun = || {
            let mut run = w.open(400, &[0x52; 32], &NFS).unwrap();
            run.items(&w.notes()).unwrap();
            run
        };
        let opens = w.openings(&NFS);
        let one = opening_len(START_DEPTH);
        let beside = [opening_past(START_DEPTH, &w.spent_vals, &global_nullifier(&NFS[0]), 1), opens[one..].to_vec()].concat();
        assert_eq!(begun().items(&beside), Err(Refused::Spent));
        let mut far = opens.clone();
        far[2] ^= 1;
        assert_eq!(begun().items(&far), Err(Refused::Spent));
        assert_eq!(begun().items(&opens[..opens.len() - 1]), Err(Refused::Shape));
        assert_eq!(begun().items(&[opens.as_slice(), &[0]].concat()), Err(Refused::Order));
    }

    #[test]
    fn open_masp_authenticates_ports_isolates_native_takes_and_blocks_legacy_reinterpretation() {
        const ASSET_A: u64 = 0x351D_0000_0000_0001;
        const ASSET_B: u64 = 0x351D_0000_0000_0002;
        let mk_masp_world = |vk_tag: &[u8], pt: Dg| -> World {
            let mut w = world();
            let words: Vec<u8> = [0u64, 0, 0, 1, 2, START_DEPTH as u64, MAX_DEPTH as u64, 1 << 12, 300]
                .iter()
                .flat_map(|v| v.to_le_bytes())
                .collect();
            let key = [&[1; 50][..], &[2; 50], &[3; 50], &words, &VERIFIER, &VK, &[TIER_EVERYDAY80]].concat();
            let x = dg(&digest50_framed(vk_tag, &[&key[..50], &key[50..100], &key[100..150], &words, &key[222..]])[..32]);
            w.key = key;
            let n = w.notes();
            let tail = &n[n.len() - 66..];
            let nullifiers = digest50_framed(b"solana-squared.global-nullifiers/v1", &[&tail[0..8], &tail[8..58], &tail[58..66]]);
            let cm = dg(&digest50_framed(b"solana-squared.shielded/v3", &[&[3; 50], w.anchors.as_flattened(), &nullifiers])[..32]);
            let rec = [ACCOUNT, x, [5, 0, 0, 0], ZERO, cm, pt];
            let v = lone(digit(&place(&ACCOUNT), 0), chain_from(ZERO, &rec));
            let a = chain_from(ZERO, &[v, [7; 4], [2, 3, 0, 0]]);
            w.state = wide(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]]));
            let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
            w.account = blocks.iter().flat_map(|v| v.to_le_bytes()).collect();
            w
        };

        // 1. MASP-4: Legacy `vk.shielded/v5` with `word(0) == 0` is refused by BOTH `open` AND `open_masp`!
        let legacy_zero = mk_masp_world(b"solana-squared.vk.shielded/v5", [1, 1_000, 0, 0]);
        let lz_spend = legacy_zero.spend(400, &[0x52; 32], &NFS);
        assert_eq!(NoteOut::open(&HostKeccak256, &PAYER, &VAULT, &legacy_zero.state, 3, &INST, &lz_spend), Err(Refused::Key));
        assert_eq!(NoteOut::open_masp(&HostKeccak256, &PAYER, &VAULT, &legacy_zero.state, 3, &INST, 0, &lz_spend), Err(Refused::Key));
        assert_eq!(NoteOut::open_masp_burn(&HostKeccak256, &PAYER, &VAULT, &legacy_zero.state, 3, &INST, ASSET_A, &lz_spend), Err(Refused::Key));

        // Legacy 2-asset world (`word(0) = 7`) is refused by `open_masp`!
        let legacy = world();
        assert_eq!(
            NoteOut::open_masp(&HostKeccak256, &PAYER, &VAULT, &legacy.state, 3, &INST, 7, &legacy.spend(400, &[0x52; 32], &NFS)),
            Err(Refused::Key),
        );

        // 2. Settled MASP account holding 1,000 SOL and 700 ASSET_A in authenticated `pt = [2, 1000, ASSET_A, 700]`.
        let w = mk_masp_world(b"solana-squared.vk.shielded-masp/v1", [2, 1_000, ASSET_A, 700]);
        let opens = w.openings(&NFS);
        let spend400 = w.spend(400, &[0x52; 32], &NFS);
        let spend701 = w.spend(701, &[0x52; 32], &NFS);
        let spend1001 = w.spend(1_001, &[0x52; 32], &NFS);

        // MASP account (`vk.shielded-masp/v1`) is refused by legacy `NoteOut::open`!
        assert_eq!(NoteOut::open(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, &spend400), Err(Refused::Key));

        // 3. Native SOL exit (`asset == 0`): bounded strictly by authenticated `pt[1] = 1,000`!
        assert_eq!(NoteOut::open_masp(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, 0, &spend1001), Err(Refused::Amount));
        let mut run_sol = NoteOut::open_masp(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, 0, &spend400).unwrap();
        assert_eq!((run_sol.asset, run_sol.port), (0, 1_000));
        run_sol.items(&w.notes()).unwrap();
        run_sol.items(&opens).unwrap();
        let rcpt_sol = [&RECEIPT_MAGIC[..], &VK, &run_sol.statement, &1u16.to_le_bytes(), &[TIER_EVERYDAY80, 0], &[9; 4]].concat();
        assert_eq!(run_sol.takes(&VAULT, &TO, Went::default(), &VERIFIER, &rcpt_sol).unwrap().0, 400);
        assert_eq!(run_sol.takes(&VAULT, &TO, Went { paid: 601, ..Went::default() }, &VERIFIER, &rcpt_sol), Err(Refused::Amount));
        // Native SOL run cannot call `takes_asset` or `burn_masp`!
        assert_eq!(run_sol.takes_asset(&VAULT, &TO, ASSET_A, Went::default(), &VERIFIER, &rcpt_sol), Err(Refused::Amount));
        assert_eq!(run_sol.burn_masp(&VAULT, &TO, ASSET_A, Went::default(), &VERIFIER, &rcpt_sol), Err(Refused::Amount));

        // 4. In-record non-native ASSET_A exit: bounded strictly by authenticated `pt[3] = 700`!
        //    Requesting 701 (> settled 700) OR wrong asset ASSET_B (not in `pt`) FAILS BEFORE ANY PAYOUT!
        assert_eq!(NoteOut::open_masp(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, ASSET_A, &spend701), Err(Refused::Amount));
        assert_eq!(NoteOut::open_masp(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, ASSET_B, &spend400), Err(Refused::Amount));
        let mut run_a = NoteOut::open_masp(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, ASSET_A, &spend400).unwrap();
        assert_eq!((run_a.asset, run_a.port), (ASSET_A, 700));
        assert_ne!(run_a.statement, run_sol.statement);
        // Serialization preserves `run_a.asset` across transactions!
        let mut raw = [0u8; RUN_LEN];
        run_a.write(&mut raw);
        run_a = NoteOut::read(&raw).unwrap();
        assert_eq!(run_a.asset, ASSET_A);
        run_a.items(&w.notes()).unwrap();
        run_a.items(&opens).unwrap();
        let rcpt_a = [&RECEIPT_MAGIC[..], &VK, &run_a.statement, &1u16.to_le_bytes(), &[TIER_EVERYDAY80, 0], &[9; 4]].concat();
        // CRITICAL SECURITY CONTROL (FINDING-MASP-FROZEN-PORT): non-native run MUST NEVER succeed through native `takes()`!
        assert_eq!(run_a.takes(&VAULT, &TO, Went::default(), &VERIFIER, &rcpt_a), Err(Refused::Amount));
        assert_eq!(run_a.burn_masp(&VAULT, &TO, ASSET_A, Went::default(), &VERIFIER, &rcpt_a), Err(Refused::Amount));
        // Wrong `expected_asset` on `takes_asset` is refused; right `expected_asset` succeeds within authenticated `pt[3] = 700`!
        assert_eq!(run_a.takes_asset(&VAULT, &TO, ASSET_B, Went::default(), &VERIFIER, &rcpt_a), Err(Refused::Amount));
        let (payout, went_a1) = run_a.takes_asset(&VAULT, &TO, ASSET_A, Went::default(), &VERIFIER, &rcpt_a).unwrap();
        assert_eq!((payout.asset, payout.units, went_a1.paid), (ASSET_A, 400, 400));
        // Exceeding settled `pt[3] = 700` on a second withdrawal of 400 is refused!
        assert_eq!(run_a.takes_asset(&VAULT, &TO, ASSET_A, went_a1, &VERIFIER, &rcpt_a), Err(Refused::Amount));

        // 5. External multi-asset burn-only run (`open_masp_burn` for ASSET_B): NEVER succeeds through `takes` OR `takes_asset`!
        let mut run_b = NoteOut::open_masp_burn(&HostKeccak256, &PAYER, &VAULT, &w.state, 3, &INST, ASSET_B, &spend400).unwrap();
        assert_eq!((run_b.asset, run_b.port), (ASSET_B, u64::MAX));
        assert_ne!(run_b.statement, run_a.statement);
        run_b.items(&w.notes()).unwrap();
        run_b.items(&opens).unwrap();
        let rcpt_b = [&RECEIPT_MAGIC[..], &VK, &run_b.statement, &1u16.to_le_bytes(), &[TIER_EVERYDAY80, 0], &[9; 4]].concat();
        assert_eq!(run_b.takes(&VAULT, &TO, Went::default(), &VERIFIER, &rcpt_b), Err(Refused::Amount));
        assert_eq!(run_b.takes_asset(&VAULT, &TO, ASSET_B, Went::default(), &VERIFIER, &rcpt_b), Err(Refused::Amount));
        // Wrong receipt (`rcpt_a` for ASSET_A) is refused on `burn_masp` for ASSET_B!
        assert_eq!(run_b.burn_masp(&VAULT, &TO, ASSET_B, Went::default(), &VERIFIER, &rcpt_a), Err(Refused::Receipt));
        let burned = run_b.burn_masp(&VAULT, &TO, ASSET_B, Went::default(), &VERIFIER, &rcpt_b).unwrap();
        assert_eq!((burned.asset, burned.units), (ASSET_B, 400));
    }

    /// The settled account is under the key that is shown, so nothing but the key's own depths is wrong.
    #[test]
    fn a_key_of_other_depths_is_refused_under_the_account_that_has_it() {
        let open = |depths| World::keyed(depths, START_DEPTH, 1_000, vec![], vec![[0x52; 32]]).open(400, &[0x52; 32], &NFS).map(|_| ());
        assert_eq!(open([START_DEPTH, MAX_DEPTH]), Ok(()));
        for depths in [[START_DEPTH - 1, MAX_DEPTH], [START_DEPTH + 1, MAX_DEPTH], [START_DEPTH, MAX_DEPTH - 1], [START_DEPTH, MAX_DEPTH + 1]] {
            assert_eq!(open(depths), Err(Refused::Key), "{depths:?}");
        }
    }

    /// A gap in the tree at a slot that was not given out yet shows nothing.
    #[test]
    fn a_gap_at_a_slot_past_the_last_is_refused() {
        let gap = ([0; 50], [0xFF; 50]);
        let (root, paths) = tree(START_DEPTH, &[([0; 50], [0; 50]), gap]);
        let shown = [&1u64.to_le_bytes()[..], &gap.0, &gap.1, paths[1].as_flattened()].concat();
        let under = |next| opened(&mut Reader(&shown), START_DEPTH, next, &root, &global_nullifier(&NFS[0]));
        assert_eq!((under(2), under(1)), (Ok(()), Err(Refused::Spent)));
    }
}
