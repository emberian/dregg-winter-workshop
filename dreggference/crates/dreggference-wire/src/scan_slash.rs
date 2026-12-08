// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Non-interactive column-scan fraud proof: one transaction judges a whole output cell of a
//! signed [`crate::receipt::StreamReceipt`] and slashes the worker's bond, with no court case,
//! no worker round, and no hold on the bond in between.
//!
//! The `Dispute58` court ([`crate::col_dispute::dispute58`]) settles the same question, whether
//!
//! ```text
//! Y[t][j] = sum_k center(B[t][k]) * trit(W[k][j]) * scale(k / 128, j)   (mod Q_STREAM)
//! ```
//!
//! holds for a cell the worker committed under `y_root`, by bisecting the sum with the worker
//! over several rounds while `bond.active_disputes` pins the bond. The bisection exists because
//! the `K` terms do not fit a transaction: a row of `K` query residues is `7.25 * K` bytes under
//! `query_root` (`37,120 B` at `K = 5120`) and the `PTQ1_0` column is `K / 128 * 28` bytes.
//! Here the challenger alone stages those bytes in an evidence account it owns, over as many
//! transactions as they take, and a single `INSTANT_SCAN_COLUMN_SLASH` then
//! - authenticates the row against the receipt's `query_root`, the column against the model's
//!   `W` commitment, and the claimed cell against the receipt's `y_root`, with the court's own
//!   leaf and node hashes, and
//! - recomputes the sum and slashes when the committed cell differs from it.
//!
//! The worker takes no part, so it cannot stall, and an honest worker's bond is never touched:
//! an evidence account is the challenger's own data until the instruction that proves fraud.
//! That instruction hashes the `K / 16` leaves of the row and about as many nodes, and adds `K`
//! residues, so its transaction requests a compute budget that grows with `K`.
//!
//! The challenger needs the opening of the disputed cell under `y_root`, which only someone
//! holding the worker's output tree can produce. A challenger without it uses the court, whose
//! first round makes the worker open the cell.
//!
//! # Who is paid
//!
//! The finder share goes to the payer of the escrow the receipt bills, whoever stages the
//! evidence: the slash carries a [`crate::receipt::TabPayerProof`] opening the receipt's `tab`
//! to that payer, and pays only a `$DREGG` account the payer owns. The evidence owner signs the
//! slash, holds the `ACCEPTED` `ML-DSA-44` job for the receipt ([`crate::pq_receipt`]) and gets
//! back the rent of both accounts, nothing more, so copying staged evidence or racing the
//! slash earns nothing. A slash with no proof sends everything to the treasury, and for a
//! receipt with a nonzero `tab` is refused until
//! [`crate::receipt::finder_priority_end`], so it cannot be used to burn the payer's share
//! first. Evidence is judged only [`SCAN_COMMIT_MIN_AGE_SLOTS`] after it was initialized.
//!
//! # Evidence layout
//!
//! ```text
//! account  = "DRGSCN01" || owner(32) || init_slot(8) || payload
//! payload  = dispute_len(2) || dispute(dispute_len) || opening
//! dispute  = OPEN_BOND_DISPUTE body without a b* opening (receipt, client authorization,
//!            manifest opening of the disputed matrix)
//! opening  = row_t(4) || col_j(4) || y_claimed(8)
//!         || y_path(d_y * 32)            cell (row_t, col_j) under y_root
//!         || w_col_path(d_n * 32)        column col_j under the matrix root
//!         || w_col(K / 128 * 28)         the whole PTQ1_0 column
//!         || q_row(K / 16 * 116)         the whole packed query row
//!         || q_siblings(* 32)            boundary siblings of the row under query_root
//! ```

use crate::col_dispute::dispute58::{
    decode_block_scale, hash_q_leaf, hash_wcol_leaf, hash_wmat_leaf, hash_y_leaf,
    merkle_verify_with, reduce_q58_i128, tree_depth, valid_dispute58_dims, ScaleMode, DOM_Q_NODE,
    DOM_WCOL_NODE, DOM_WMAT_NODE, DOM_Y_NODE, PACKED58_SUB16_BYTES, Q_STREAM, SUB_CHUNK,
};
use crate::col_dispute::{PTQ1_BLOCK_BYTES, TILE};
use crate::receipt::Hashv;

/// Evidence account discriminator.
pub const SCAN_EVIDENCE_DISC: [u8; 8] = *b"DRGSCN01";
/// Slots an evidence account must have been initialized before it is judged.
pub const SCAN_COMMIT_MIN_AGE_SLOTS: u64 = 2;
/// Largest `WRITE_SCAN_EVIDENCE` chunk that fits one transaction with one signer.
pub const MAX_WRITE_CHUNK: usize = 1000;
/// Deepest tree [`RangeRoot`] folds (`2^24` leaves; a query tree has at most `2^19`).
pub const RANGE_ROOT_MAX_DEPTH: usize = 24;

/// Instruction opcodes (first byte of instruction data).
pub mod ix {
    pub const INIT_SCAN_EVIDENCE: u8 = 45;
    pub const WRITE_SCAN_EVIDENCE: u8 = 46;
    pub const INSTANT_SCAN_COLUMN_SLASH: u8 = 47;
    pub const CLOSE_SCAN_EVIDENCE: u8 = 48;
}

/// Account layouts.
pub mod accounts {
    /// `INIT_SCAN_EVIDENCE` / `WRITE_SCAN_EVIDENCE`: `[owner (signer), evidence (w)]`.
    pub const STAGE_LEN: usize = 2;
    /// `CLOSE_SCAN_EVIDENCE`: `[owner (signer, w), evidence (w)]`.
    pub const CLOSE_LEN: usize = 2;

    /// `INSTANT_SCAN_COLUMN_SLASH`:
    /// `[challenger (signer, w), config, operator_bond (w), operator_vault (w),
    ///   finder_dregg (w), treasury_dregg (w), dregg_mint, token_2022_program, model,
    ///   evidence (w), mldsa_job (w), opslash (w), system, instructions_sysvar]`.
    pub const SLASH_LEN: usize = 14;
    /// `DRGCHN/SRCPT/v2` appends the operator identity whose two worker keys are pinned.
    pub const SLASH_LEN_WITH_NODE_ID: usize = 15;
    pub const SLASH_CHALLENGER: usize = 0;
    pub const SLASH_CONFIG: usize = 1;
    pub const SLASH_BOND: usize = 2;
    pub const SLASH_VAULT: usize = 3;
    pub const SLASH_FINDER_DREGG: usize = 4;
    pub const SLASH_TREASURY_DREGG: usize = 5;
    pub const SLASH_MINT: usize = 6;
    pub const SLASH_TOKEN_PROGRAM: usize = 7;
    pub const SLASH_MODEL: usize = 8;
    pub const SLASH_EVIDENCE: usize = 9;
    pub const SLASH_MLDSA_JOB: usize = 10;
    pub const SLASH_OPSLASH: usize = 11;
    pub const SLASH_SYSTEM: usize = 12;
    pub const SLASH_INSTRUCTIONS: usize = 13;
    pub const SLASH_NODE_ID: usize = 14;
}

/// Byte offsets of an evidence account.
pub mod evidence {
    pub const OWNER: usize = 8;
    pub const INIT_SLOT: usize = 40;
    /// Start of the payload; the account's length fixes the payload's.
    pub const PAYLOAD: usize = 48;
}

/// Why evidence does not prove fraud.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScanError {
    /// The opening has the wrong length for the statement's dimensions.
    Malformed,
    /// The statement's dimensions are not ones the court judges, or the cell is outside them.
    InvalidDimensions,
    /// The claimed cell or a query residue is not reduced modulo `Q_STREAM`.
    NonCanonicalResidue,
    /// The claimed cell does not open under `y_root`.
    InvalidYProof,
    /// The column does not open under the matrix root.
    InvalidColumnProof,
    /// The query row does not open under `query_root`.
    InvalidQueryProof,
    /// A column block's scale does not decode under the model's scale mode.
    InvalidScale,
    /// Everything authenticates and the claimed cell is the correct one.
    MatchesHonest,
}

/// What the receipt and the model commit to about the disputed matrix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanStatement {
    pub scale_mode: ScaleMode,
    pub scale_shift_s: i8,
    /// Root of the disputed matrix's column tree (`DPW/WMAT`).
    pub w_mat_root: [u8; 32],
    pub query_root: [u8; 32],
    pub y_root: [u8; 32],
    pub m_rows: u32,
    pub dim_k: u32,
    pub dim_n: u32,
}

/// A proven fault: the worker committed `y_claimed` for cell `(row_t, col_j)`, and the value its
/// own query and the registered weights determine is `y_actual`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanFraud {
    pub row_t: u32,
    pub col_j: u32,
    pub y_claimed: u64,
    pub y_actual: u64,
}

/// Evidence account header (`48 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanEvidenceHeader {
    pub owner: [u8; 32],
    pub init_slot: u64,
}

impl ScanEvidenceHeader {
    pub const LEN: usize = evidence::PAYLOAD;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let dst = dst.get_mut(..Self::LEN)?;
        dst[..8].copy_from_slice(&SCAN_EVIDENCE_DISC);
        dst[evidence::OWNER..evidence::OWNER + 32].copy_from_slice(&self.owner);
        dst[evidence::INIT_SLOT..evidence::INIT_SLOT + 8].copy_from_slice(&self.init_slot.to_le_bytes());
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != SCAN_EVIDENCE_DISC {
            return None;
        }
        Some(Self {
            owner: src[evidence::OWNER..evidence::OWNER + 32].try_into().ok()?,
            init_slot: u64::from_le_bytes(
                src[evidence::INIT_SLOT..evidence::INIT_SLOT + 8].try_into().ok()?,
            ),
        })
    }

    /// Whether evidence initialized at `init_slot` may be judged at `now_slot`.
    pub fn aged(&self, now_slot: u64) -> bool {
        self.init_slot
            .checked_add(SCAN_COMMIT_MIN_AGE_SLOTS)
            .is_some_and(|ready| now_slot >= ready)
    }
}

/// `WRITE_SCAN_EVIDENCE` body: `offset_le4 || bytes` into a payload of `payload_len` bytes.
pub fn decode_write(body: &[u8], payload_len: usize) -> Option<(usize, &[u8])> {
    if body.len() < 5 || body.len() - 4 > MAX_WRITE_CHUNK {
        return None;
    }
    let offset = u32::from_le_bytes(body[..4].try_into().ok()?) as usize;
    let bytes = &body[4..];
    (offset.checked_add(bytes.len())? <= payload_len).then_some((offset, bytes))
}

/// Split an evidence payload into the `OPEN_BOND_DISPUTE` body and the scan opening.
pub fn split_payload(payload: &[u8]) -> Option<(&[u8], &[u8])> {
    let len = usize::from(u16::from_le_bytes(payload.get(..2)?.try_into().ok()?));
    let rest = &payload[2..];
    (len <= rest.len()).then(|| rest.split_at(len))
}

/// Byte length of a scan opening with `q_siblings` boundary siblings, or `None` for dimensions
/// the court does not judge.
pub fn opening_len(m_rows: u32, dim_k: u32, dim_n: u32, q_siblings: usize) -> Option<usize> {
    if !valid_dispute58_dims(m_rows, dim_k, dim_n, 0) {
        return None;
    }
    let (m, k, n) = (m_rows as usize, dim_k as usize, dim_n as usize);
    Some(
        16 + (tree_depth(m * n) + tree_depth(n)) * 32
            + k / TILE * PTQ1_BLOCK_BYTES
            + k / SUB_CHUNK * PACKED58_SUB16_BYTES
            + q_siblings * 32,
    )
}

const M58: u64 = (1u64 << 58) - 1;
const SUBS_PER_BLOCK: usize = TILE / SUB_CHUNK;
const BLOCK_Q_BYTES: usize = SUBS_PER_BLOCK * PACKED58_SUB16_BYTES;

#[cfg(test)]
#[inline(always)]
fn le64_at(s: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(s[off..off + 8].try_into().unwrap())
}

/// Residue `i` (`0..16`) of a packed `116 B` chunk: `58` bits at bit offset `58 * i`. That
/// offset is even, so the residue always lies within eight bytes of its first one.
#[cfg(test)]
#[inline(always)]
fn residue58(chunk: &[u8; PACKED58_SUB16_BYTES], i: usize) -> u64 {
    let bit = 58 * i;
    (le64_at(chunk, bit >> 3) >> (bit & 7)) & M58
}

macro_rules! mac_res58 {
    ($acc:ident, $r:expr, $b:expr, $P:expr) => {{
        let r: u64 = $r;
        if r >= Q_STREAM {
            return Err(ScanError::NonCanonicalResidue);
        }
        let q = if $P == 1u64 {
            $b as u64
        } else {
            ($b as u64).wrapping_mul($P) & 255
        };
        let t = (q.wrapping_mul(3) >> 8).wrapping_sub(1) as i64;
        $acc = $acc.wrapping_add(t.wrapping_mul(r as i64));
    }};
}

/// Accumulate `4 * count` packed 58-bit residues (`count * 29 B`) against `4 * count` `PTQ1_0`
/// bytes at fixed digit power `P`. Kept out-of-line so `Q_STREAM` and `M58` stay register-resident
/// across all quads and each 64-bit load compiles to a single `ldxdw` with zero stack spills.
#[inline(never)]
fn dot_quads_pow<const P: u64>(q_bytes: &[u8], w_bytes: &[u8]) -> Result<i64, ScanError> {
    let mut acc = 0i64;
    for (q29, b4) in q_bytes.chunks_exact(29).zip(w_bytes.chunks_exact(4)) {
        let q29: &[u8; 29] = q29.try_into().unwrap();
        let w0 = u64::from_le_bytes(q29[0..8].try_into().unwrap());
        mac_res58!(acc, w0 & M58, b4[0], P);
        let w1 = u64::from_le_bytes(q29[7..15].try_into().unwrap());
        mac_res58!(acc, (w1 >> 2) & M58, b4[1], P);
        let w2 = u64::from_le_bytes(q29[14..22].try_into().unwrap());
        mac_res58!(acc, (w2 >> 4) & M58, b4[2], P);
        let w3 = u64::from_le_bytes(q29[21..29].try_into().unwrap());
        mac_res58!(acc, w3 >> 6, b4[3], P);
    }
    Ok(acc)
}

/// Exact unscaled 128-element `PTQ1_0` block dot product `<B[t][128g..128(g+1)], trit(W[:, j])>`
/// congruent modulo `Q_STREAM` to `sum_e center_q58(b_e) * ptq1_0_trit(block, e)` (since
/// `center_q58(b) == b (mod Q_STREAM)`), while strictly rejecting any `b >= Q_STREAM`.
#[inline(never)]
fn dot_ptq1_block(
    block: &[u8; PTQ1_BLOCK_BYTES],
    q_group: &[u8; BLOCK_Q_BYTES],
) -> Result<i128, ScanError> {
    let b16 = &block[..16];
    let b8 = &block[16..24];
    let b24 = block[24];
    let b25 = block[25];

    // Pairs of 16-element sums satisfy `|s_a + s_b| <= 32 * (Q_STREAM - 1) < i64::MAX`.
    let s01 = dot_quads_pow::<1>(&q_group[0..116], b16)?
        .wrapping_add(dot_quads_pow::<3>(&q_group[116..232], b16)?);
    let s23 = dot_quads_pow::<9>(&q_group[232..348], b16)?
        .wrapping_add(dot_quads_pow::<27>(&q_group[348..464], b16)?);
    let s45 = dot_quads_pow::<81>(&q_group[464..580], b16)?
        .wrapping_add(dot_quads_pow::<1>(&q_group[580..638], b8)?)
        .wrapping_add(dot_quads_pow::<3>(&q_group[638..696], b8)?);

    let mut s67 = dot_quads_pow::<9>(&q_group[696..754], b8)?
        .wrapping_add(dot_quads_pow::<27>(&q_group[754..812], b8)?)
        .wrapping_add(dot_quads_pow::<81>(&q_group[812..870], b8)?);

    // Tail elements 120..128 packed in `block[24..26]` (digits 0..3).
    let q_t0: &[u8; 29] = q_group[870..899].try_into().unwrap();
    mac_res58!(s67, u64::from_le_bytes(q_t0[0..8].try_into().unwrap()) & M58, b24, 1u64);
    mac_res58!(s67, (u64::from_le_bytes(q_t0[7..15].try_into().unwrap()) >> 2) & M58, b25, 1u64);
    mac_res58!(s67, (u64::from_le_bytes(q_t0[14..22].try_into().unwrap()) >> 4) & M58, b24, 3u64);
    mac_res58!(s67, u64::from_le_bytes(q_t0[21..29].try_into().unwrap()) >> 6, b25, 3u64);

    let q_t1: &[u8; 29] = q_group[899..928].try_into().unwrap();
    mac_res58!(s67, u64::from_le_bytes(q_t1[0..8].try_into().unwrap()) & M58, b24, 9u64);
    mac_res58!(s67, (u64::from_le_bytes(q_t1[7..15].try_into().unwrap()) >> 2) & M58, b25, 9u64);
    mac_res58!(s67, (u64::from_le_bytes(q_t1[14..22].try_into().unwrap()) >> 4) & M58, b24, 27u64);
    mac_res58!(s67, u64::from_le_bytes(q_t1[21..29].try_into().unwrap()) >> 6, b25, 27u64);

    Ok(i128::from(s01)
        .wrapping_add(i128::from(s23))
        .wrapping_add(i128::from(s45))
        .wrapping_add(i128::from(s67)))
}

/// Root of an all-zero-leaf subtree of height `level` (the padding of every court tree).
fn zero_subtree(h: Hashv, node_dom: &[u8], level: usize) -> [u8; 32] {
    let mut node = [0u8; 32];
    let mut l = 0usize;
    while l < level {
        node = h(&[node_dom, &node, &node]);
        l = l.wrapping_add(1);
    }
    node
}

/// Streaming Merkle root of a tree of depth `depth` from a contiguous run of its leaves, in
/// `O(depth)` memory. Leaves are pushed left to right starting at `first_idx`; whenever a node
/// outside the run is needed, `sibling(level, index)` supplies it. The verifier reads those
/// nodes from a proof in the order they are asked for, and the prover records them from the
/// full tree with the same routine, so the two agree on the order by construction.
///
/// The root this computes equals the committed one only if every pushed leaf is the committed
/// leaf at its index (given collision resistance), whatever `sibling` returns.
pub struct RangeRoot<'a, F> {
    h: Hashv,
    node_dom: &'a [u8],
    depth: usize,
    next_idx: usize,
    pending: [[u8; 32]; RANGE_ROOT_MAX_DEPTH],
    pending_idx: [usize; RANGE_ROOT_MAX_DEPTH],
    have: u32,
    root: Option<[u8; 32]>,
    sibling: F,
}

impl<'a, F: FnMut(usize, usize) -> Option<[u8; 32]>> RangeRoot<'a, F> {
    pub fn new(h: Hashv, node_dom: &'a [u8], depth: usize, first_idx: usize, sibling: F) -> Option<Self> {
        if depth > RANGE_ROOT_MAX_DEPTH || first_idx >> depth != 0 {
            return None;
        }
        Some(Self {
            h,
            node_dom,
            depth,
            next_idx: first_idx,
            pending: [[0u8; 32]; RANGE_ROOT_MAX_DEPTH],
            pending_idx: [0usize; RANGE_ROOT_MAX_DEPTH],
            have: 0,
            root: None,
            sibling,
        })
    }

    /// Push the next leaf of the run.
    #[inline]
    pub fn push(&mut self, leaf: [u8; 32]) -> Option<()> {
        let idx = self.next_idx;
        let depth = self.depth.min(RANGE_ROOT_MAX_DEPTH);
        if self.root.is_some() || idx >> depth != 0 {
            return None;
        }
        self.next_idx = idx.wrapping_add(1);
        self.carry(leaf, idx, 0)
    }

    /// Fold `node` (index `idx` at `level`) upwards for as long as its left sibling is known.
    fn carry(&mut self, mut node: [u8; 32], mut idx: usize, mut level: usize) -> Option<()> {
        let depth = self.depth.min(RANGE_ROOT_MAX_DEPTH);
        while level < depth {
            let bit = 1u32 << (level as u32);
            if idx & 1 == 0 {
                self.pending[level] = node;
                self.pending_idx[level] = idx;
                self.have |= bit;
                return Some(());
            }
            let left = if self.have & bit != 0 {
                self.have &= !bit;
                self.pending[level]
            } else {
                (self.sibling)(level, idx.wrapping_sub(1))?
            };
            node = (self.h)(&[self.node_dom, &left, &node]);
            idx >>= 1;
            level = level.wrapping_add(1);
        }
        self.root = Some(node);
        Some(())
    }

    /// Close the run on its right in place (avoids moving `RangeRoot` by value on SBF).
    fn finish_in_place(&mut self) -> Option<[u8; 32]> {
        let depth = self.depth.min(RANGE_ROOT_MAX_DEPTH);
        let mut level = 0usize;
        while level < depth {
            let bit = 1u32 << (level as u32);
            if self.have & bit != 0 {
                self.have &= !bit;
                let idx = self.pending_idx[level];
                let right = (self.sibling)(level, idx.wrapping_add(1))?;
                let node = (self.h)(&[self.node_dom, &self.pending[level], &right]);
                self.carry(node, idx >> 1, level.wrapping_add(1))?;
            }
            level = level.wrapping_add(1);
        }
        self.root
    }

    /// Close the run on its right and return the root (`None` if no leaf was pushed or a
    /// sibling was unavailable).
    #[inline]
    pub fn finish(mut self) -> Option<[u8; 32]> {
        self.finish_in_place()
    }
}

/// Root of the column tree over all `K / 128` blocks of `w_col`: every real leaf is given, so
/// the fold closes on padding alone. Out of line so its fold state has its own stack frame.
#[inline(never)]
fn column_root(h: Hashv, w_col: &[u8], d_w: usize) -> Option<[u8; 32]> {
    // `finish_in_place` asks for padding subtrees in ascending `level` order, so caching the
    // running zero-subtree hash evaluates each level at most once (`<= d_w` hashes total).
    let mut z_level = 0usize;
    let mut z_node = [0u8; 32];
    let mut col = RangeRoot::new(h, DOM_WCOL_NODE, d_w, 0, |level, _| {
        if level < z_level {
            return Some(zero_subtree(h, DOM_WCOL_NODE, level));
        }
        while z_level < level {
            z_node = h(&[DOM_WCOL_NODE, &z_node, &z_node]);
            z_level = z_level.wrapping_add(1);
        }
        Some(z_node)
    })?;
    let mut g = 0u32;
    for block in w_col.chunks_exact(PTQ1_BLOCK_BYTES) {
        col.push(hash_wcol_leaf(h, g, block.try_into().ok()?))?;
        g = g.wrapping_add(1);
    }
    col.finish_in_place()
}

/// Judge a scan opening against `st`. `Ok` is a proven fault; [`ScanError::MatchesHonest`] means
/// the worker's cell is correct; every other error means the opening proves nothing.
#[inline(never)]
pub fn verify_scan_fraud(h: Hashv, st: &ScanStatement, opening: &[u8]) -> Result<ScanFraud, ScanError> {
    if !valid_dispute58_dims(st.m_rows, st.dim_k, st.dim_n, 0) {
        return Err(ScanError::InvalidDimensions);
    }
    let (m, k, n) = (st.m_rows as usize, st.dim_k as usize, st.dim_n as usize);
    let groups = k / TILE;
    let steps = k / SUB_CHUNK;
    let (d_y, d_n, d_w) = (tree_depth(m * n), tree_depth(n), tree_depth(groups));
    let d_q = tree_depth(m * steps);
    let fixed = 16
        + (d_y + d_n) * 32
        + groups * PTQ1_BLOCK_BYTES
        + steps * PACKED58_SUB16_BYTES;
    if opening.len() < fixed || ((opening.len() - fixed) & 31) != 0 {
        return Err(ScanError::Malformed);
    }
    let field = |at: usize| u32::from_le_bytes([opening[at], opening[at + 1], opening[at + 2], opening[at + 3]]);
    let (row_t, col_j) = (field(0), field(4));
    let y_claimed = u64::from(field(8)) | (u64::from(field(12)) << 32);
    if row_t >= st.m_rows || col_j >= st.dim_n {
        return Err(ScanError::InvalidDimensions);
    }
    if y_claimed >= Q_STREAM {
        return Err(ScanError::NonCanonicalResidue);
    }
    let (y_path, rest) = opening[16..].split_at(d_y * 32);
    let (w_col_path, rest) = rest.split_at(d_n * 32);
    let (w_col, rest) = rest.split_at(groups * PTQ1_BLOCK_BYTES);
    let (q_row, mut q_siblings) = rest.split_at(steps * PACKED58_SUB16_BYTES);

    // The cell the worker committed.
    let cell = (row_t as usize) * n + (col_j as usize);
    let y_leaf = hash_y_leaf(h, cell as u32, y_claimed);
    if !merkle_verify_with(h, DOM_Y_NODE, &st.y_root, cell, d_y, y_leaf, y_path) {
        return Err(ScanError::InvalidYProof);
    }

    // The registered column: every block is supplied, so its root needs no proof, and the
    // column root is opened under the matrix root.
    let w_col_root = column_root(h, w_col, d_w).ok_or(ScanError::InvalidColumnProof)?;
    let w_leaf = hash_wmat_leaf(h, col_j, &w_col_root);
    if !merkle_verify_with(h, DOM_WMAT_NODE, &st.w_mat_root, col_j as usize, d_n, w_leaf, w_col_path) {
        return Err(ScanError::InvalidColumnProof);
    }

    // The query row, hashed under `query_root` and scanned block-by-block against `w_col`.
    // Each `block_acc` has `|block_acc| < 2^65` and `|scale| < 2^16`, so even at `K = 32,640`
    // (`255` blocks) `|total_acc| < 2^89 << 2^116` and a single final `reduce_q58_i128` is exact.
    let mut row = RangeRoot::new(h, DOM_Q_NODE, d_q, (row_t as usize) * steps, |_, _| {
        let (sib, tail) = q_siblings.split_first_chunk::<32>()?;
        q_siblings = tail;
        Some(*sib)
    })
    .ok_or(ScanError::InvalidDimensions)?;
    let mut total_acc: i128 = 0;
    let mut s = 0u32;
    for (block_slice, q_group_slice) in w_col
        .chunks_exact(PTQ1_BLOCK_BYTES)
        .zip(q_row.chunks_exact(BLOCK_Q_BYTES))
    {
        for chunk in q_group_slice.chunks_exact(PACKED58_SUB16_BYTES) {
            let chunk: &[u8; PACKED58_SUB16_BYTES] =
                chunk.try_into().map_err(|_| ScanError::Malformed)?;
            row.push(hash_q_leaf(h, row_t, s, chunk))
                .ok_or(ScanError::InvalidQueryProof)?;
            s = s.wrapping_add(1);
        }
        let block: &[u8; PTQ1_BLOCK_BYTES] =
            block_slice.try_into().map_err(|_| ScanError::Malformed)?;
        let q_group: &[u8; BLOCK_Q_BYTES] =
            q_group_slice.try_into().map_err(|_| ScanError::Malformed)?;
        let block_acc = dot_ptq1_block(block, q_group)?;
        let scale = decode_block_scale(block, st.scale_mode, st.scale_shift_s)
            .ok_or(ScanError::InvalidScale)?;
        total_acc = total_acc.wrapping_add(block_acc.wrapping_mul(scale));
    }
    let query_root = row.finish_in_place().ok_or(ScanError::InvalidQueryProof)?;
    if query_root != st.query_root || !q_siblings.is_empty() {
        return Err(ScanError::InvalidQueryProof);
    }

    let y_actual = reduce_q58_i128(total_acc);
    if y_claimed == y_actual {
        return Err(ScanError::MatchesHonest);
    }
    Ok(ScanFraud { row_t, col_j, y_claimed, y_actual })
}

/// Host-side construction of evidence from the trees a client or auditor holds.
#[cfg(feature = "alloc")]
pub mod host {
    use super::*;
    use crate::col_dispute::dispute58::host::{sha256v, MerkleTree58};
    use alloc::vec::Vec;

    /// The committed data a scan opening is cut from.
    pub struct ScanWitness<'a> {
        pub m_rows: u32,
        pub dim_k: u32,
        pub dim_n: u32,
        /// The worker's output tree (`build_y58_tree`), whose root is the receipt's `y_root`.
        pub y_tree: &'a MerkleTree58,
        /// The matrix tree over column roots (`build_w_mat_tree`).
        pub w_mat_tree: &'a MerkleTree58,
        /// The `K / 128` blocks of the disputed column.
        pub w_col: &'a [[u8; PTQ1_BLOCK_BYTES]],
        /// The query tree (`build_q58_tree`), whose root is the receipt's `query_root`, and its
        /// packed chunks for all rows in leaf order.
        pub q_tree: &'a MerkleTree58,
        pub q_chunks: &'a [[u8; PACKED58_SUB16_BYTES]],
    }

    /// The scan opening for cell `(row_t, col_j)`, claiming the worker committed `y_claimed`.
    pub fn build_opening(w: &ScanWitness, row_t: u32, col_j: u32, y_claimed: u64) -> Option<Vec<u8>> {
        opening_len(w.m_rows, w.dim_k, w.dim_n, 0)?;
        let (m, k, n) = (w.m_rows as usize, w.dim_k as usize, w.dim_n as usize);
        let steps = k / SUB_CHUNK;
        if row_t >= w.m_rows
            || col_j >= w.dim_n
            || w.w_col.len() != k / TILE
            || w.q_chunks.len() != m * steps
            || w.y_tree.depth != tree_depth(m * n)
            || w.w_mat_tree.depth != tree_depth(n)
            || w.q_tree.depth != tree_depth(m * steps)
        {
            return None;
        }
        let mut out = Vec::new();
        out.extend_from_slice(&row_t.to_le_bytes());
        out.extend_from_slice(&col_j.to_le_bytes());
        out.extend_from_slice(&y_claimed.to_le_bytes());
        out.extend_from_slice(&w.y_tree.prove_bytes(row_t as usize * n + col_j as usize));
        out.extend_from_slice(&w.w_mat_tree.prove_bytes(col_j as usize));
        for block in w.w_col {
            out.extend_from_slice(block);
        }
        let first = row_t as usize * steps;
        for chunk in &w.q_chunks[first..first + steps] {
            out.extend_from_slice(chunk);
        }
        // The boundary siblings, in the order the verifier's fold asks for them.
        let mut siblings = Vec::new();
        let mut row = RangeRoot::new(sha256v, DOM_Q_NODE, w.q_tree.depth, first, |level, idx| {
            let node = *w.q_tree.layers.get(level)?.get(idx)?;
            siblings.extend_from_slice(&node);
            Some(node)
        })?;
        for leaf in &w.q_tree.layers[0][first..first + steps] {
            row.push(*leaf)?;
        }
        if row.finish()? != w.q_tree.root() {
            return None;
        }
        out.extend_from_slice(&siblings);
        Some(out)
    }

    /// An evidence payload from an `OPEN_BOND_DISPUTE` body (the instruction data of
    /// [`crate::receipt::OpenBondDisputeArgs::encode`] without its opcode byte, built without a
    /// `b*` opening) and a scan opening.
    pub fn build_payload(dispute_body: &[u8], opening: &[u8]) -> Option<Vec<u8>> {
        let len = u16::try_from(dispute_body.len()).ok()?;
        let mut out = Vec::with_capacity(2 + dispute_body.len() + opening.len());
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(dispute_body);
        out.extend_from_slice(opening);
        Some(out)
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::host::{build_opening, build_payload, ScanWitness};
    use super::*;
    use crate::col_dispute::dispute58::host::{
        build_q58_tree, build_w_mat_tree, build_y58_tree, sha256v, MerkleTree58,
    };
    use crate::col_dispute::dispute58::{addq58, eval_case_b_sub16, pack58_sub16, unpack58_sub16};
    use crate::col_dispute::ptq1_0_encode;
    use alloc::vec::Vec;

    /// Deterministic pseudo-random stream for test data.
    struct Lcg(u64);

    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 11
        }
    }

    /// A committed `m x k` query, `k x n` ternary matrix, and the honest output, with every tree.
    struct Instance {
        m: usize,
        k: usize,
        n: usize,
        cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>>,
        w_mat: MerkleTree58,
        q_tree: MerkleTree58,
        q_chunks: Vec<[u8; PACKED58_SUB16_BYTES]>,
        y: Vec<u64>,
    }

    fn instance(m: usize, k: usize, n: usize, seed: u64) -> Instance {
        let mut rng = Lcg(seed);
        let groups = k / TILE;
        let cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>> = (0..n)
            .map(|_| {
                (0..groups)
                    .map(|_| {
                        let mut trits = [0i8; 128];
                        for t in trits.iter_mut() {
                            *t = (rng.next() % 3) as i8 - 1;
                        }
                        let mut block = ptq1_0_encode(&trits, 0);
                        // `ColMaxNorm7Int`: a signed `i16` scale in the last two bytes.
                        let scale = (rng.next() % 255) as i16 - 127;
                        block[26..28].copy_from_slice(&scale.to_le_bytes());
                        block
                    })
                    .collect()
            })
            .collect();
        let half = (Q_STREAM / 2) as i64;
        let centered: Vec<i64> = (0..m * k)
            .map(|_| (rng.next() % Q_STREAM) as i64 - half)
            .collect();
        let (q_tree, q_chunks) = build_q58_tree(&centered, m, k).unwrap();
        let (w_mat, _) = build_w_mat_tree(&cols).unwrap();
        // The honest output through the court's own sub-chunk evaluator.
        let steps = k / SUB_CHUNK;
        let mut y = Vec::with_capacity(m * n);
        for t in 0..m {
            for col in &cols {
                let mut acc = 0u64;
                for s in 0..steps {
                    let b = unpack58_sub16(&q_chunks[t * steps + s]).unwrap();
                    let dot = eval_case_b_sub16(&b, &col[s / 8], s % 8, ScaleMode::ColMaxNorm7Int, 0).unwrap();
                    acc = addq58(acc, dot);
                }
                y.push(acc);
            }
        }
        Instance { m, k, n, cols, w_mat, q_tree, q_chunks, y }
    }

    impl Instance {
        fn statement(&self, y_tree: &MerkleTree58) -> ScanStatement {
            ScanStatement {
                scale_mode: ScaleMode::ColMaxNorm7Int,
                scale_shift_s: 0,
                w_mat_root: self.w_mat.root(),
                query_root: self.q_tree.root(),
                y_root: y_tree.root(),
                m_rows: self.m as u32,
                dim_k: self.k as u32,
                dim_n: self.n as u32,
            }
        }

        fn opening(&self, y_tree: &MerkleTree58, committed: &[u64], t: usize, j: usize) -> Vec<u8> {
            let witness = ScanWitness {
                m_rows: self.m as u32,
                dim_k: self.k as u32,
                dim_n: self.n as u32,
                y_tree,
                w_mat_tree: &self.w_mat,
                w_col: &self.cols[j],
                q_tree: &self.q_tree,
                q_chunks: &self.q_chunks,
            };
            build_opening(&witness, t as u32, j as u32, committed[t * self.n + j]).unwrap()
        }
    }

    #[test]
    fn random_access_residue_matches_the_packed_codec() {
        let mut rng = Lcg(7);
        for _ in 0..64 {
            let mut vals = [0u64; SUB_CHUNK];
            for v in vals.iter_mut() {
                *v = rng.next() % Q_STREAM;
            }
            vals[3] = Q_STREAM - 1;
            vals[15] = 0;
            let packed = pack58_sub16(&vals).unwrap();
            for (i, &v) in vals.iter().enumerate() {
                assert_eq!(residue58(&packed, i), v);
            }
        }
    }

    #[test]
    fn range_root_folds_any_run_of_a_padded_tree() {
        for leaves in [1usize, 2, 3, 5, 8, 13] {
            let hashes: Vec<[u8; 32]> = (0..leaves).map(|i| sha256v(&[b"leaf", &[i as u8]])).collect();
            let tree = MerkleTree58::build(DOM_Q_NODE, hashes.clone());
            for first in 0..leaves {
                for end in first + 1..=leaves {
                    let mut asked = 0usize;
                    let mut fold = RangeRoot::new(sha256v, DOM_Q_NODE, tree.depth, first, |level, idx| {
                        asked += 1;
                        tree.layers[level].get(idx).copied()
                    })
                    .unwrap();
                    for leaf in &hashes[first..end] {
                        fold.push(*leaf).unwrap();
                    }
                    assert_eq!(fold.finish(), Some(tree.root()), "{leaves} leaves, run {first}..{end}");
                    assert!(asked <= 2 * tree.depth);
                }
            }
            // A run of every real leaf closes on padding alone.
            let mut whole = RangeRoot::new(sha256v, DOM_Q_NODE, tree.depth, 0, |level, _| {
                Some(zero_subtree(sha256v, DOM_Q_NODE, level))
            })
            .unwrap();
            for leaf in &hashes {
                whole.push(*leaf).unwrap();
            }
            assert_eq!(whole.finish(), Some(tree.root()));
        }
        // Nothing pushed, a start outside the tree, or a run past its end has no root.
        assert!(RangeRoot::new(sha256v, DOM_Q_NODE, 3, 0, |_, _| None).unwrap().finish().is_none());
        assert!(RangeRoot::new(sha256v, DOM_Q_NODE, 3, 8, |_, _| None).is_none());
        let mut over = RangeRoot::new(sha256v, DOM_Q_NODE, 1, 0, |_, _| None).unwrap();
        over.push([1; 32]).unwrap();
        over.push([2; 32]).unwrap();
        assert!(over.push([3; 32]).is_none());
    }

    #[test]
    fn one_wrong_cell_is_proven_and_an_honest_one_is_not() {
        // Three rows leave padding in the query tree; `K = 256` spans two column blocks.
        let inst = instance(3, 256, 128, 0xD5EE);
        let honest_tree = build_y58_tree(&inst.y).unwrap();
        let st = inst.statement(&honest_tree);
        for (t, j) in [(0usize, 0usize), (1, 77), (2, 127)] {
            let opening = inst.opening(&honest_tree, &inst.y, t, j);
            assert_eq!(verify_scan_fraud(sha256v, &st, &opening), Err(ScanError::MatchesHonest));
        }

        // The worker commits a wrong value for one cell of the middle row.
        let (t, j) = (1usize, 41usize);
        let mut committed = inst.y.clone();
        committed[t * inst.n + j] = addq58(committed[t * inst.n + j], 1);
        let bad_tree = build_y58_tree(&committed).unwrap();
        let st = inst.statement(&bad_tree);
        let opening = inst.opening(&bad_tree, &committed, t, j);
        assert_eq!(
            opening.len(),
            opening_len(3, 256, 128, (opening.len() - opening_len(3, 256, 128, 0).unwrap()) / 32).unwrap()
        );
        assert_eq!(
            verify_scan_fraud(sha256v, &st, &opening),
            Ok(ScanFraud {
                row_t: t as u32,
                col_j: j as u32,
                y_claimed: committed[t * inst.n + j],
                y_actual: inst.y[t * inst.n + j],
            })
        );
        // Its other cells are still honest.
        let other = inst.opening(&bad_tree, &committed, t, j + 1);
        assert_eq!(verify_scan_fraud(sha256v, &st, &other), Err(ScanError::MatchesHonest));

        // Evidence that does not authenticate proves nothing, wherever it is altered.
        let fixed = opening_len(3, 256, 128, 0).unwrap();
        let (d_y, d_n) = (tree_depth(3 * 128), tree_depth(128));
        let y_path_at = 16;
        let w_path_at = y_path_at + d_y * 32;
        let w_col_at = w_path_at + d_n * 32;
        let q_row_at = w_col_at + 2 * PTQ1_BLOCK_BYTES;
        assert!(opening.len() > fixed, "a middle row needs boundary siblings");
        for (at, want) in [
            (8, ScanError::InvalidYProof),
            (y_path_at, ScanError::InvalidYProof),
            (w_path_at, ScanError::InvalidColumnProof),
            (w_col_at, ScanError::InvalidColumnProof),
            (w_col_at + PTQ1_BLOCK_BYTES + 27, ScanError::InvalidColumnProof),
            (q_row_at, ScanError::InvalidQueryProof),
            (fixed - 1, ScanError::InvalidQueryProof),
            (fixed, ScanError::InvalidQueryProof),
            (opening.len() - 1, ScanError::InvalidQueryProof),
        ] {
            let mut forged = opening.clone();
            forged[at] ^= 1;
            let got = verify_scan_fraud(sha256v, &st, &forged);
            // Flipping a query bit can also push a residue out of range.
            assert!(
                got == Err(want) || (at >= q_row_at && got == Err(ScanError::NonCanonicalResidue)),
                "byte {at}: {got:?}"
            );
        }
        // The right cell of another row or column does not stand in for this one.
        let mut moved = opening.clone();
        moved[0] = 0;
        assert_eq!(verify_scan_fraud(sha256v, &st, &moved), Err(ScanError::InvalidYProof));
        // Surplus or missing siblings, and a truncated opening, are refused.
        let mut long = opening.clone();
        long.extend_from_slice(&[0u8; 32]);
        assert_eq!(verify_scan_fraud(sha256v, &st, &long), Err(ScanError::InvalidQueryProof));
        assert_eq!(
            verify_scan_fraud(sha256v, &st, &opening[..opening.len() - 32]),
            Err(ScanError::InvalidQueryProof)
        );
        assert_eq!(verify_scan_fraud(sha256v, &st, &opening[..fixed - 1]), Err(ScanError::Malformed));
        assert_eq!(
            verify_scan_fraud(sha256v, &ScanStatement { dim_k: 200, ..st }, &opening),
            Err(ScanError::InvalidDimensions)
        );
        let mut out_of_range = opening.clone();
        out_of_range[8..16].copy_from_slice(&Q_STREAM.to_le_bytes());
        assert_eq!(
            verify_scan_fraud(sha256v, &st, &out_of_range),
            Err(ScanError::NonCanonicalResidue)
        );

        // The payload framing round-trips, and the staging write stays inside the payload.
        let payload = build_payload(&[0xAB; 300], &opening).unwrap();
        let (dispute, back) = split_payload(&payload).unwrap();
        assert_eq!((dispute, back), (&[0xAB; 300][..], &opening[..]));
        assert_eq!(split_payload(&payload[..200]), None);
        let mut body = Vec::from(10u32.to_le_bytes());
        body.extend_from_slice(&[1, 2, 3]);
        assert_eq!(decode_write(&body, 13), Some((10, &[1u8, 2, 3][..])));
        assert_eq!(decode_write(&body, 12), None);
        assert_eq!(decode_write(&body[..4], 100), None);

        let header = ScanEvidenceHeader { owner: [9; 32], init_slot: 700 };
        let mut account = [0u8; ScanEvidenceHeader::LEN + 4];
        header.pack(&mut account).unwrap();
        assert_eq!(ScanEvidenceHeader::unpack(&account), Some(header));
        assert!(!header.aged(700 + SCAN_COMMIT_MIN_AGE_SLOTS - 1));
        assert!(header.aged(700 + SCAN_COMMIT_MIN_AGE_SLOTS));
    }

    #[test]
    fn k5120_bonsai_scan_and_extreme_block_residues_match_dispute58() {
        // Extreme residue saturation: all +1 and all -1 trits with `Q_STREAM - 1` residues
        // exercise the `32 * (Q_STREAM - 1) < i64::MAX` pair-sum ceiling.
        for trit in [-1i8, 0, 1] {
            let block = ptq1_0_encode(&[trit; 128], 1);
            let max_chunk = pack58_sub16(&[Q_STREAM - 1; SUB_CHUNK]).unwrap();
            let mut q_group = [0u8; BLOCK_Q_BYTES];
            for s in 0..SUBS_PER_BLOCK {
                q_group[s * PACKED58_SUB16_BYTES..(s + 1) * PACKED58_SUB16_BYTES]
                    .copy_from_slice(&max_chunk);
            }
            let fast = reduce_q58_i128(dot_ptq1_block(&block, &q_group).unwrap());
            let mut ref_acc = 0u64;
            let mut b1 = block;
            b1[26..28].copy_from_slice(&1i16.to_le_bytes());
            for s in 0..SUBS_PER_BLOCK {
                let vals = unpack58_sub16(&max_chunk).unwrap();
                ref_acc = addq58(
                    ref_acc,
                    eval_case_b_sub16(&vals, &b1, s, ScaleMode::ColMaxNorm7Int, 0).unwrap(),
                );
            }
            assert_eq!(fast, ref_acc, "trit={trit}");
        }

        // Full K = 5120 (40 PTQ1_0 blocks, 320 query chunks) end-to-end fraud verification.
        let inst = instance(2, 5120, 128, 0xB05A1);
        let mut committed = inst.y.clone();
        let (t, j) = (1usize, 93usize);
        committed[t * inst.n + j] = addq58(committed[t * inst.n + j], 7);
        let bad_tree = build_y58_tree(&committed).unwrap();
        let st = inst.statement(&bad_tree);
        let opening = inst.opening(&bad_tree, &committed, t, j);
        assert_eq!(
            verify_scan_fraud(sha256v, &st, &opening),
            Ok(ScanFraud {
                row_t: t as u32,
                col_j: j as u32,
                y_claimed: committed[t * inst.n + j],
                y_actual: inst.y[t * inst.n + j],
            })
        );
        let honest_opening = inst.opening(&bad_tree, &committed, 0, j);
        assert_eq!(verify_scan_fraud(sha256v, &st, &honest_opening), Err(ScanError::MatchesHonest));
    }
}
