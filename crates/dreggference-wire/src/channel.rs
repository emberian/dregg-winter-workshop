// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGCHN01` inference payment channels: zero-alloc account layouts, signed messages,
//! receipt leaves, the receipt MMR, and instruction codecs shared by the zero-alloc SBF
//! program, the SDK, and the node.
//!
//! Hashing and strict Ed25519 point checks are passed in as function pointers so the
//! zero-alloc SBF program uses native `sol_sha256` and `sol_curve_group_op` syscalls while
//! host code uses `sha2` and `hfhss_wire::ed25519_strict`.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// SHA-256 of the concatenation of `parts`.
pub type Hashv = fn(&[&[u8]]) -> [u8; 32];

/// Software SHA-256 for host code.
#[cfg(feature = "alloc")]
pub fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    for part in parts {
        h.update(part);
    }
    h.finalize().into()
}

pub const SEED_CHANNEL: &[u8] = b"channel";
pub const SEED_CHANNEL_ESCROW: &[u8] = b"channel_escrow";
/// `[SEED_CASE, case]`: the open dispute that owns a `PTJ1` case.
pub const SEED_CASE: &[u8] = b"chcase";
/// `[SEED_SLASHED, channel, statement]`: a statement that has been slashed.
pub const SEED_SLASHED: &[u8] = b"chslash";

pub const CHANNEL_DISC: [u8; 8] = *b"DRGCHN01";
pub const CASE_DISC: [u8; 8] = *b"DRGCCS01";
pub const SLASHED_DISC: [u8; 8] = *b"DRGCSL01";

pub mod ix {
    pub const OPEN_CHANNEL: u8 = 7;
    pub const CHECKPOINT_OR_CLOSE_CHANNEL: u8 = 8;
    pub const FORCE_CLOSE_INIT: u8 = 9;
    pub const FORCE_CLOSE_FINALIZE: u8 = 10;
    pub const DISPUTE_CHANNEL_PROJECTION: u8 = 11;
    pub const SLASH_FROM_CHANNEL_DISPUTE: u8 = 12;
    pub const RELEASE_CHANNEL_DISPUTE: u8 = 13;
}

/// A channel nonce starts with a slot at most this old when the channel opens,
/// and the account cannot be deleted until that many slots have passed since
/// it. A deleted channel's address therefore cannot be opened again, so its
/// signed states cannot be replayed.
pub const OPEN_WINDOW_SLOTS: u64 = 150;

/// Input widths the `PTJ1` court can judge.
pub const COURT_WIDTHS: [u32; 4] = [5120, 6144, 10240, 17408];
/// `PTJ1` case size when `K = 5120`.
pub const CASE_LEN_K5120: usize = 198;
/// `PTJ1` case size when the width is recorded in the case.
pub const CASE_LEN_WIDE: usize = 202;

pub const fn case_len(k: u32) -> usize {
    if k == 5120 {
        CASE_LEN_K5120
    } else {
        CASE_LEN_WIDE
    }
}

pub fn court_width(k: u32) -> bool {
    COURT_WIDTHS.contains(&k)
}

const OWNER_DOMAIN: &[u8] = b"DRGCHN/OWNER/v1";
pub const STATE_DOMAIN: &[u8; 15] = b"DRGCHN/STATE/v1";
pub const ATTEST_DOMAIN: &[u8; 14] = b"DRGCHN/WATT/v1";
const LEAF_DOMAIN: &[u8] = b"DRGCHN/LEAF/v1";
const LAYERED_DOMAIN: &[u8] = b"DRGCHN/LAYERED/v1";
const LAYER_DOMAIN: &[u8] = b"DRGCHN/LAYER/v1";
const LAYER_NODE_DOMAIN: &[u8] = b"DRGCHN/LAYERNODE/v1";
const STATEMENT_DOMAIN: &[u8] = b"DRGCHN/STMT/v1";
const MMR_LEAF_DOMAIN: &[u8] = b"DRGCHN/MMR/LEAF";
const MMR_NODE_DOMAIN: &[u8] = b"DRGCHN/MMR/NODE";
const MMR_BAG_DOMAIN: &[u8] = b"DRGCHN/MMR/BAG";
const MMR_ROOT_DOMAIN: &[u8] = b"DRGCHN/MMR/ROOT";
pub const MANIFEST_LEAF_DOMAIN: &[u8] = b"DRGMAN/LEAF/v1";
pub const MANIFEST_NODE_DOMAIN: &[u8] = b"DRGMAN/NODE/v1";
pub const MANIFEST_AUX_DOMAIN: &[u8] = b"DRGMAN/AUX/v1";

pub const STATE_MESSAGE_LEN: usize = 15 + 112;
pub const ATTEST_MESSAGE_LEN: usize = 14 + 32 + 8 + 32;
/// At most 512 matrix projections per layered receipt (depth `<= 9`, covering 64-layer 27B–70B LLMs).
pub const MAX_LAYER_DEPTH: usize = 9;
/// At most 512 matrices committed under a single `ModelRecord` `ModelManifest` PDA (`<= 9` siblings, `288 B`).
pub const MAX_MANIFEST_MATRICES: u32 = crate::protocol::MAX_MANIFEST_MATRICES;
pub const MAX_MANIFEST_DEPTH: usize = crate::protocol::MAX_MANIFEST_DEPTH;
/// A proof in an MMR of up to `2^32` leaves.
pub const MAX_MMR_PATH: usize = 33;

/// The 32-byte channel PDA seed: the opening slot, then a commitment to the
/// owner, who funds the channel and receives every refund.
pub fn channel_nonce(h: Hashv, open_slot: u64, owner: &[u8; 32]) -> [u8; 32] {
    let mut nonce = [0u8; 32];
    nonce[..8].copy_from_slice(&open_slot.to_le_bytes());
    nonce[8..].copy_from_slice(&h(&[OWNER_DOMAIN, owner])[..24]);
    nonce
}

pub fn nonce_open_slot(nonce: &[u8; 32]) -> u64 {
    u64::from_le_bytes(nonce[..8].try_into().expect("8"))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ChannelStatus {
    Open = 0,
    Closing = 1,
}

/// The `DRGCHN01` account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Channel {
    /// The key that signs states. It need not be able to sign transactions.
    pub user: [u8; 32],
    pub worker: [u8; 32],
    pub model_id: u64,
    pub payment_mint: [u8; 32],
    pub deposit_cap: u64,
    pub settled_seq: u64,
    pub settled_cum_fee: u64,
    pub settled_mmr_root: [u8; 32],
    pub close_deadline_slot: u64,
    /// The most recently opened dispute case. Disputes live in their own
    /// accounts and neither block nor are blocked by the channel.
    pub last_dispute_case: [u8; 32],
    pub status: u8,
    pub bump: u8,
    pub payment_decimals: u8,
    pub escrow_bump: u8,
}

impl Channel {
    pub const LEN: usize = 216;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&CHANNEL_DISC);
        dst[8..40].copy_from_slice(&self.user);
        dst[40..72].copy_from_slice(&self.worker);
        dst[72..80].copy_from_slice(&self.model_id.to_le_bytes());
        dst[80..112].copy_from_slice(&self.payment_mint);
        dst[112..120].copy_from_slice(&self.deposit_cap.to_le_bytes());
        dst[120..128].copy_from_slice(&self.settled_seq.to_le_bytes());
        dst[128..136].copy_from_slice(&self.settled_cum_fee.to_le_bytes());
        dst[136..168].copy_from_slice(&self.settled_mmr_root);
        dst[168..176].copy_from_slice(&self.close_deadline_slot.to_le_bytes());
        dst[176..208].copy_from_slice(&self.last_dispute_case);
        dst[208] = self.status;
        dst[209] = self.bump;
        dst[210] = self.payment_decimals;
        dst[211] = self.escrow_bump;
        dst[212..216].fill(0);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != CHANNEL_DISC || src[208] > 1 {
            return None;
        }
        Some(Self {
            user: array(src, 8),
            worker: array(src, 40),
            model_id: word(src, 72),
            payment_mint: array(src, 80),
            deposit_cap: word(src, 112),
            settled_seq: word(src, 120),
            settled_cum_fee: word(src, 128),
            settled_mmr_root: array(src, 136),
            close_deadline_slot: word(src, 168),
            last_dispute_case: array(src, 176),
            status: src[208],
            bump: src[209],
            payment_decimals: src[210],
            escrow_bump: src[211],
        })
    }
}

fn array(src: &[u8], at: usize) -> [u8; 32] {
    src[at..at + 32].try_into().expect("32")
}

fn word(src: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(src[at..at + 8].try_into().expect("8"))
}

/// The co-signed channel state (`127 B` message byte-exact with `keygate` `TAG_SIGN_CHANNEL_STATE = 4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelState {
    pub seq: u64,
    pub cum_fee: u64,
    pub settled_mmr_root: [u8; 32],
    pub receipt_leaf: [u8; 32],
}

impl ChannelState {
    pub const LEN: usize = 80;

    /// The bytes both parties sign. `channel` is the channel account address,
    /// which commits to the program, both parties, and the opening.
    pub fn message(&self, channel: &[u8; 32]) -> [u8; STATE_MESSAGE_LEN] {
        let mut out = [0u8; STATE_MESSAGE_LEN];
        out[..15].copy_from_slice(STATE_DOMAIN);
        out[15..47].copy_from_slice(channel);
        out[47..].copy_from_slice(&self.encode());
        out
    }

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..8].copy_from_slice(&self.seq.to_le_bytes());
        out[8..16].copy_from_slice(&self.cum_fee.to_le_bytes());
        out[16..48].copy_from_slice(&self.settled_mmr_root);
        out[48..80].copy_from_slice(&self.receipt_leaf);
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            seq: word(src, 0),
            cum_fee: word(src, 8),
            settled_mmr_root: array(src, 16),
            receipt_leaf: array(src, 48),
        })
    }
}

/// What the worker signs about prompt `seq`.
pub fn attest_message(
    channel: &[u8; 32],
    seq: u64,
    receipt_leaf: &[u8; 32],
) -> [u8; ATTEST_MESSAGE_LEN] {
    let mut out = [0u8; ATTEST_MESSAGE_LEN];
    out[..14].copy_from_slice(ATTEST_DOMAIN);
    out[14..46].copy_from_slice(channel);
    out[46..54].copy_from_slice(&seq.to_le_bytes());
    out[54..].copy_from_slice(receipt_leaf);
    out
}

/// One `Y = B W mod Q5` projection: the statement a `PTJ1` case judges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Projection {
    pub model_id: u64,
    pub m: u32,
    pub n: u32,
    pub prompt_root: [u8; 32],
    pub response_root: [u8; 32],
}

impl Projection {
    const LEN: usize = 8 + 4 + 4 + 32 + 32;

    fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..8].copy_from_slice(&self.model_id.to_le_bytes());
        out[8..12].copy_from_slice(&self.m.to_le_bytes());
        out[12..16].copy_from_slice(&self.n.to_le_bytes());
        out[16..48].copy_from_slice(&self.prompt_root);
        out[48..80].copy_from_slice(&self.response_root);
        out
    }

    fn read(r: &mut Reader) -> Option<Self> {
        Some(Self {
            model_id: r.u64()?,
            m: r.u32()?,
            n: r.u32()?,
            prompt_root: r.array()?,
            response_root: r.array()?,
        })
    }
}

/// The identity of a slashable statement: what a `PTJ1` case says, without
/// the fee or auxiliary tag, so one false projection is slashed once.
pub fn statement_digest(
    h: Hashv,
    model_root: &[u8],
    n: u32,
    m: u32,
    prompt_root: &[u8],
    response_root: &[u8],
    k: u32,
) -> [u8; 32] {
    h(&[
        STATEMENT_DOMAIN,
        model_root,
        &n.to_le_bytes(),
        &m.to_le_bytes(),
        prompt_root,
        response_root,
        &k.to_le_bytes(),
    ])
}

/// Receipt of a single projection.
pub fn flat_receipt_leaf(h: Hashv, p: &Projection, fee: u64, aux_tag: &[u8; 32]) -> [u8; 32] {
    h(&[LEAF_DOMAIN, &p.encode(), &fee.to_le_bytes(), aux_tag])
}

/// Receipt of a multi-layer pass committed by `layer_root`.
pub fn layered_receipt_leaf(
    h: Hashv,
    pipeline_model_id: u64,
    fee: u64,
    aux_tag: &[u8; 32],
    layer_root: &[u8; 32],
) -> [u8; 32] {
    h(&[
        LAYERED_DOMAIN,
        &pipeline_model_id.to_le_bytes(),
        &fee.to_le_bytes(),
        aux_tag,
        layer_root,
    ])
}

pub fn layer_leaf(h: Hashv, index: u32, p: &Projection) -> [u8; 32] {
    h(&[LAYER_DOMAIN, &index.to_le_bytes(), &p.encode()])
}

fn layer_node(h: Hashv, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    h(&[LAYER_NODE_DOMAIN, left, right])
}

/// Root and the sibling path of layer `at` over up to 64 layers.
#[cfg(feature = "alloc")]
pub fn layer_tree(h: Hashv, layers: &[Projection], at: usize) -> Option<([u8; 32], Vec<[u8; 32]>)> {
    if layers.is_empty() || layers.len() > 1 << MAX_LAYER_DEPTH || at >= layers.len() {
        return None;
    }
    let mut level: Vec<[u8; 32]> = layers
        .iter()
        .enumerate()
        .map(|(i, p)| layer_leaf(h, i as u32, p))
        .collect();
    level.resize(layers.len().next_power_of_two(), [0; 32]);
    let (mut index, mut path) = (at, Vec::new());
    while level.len() > 1 {
        path.push(level[index ^ 1]);
        level = level
            .chunks_exact(2)
            .map(|p| layer_node(h, &p[0], &p[1]))
            .collect();
        index >>= 1;
    }
    Some((level[0], path))
}

pub fn layer_root_from_path_bytes(
    h: Hashv,
    index: u32,
    p: &Projection,
    path_bytes: &[u8],
) -> Option<[u8; 32]> {
    if path_bytes.len() % 32 != 0 {
        return None;
    }
    let depth = path_bytes.len() / 32;
    if depth > MAX_LAYER_DEPTH || u64::from(index) >= 1u64 << depth {
        return None;
    }
    let mut acc = layer_leaf(h, index, p);
    for d in 0..depth {
        let sibling: &[u8; 32] = path_bytes[d * 32..(d + 1) * 32].try_into().unwrap();
        acc = if (index >> d) & 1 == 0 {
            layer_node(h, &acc, sibling)
        } else {
            layer_node(h, sibling, &acc)
        };
    }
    Some(acc)
}

pub fn layer_root_from_path(
    h: Hashv,
    index: u32,
    p: &Projection,
    path: &[[u8; 32]],
) -> Option<[u8; 32]> {
    if path.len() > MAX_LAYER_DEPTH || u64::from(index) >= 1 << path.len() {
        return None;
    }
    let mut acc = layer_leaf(h, index, p);
    for (depth, sibling) in path.iter().enumerate() {
        acc = if (index >> depth) & 1 == 0 {
            layer_node(h, &acc, sibling)
        } else {
            layer_node(h, sibling, &acc)
        };
    }
    Some(acc)
}

/// One matrix entry inside a multi-matrix LLM `ModelManifest` committed under a single `ModelRecord` PDA.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ManifestEntry {
    pub matrix_idx: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub matrix_ptq1_root: [u8; 32],
}

impl ManifestEntry {
    pub const LEN: usize = 4 + 4 + 4 + 32;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..4].copy_from_slice(&self.matrix_idx.to_le_bytes());
        out[4..8].copy_from_slice(&self.dim_k.to_le_bytes());
        out[8..12].copy_from_slice(&self.dim_n.to_le_bytes());
        out[12..44].copy_from_slice(&self.matrix_ptq1_root);
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN {
            return None;
        }
        Some(Self {
            matrix_idx: u32::from_le_bytes(src[0..4].try_into().unwrap()),
            dim_k: u32::from_le_bytes(src[4..8].try_into().unwrap()),
            dim_n: u32::from_le_bytes(src[8..12].try_into().unwrap()),
            matrix_ptq1_root: src[12..44].try_into().unwrap(),
        })
    }

    fn read(r: &mut Reader) -> Option<Self> {
        Some(Self {
            matrix_idx: r.u32()?,
            dim_k: r.u32()?,
            dim_n: r.u32()?,
            matrix_ptq1_root: r.array()?,
        })
    }
}

/// Canonical `aux_tag` binding a `Flat` receipt on a multi-matrix `ModelManifest` to `matrix_idx`.
pub fn manifest_aux_tag(h: Hashv, matrix_idx: u32) -> [u8; 32] {
    h(&[MANIFEST_AUX_DOMAIN, &matrix_idx.to_le_bytes()])
}

/// Exact canonical binary Merkle tree depth for a `ModelManifest` with `num_layers` matrices.
pub const fn expected_manifest_depth(num_layers: u32) -> usize {
    if num_layers <= 1 {
        0
    } else {
        num_layers.next_power_of_two().trailing_zeros() as usize
    }
}

/// Domain-separated SHA-256 leaf digest for one `ManifestEntry`.
pub fn manifest_leaf(h: Hashv, entry: &ManifestEntry) -> [u8; 32] {
    h(&[
        MANIFEST_LEAF_DOMAIN,
        &entry.matrix_idx.to_le_bytes(),
        &entry.dim_k.to_le_bytes(),
        &entry.dim_n.to_le_bytes(),
        &entry.matrix_ptq1_root,
    ])
}

/// Domain-separated SHA-256 internal node digest for a `ModelManifest` Merkle tree.
pub fn manifest_node(h: Hashv, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    h(&[MANIFEST_NODE_DOMAIN, left, right])
}

/// Compute the root and `<= 9`-sibling inclusion proof for matrix `at` inside a `1..=512`-matrix manifest.
#[cfg(feature = "alloc")]
pub fn manifest_tree(
    h: Hashv,
    entries: &[ManifestEntry],
    at: usize,
) -> Option<([u8; 32], Vec<[u8; 32]>)> {
    if entries.is_empty()
        || entries.len() > MAX_MANIFEST_MATRICES as usize
        || at >= entries.len()
        || entries
            .iter()
            .enumerate()
            .any(|(i, e)| e.matrix_idx != i as u32)
    {
        return None;
    }
    if entries.len() == 1 {
        return Some((entries[0].matrix_ptq1_root, Vec::new()));
    }
    let mut level: Vec<[u8; 32]> = entries.iter().map(|e| manifest_leaf(h, e)).collect();
    level.resize(entries.len().next_power_of_two(), [0; 32]);
    let (mut index, mut path) = (at, Vec::new());
    while level.len() > 1 {
        path.push(level[index ^ 1]);
        level = level
            .chunks_exact(2)
            .map(|pair| manifest_node(h, &pair[0], &pair[1]))
            .collect();
        index >>= 1;
    }
    Some((level[0], path))
}

/// Compute the `ModelRecord.ptq1_merkle_root` for `1..=512` matrices.
#[cfg(feature = "alloc")]
pub fn manifest_root(h: Hashv, entries: &[ManifestEntry]) -> Option<[u8; 32]> {
    manifest_tree(h, entries, 0).map(|(root, _)| root)
}

/// Zero-alloc manifest root verification from concatenated 32-byte sibling hashes (`<= 9` siblings, `<= 288 B`).
pub fn manifest_root_from_path_bytes(
    h: Hashv,
    num_layers: u32,
    entry: &ManifestEntry,
    path_bytes: &[u8],
) -> Option<[u8; 32]> {
    if num_layers <= 1
        || num_layers > MAX_MANIFEST_MATRICES
        || entry.matrix_idx >= num_layers
        || path_bytes.len() % 32 != 0
    {
        return None;
    }
    let depth = path_bytes.len() / 32;
    if depth != expected_manifest_depth(num_layers) || depth > MAX_MANIFEST_DEPTH {
        return None;
    }
    let mut acc = manifest_leaf(h, entry);
    for d in 0..depth {
        let sibling: &[u8; 32] = path_bytes[d * 32..(d + 1) * 32].try_into().unwrap();
        acc = if (entry.matrix_idx >> d) & 1 == 0 {
            manifest_node(h, &acc, sibling)
        } else {
            manifest_node(h, sibling, &acc)
        };
    }
    Some(acc)
}

pub fn manifest_root_from_path(
    h: Hashv,
    num_layers: u32,
    entry: &ManifestEntry,
    path: &[[u8; 32]],
) -> Option<[u8; 32]> {
    if num_layers <= 1
        || num_layers > MAX_MANIFEST_MATRICES
        || entry.matrix_idx >= num_layers
    {
        return None;
    }
    let depth = path.len();
    if depth != expected_manifest_depth(num_layers) || depth > MAX_MANIFEST_DEPTH {
        return None;
    }
    let mut acc = manifest_leaf(h, entry);
    for (d, sibling) in path.iter().enumerate() {
        acc = if (entry.matrix_idx >> d) & 1 == 0 {
            manifest_node(h, &acc, sibling)
        } else {
            manifest_node(h, sibling, &acc)
        };
    }
    Some(acc)
}

/// Zero-copy borrowed manifest opening attached to `DISPUTE_CHANNEL_PROJECTION` when `model.num_layers > 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ManifestProofRef<'a> {
    pub entry: ManifestEntry,
    pub path_bytes: &'a [u8],
}

/// Owned host manifest opening for multi-matrix `ModelManifest` disputes.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ManifestProof {
    pub entry: ManifestEntry,
    pub path: Vec<[u8; 32]>,
}

/// Append-only Merkle mountain range over receipt leaves.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, Default)]
pub struct ReceiptMmr {
    levels: Vec<Vec<[u8; 32]>>,
}

#[cfg(feature = "alloc")]
impl ReceiptMmr {
    pub fn len(&self) -> u64 {
        self.levels.first().map_or(0, |l| l.len() as u64)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn push(&mut self, h: Hashv, receipt_leaf: &[u8; 32]) {
        let mut node = h(&[MMR_LEAF_DOMAIN, receipt_leaf]);
        for height in 0.. {
            if self.levels.len() == height {
                self.levels.push(Vec::new());
            }
            let level = &mut self.levels[height];
            level.push(node);
            if level.len() % 2 != 0 {
                break;
            }
            node = h(&[MMR_NODE_DOMAIN, &level[level.len() - 2], &node]);
        }
    }

    fn peaks(&self) -> Vec<(usize, [u8; 32])> {
        (0..self.levels.len())
            .rev()
            .filter(|&height| self.levels[height].len() % 2 == 1)
            .map(|height| (height, *self.levels[height].last().expect("odd")))
            .collect()
    }

    pub fn root(&self, h: Hashv) -> [u8; 32] {
        if self.is_empty() {
            return [0; 32];
        }
        let peaks = self.peaks();
        mmr_root(h, self.len(), bag(h, &peaks))
    }

    pub fn prove(&self, h: Hashv, index: u64) -> Option<Vec<[u8; 32]>> {
        if index >= self.len() {
            return None;
        }
        let peaks = self.peaks();
        let mut start = 0u64;
        let at = peaks.iter().position(|&(height, _)| {
            let end = start + (1 << height);
            let found = index < end;
            if !found {
                start = end;
            }
            found
        })?;
        let height = peaks[at].0;
        let mut path: Vec<[u8; 32]> = (0..height)
            .map(|d| self.levels[d][((index >> d) ^ 1) as usize])
            .collect();
        if at + 1 < peaks.len() {
            path.push(bag(h, &peaks[at + 1..]));
        }
        path.extend(peaks[..at].iter().rev().map(|p| p.1));
        Some(path)
    }
}

#[cfg(feature = "alloc")]
fn bag(h: Hashv, peaks: &[(usize, [u8; 32])]) -> [u8; 32] {
    let mut rest = peaks.iter().rev();
    let first = rest.next().map_or([0; 32], |p| p.1);
    rest.fold(first, |acc, p| h(&[MMR_BAG_DOMAIN, &p.1, &acc]))
}

fn mmr_root(h: Hashv, count: u64, bagged: [u8; 32]) -> [u8; 32] {
    h(&[MMR_ROOT_DOMAIN, &count.to_le_bytes(), &bagged])
}

/// Zero-alloc MMR root verification from concatenated 32-byte sibling hashes.
pub fn mmr_root_from_path_bytes(
    h: Hashv,
    count: u64,
    index: u64,
    receipt_leaf: &[u8; 32],
    path_bytes: &[u8],
) -> Option<[u8; 32]> {
    if index >= count || path_bytes.len() % 32 != 0 {
        return None;
    }
    let path_len = path_bytes.len() / 32;
    let mut start = 0u64;
    let mut height = 63u32;
    loop {
        if count & (1 << height) != 0 {
            let end = start + (1u64 << height);
            if index < end {
                break;
            }
            start = end;
        }
        height = height.checked_sub(1)?;
    }
    let lower = count & ((1u64 << height) - 1) != 0;
    let higher = count.checked_shr(height + 1).map_or(0, u64::count_ones);
    if path_len != height as usize + usize::from(lower) + higher as usize {
        return None;
    }
    let local = index - start;
    let mut pos = 0usize;
    let mut next_sib = || -> Option<&[u8; 32]> {
        let s: &[u8; 32] = path_bytes.get(pos..pos + 32)?.try_into().ok()?;
        pos += 32;
        Some(s)
    };
    let mut acc = h(&[MMR_LEAF_DOMAIN, receipt_leaf]);
    for d in 0..height {
        let sibling = next_sib()?;
        acc = if (local >> d) & 1 == 0 {
            h(&[MMR_NODE_DOMAIN, &acc, sibling])
        } else {
            h(&[MMR_NODE_DOMAIN, sibling, &acc])
        };
    }
    if lower {
        acc = h(&[MMR_BAG_DOMAIN, &acc, next_sib()?]);
    }
    while let Some(peak) = next_sib() {
        acc = h(&[MMR_BAG_DOMAIN, peak, &acc]);
    }
    Some(mmr_root(h, count, acc))
}

pub fn mmr_root_from_path(
    h: Hashv,
    count: u64,
    index: u64,
    receipt_leaf: &[u8; 32],
    path: &[[u8; 32]],
) -> Option<[u8; 32]> {
    if index >= count {
        return None;
    }
    let mut start = 0u64;
    let mut height = 63u32;
    loop {
        if count & (1 << height) != 0 {
            let end = start + (1u64 << height);
            if index < end {
                break;
            }
            start = end;
        }
        height = height.checked_sub(1)?;
    }
    let lower = count & ((1u64 << height) - 1) != 0;
    let higher = count.checked_shr(height + 1).map_or(0, u64::count_ones);
    if path.len() != height as usize + usize::from(lower) + higher as usize {
        return None;
    }
    let local = index - start;
    let mut siblings = path.iter();
    let mut acc = h(&[MMR_LEAF_DOMAIN, receipt_leaf]);
    for d in 0..height {
        let sibling = siblings.next()?;
        acc = if (local >> d) & 1 == 0 {
            h(&[MMR_NODE_DOMAIN, &acc, sibling])
        } else {
            h(&[MMR_NODE_DOMAIN, sibling, &acc])
        };
    }
    if lower {
        acc = h(&[MMR_BAG_DOMAIN, &acc, siblings.next()?]);
    }
    for peak in siblings {
        acc = h(&[MMR_BAG_DOMAIN, peak, &acc]);
    }
    Some(mmr_root(h, count, acc))
}

/// Zero-copy borrowed view of `DISPUTE_CHANNEL_PROJECTION` instruction body for `#![no_std]` SBF.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptSourceRef<'a> {
    Attested {
        seq: u64,
    },
    Settled {
        count: u64,
        index: u64,
        path_bytes: &'a [u8],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DisputedReceiptRef<'a> {
    Flat {
        projection: Projection,
        fee: u64,
        aux_tag: [u8; 32],
    },
    Layered {
        pipeline_model_id: u64,
        fee: u64,
        aux_tag: [u8; 32],
        index: u32,
        projection: Projection,
        path_bytes: &'a [u8],
    },
}

impl DisputedReceiptRef<'_> {
    pub fn projection(&self) -> &Projection {
        match self {
            Self::Flat { projection, .. } | Self::Layered { projection, .. } => projection,
        }
    }

    pub fn channel_model_id(&self) -> u64 {
        match self {
            Self::Flat { projection, .. } => projection.model_id,
            Self::Layered {
                pipeline_model_id, ..
            } => *pipeline_model_id,
        }
    }

    pub fn leaf(&self, h: Hashv) -> Option<[u8; 32]> {
        match self {
            Self::Flat {
                projection,
                fee,
                aux_tag,
            } => Some(flat_receipt_leaf(h, projection, *fee, aux_tag)),
            Self::Layered {
                pipeline_model_id,
                fee,
                aux_tag,
                index,
                projection,
                path_bytes,
            } => {
                let root = layer_root_from_path_bytes(h, *index, projection, path_bytes)?;
                Some(layered_receipt_leaf(
                    h,
                    *pipeline_model_id,
                    *fee,
                    aux_tag,
                    &root,
                ))
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DisputeArgsRef<'a> {
    pub source: ReceiptSourceRef<'a>,
    pub receipt: DisputedReceiptRef<'a>,
    pub manifest: Option<ManifestProofRef<'a>>,
}

impl<'a> DisputeArgsRef<'a> {
    /// Zero-copy decode of `DISPUTE_CHANNEL_PROJECTION` body, rejecting trailing bytes.
    pub fn decode(body: &'a [u8]) -> Option<Self> {
        let mut r = Reader(body);
        let source = match r.u8()? {
            0 => ReceiptSourceRef::Attested { seq: r.u64()? },
            1 => ReceiptSourceRef::Settled {
                count: r.u64()?,
                index: r.u64()?,
                path_bytes: r.path_bytes(MAX_MMR_PATH)?,
            },
            _ => return None,
        };
        let receipt = match r.u8()? {
            0 => DisputedReceiptRef::Flat {
                projection: Projection::read(&mut r)?,
                fee: r.u64()?,
                aux_tag: r.array()?,
            },
            1 => {
                let pipeline_model_id = r.u64()?;
                let fee = r.u64()?;
                let aux_tag = r.array()?;
                let index = r.u32()?;
                DisputedReceiptRef::Layered {
                    pipeline_model_id,
                    fee,
                    aux_tag,
                    index,
                    projection: Projection::read(&mut r)?,
                    path_bytes: r.path_bytes(MAX_LAYER_DEPTH)?,
                }
            }
            _ => return None,
        };
        let manifest = if r.0.is_empty() {
            None
        } else {
            match r.u8()? {
                0 => None,
                1 => Some(ManifestProofRef {
                    entry: ManifestEntry::read(&mut r)?,
                    path_bytes: r.path_bytes(MAX_MANIFEST_DEPTH)?,
                }),
                _ => return None,
            }
        };
        r.0.is_empty().then_some(Self {
            source,
            receipt,
            manifest,
        })
    }
}

/// Owned host representation of `DISPUTE_CHANNEL_PROJECTION`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptSource {
    Attested {
        seq: u64,
    },
    Settled {
        count: u64,
        index: u64,
        path: Vec<[u8; 32]>,
    },
}

#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DisputedReceipt {
    Flat {
        projection: Projection,
        fee: u64,
        aux_tag: [u8; 32],
    },
    Layered {
        pipeline_model_id: u64,
        fee: u64,
        aux_tag: [u8; 32],
        index: u32,
        projection: Projection,
        path: Vec<[u8; 32]>,
    },
}

#[cfg(feature = "alloc")]
impl DisputedReceipt {
    pub fn projection(&self) -> &Projection {
        match self {
            Self::Flat { projection, .. } | Self::Layered { projection, .. } => projection,
        }
    }

    pub fn channel_model_id(&self) -> u64 {
        match self {
            Self::Flat { projection, .. } => projection.model_id,
            Self::Layered {
                pipeline_model_id, ..
            } => *pipeline_model_id,
        }
    }

    pub fn leaf(&self, h: Hashv) -> Option<[u8; 32]> {
        match self {
            Self::Flat {
                projection,
                fee,
                aux_tag,
            } => Some(flat_receipt_leaf(h, projection, *fee, aux_tag)),
            Self::Layered {
                pipeline_model_id,
                fee,
                aux_tag,
                index,
                projection,
                path,
            } => {
                let root = layer_root_from_path(h, *index, projection, path)?;
                Some(layered_receipt_leaf(
                    h,
                    *pipeline_model_id,
                    *fee,
                    aux_tag,
                    &root,
                ))
            }
        }
    }
}

#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisputeArgs {
    pub source: ReceiptSource,
    pub receipt: DisputedReceipt,
    pub manifest: Option<ManifestProof>,
}

#[cfg(feature = "alloc")]
impl DisputeArgs {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = alloc::vec![ix::DISPUTE_CHANNEL_PROJECTION];
        match &self.source {
            ReceiptSource::Attested { seq } => {
                out.push(0);
                out.extend_from_slice(&seq.to_le_bytes());
            }
            ReceiptSource::Settled { count, index, path } => {
                out.push(1);
                out.extend_from_slice(&count.to_le_bytes());
                out.extend_from_slice(&index.to_le_bytes());
                write_path(&mut out, path);
            }
        }
        match &self.receipt {
            DisputedReceipt::Flat {
                projection,
                fee,
                aux_tag,
            } => {
                out.push(0);
                out.extend_from_slice(&projection.encode());
                out.extend_from_slice(&fee.to_le_bytes());
                out.extend_from_slice(aux_tag);
            }
            DisputedReceipt::Layered {
                pipeline_model_id,
                fee,
                aux_tag,
                index,
                projection,
                path,
            } => {
                out.push(1);
                out.extend_from_slice(&pipeline_model_id.to_le_bytes());
                out.extend_from_slice(&fee.to_le_bytes());
                out.extend_from_slice(aux_tag);
                out.extend_from_slice(&index.to_le_bytes());
                out.extend_from_slice(&projection.encode());
                write_path(&mut out, path);
            }
        }
        if let Some(m) = &self.manifest {
            out.push(1);
            out.extend_from_slice(&m.entry.encode());
            write_path(&mut out, &m.path);
        }
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        let borrowed = DisputeArgsRef::decode(body)?;
        let to_vec = |b: &[u8]| -> Vec<[u8; 32]> {
            b.chunks_exact(32)
                .map(|c| c.try_into().expect("32"))
                .collect()
        };
        let source = match borrowed.source {
            ReceiptSourceRef::Attested { seq } => ReceiptSource::Attested { seq },
            ReceiptSourceRef::Settled {
                count,
                index,
                path_bytes,
            } => ReceiptSource::Settled {
                count,
                index,
                path: to_vec(path_bytes),
            },
        };
        let receipt = match borrowed.receipt {
            DisputedReceiptRef::Flat {
                projection,
                fee,
                aux_tag,
            } => DisputedReceipt::Flat {
                projection,
                fee,
                aux_tag,
            },
            DisputedReceiptRef::Layered {
                pipeline_model_id,
                fee,
                aux_tag,
                index,
                projection,
                path_bytes,
            } => DisputedReceipt::Layered {
                pipeline_model_id,
                fee,
                aux_tag,
                index,
                projection,
                path: to_vec(path_bytes),
            },
        };
        let manifest = borrowed.manifest.map(|m| ManifestProof {
            entry: m.entry,
            path: to_vec(m.path_bytes),
        });
        Some(Self {
            source,
            receipt,
            manifest,
        })
    }
}

#[cfg(feature = "alloc")]
fn write_path(out: &mut Vec<u8>, path: &[[u8; 32]]) {
    out.push(path.len() as u8);
    for node in path {
        out.extend_from_slice(node);
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.0.len() < n {
            return None;
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Some(head)
    }
    fn u8(&mut self) -> Option<u8> {
        self.take(1).map(|b| b[0])
    }
    fn u32(&mut self) -> Option<u32> {
        self.take(4)
            .map(|b| u32::from_le_bytes(b.try_into().expect("4")))
    }
    fn u64(&mut self) -> Option<u64> {
        self.take(8)
            .map(|b| u64::from_le_bytes(b.try_into().expect("8")))
    }
    fn array(&mut self) -> Option<[u8; 32]> {
        self.take(32).map(|b| b.try_into().expect("32"))
    }
    fn path_bytes(&mut self, max: usize) -> Option<&'a [u8]> {
        let len = usize::from(self.u8()?);
        if len > max {
            return None;
        }
        self.take(len * 32)
    }
}

/// An open dispute: the account that signs for, and claims, one `PTJ1` case.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DisputeRecord {
    pub channel: [u8; 32],
    pub case: [u8; 32],
    pub opener: [u8; 32],
    pub worker: [u8; 32],
    pub statement: [u8; 32],
    pub deadline_slot: u64,
    pub bump: u8,
}

impl DisputeRecord {
    pub const LEN: usize = 8 + 5 * 32 + 8 + 1;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&CASE_DISC);
        dst[8..40].copy_from_slice(&self.channel);
        dst[40..72].copy_from_slice(&self.case);
        dst[72..104].copy_from_slice(&self.opener);
        dst[104..136].copy_from_slice(&self.worker);
        dst[136..168].copy_from_slice(&self.statement);
        dst[168..176].copy_from_slice(&self.deadline_slot.to_le_bytes());
        dst[176] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != CASE_DISC {
            return None;
        }
        Some(Self {
            channel: array(src, 8),
            case: array(src, 40),
            opener: array(src, 72),
            worker: array(src, 104),
            statement: array(src, 136),
            deadline_slot: word(src, 168),
            bump: src[176],
        })
    }
}

/// Whether an `Ed25519SigVerify` instruction's data verifies exactly these
/// `(public key, message)` pairs, in order, from its own bytes. Refuses
/// non-canonical scalars and points rejected by `check_point`.
pub fn ed25519_ix_covers_with(
    data: &[u8],
    expected: &[(&[u8; 32], &[u8])],
    check_point: fn(&[u8; 32]) -> bool,
) -> bool {
    if data.len() < 2 || usize::from(data[0]) != expected.len() {
        return false;
    }
    expected.iter().enumerate().all(|(i, (pubkey, message))| {
        let base = 2 + 14 * i;
        let Some(table) = data.get(base..base + 14) else {
            return false;
        };
        let field = |at: usize| u16::from_le_bytes([table[at], table[at + 1]]);
        if [field(2), field(6), field(12)] != [u16::MAX; 3]
            || usize::from(field(10)) != message.len()
        {
            return false;
        }
        let slice = |off: u16, len: usize| data.get(usize::from(off)..usize::from(off) + len);
        let (Some(sig), Some(key), Some(msg)) = (
            slice(field(0), 64),
            slice(field(4), 32),
            slice(field(8), message.len()),
        ) else {
            return false;
        };
        key == &pubkey[..]
            && msg == *message
            && crate::protocol::scalar_is_canonical(sig[32..].try_into().expect("32"))
            && check_point(pubkey)
            && check_point(sig[..32].try_into().expect("32"))
    })
}

/// Host helper verifying `Ed25519SigVerify` instruction data against `hfhss_wire::ed25519_strict::strict_point`.
#[cfg(feature = "alloc")]
pub fn ed25519_ix_covers(data: &[u8], expected: &[(&[u8; 32], &[u8])]) -> bool {
    ed25519_ix_covers_with(data, expected, hfhss_wire::ed25519_strict::strict_point)
}

/// Build `Ed25519SigVerify` instruction data over `(pubkey, signature, message)` entries;
/// identical messages are stored once.
#[cfg(feature = "alloc")]
pub fn ed25519_ix_data(entries: &[(&[u8; 32], &[u8; 64], &[u8])]) -> Vec<u8> {
    let header = 2 + 14 * entries.len();
    let mut table = alloc::vec![entries.len() as u8, 0];
    let mut body: Vec<u8> = Vec::new();
    let mut messages: Vec<(&[u8], u16)> = Vec::new();
    for (pubkey, signature, message) in entries {
        let sig_at = (header + body.len()) as u16;
        body.extend_from_slice(&signature[..]);
        let key_at = (header + body.len()) as u16;
        body.extend_from_slice(&pubkey[..]);
        let msg_at = match messages.iter().find(|(m, _)| m == message) {
            Some(&(_, at)) => at,
            None => {
                let at = (header + body.len()) as u16;
                body.extend_from_slice(message);
                messages.push((message, at));
                at
            }
        };
        for value in [
            sig_at,
            u16::MAX,
            key_at,
            u16::MAX,
            msg_at,
            message.len() as u16,
            u16::MAX,
        ] {
            table.extend_from_slice(&value.to_le_bytes());
        }
    }
    table.extend_from_slice(&body);
    table
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;

    #[test]
    fn state_message_matches_keygate_vector() {
        let state = ChannelState {
            seq: 0x0807_0605_0403_0201,
            cum_fee: 0x1817_1615_1413_1211,
            settled_mmr_root: [2; 32],
            receipt_leaf: [3; 32],
        };
        let mut expected = b"DRGCHN/STATE/v1".to_vec();
        expected.extend([1; 32]);
        expected.extend([1, 2, 3, 4, 5, 6, 7, 8]);
        expected.extend([0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]);
        expected.extend([2; 32]);
        expected.extend([3; 32]);
        assert_eq!(state.message(&[1; 32]).as_slice(), expected.as_slice());
        assert_eq!(ChannelState::decode(&state.encode()), Some(state));
    }

    #[test]
    fn mmr_proofs_verify_for_every_leaf_and_reject_mutations() {
        let mut mmr = ReceiptMmr::default();
        let leaf = |i: u64| sha256(&[&i.to_le_bytes()]);
        for count in 1..=70u64 {
            mmr.push(sha256, &leaf(count - 1));
            let root = mmr.root(sha256);
            for index in 0..count {
                let path = mmr.prove(sha256, index).unwrap();
                let path_bytes: Vec<u8> = path.iter().flat_map(|s| s.iter().copied()).collect();
                assert_eq!(
                    mmr_root_from_path(sha256, count, index, &leaf(index), &path),
                    Some(root)
                );
                assert_eq!(
                    mmr_root_from_path_bytes(sha256, count, index, &leaf(index), &path_bytes),
                    Some(root)
                );
                assert_ne!(
                    mmr_root_from_path(sha256, count, index, &leaf(index + 1), &path),
                    Some(root)
                );
                if !path.is_empty() {
                    let mut flipped = path.clone();
                    flipped[0][0] ^= 1;
                    assert_ne!(
                        mmr_root_from_path(sha256, count, index, &leaf(index), &flipped),
                        Some(root)
                    );
                }
            }
        }
    }

    #[test]
    fn ten_thousand_leaf_proofs_fit_in_fourteen_hashes() {
        let mut mmr = ReceiptMmr::default();
        for i in 0..10_000u64 {
            mmr.push(sha256, &sha256(&[&i.to_le_bytes()]));
        }
        let longest = (0..10_000)
            .map(|i| mmr.prove(sha256, i).unwrap().len())
            .max();
        assert_eq!(longest, Some(14));
    }

    #[test]
    fn layer_paths_verify_for_64_layers() {
        let layers: Vec<Projection> = (0..64u8)
            .map(|i| Projection {
                model_id: u64::from(i),
                m: 1,
                n: 128,
                prompt_root: [i; 32],
                response_root: [i + 1; 32],
            })
            .collect();
        for at in [0, 1, 31, 63] {
            let (root, path) = layer_tree(sha256, &layers, at).unwrap();
            let path_bytes: Vec<u8> = path.iter().flat_map(|s| s.iter().copied()).collect();
            assert_eq!(path.len(), 6);
            assert_eq!(
                layer_root_from_path(sha256, at as u32, &layers[at], &path),
                Some(root)
            );
            assert_eq!(
                layer_root_from_path_bytes(sha256, at as u32, &layers[at], &path_bytes),
                Some(root)
            );
        }
    }

    #[test]
    fn model_manifest_401_matrices_verifies_in_9_siblings_and_rejects_tamper() {
        let entries: Vec<ManifestEntry> = (0..401u32)
            .map(|i| ManifestEntry {
                matrix_idx: i,
                dim_k: COURT_WIDTHS[(i as usize) % COURT_WIDTHS.len()],
                dim_n: if i % 2 == 0 { 5120 } else { 17408 },
                matrix_ptq1_root: sha256(&[b"mat", &i.to_le_bytes()]),
            })
            .collect();
        for at in [0usize, 1, 137, 400] {
            let (root, path) = manifest_tree(sha256, &entries, at).unwrap();
            assert_eq!(path.len(), 9); // 288 B for 401-matrix 27B LLM!
            let path_bytes: Vec<u8> = path.iter().flat_map(|s| s.iter().copied()).collect();
            assert_eq!(
                manifest_root_from_path_bytes(sha256, 401, &entries[at], &path_bytes),
                Some(root)
            );
            assert_eq!(
                manifest_root_from_path(sha256, 401, &entries[at], &path),
                Some(root)
            );
            let mut tampered = entries[at];
            tampered.dim_k = 17408 ^ tampered.dim_k;
            assert_ne!(
                manifest_root_from_path_bytes(sha256, 401, &tampered, &path_bytes),
                Some(root)
            );
            // Wrong depth or out-of-bounds matrix_idx rejected.
            assert_eq!(
                manifest_root_from_path_bytes(sha256, 401, &entries[at], &path_bytes[..32 * 8]),
                None
            );
            let mut oob = entries[at];
            oob.matrix_idx = 401;
            assert_eq!(
                manifest_root_from_path_bytes(sha256, 401, &oob, &path_bytes),
                None
            );
        }

        // Round-trip DisputeArgs with ManifestProof.
        let (_, path) = manifest_tree(sha256, &entries, 137).unwrap();
        let args = DisputeArgs {
            source: ReceiptSource::Attested { seq: 5 },
            receipt: DisputedReceipt::Flat {
                projection: Projection {
                    model_id: 1,
                    m: 1,
                    n: 17408,
                    prompt_root: [0x11; 32],
                    response_root: [0x22; 32],
                },
                fee: 1_000,
                aux_tag: manifest_aux_tag(sha256, 137),
            },
            manifest: Some(ManifestProof {
                entry: entries[137],
                path,
            }),
        };
        let encoded = args.encode();
        assert_eq!(DisputeArgs::decode(&encoded[1..]), Some(args));
    }
}
