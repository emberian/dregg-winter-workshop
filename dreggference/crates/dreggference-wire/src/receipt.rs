// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Signed stream receipts, model manifests, and bond-direct `Dispute58` records: the zero-alloc
//! layouts and instruction codecs shared by the SBF program, the SDK, and the node.
//!
//! A worker answers each `StreamReinsPIRe` query with a signed [`StreamReceipt`] binding its
//! `OperatorBond` owner key to `(query_root, ksk_root, y_root, b_star_root, issued_slot, fee)`.
//! A false receipt is slashed straight from the bond (`OPEN_BOND_DISPUTE` -> `Dispute58` court ->
//! `SETTLE_BOND_SLASH`); payment for honest work flows separately through the post-quantum
//! [`crate::tab_escrow`] `PayWord` stream, so no payment account takes part in a dispute.
//!
//! Hashing and strict Ed25519 point checks are passed in as function pointers so the
//! zero-alloc SBF program uses native `sol_sha256` and `sol_curve_group_op` syscalls while
//! host code uses `sha2` and `crate::ed25519_strict`.
//!
//! The `DRGCHN/...` byte strings below are frozen domain-separation tags of the receipt and
//! query-authorization messages (signed by deployed workers and clients).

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

/// `[SEED_BONDCASE, dispute58_pda]`: active bond-direct dispute record.
pub const SEED_BONDCASE: &[u8] = b"bondcase";
/// `[SEED_OPSLASH, worker, receipt_digest]`: permanent replay guard for bond-direct slashing.
pub const SEED_OPSLASH: &[u8] = b"opslash";

pub const BONDCASE_DISC: [u8; 8] = *b"DRGBDC01";
pub const OPSLASH_DISC: [u8; 8] = *b"DRGOPSL1";

pub mod ix {
    pub const OPEN_BOND_DISPUTE: u8 = 14;
    pub const SETTLE_BOND_SLASH: u8 = 15;
    pub const RELEASE_BOND_DISPUTE: u8 = 16;
}

/// Input widths `K` the `Dispute58` court can judge: positive multiples of the `128`-weight tile
/// up to `COL_DISPUTE_MAX_K`.
pub fn dispute58_width(k: u32) -> bool {
    k > 0
        && k % (crate::col_dispute::TILE as u32) == 0
        && (k as usize) <= crate::col_dispute::COL_DISPUTE_MAX_K
}

pub const STREAM_RECEIPT_DOMAIN: &[u8; 15] = b"DRGCHN/SRCPT/v1";
pub const WORKER_STREAM_RECEIPT_DOMAIN: &[u8; 15] = b"DRGCHN/SRCPT/v2";
pub const STREAM_ATTEST_DOMAIN: &[u8; 15] = b"DRGCHN/SATTS/v1";
pub const QAUTH_DOMAIN: &[u8; 15] = b"DRGCHN/QAUTH/v1";
pub const STREAM_RECEIPT_DEPLOYMENT_DOMAIN: &[u8; 15] = b"DRGCHN/SRCPT/v3";
pub const WORKER_STREAM_RECEIPT_DEPLOYMENT_DOMAIN: &[u8; 15] = b"DRGCHN/SRCPT/v4";
pub const STREAM_ATTEST_DEPLOYMENT_DOMAIN: &[u8; 15] = b"DRGCHN/SATTS/v2";
pub const QAUTH_DEPLOYMENT_DOMAIN: &[u8; 15] = b"DRGCHN/QAUTH/v2";
pub const STREAM_ATTEST_MESSAGE_LEN: usize = 15 + 32;
pub const STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN: usize = 15 + 32 + 32 + 32;
pub const QAUTH_MESSAGE_LEN: usize = 15 + 32 + 8 + 32 + 32 + 8 + 8; // 135 B
pub const QAUTH_DEPLOYMENT_MESSAGE_LEN: usize = QAUTH_MESSAGE_LEN + 64; // 199 B

/// Verifier-pinned deployment of a signed receipt or authorization. Neither field is taken from
/// the untrusted signature payload, so equal operator keys on two clusters cannot cross-replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeploymentDomain {
    pub program_id: [u8; 32],
    pub cluster_genesis: [u8; 32],
}

impl DeploymentDomain {
    pub const fn new(program_id: [u8; 32], cluster_genesis: [u8; 32]) -> Self {
        Self { program_id, cluster_genesis }
    }
}
pub const MANIFEST_LEAF_DOMAIN: &[u8] = b"DRGMAN/LEAF/v1";
pub const MANIFEST_NODE_DOMAIN: &[u8] = b"DRGMAN/NODE/v1";

/// At most 512 matrices committed under a single `ModelRecord` `ModelManifest` PDA (`<= 9` siblings, `288 B`).
pub const MAX_MANIFEST_MATRICES: u32 = crate::protocol::MAX_MANIFEST_MATRICES;
pub const MAX_MANIFEST_DEPTH: usize = crate::protocol::MAX_MANIFEST_DEPTH;

fn array(src: &[u8], at: usize) -> [u8; 32] {
    src[at..at + 32].try_into().expect("32")
}

fn word(src: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(src[at..at + 8].try_into().expect("8"))
}

/// Pre-GPU user Ed25519 request authentication message (`135 B`):
/// `"DRGCHN/QAUTH/v1" || tab || seq_le8 || query_root || ksk_root || min_slot_le8 || fee_le8`.
/// Binds the client's exact query, KSK upload, and slot freshness floor before worker execution
/// so a worker can neither substitute `B' != B` nor back-date `issued_slot < min_slot`.
pub fn qauth_message(
    tab: &[u8; 32],
    seq: u64,
    query_root: &[u8; 32],
    ksk_root: &[u8; 32],
    min_slot: u64,
    fee: u64,
) -> [u8; QAUTH_MESSAGE_LEN] {
    let mut out = [0u8; QAUTH_MESSAGE_LEN];
    out[0..15].copy_from_slice(QAUTH_DOMAIN);
    out[15..47].copy_from_slice(tab);
    out[47..55].copy_from_slice(&seq.to_le_bytes());
    out[55..87].copy_from_slice(query_root);
    out[87..119].copy_from_slice(ksk_root);
    out[119..127].copy_from_slice(&min_slot.to_le_bytes());
    out[127..135].copy_from_slice(&fee.to_le_bytes());
    out
}

/// Deployment-bound query authorization (`199 B`):
/// `"DRGCHN/QAUTH/v2" || program_id || cluster_genesis || tab || seq || query_root || ksk_root || min_slot || fee`.
pub fn qauth_message_in(
    deployment: &DeploymentDomain,
    tab: &[u8; 32],
    seq: u64,
    query_root: &[u8; 32],
    ksk_root: &[u8; 32],
    min_slot: u64,
    fee: u64,
) -> [u8; QAUTH_DEPLOYMENT_MESSAGE_LEN] {
    let mut out = [0u8; QAUTH_DEPLOYMENT_MESSAGE_LEN];
    out[..15].copy_from_slice(QAUTH_DEPLOYMENT_DOMAIN);
    out[15..47].copy_from_slice(&deployment.program_id);
    out[47..79].copy_from_slice(&deployment.cluster_genesis);
    let legacy = qauth_message(tab, seq, query_root, ksk_root, min_slot, fee);
    out[79..].copy_from_slice(&legacy[15..]);
    out
}

/// Canonical 58-bit `StreamReceipt` binding BOTH `y_root` AND `b_star_root` + `ksk_root`
/// + `issued_slot` directly to `worker` (`OperatorBond` owner), slashable bond-direct whether or
/// not the `DRGTAB01` escrow `tab` that paid for the query still exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamReceipt {
    /// Address of the `DRGTAB01` escrow the query is billed to (all-zero for an unbilled query).
    pub tab: [u8; 32],
    pub worker: [u8; 32],
    pub model_id: u64,
    pub matrix_idx: u32,
    pub m_rows: u32,
    pub seq: u64,
    pub issued_slot: u64,
    pub query_root: [u8; 32],
    pub ksk_root: [u8; 32],
    pub y_root: [u8; 32],
    pub b_star_root: [u8; 32],
    pub fee: u64,
}

impl StreamReceipt {
    pub const LEN: usize = 32 + 32 + 8 + 4 + 4 + 8 + 8 + 32 * 4 + 8; // 232 B

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.tab);
        out[32..64].copy_from_slice(&self.worker);
        out[64..72].copy_from_slice(&self.model_id.to_le_bytes());
        out[72..76].copy_from_slice(&self.matrix_idx.to_le_bytes());
        out[76..80].copy_from_slice(&self.m_rows.to_le_bytes());
        out[80..88].copy_from_slice(&self.seq.to_le_bytes());
        out[88..96].copy_from_slice(&self.issued_slot.to_le_bytes());
        out[96..128].copy_from_slice(&self.query_root);
        out[128..160].copy_from_slice(&self.ksk_root);
        out[160..192].copy_from_slice(&self.y_root);
        out[192..224].copy_from_slice(&self.b_star_root);
        out[224..232].copy_from_slice(&self.fee.to_le_bytes());
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            tab: array(src, 0),
            worker: array(src, 32),
            model_id: word(src, 64),
            matrix_idx: u32::from_le_bytes(src[72..76].try_into().unwrap()),
            m_rows: u32::from_le_bytes(src[76..80].try_into().unwrap()),
            seq: word(src, 80),
            issued_slot: word(src, 88),
            query_root: array(src, 96),
            ksk_root: array(src, 128),
            y_root: array(src, 160),
            b_star_root: array(src, 192),
            fee: word(src, 224),
        })
    }

    pub fn digest(&self, h: Hashv) -> [u8; 32] {
        h(&[STREAM_RECEIPT_DOMAIN, &self.encode()])
    }

    pub fn digest_in(&self, h: Hashv, deployment: &DeploymentDomain) -> [u8; 32] {
        h(&[
            STREAM_RECEIPT_DEPLOYMENT_DOMAIN,
            &deployment.program_id,
            &deployment.cluster_genesis,
            &self.encode(),
        ])
    }

    pub fn attest_message_in(
        &self,
        h: Hashv,
        deployment: &DeploymentDomain,
    ) -> [u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN] {
        stream_attest_message_in(deployment, &self.digest_in(h, deployment))
    }

    pub fn attest_message(&self, h: Hashv) -> [u8; STREAM_ATTEST_MESSAGE_LEN] {
        stream_attest_message(&self.digest(h))
    }

    /// Client-side receipt acceptance check (`P1-1`, `P1-2`):
    /// verifies the worker-signed `StreamReceipt` binds the client's exact `query_root` and
    /// `ksk_root`, commits distinct non-zero `y_root` and `b_star_root`, and carries a fresh
    /// `issued_slot >= min_slot` within `max_skew` slots of `observed_slot`
    /// (preventing back-dated undisputable receipts and `B' != B` query substitution).
    pub fn verify_client_acceptance(
        &self,
        expected_q_root: &[u8; 32],
        expected_ksk_root: &[u8; 32],
        min_slot: u64,
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), &'static str> {
        if &self.query_root != expected_q_root {
            return Err("StreamReceipt query_root does not match client query");
        }
        if &self.ksk_root != expected_ksk_root {
            return Err("StreamReceipt ksk_root does not match client KSK");
        }
        if self.y_root == [0u8; 32]
            || self.b_star_root == [0u8; 32]
            || self.y_root == self.b_star_root
        {
            return Err("StreamReceipt y_root and b_star_root must be distinct and non-zero");
        }
        if self.issued_slot < min_slot {
            return Err("StreamReceipt issued_slot back-dated below signed QAUTH min_slot");
        }
        if observed_slot > self.issued_slot.saturating_add(max_skew) {
            return Err("StreamReceipt issued_slot is stale / back-dated");
        }
        if self.issued_slot > observed_slot.saturating_add(max_skew) {
            return Err("StreamReceipt issued_slot is skewed into the future");
        }
        Ok(())
    }
}

/// The two fields a `DRGCHN/SRCPT/v2` body adds to the court's common receipt statement.
/// The `Ed448` signature itself is not needed on chain: the accepted `ML-DSA-44` job attests the
/// same digest, while `OperatorNodeIdentity` pins both of these fields to the bonded operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerReceiptBinding {
    pub ed448_pk: [u8; 57],
    pub mldsa44_pk_hash: [u8; 32],
}

impl WorkerReceiptBinding {
    pub const LEN: usize = 57 + 32;
}

/// Canonical `289 B` body signed by live workers under `DRGCHN/SRCPT/v2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerStreamReceiptBody {
    pub channel: [u8; 32],
    pub worker_ed448_pk: [u8; 57],
    pub model_id: u64,
    pub matrix_idx: u32,
    pub m_rows: u32,
    pub seq: u64,
    pub issued_slot: u64,
    pub query_root: [u8; 32],
    pub ksk_root: [u8; 32],
    pub y_root: [u8; 32],
    pub b_star_root: [u8; 32],
    pub fee: u64,
    pub mldsa44_pk_hash: [u8; 32],
}

impl WorkerStreamReceiptBody {
    pub const LEN: usize = 32 + 57 + 8 + 4 + 4 + 8 + 8 + 32 * 4 + 8 + 32;

    pub fn from_dispute_receipt(receipt: &StreamReceipt, binding: WorkerReceiptBinding) -> Self {
        Self {
            channel: receipt.tab,
            worker_ed448_pk: binding.ed448_pk,
            model_id: receipt.model_id,
            matrix_idx: receipt.matrix_idx,
            m_rows: receipt.m_rows,
            seq: receipt.seq,
            issued_slot: receipt.issued_slot,
            query_root: receipt.query_root,
            ksk_root: receipt.ksk_root,
            y_root: receipt.y_root,
            b_star_root: receipt.b_star_root,
            fee: receipt.fee,
            mldsa44_pk_hash: binding.mldsa44_pk_hash,
        }
    }

    pub fn binding(&self) -> WorkerReceiptBinding {
        WorkerReceiptBinding {
            ed448_pk: self.worker_ed448_pk,
            mldsa44_pk_hash: self.mldsa44_pk_hash,
        }
    }

    /// Project to the common statement the `Dispute58` court judges; `worker` is the Solana
    /// operator identity from `OperatorBond`, not the `57 B` worker transport key.
    pub fn to_dispute_receipt(&self, worker: [u8; 32]) -> StreamReceipt {
        StreamReceipt {
            tab: self.channel,
            worker,
            model_id: self.model_id,
            matrix_idx: self.matrix_idx,
            m_rows: self.m_rows,
            seq: self.seq,
            issued_slot: self.issued_slot,
            query_root: self.query_root,
            ksk_root: self.ksk_root,
            y_root: self.y_root,
            b_star_root: self.b_star_root,
            fee: self.fee,
        }
    }

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.channel);
        out[32..89].copy_from_slice(&self.worker_ed448_pk);
        out[89..97].copy_from_slice(&self.model_id.to_le_bytes());
        out[97..101].copy_from_slice(&self.matrix_idx.to_le_bytes());
        out[101..105].copy_from_slice(&self.m_rows.to_le_bytes());
        out[105..113].copy_from_slice(&self.seq.to_le_bytes());
        out[113..121].copy_from_slice(&self.issued_slot.to_le_bytes());
        out[121..153].copy_from_slice(&self.query_root);
        out[153..185].copy_from_slice(&self.ksk_root);
        out[185..217].copy_from_slice(&self.y_root);
        out[217..249].copy_from_slice(&self.b_star_root);
        out[249..257].copy_from_slice(&self.fee.to_le_bytes());
        out[257..289].copy_from_slice(&self.mldsa44_pk_hash);
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            channel: array(src, 0),
            worker_ed448_pk: src[32..89].try_into().ok()?,
            model_id: word(src, 89),
            matrix_idx: u32::from_le_bytes(src[97..101].try_into().ok()?),
            m_rows: u32::from_le_bytes(src[101..105].try_into().ok()?),
            seq: word(src, 105),
            issued_slot: word(src, 113),
            query_root: array(src, 121),
            ksk_root: array(src, 153),
            y_root: array(src, 185),
            b_star_root: array(src, 217),
            fee: word(src, 249),
            mldsa44_pk_hash: array(src, 257),
        })
    }

    /// `SHA-256("DRGCHN/SRCPT/v2" || body_289)`, exactly the digest signed by both worker keys.
    pub fn digest(&self, h: Hashv) -> [u8; 32] {
        h(&[WORKER_STREAM_RECEIPT_DOMAIN, &self.encode()])
    }

    /// `SHA-256("DRGCHN/SRCPT/v4" || program_id || cluster_genesis || body_289)`.
    pub fn digest_in(&self, h: Hashv, deployment: &DeploymentDomain) -> [u8; 32] {
        h(&[
            WORKER_STREAM_RECEIPT_DEPLOYMENT_DOMAIN,
            &deployment.program_id,
            &deployment.cluster_genesis,
            &self.encode(),
        ])
    }
}

pub fn stream_attest_message(receipt_digest: &[u8; 32]) -> [u8; STREAM_ATTEST_MESSAGE_LEN] {
    let mut out = [0u8; STREAM_ATTEST_MESSAGE_LEN];
    out[..15].copy_from_slice(STREAM_ATTEST_DOMAIN);
    out[15..47].copy_from_slice(receipt_digest);
    out
}

/// `"DRGCHN/SATTS/v2" || program_id || cluster_genesis || receipt_digest`.
pub fn stream_attest_message_in(
    deployment: &DeploymentDomain,
    receipt_digest: &[u8; 32],
) -> [u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN] {
    let mut out = [0u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN];
    out[..15].copy_from_slice(STREAM_ATTEST_DEPLOYMENT_DOMAIN);
    out[15..47].copy_from_slice(&deployment.program_id);
    out[47..79].copy_from_slice(&deployment.cluster_genesis);
    out[79..111].copy_from_slice(receipt_digest);
    out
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

/// Zero-copy borrowed manifest opening attached to `OPEN_BOND_DISPUTE` when `model.num_layers > 1`.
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

/// Active bond-direct dispute record (`[SEED_BONDCASE, dispute58_pda]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BondDisputeRecord {
    pub worker: [u8; 32],
    pub challenger: [u8; 32],
    pub dispute58_pda: [u8; 32],
    pub receipt_digest: [u8; 32],
    /// The disputed receipt's `tab`: whose payer the finder share of a slash belongs to
    /// ([`TabPayerProof`]).
    pub tab: [u8; 32],
    pub issued_slot: u64,
    pub deadline_slot: u64,
    pub bump: u8,
}

impl BondDisputeRecord {
    pub const LEN: usize = 8 + 5 * 32 + 2 * 8 + 1; // 185 B

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&BONDCASE_DISC);
        dst[8..40].copy_from_slice(&self.worker);
        dst[40..72].copy_from_slice(&self.challenger);
        dst[72..104].copy_from_slice(&self.dispute58_pda);
        dst[104..136].copy_from_slice(&self.receipt_digest);
        dst[136..168].copy_from_slice(&self.tab);
        dst[168..176].copy_from_slice(&self.issued_slot.to_le_bytes());
        dst[176..184].copy_from_slice(&self.deadline_slot.to_le_bytes());
        dst[184] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != BONDCASE_DISC {
            return None;
        }
        Some(Self {
            worker: array(src, 8),
            challenger: array(src, 40),
            dispute58_pda: array(src, 72),
            receipt_digest: array(src, 104),
            tab: array(src, 136),
            issued_slot: word(src, 168),
            deadline_slot: word(src, 176),
            bump: src[184],
        })
    }
}

/// Opens a receipt's `tab` address to the key that paid for the query, the only key a slash of
/// that receipt pays its finder share to.
///
/// The worker signs `tab` and the client's `QAUTH` names it, but neither signature names the
/// client: any key can sign a `QAUTH` over a receipt's public fields, so the key that signed one
/// identifies nobody. A `tab` is the program address of an escrow or channel whose seeds contain
/// its payer, and only that payer's seeds derive it. The body of `SETTLE_BOND_SLASH` and
/// `INSTANT_SCAN_COLUMN_SLASH` is one of these, or empty:
///
/// ```text
/// PqTab       payer(32) || nonce(32) || bump(1)                                   65 B
///             tab = [SEED_PQ_TAB, payer, nonce, bump]
/// PayChannel  owner(32) || vault_nonce(32) || vault_bump(1) || channel_id(32) || channel_bump(1)   98 B
///             tab = [SEED_PAY_CHANNEL, [SEED_USER_VAULT, owner, vault_nonce, vault_bump], channel_id, channel_bump]
/// ```
///
/// With an empty body the whole slash goes to the treasury. A receipt with a nonzero `tab` takes
/// an empty body only once its payer's priority has lapsed ([`finder_priority_end`] for the scan
/// path, the dispute record's `deadline_slot` for the court path), so nobody else can burn the
/// payer's share by slashing first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabPayerProof {
    PqTab { payer: [u8; 32], nonce: [u8; 32], bump: u8 },
    PayChannel {
        owner: [u8; 32],
        vault_nonce: [u8; 32],
        vault_bump: u8,
        channel_id: [u8; 32],
        channel_bump: u8,
    },
}

impl TabPayerProof {
    pub const PQ_TAB_LEN: usize = 32 + 32 + 1;
    pub const PAY_CHANNEL_LEN: usize = 32 + 32 + 1 + 32 + 1;

    pub fn decode(body: &[u8]) -> Option<Self> {
        match body.len() {
            Self::PQ_TAB_LEN => Some(Self::PqTab {
                payer: array(body, 0),
                nonce: array(body, 32),
                bump: body[64],
            }),
            Self::PAY_CHANNEL_LEN => Some(Self::PayChannel {
                owner: array(body, 0),
                vault_nonce: array(body, 32),
                vault_bump: body[64],
                channel_id: array(body, 65),
                channel_bump: body[97],
            }),
            _ => None,
        }
    }

    #[cfg(feature = "alloc")]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::PAY_CHANNEL_LEN);
        match self {
            Self::PqTab { payer, nonce, bump } => {
                out.extend_from_slice(payer);
                out.extend_from_slice(nonce);
                out.push(*bump);
            }
            Self::PayChannel { owner, vault_nonce, vault_bump, channel_id, channel_bump } => {
                out.extend_from_slice(owner);
                out.extend_from_slice(vault_nonce);
                out.push(*vault_bump);
                out.extend_from_slice(channel_id);
                out.push(*channel_bump);
            }
        }
        out
    }

    /// The key the finder share is paid to.
    pub fn payer(&self) -> &[u8; 32] {
        match self {
            Self::PqTab { payer, .. } => payer,
            Self::PayChannel { owner, .. } => owner,
        }
    }

    /// Whether `tab` is the address this proof derives. `program_address` is the layer's
    /// `create_program_address` under the settlement program (`None` for seeds on the curve).
    pub fn derives(
        &self,
        tab: &[u8; 32],
        mut program_address: impl FnMut(&[&[u8]]) -> Option<[u8; 32]>,
    ) -> bool {
        let derived = match self {
            Self::PqTab { payer, nonce, bump } => {
                program_address(&[crate::tab_escrow::SEED_PQ_TAB, payer, nonce, &[*bump]])
            }
            Self::PayChannel { owner, vault_nonce, vault_bump, channel_id, channel_bump } => {
                program_address(&[
                    crate::pay_channel::SEED_USER_VAULT,
                    owner,
                    vault_nonce,
                    &[*vault_bump],
                ])
                .and_then(|vault| {
                    program_address(&[
                        crate::pay_channel::SEED_PAY_CHANNEL,
                        &vault,
                        channel_id,
                        &[*channel_bump],
                    ])
                })
            }
        };
        *tab != [0u8; 32] && derived == Some(*tab)
    }
}

/// Last slot at which only the payer of a receipt's nonzero `tab` may be the finder of an
/// `INSTANT_SCAN_COLUMN_SLASH`: half the challenge window after the receipt was issued.
pub const fn finder_priority_end(issued_slot: u64, challenge_window_slots: u64) -> u64 {
    issued_slot.saturating_add(challenge_window_slots / 2)
}

/// Zero-copy borrowed view of `OPEN_BOND_DISPUTE` instruction body (`0 B` heap on SBF).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenBondDisputeArgsRef<'a> {
    pub tab: [u8; 32],
    pub matrix_idx: u32,
    pub m_rows: u32,
    pub seq: u64,
    pub issued_slot: u64,
    pub fee: u64,
    pub query_root: [u8; 32],
    pub ksk_root: [u8; 32],
    pub y_root: [u8; 32],
    pub b_star_root: [u8; 32],
    /// Client Ed25519 key that signed `qauth_message(tab, seq, query_root, ksk_root, min_slot, fee)`.
    pub client_pubkey: [u8; 32],
    /// Signed client slot freshness floor (`receipt.issued_slot >= min_slot`).
    pub min_slot: u64,
    /// Present only in the deployment-bound instruction encoding (flag `0x20`).
    pub cluster_genesis: Option<[u8; 32]>,
    /// `Some` selects the `289 B` `DRGCHN/SRCPT/v2` digest and pinned worker identity gate.
    pub worker_binding: Option<WorkerReceiptBinding>,
    pub manifest: Option<ManifestProofRef<'a>>,
    pub h_manifest: Option<ManifestProofRef<'a>>,
    pub b_star_opening: Option<(u32, u32, u64, &'a [u8])>,
}

impl<'a> OpenBondDisputeArgsRef<'a> {
    pub fn decode(body: &'a [u8]) -> Option<Self> {
        Self::decode_impl(body, false)
    }

    /// Decode the bound form and return its nonzero cluster genesis separately. The caller must
    /// combine it with its own program id before verifying any signature.
    pub fn decode_in(body: &'a [u8]) -> Option<(Self, [u8; 32])> {
        let args = Self::decode_impl(body, true)?;
        let genesis = args.cluster_genesis?;
        (genesis != [0u8; 32]).then_some((args, genesis))
    }

    fn decode_impl(body: &'a [u8], allow_deployment: bool) -> Option<Self> {
        let mut r = Reader(body);
        let flags = r.u8()?;
        let allowed = if allow_deployment { 0x3f } else { 0x1f };
        if flags & !allowed != 0 || (!allow_deployment && flags & 0x20 != 0) {
            return None;
        }
        let cluster_genesis = if flags & 0x20 != 0 {
            Some(r.array()?)
        } else {
            None
        };
        let tab = if flags & 0x01 != 0 {
            r.array()?
        } else {
            [0u8; 32]
        };
        let matrix_idx = r.u32()?;
        let m_rows = r.u32()?;
        let seq = r.u64()?;
        let issued_slot = r.u64()?;
        let fee = r.u64()?;
        let query_root = r.array()?;
        let ksk_root = r.array()?;
        let y_root = r.array()?;
        let b_star_root = r.array()?;
        let client_pubkey = r.array()?;
        let min_slot = r.u64()?;
        let worker_binding = if flags & 0x10 != 0 {
            Some(WorkerReceiptBinding {
                ed448_pk: r.take(57)?.try_into().ok()?,
                mldsa44_pk_hash: r.array()?,
            })
        } else {
            None
        };
        let manifest = if flags & 0x02 != 0 {
            Some(ManifestProofRef {
                entry: ManifestEntry::read(&mut r)?,
                path_bytes: r.path_bytes(MAX_MANIFEST_DEPTH)?,
            })
        } else {
            None
        };
        let h_manifest = if flags & 0x04 != 0 {
            Some(ManifestProofRef {
                entry: ManifestEntry::read(&mut r)?,
                path_bytes: r.path_bytes(MAX_MANIFEST_DEPTH)?,
            })
        } else {
            None
        };
        let b_star_opening = if flags & 0x08 != 0 {
            let row_t = r.u32()?;
            let col_j = r.u32()?;
            let b_star_val = r.u64()?;
            let path = r.path_bytes(30)?;
            Some((row_t, col_j, b_star_val, path))
        } else {
            None
        };
        r.0.is_empty().then_some(Self {
            tab,
            matrix_idx,
            m_rows,
            seq,
            issued_slot,
            fee,
            query_root,
            ksk_root,
            y_root,
            b_star_root,
            client_pubkey,
            min_slot,
            cluster_genesis,
            worker_binding,
            manifest,
            h_manifest,
            b_star_opening,
        })
    }

    pub fn into_receipt(&self, worker: [u8; 32], model_id: u64) -> StreamReceipt {
        StreamReceipt {
            tab: self.tab,
            worker,
            model_id,
            matrix_idx: self.matrix_idx,
            m_rows: self.m_rows,
            seq: self.seq,
            issued_slot: self.issued_slot,
            query_root: self.query_root,
            ksk_root: self.ksk_root,
            y_root: self.y_root,
            b_star_root: self.b_star_root,
            fee: self.fee,
        }
    }

    pub fn receipt_digest(&self, worker: [u8; 32], model_id: u64, h: Hashv) -> [u8; 32] {
        let receipt = self.into_receipt(worker, model_id);
        match self.worker_binding {
            Some(binding) => WorkerStreamReceiptBody::from_dispute_receipt(&receipt, binding).digest(h),
            None => receipt.digest(h),
        }
    }

    pub fn receipt_digest_in(
        &self,
        worker: [u8; 32],
        model_id: u64,
        h: Hashv,
        deployment: &DeploymentDomain,
    ) -> [u8; 32] {
        let receipt = self.into_receipt(worker, model_id);
        match self.worker_binding {
            Some(binding) => WorkerStreamReceiptBody::from_dispute_receipt(&receipt, binding)
                .digest_in(h, deployment),
            None => receipt.digest_in(h, deployment),
        }
    }

    pub fn qauth_message_in(
        &self,
        deployment: &DeploymentDomain,
    ) -> [u8; QAUTH_DEPLOYMENT_MESSAGE_LEN] {
        qauth_message_in(
            deployment,
            &self.tab,
            self.seq,
            &self.query_root,
            &self.ksk_root,
            self.min_slot,
            self.fee,
        )
    }

    pub fn qauth_message(&self) -> [u8; QAUTH_MESSAGE_LEN] {
        qauth_message(
            &self.tab,
            self.seq,
            &self.query_root,
            &self.ksk_root,
            self.min_slot,
            self.fee,
        )
    }
}

/// Owned host builder for `OPEN_BOND_DISPUTE`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenBondDisputeArgs {
    pub receipt: StreamReceipt,
    pub client_pubkey: [u8; 32],
    pub min_slot: u64,
    /// `Some` encodes and digests this dispute as a live worker `DRGCHN/SRCPT/v2` receipt.
    pub worker_binding: Option<WorkerReceiptBinding>,
    pub manifest: Option<ManifestProof>,
    pub h_manifest: Option<ManifestProof>,
    pub b_star_opening: Option<(u32, u32, u64, Vec<u8>)>,
}

#[cfg(feature = "alloc")]
impl OpenBondDisputeArgs {
    /// Convert a live `289 B` worker receipt body into the exact instruction arguments the court
    /// verifies. `operator` is the bonded Solana owner looked up from its `OperatorNodeIdentity`.
    #[allow(clippy::too_many_arguments)]
    pub fn from_worker_receipt(
        worker: WorkerStreamReceiptBody,
        operator: [u8; 32],
        client_pubkey: [u8; 32],
        min_slot: u64,
        manifest: Option<ManifestProof>,
        h_manifest: Option<ManifestProof>,
        b_star_opening: Option<(u32, u32, u64, Vec<u8>)>,
    ) -> Self {
        Self {
            receipt: worker.to_dispute_receipt(operator),
            client_pubkey,
            min_slot,
            worker_binding: Some(worker.binding()),
            manifest,
            h_manifest,
            b_star_opening,
        }
    }

    pub fn receipt_digest(&self, h: Hashv) -> [u8; 32] {
        match self.worker_binding {
            Some(binding) => WorkerStreamReceiptBody::from_dispute_receipt(&self.receipt, binding).digest(h),
            None => self.receipt.digest(h),
        }
    }

    pub fn receipt_digest_in(&self, h: Hashv, deployment: &DeploymentDomain) -> [u8; 32] {
        match self.worker_binding {
            Some(binding) => WorkerStreamReceiptBody::from_dispute_receipt(&self.receipt, binding)
                .digest_in(h, deployment),
            None => self.receipt.digest_in(h, deployment),
        }
    }

    pub fn qauth_message_in(
        &self,
        deployment: &DeploymentDomain,
    ) -> [u8; QAUTH_DEPLOYMENT_MESSAGE_LEN] {
        qauth_message_in(
            deployment,
            &self.receipt.tab,
            self.receipt.seq,
            &self.receipt.query_root,
            &self.receipt.ksk_root,
            self.min_slot,
            self.receipt.fee,
        )
    }

    pub fn qauth_message(&self) -> [u8; QAUTH_MESSAGE_LEN] {
        qauth_message(
            &self.receipt.tab,
            self.receipt.seq,
            &self.receipt.query_root,
            &self.receipt.ksk_root,
            self.min_slot,
            self.receipt.fee,
        )
    }

    pub fn encode(&self) -> Vec<u8> {
        self.encode_inner(None)
    }

    /// Encode with flag `0x20` and a nonzero cluster genesis immediately after the flags.
    pub fn encode_in(&self, cluster_genesis: &[u8; 32]) -> Option<Vec<u8>> {
        if cluster_genesis == &[0u8; 32] {
            return None;
        }
        Some(self.encode_inner(Some(*cluster_genesis)))
    }

    fn encode_inner(&self, cluster_genesis: Option<[u8; 32]>) -> Vec<u8> {
        let mut flags = 0u8;
        if self.receipt.tab != [0u8; 32] {
            flags |= 0x01;
        }
        if self.manifest.is_some() {
            flags |= 0x02;
        }
        if self.h_manifest.is_some() {
            flags |= 0x04;
        }
        if let Some((_, _, _, ref p)) = self.b_star_opening {
            assert_eq!(p.len() % 32, 0);
            flags |= 0x08;
        }
        if self.worker_binding.is_some() {
            flags |= 0x10;
        }
        if cluster_genesis.is_some() {
            flags |= 0x20;
        }
        let mut out = alloc::vec![ix::OPEN_BOND_DISPUTE, flags];
        if let Some(genesis) = cluster_genesis {
            out.extend_from_slice(&genesis);
        }
        if self.receipt.tab != [0u8; 32] {
            out.extend_from_slice(&self.receipt.tab);
        }
        out.extend_from_slice(&self.receipt.matrix_idx.to_le_bytes());
        out.extend_from_slice(&self.receipt.m_rows.to_le_bytes());
        out.extend_from_slice(&self.receipt.seq.to_le_bytes());
        out.extend_from_slice(&self.receipt.issued_slot.to_le_bytes());
        out.extend_from_slice(&self.receipt.fee.to_le_bytes());
        out.extend_from_slice(&self.receipt.query_root);
        out.extend_from_slice(&self.receipt.ksk_root);
        out.extend_from_slice(&self.receipt.y_root);
        out.extend_from_slice(&self.receipt.b_star_root);
        out.extend_from_slice(&self.client_pubkey);
        out.extend_from_slice(&self.min_slot.to_le_bytes());
        if let Some(binding) = self.worker_binding {
            out.extend_from_slice(&binding.ed448_pk);
            out.extend_from_slice(&binding.mldsa44_pk_hash);
        }
        if let Some(ref m) = self.manifest {
            out.extend_from_slice(&m.entry.encode());
            write_path(&mut out, &m.path);
        }
        if let Some(ref hm) = self.h_manifest {
            out.extend_from_slice(&hm.entry.encode());
            write_path(&mut out, &hm.path);
        }
        if let Some((row_t, col_j, b_star_val, ref path_bytes)) = self.b_star_opening {
            out.extend_from_slice(&row_t.to_le_bytes());
            out.extend_from_slice(&col_j.to_le_bytes());
            out.extend_from_slice(&b_star_val.to_le_bytes());
            out.push((path_bytes.len() / 32) as u8);
            out.extend_from_slice(path_bytes);
        }
        out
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

/// Host helper verifying `Ed25519SigVerify` instruction data against `crate::ed25519_strict::strict_point`.
#[cfg(feature = "alloc")]
pub fn ed25519_ix_covers(data: &[u8], expected: &[(&[u8; 32], &[u8])]) -> bool {
    ed25519_ix_covers_with(data, expected, crate::ed25519_strict::strict_point)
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
    fn model_manifest_401_matrices_verifies_in_9_siblings_and_rejects_tamper() {
        let entries: Vec<ManifestEntry> = (0..401u32)
            .map(|i| ManifestEntry {
                matrix_idx: i,
                dim_k: [5120u32, 6144, 10240, 17408][(i as usize) % 4],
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
    }

    #[test]
    fn stream_receipt_qauth_and_open_bond_dispute_codec_roundtrip() {
        let receipt = StreamReceipt {
            tab: [0xC1; 32],
            worker: [0x11; 32],
            model_id: 42,
            matrix_idx: 3,
            m_rows: 4,
            seq: 9,
            issued_slot: 1005,
            query_root: [0x21; 32],
            ksk_root: [0x31; 32],
            y_root: [0x41; 32],
            b_star_root: [0x51; 32],
            fee: 10_000,
        };
        assert_eq!(StreamReceipt::decode(&receipt.encode()), Some(receipt));
        assert!(receipt
            .verify_client_acceptance(&[0x21; 32], &[0x31; 32], 1000, 1008, 10)
            .is_ok());
        // Backdated issued_slot < min_slot MUST fail.
        assert!(receipt
            .verify_client_acceptance(&[0x21; 32], &[0x31; 32], 1006, 1008, 10)
            .is_err());
        // Substituted query_root MUST fail.
        assert!(receipt
            .verify_client_acceptance(&[0x22; 32], &[0x31; 32], 1000, 1008, 10)
            .is_err());
        // Duplicated y_root == b_star_root MUST fail.
        let mut dup = receipt;
        dup.b_star_root = dup.y_root;
        assert!(dup
            .verify_client_acceptance(&[0x21; 32], &[0x31; 32], 1000, 1008, 10)
            .is_err());

        let args = OpenBondDisputeArgs {
            receipt,
            client_pubkey: [0x77; 32],
            min_slot: 1000,
            worker_binding: None,
            manifest: None,
            h_manifest: None,
            b_star_opening: Some((3, 17, 12345, alloc::vec![0xAB; 64])),
        };
        let enc = args.encode();
        assert_eq!(enc[0], ix::OPEN_BOND_DISPUTE);
        let dec = OpenBondDisputeArgsRef::decode(&enc[1..]).unwrap();
        assert_eq!(dec.into_receipt(receipt.worker, receipt.model_id), receipt);
        assert_eq!(dec.client_pubkey, [0x77; 32]);
        assert_eq!(dec.min_slot, 1000);
        assert_eq!(dec.qauth_message(), args.qauth_message());
        assert_eq!(dec.b_star_opening, Some((3, 17, 12345, &[0xAB; 64][..])));

        let binding = WorkerReceiptBinding {
            ed448_pk: [0x91; 57],
            mldsa44_pk_hash: [0xA1; 32],
        };
        let worker = WorkerStreamReceiptBody::from_dispute_receipt(&receipt, binding);
        assert_eq!(WorkerStreamReceiptBody::LEN, 289);
        assert_eq!(WorkerStreamReceiptBody::decode(&worker.encode()), Some(worker));
        assert_eq!(worker.to_dispute_receipt(receipt.worker), receipt);
        let worker_args = OpenBondDisputeArgs::from_worker_receipt(
            worker,
            receipt.worker,
            args.client_pubkey,
            args.min_slot,
            args.manifest.clone(),
            args.h_manifest.clone(),
            args.b_star_opening.clone(),
        );
        let worker_enc = worker_args.encode();
        let worker_dec = OpenBondDisputeArgsRef::decode(&worker_enc[1..]).unwrap();
        assert_eq!(worker_dec.worker_binding, Some(binding));
        assert_eq!(worker_args.receipt_digest(sha256), worker.digest(sha256));
        assert_eq!(
            worker_dec.receipt_digest(receipt.worker, receipt.model_id, sha256),
            worker.digest(sha256)
        );
        assert_ne!(worker_args.receipt_digest(sha256), args.receipt_digest(sha256));
        assert!(OpenBondDisputeArgsRef::decode(&worker_enc[1..worker_enc.len() - 1]).is_none());

        let domain_a = DeploymentDomain::new([0xA1; 32], [0xA2; 32]);
        let domain_b = DeploymentDomain::new([0xB1; 32], [0xA2; 32]);
        assert_ne!(args.receipt_digest(sha256), args.receipt_digest_in(sha256, &domain_a));
        assert_ne!(
            args.receipt_digest_in(sha256, &domain_a),
            args.receipt_digest_in(sha256, &domain_b)
        );
        assert_ne!(args.qauth_message().to_vec(), args.qauth_message_in(&domain_a).to_vec());
        assert_ne!(args.qauth_message_in(&domain_a), args.qauth_message_in(&domain_b));
        let bound_enc = args.encode_in(&domain_a.cluster_genesis).unwrap();
        assert_eq!(bound_enc[1] & 0x20, 0x20);
        assert!(OpenBondDisputeArgsRef::decode(&bound_enc[1..]).is_none());
        let (bound_dec, genesis) = OpenBondDisputeArgsRef::decode_in(&bound_enc[1..]).unwrap();
        assert_eq!(genesis, domain_a.cluster_genesis);
        assert_eq!(bound_dec.into_receipt(receipt.worker, receipt.model_id), receipt);
        assert_eq!(bound_dec.qauth_message_in(&domain_a), args.qauth_message_in(&domain_a));
        assert_eq!(
            bound_dec.receipt_digest_in(receipt.worker, receipt.model_id, sha256, &domain_a),
            args.receipt_digest_in(sha256, &domain_a)
        );
        assert!(args.encode_in(&[0; 32]).is_none());
    }
}
