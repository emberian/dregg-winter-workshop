// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Off-chain side of a `DRGCHN01` channel: the user's and worker's per-prompt
//! exchange, and the weight-holding watcher that turns a response which fails
//! the user's `Settled` check into a `PTJ1` dispute.
//!
//! Per prompt the worker returns `Y`, the wrap witness and a signature over a
//! receipt of the projection. The user checks the signature and the roots, runs
//! the zero-weight `Settled` check, and only then appends the receipt to its
//! MMR and has its [`StateSigner`] sign the new cumulative state. The worker
//! countersigns and serves nothing further until it has been paid, so either
//! side can lose at most one prompt.
//!
//! # What the watcher learns
//!
//! A user holding no weights knows which row of a response is wrong but not
//! which column. It hands a watcher the signed receipt, that row of `B`, that
//! row of `Y` and two Merkle proofs. `B` is the ciphertext the worker already
//! received. With [`crate::inference::ThinClientHint`] rows it is an LWE
//! ciphertext under a secret that never leaves the user, so recovering the
//! plaintext means breaking that LWE instance. A dispute publishes the row on
//! chain. [`crate::wan_pipeline::ZeroCustodianRlweClient`] does not give this
//! property today: its pad upload encrypts the LWE secret in a ring of degree
//! `N`, which at `N = 128` lattice reduction recovers.
//!
//! The watcher can only convict a false `Y mod Q5`. A response whose `Y` is
//! right but whose wrap witness is wrong fails `Settled`, is not paid for, and
//! is not slashable.

use crate::inference::{
    build_merkle_tree, compute_output_merkle_root, merkle_path_bytes, ptj1_dot_q5,
    sha256_matrix_node, sha256_parts, InferenceError, PTJ1_OUTPUT_DOMAIN, PTJ1_ROW_DOMAIN,
};
use crate::wan_pipeline::StageSettledVerifier;
use dreggference_wire::channel::{
    attest_message, court_width, sha256, ChannelState, DisputeArgs, DisputedReceipt, Projection,
    ReceiptMmr, ReceiptSource,
};
use dreggference_wire::pouw::{node_hash, ptq1_block_leaf_hash};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use thiserror::Error;

const GROUP: usize = 128;
const BLOCK: usize = 28;
const TILE_BYTES: usize = GROUP * (BLOCK + 1);

#[derive(Debug, Error)]
pub enum ChannelSessionError {
    #[error("response is not a valid attestation by the channel's worker")]
    BadAttestation,
    #[error("response does not commit to the request and output received")]
    WrongStatement,
    #[error("fee {fee} exceeds the agreed {max}")]
    FeeTooHigh { fee: u64, max: u64 },
    #[error("row {} failed the Settled check", .0.row)]
    Unsettled(Box<Evidence>),
    #[error("state signer refused: {0}")]
    Signer(String),
    #[error("the previous response has not been paid for")]
    AwaitingPayment,
    #[error("acknowledgement does not pay for the outstanding response: {0}")]
    BadAcknowledgement(&'static str),
    #[error("evidence is malformed: {0}")]
    BadEvidence(&'static str),
    #[error("every cell of the row is correct")]
    NoFalseCell,
    #[error("inference: {0}")]
    Inference(#[from] InferenceError),
}

/// Whatever holds the channel user's key. An autonomous caller should use one
/// that enforces its own limits, such as keygate's channel signer, whose
/// signed message is [`ChannelState::message`].
pub trait StateSigner {
    fn public_key(&self) -> [u8; 32];
    fn sign_state(
        &mut self,
        channel: &[u8; 32],
        state: &ChannelState,
        delta_fee: u64,
    ) -> Result<[u8; 64], String>;
}

/// A key held in this process.
pub struct LocalSigner(pub SigningKey);

impl StateSigner for LocalSigner {
    fn public_key(&self) -> [u8; 32] {
        self.0.verifying_key().to_bytes()
    }

    fn sign_state(
        &mut self,
        channel: &[u8; 32],
        state: &ChannelState,
        _delta_fee: u64,
    ) -> Result<[u8; 64], String> {
        Ok(self.0.sign(&state.message(channel)).to_bytes())
    }
}

/// The worker's answer to prompt `seq`.
#[derive(Clone, Debug)]
pub struct AttestedResponse {
    pub seq: u64,
    pub projection: Projection,
    pub fee: u64,
    pub aux_tag: [u8; 32],
    pub y_q5: Vec<u64>,
    pub z_wrap: Vec<i64>,
    pub attestation: [u8; 64],
}

/// The user's payment: a signed state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Acknowledgement {
    pub state: ChannelState,
    pub user_signature: [u8; 64],
}

/// A state both parties have signed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoSigned {
    pub state: ChannelState,
    pub user_signature: [u8; 64],
    pub worker_signature: [u8; 64],
}

/// What a user gives a watcher about a response that failed `Settled`.
#[derive(Clone, Debug)]
pub struct Evidence {
    pub channel: [u8; 32],
    pub seq: u64,
    /// The signed receipt: flat, or one layer of a layered pass.
    pub receipt: DisputedReceipt,
    pub attestation: [u8; 64],
    pub row: u32,
    pub row_b: Vec<u8>,
    pub row_path: Vec<[u8; 32]>,
    pub row_y: Vec<u64>,
    /// Siblings closing the contiguous range of this row's output leaves.
    pub row_y_path: Vec<[u8; 32]>,
}

impl Evidence {
    /// Cut the evidence for `row` out of a projection's whole `B` and `Y`.
    pub fn for_row(
        channel: [u8; 32],
        seq: u64,
        receipt: DisputedReceipt,
        attestation: [u8; 64],
        b_i40: &[u8],
        y_q5: &[u64],
        row: usize,
    ) -> Result<Self, ChannelSessionError> {
        let p = receipt.projection();
        let (m, n) = (p.m as usize, p.n as usize);
        if row >= m || n == 0 || !b_i40.len().is_multiple_of(m) || y_q5.len() != m * n {
            return Err(ChannelSessionError::BadEvidence("shape"));
        }
        let width = b_i40.len() / m;
        let rows: Vec<_> = b_i40
            .chunks_exact(width)
            .enumerate()
            .map(|(i, r)| row_leaf(i as u32, r))
            .collect();
        let outputs: Vec<_> = y_q5
            .iter()
            .enumerate()
            .map(|(i, &v)| output_leaf((i / n) as u32, (i % n) as u32, v))
            .collect();
        let row_levels = build_merkle_tree(&rows, sha256_matrix_node);
        let output_levels = build_merkle_tree(&outputs, sha256_matrix_node);
        let row_path = merkle_path_bytes(&row_levels, row)
            .chunks_exact(32)
            .map(|c| c.try_into().expect("32"))
            .collect();
        Ok(Self {
            channel,
            seq,
            receipt,
            attestation,
            row: row as u32,
            row_b: b_i40[row * width..(row + 1) * width].to_vec(),
            row_path,
            row_y: y_q5[row * n..(row + 1) * n].to_vec(),
            row_y_path: range_proof(&output_levels, row * n, (row + 1) * n),
        })
    }
}

fn row_leaf(row: u32, bytes: &[u8]) -> [u8; 32] {
    sha256_parts(&[PTJ1_ROW_DOMAIN, &row.to_le_bytes(), bytes])
}

/// Root of `m` equal-width ciphertext rows, for any model width.
fn rows_root(b_i40: &[u8], m: usize) -> Option<[u8; 32]> {
    if m == 0 || b_i40.is_empty() || !b_i40.len().is_multiple_of(m) {
        return None;
    }
    let leaves: Vec<_> = b_i40
        .chunks_exact(b_i40.len() / m)
        .enumerate()
        .map(|(i, r)| row_leaf(i as u32, r))
        .collect();
    Some(build_merkle_tree(&leaves, sha256_matrix_node).last()?[0])
}

fn output_leaf(row: u32, col: u32, value: u64) -> [u8; 32] {
    sha256_parts(&[
        PTJ1_OUTPUT_DOMAIN,
        &row.to_le_bytes(),
        &col.to_le_bytes(),
        &value.to_le_bytes(),
    ])
}

fn tree_depth(leaves: usize) -> usize {
    leaves.next_power_of_two().trailing_zeros() as usize
}

/// Siblings that close the leaf range `[lo, hi)` up to the root.
fn range_proof(levels: &[Vec<[u8; 32]>], mut lo: usize, mut hi: usize) -> Vec<[u8; 32]> {
    let mut proof = Vec::new();
    for level in &levels[..levels.len() - 1] {
        if lo % 2 == 1 {
            proof.push(level[lo - 1]);
        }
        if hi % 2 == 1 {
            proof.push(level[hi]);
        }
        lo /= 2;
        hi = hi.div_ceil(2);
    }
    proof
}

/// Root implied by `leaves` at `[lo, lo + len)` and a [`range_proof`], with the
/// sibling path of every leaf in the range.
struct Range {
    root: [u8; 32],
    /// Per level: the first index and the nodes known there.
    levels: Vec<(usize, Vec<[u8; 32]>)>,
}

impl Range {
    fn close(
        leaves: Vec<[u8; 32]>,
        mut lo: usize,
        depth: usize,
        proof: &[[u8; 32]],
    ) -> Option<Self> {
        let mut nodes = leaves;
        let mut proof = proof.iter();
        let mut levels = Vec::with_capacity(depth);
        for _ in 0..depth {
            if lo % 2 == 1 {
                nodes.insert(0, *proof.next()?);
                lo -= 1;
            }
            if nodes.len() % 2 == 1 {
                nodes.push(*proof.next()?);
            }
            let parents = nodes
                .chunks_exact(2)
                .map(|p| sha256_matrix_node(&p[0], &p[1]))
                .collect();
            levels.push((lo, std::mem::replace(&mut nodes, parents)));
            lo /= 2;
        }
        (proof.next().is_none() && nodes.len() == 1 && lo == 0).then(|| Self {
            root: nodes[0],
            levels,
        })
    }

    fn path(&self, index: usize) -> Vec<[u8; 32]> {
        self.levels
            .iter()
            .enumerate()
            .map(|(d, (lo, nodes))| nodes[((index >> d) ^ 1) - lo])
            .collect()
    }
}

/// The paying side.
pub struct UserChannel<S> {
    channel: [u8; 32],
    worker: [u8; 32],
    model_id: u64,
    max_fee: u64,
    signer: S,
    last: ChannelState,
    mmr: ReceiptMmr,
}

impl<S: StateSigner> UserChannel<S> {
    pub fn new(
        channel: [u8; 32],
        worker: [u8; 32],
        model_id: u64,
        max_fee: u64,
        signer: S,
    ) -> Self {
        Self {
            channel,
            worker,
            model_id,
            max_fee,
            signer,
            last: ChannelState {
                seq: 0,
                cum_fee: 0,
                settled_mmr_root: [0; 32],
                receipt_leaf: [0; 32],
            },
            mmr: ReceiptMmr::default(),
        }
    }

    /// Sequence number of the next prompt.
    pub fn next_seq(&self) -> u64 {
        self.last.seq + 1
    }

    pub fn last_state(&self) -> &ChannelState {
        &self.last
    }

    pub fn receipts(&self) -> &ReceiptMmr {
        &self.mmr
    }

    pub fn signer(&self) -> &S {
        &self.signer
    }

    /// Check the response to the `m_rows`-row request `b_i40` and pay for it.
    /// Nothing is signed unless every check passes; call this before
    /// unmasking the output.
    pub fn accept(
        &mut self,
        b_i40: &[u8],
        verifier: &StageSettledVerifier,
        response: &AttestedResponse,
    ) -> Result<Acknowledgement, ChannelSessionError> {
        let p = &response.projection;
        let leaf = dreggference_wire::channel::flat_receipt_leaf(
            sha256,
            p,
            response.fee,
            &response.aux_tag,
        );
        let message = attest_message(&self.channel, response.seq, &leaf);
        verify(&self.worker, &message, &response.attestation)
            .ok_or(ChannelSessionError::BadAttestation)?;
        let n = verifier.n_cols;
        let m = p.m as usize;
        if response.seq != self.next_seq()
            || p.model_id != self.model_id
            || p.n as usize != n
            || response.y_q5.len() != m * n
            || rows_root(b_i40, m) != Some(p.prompt_root)
            || compute_output_merkle_root(&response.y_q5, n) != p.response_root
        {
            return Err(ChannelSessionError::WrongStatement);
        }
        if response.fee > self.max_fee {
            return Err(ChannelSessionError::FeeTooHigh {
                fee: response.fee,
                max: self.max_fee,
            });
        }
        if let Err(row) = verifier.verify_handoff(b_i40, &response.y_q5, &response.z_wrap, m) {
            let receipt = DisputedReceipt::Flat {
                projection: *p,
                fee: response.fee,
                aux_tag: response.aux_tag,
            };
            return Err(ChannelSessionError::Unsettled(Box::new(Evidence::for_row(
                self.channel,
                response.seq,
                receipt,
                response.attestation,
                b_i40,
                &response.y_q5,
                row,
            )?)));
        }
        let mut mmr = self.mmr.clone();
        mmr.push(sha256, &leaf);
        let state = ChannelState {
            seq: response.seq,
            cum_fee: self
                .last
                .cum_fee
                .checked_add(response.fee)
                .ok_or(ChannelSessionError::WrongStatement)?,
            settled_mmr_root: mmr.root(sha256),
            receipt_leaf: leaf,
        };
        let user_signature = self
            .signer
            .sign_state(&self.channel, &state, response.fee)
            .map_err(ChannelSessionError::Signer)?;
        self.mmr = mmr;
        self.last = state;
        Ok(Acknowledgement {
            state,
            user_signature,
        })
    }
}

fn verify(key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> Option<()> {
    VerifyingKey::from_bytes(key)
        .ok()?
        .verify_strict(message, &Signature::from_bytes(signature))
        .ok()
}

/// The serving side.
pub struct WorkerChannel {
    channel: [u8; 32],
    user: [u8; 32],
    model_id: u64,
    deposit_cap: u64,
    key: SigningKey,
    paid: Option<CoSigned>,
    owed: Option<(u64, u64, [u8; 32])>,
    mmr: ReceiptMmr,
}

impl WorkerChannel {
    pub fn new(
        channel: [u8; 32],
        user: [u8; 32],
        model_id: u64,
        deposit_cap: u64,
        key: SigningKey,
    ) -> Self {
        Self {
            channel,
            user,
            model_id,
            deposit_cap,
            key,
            paid: None,
            owed: None,
            mmr: ReceiptMmr::default(),
        }
    }

    /// The newest state both have signed: what the worker settles on chain.
    pub fn latest(&self) -> Option<&CoSigned> {
        self.paid.as_ref()
    }

    pub fn receipts(&self) -> &ReceiptMmr {
        &self.mmr
    }

    /// Sign a receipt for an evaluated prompt.
    pub fn attest(
        &mut self,
        seq: u64,
        b_i40: &[u8],
        y_q5: Vec<u64>,
        z_wrap: Vec<i64>,
        n_cols: usize,
        fee: u64,
    ) -> Result<AttestedResponse, ChannelSessionError> {
        if self.owed.is_some() {
            return Err(ChannelSessionError::AwaitingPayment);
        }
        let (paid_seq, paid_fee) = self.paid.map_or((0, 0), |p| (p.state.seq, p.state.cum_fee));
        if seq <= paid_seq
            || paid_fee
                .checked_add(fee)
                .is_none_or(|total| total > self.deposit_cap)
            || n_cols == 0
            || y_q5.is_empty()
            || !y_q5.len().is_multiple_of(n_cols)
        {
            return Err(ChannelSessionError::WrongStatement);
        }
        let m = y_q5.len() / n_cols;
        let projection = Projection {
            model_id: self.model_id,
            m: m as u32,
            n: n_cols as u32,
            prompt_root: rows_root(b_i40, m).ok_or(ChannelSessionError::WrongStatement)?,
            response_root: compute_output_merkle_root(&y_q5, n_cols),
        };
        let aux_tag = [0; 32];
        let leaf =
            dreggference_wire::channel::flat_receipt_leaf(sha256, &projection, fee, &aux_tag);
        let attestation = self
            .key
            .sign(&attest_message(&self.channel, seq, &leaf))
            .to_bytes();
        self.owed = Some((seq, fee, leaf));
        Ok(AttestedResponse {
            seq,
            projection,
            fee,
            aux_tag,
            y_q5,
            z_wrap,
            attestation,
        })
    }

    /// Accept payment for the outstanding response and countersign.
    pub fn countersign(&mut self, ack: &Acknowledgement) -> Result<CoSigned, ChannelSessionError> {
        let bad = ChannelSessionError::BadAcknowledgement;
        let (seq, fee, leaf) = self.owed.ok_or(bad("nothing is owed"))?;
        let paid_fee = self.paid.map_or(0, |p| p.state.cum_fee);
        let mut mmr = self.mmr.clone();
        mmr.push(sha256, &leaf);
        let expected = ChannelState {
            seq,
            cum_fee: paid_fee + fee,
            settled_mmr_root: mmr.root(sha256),
            receipt_leaf: leaf,
        };
        if ack.state != expected {
            return Err(bad("state differs from the worker's own"));
        }
        let message = expected.message(&self.channel);
        verify(&self.user, &message, &ack.user_signature).ok_or(bad("user signature"))?;
        let signed = CoSigned {
            state: expected,
            user_signature: ack.user_signature,
            worker_signature: self.key.sign(&message).to_bytes(),
        };
        self.mmr = mmr;
        self.owed = None;
        self.paid = Some(signed);
        Ok(signed)
    }
}

/// Everything needed to open and win a `PTJ1` case for one false cell.
#[derive(Clone, Debug)]
pub struct Conviction {
    pub row: u32,
    pub col: u32,
    pub claimed: u64,
    pub actual: u64,
    pub dispute: DisputeArgs,
    /// The signed attestation message and signature for the Ed25519
    /// precompile instruction that precedes the dispute.
    pub attest_message: Vec<u8>,
    pub attestation: [u8; 64],
    /// `K / 128` records of `tile || path`, imported one per court `op 3`.
    pub column_witness: Vec<u8>,
    pub column_record_len: usize,
    /// The court `op 4` witness: row, claimed value, row path, output path.
    pub resolve_witness: Vec<u8>,
}

/// Holds a registered model's `PTQ1_0` tiles, for any width the court judges.
pub struct ColumnWatcher {
    k: usize,
    n: usize,
    tiles: Vec<u8>,
    tree: Vec<Vec<[u8; 32]>>,
}

impl ColumnWatcher {
    /// `tiles` are `(k / 128) * (n / 128)` tiles in row-major order.
    pub fn new(k: u32, n: u32, tiles: Vec<u8>) -> Result<Self, ChannelSessionError> {
        let (k, n) = (k as usize, n as usize);
        let bad = ChannelSessionError::BadEvidence;
        if !court_width(k as u32) || n == 0 || !n.is_multiple_of(GROUP) {
            return Err(bad("unsupported model shape"));
        }
        let columns = n / GROUP;
        if tiles.len() != k / GROUP * columns * TILE_BYTES {
            return Err(bad("wrong tile byte length"));
        }
        let leaves: Vec<_> = tiles
            .chunks_exact(TILE_BYTES)
            .enumerate()
            .map(|(i, tile)| {
                let (blocks, scales) = tile.split_at(GROUP * BLOCK);
                let q: Vec<_> = scales.iter().map(|&v| v as i8).collect();
                ptq1_block_leaf_hash(i / columns, i % columns, blocks, &q)
            })
            .collect();
        let tree = build_merkle_tree(&leaves, node_hash);
        Ok(Self { k, n, tiles, tree })
    }

    /// The model root to compare with the registered `ptq1_merkle_root`.
    pub fn weight_root(&self) -> [u8; 32] {
        self.tree.last().expect("root")[0]
    }

    fn column(&self, col: usize) -> Vec<u8> {
        let columns = self.n / GROUP;
        let (bj, c) = (col / GROUP, col % GROUP);
        let mut out = Vec::with_capacity(self.k / GROUP * (BLOCK + 1));
        for bl in 0..self.k / GROUP {
            let tile = &self.tiles[(bl * columns + bj) * TILE_BYTES..][..TILE_BYTES];
            out.extend_from_slice(&tile[c * BLOCK..(c + 1) * BLOCK]);
            out.push(tile[GROUP * BLOCK + c]);
        }
        out
    }

    /// Check evidence against the worker's signature and commitments, then
    /// find a false cell in the row.
    pub fn convict(
        &self,
        worker: &[u8; 32],
        evidence: &Evidence,
    ) -> Result<Conviction, ChannelSessionError> {
        let bad = ChannelSessionError::BadEvidence;
        let p = evidence.receipt.projection();
        let leaf = evidence.receipt.leaf(sha256).ok_or(bad("receipt"))?;
        let message = attest_message(&evidence.channel, evidence.seq, &leaf);
        verify(worker, &message, &evidence.attestation)
            .ok_or(ChannelSessionError::BadAttestation)?;
        let (m, n, t) = (p.m as usize, self.n, evidence.row as usize);
        if p.n as usize != n
            || t >= m
            || evidence.row_b.len() != 5 * self.k
            || evidence.row_y.len() != n
            || evidence.row_path.len() != tree_depth(m)
        {
            return Err(bad("shape"));
        }
        let mut node = row_leaf(evidence.row, &evidence.row_b);
        for (d, sibling) in evidence.row_path.iter().enumerate() {
            node = if (t >> d) & 1 == 0 {
                sha256_matrix_node(&node, sibling)
            } else {
                sha256_matrix_node(sibling, &node)
            };
        }
        if node != p.prompt_root {
            return Err(bad("row is not under the signed prompt root"));
        }
        let leaves = evidence
            .row_y
            .iter()
            .enumerate()
            .map(|(c, &v)| output_leaf(evidence.row, c as u32, v))
            .collect();
        let range = Range::close(leaves, t * n, tree_depth(m * n), &evidence.row_y_path)
            .filter(|r| r.root == p.response_root)
            .ok_or(bad("output row is not under the signed response root"))?;
        let (col, actual) = (0..n)
            .map(|c| (c, ptj1_dot_q5(&evidence.row_b, &self.column(c))))
            .find(|&(c, actual)| actual != evidence.row_y[c])
            .ok_or(ChannelSessionError::NoFalseCell)?;

        let columns = n / GROUP;
        let depth = self.tree.len() - 1;
        let mut column_witness = Vec::new();
        for bl in 0..self.k / GROUP {
            let index = bl * columns + col / GROUP;
            column_witness.extend_from_slice(&self.tiles[index * TILE_BYTES..][..TILE_BYTES]);
            column_witness.extend_from_slice(&merkle_path_bytes(&self.tree, index));
        }
        let claimed = evidence.row_y[col];
        let mut resolve_witness = evidence.row_b.clone();
        resolve_witness.extend_from_slice(&claimed.to_le_bytes());
        for sibling in evidence.row_path.iter().chain(&range.path(t * n + col)) {
            resolve_witness.extend_from_slice(sibling);
        }
        Ok(Conviction {
            row: evidence.row,
            col: col as u32,
            claimed,
            actual,
            dispute: DisputeArgs {
                source: ReceiptSource::Attested { seq: evidence.seq },
                receipt: evidence.receipt.clone(),
            },
            attest_message: message.to_vec(),
            attestation: evidence.attestation,
            column_witness,
            column_record_len: TILE_BYTES + 32 * depth,
            resolve_witness,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn range_proofs_close_every_row_of_odd_shapes() {
        for (m, n) in [(1usize, 128usize), (2, 128), (3, 128), (1, 384), (5, 384)] {
            let leaves: Vec<_> = (0..m * n)
                .map(|i| output_leaf((i / n) as u32, (i % n) as u32, i as u64))
                .collect();
            let tree = build_merkle_tree(&leaves, sha256_matrix_node);
            let root = tree.last().unwrap()[0];
            for t in 0..m {
                let proof = range_proof(&tree, t * n, (t + 1) * n);
                let row = leaves[t * n..(t + 1) * n].to_vec();
                let range =
                    Range::close(row.clone(), t * n, tree_depth(m * n), &proof).expect("closes");
                assert_eq!(range.root, root, "{m}x{n} row {t}");
                for index in [t * n, t * n + n / 2, (t + 1) * n - 1] {
                    let path: Vec<u8> = range.path(index).concat();
                    assert_eq!(
                        path,
                        merkle_path_bytes(&tree, index),
                        "{m}x{n} leaf {index}"
                    );
                }
                let mut wrong = row;
                wrong[1][0] ^= 1;
                let altered = Range::close(wrong, t * n, tree_depth(m * n), &proof);
                assert_ne!(altered.unwrap().root, root);
            }
        }
    }
}
