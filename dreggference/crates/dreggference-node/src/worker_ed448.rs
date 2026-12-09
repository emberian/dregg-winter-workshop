// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Off-chain frames between the client and a TCP `dark-pouw-worker`: the client's Ed448
//! [`WorkerQueryAuth`] (`QAUTH`, 291 B) and the worker's [`WorkerStreamReceipt`] (4,135 B).
//!
//! `QAUTH` signs the message of its Solana L1 counterpart in [`crate::stream_dispute`]
//! (`DRGCHN/QAUTH/v1` over the 120-byte body) with strict RFC 8032 Ed448 under the empty context.
//! The receipt body pins `SHA-256` of the worker's `ML-DSA-44` key and is signed twice over
//! `DRGCHN/SATTS/v1 || SHA-256(DRGCHN/SRCPT/v2 || body)`: with Ed448, and with `ML-DSA-44`
//! ([`dreggference_wire::pq_receipt`]). Both signatures must verify. The L1 forms
//! (`SignedStreamQueryAuth`, `SignedStreamReceipt`) use Ed25519 because the Solana
//! `Ed25519SigVerify` precompile checks them.
//!
//! # Slashing
//!
//! A receipt signature is not a fraud statement: it is made under a different message scheme, and
//! reusing it as one would be a cross-protocol signature. A worker that wants its receipts to be
//! slashable against its staked [`OperatorId`] additionally signs
//! [`WorkerStreamReceipt::commitment`], a `CorruptStreamColumn` [`FraudStatement`] whose
//! `session_id` is the receipt's [`WorkerStreamReceipt::commitment_slot`] (the channel, refined by
//! the matrix index for every matrix but the first), `round_or_step` the receipt `seq` and
//! `payload_digest` the receipt digest. That commitment is harmless while the worker never signs
//! two receipts for one slot.
//!
//! On chain the commitment is slashable only as half of an equivocation: `OPEN_ED448_FRAUD_SLASH`
//! with `purpose::EQUIVOCATION` (`dreggference-program` `ed448_slash.rs`) takes two commitments
//! to different receipts for one `(channel, matrix_idx, seq)` ([`FraudKind::allows_equivocation`]
//! admits `CorruptStreamColumn`), and [`AttestedFraudProof::for_equivocation`] builds that proof.
//! The limbs of one query (same channel and seq, one receipt per matrix) are distinct slots, not
//! an equivocation. One commitment cannot slash by itself: the single-statement `DRGCFLT1`
//! computational-fault path has no `CorruptStreamColumn` variant
//! (`dreggference_wire::ed448_slash::verify_comp_fault_witness` covers droplet strips and SCRAPE
//! parity only). A wrong column is slashed from the signed receipt itself, through
//! `INSTANT_SCAN_COLUMN_SLASH` (`scan_slash.rs`) or `OPEN_BOND_DISPUTE` and the `Dispute58` court
//! (`bond_dispute.rs`). [`WorkerStreamReceipt::to_fraud_envelope`] and
//! [`verify_stream_column_envelope`] are an off-chain attribution check: the envelope's
//! `aux_evidence` opens with the signed receipt the commitment names, followed by the fault
//! evidence. No instruction consumes that single-statement envelope.

use std::collections::{BTreeMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use dregg_id::node::OperatorId;
use dregg_id::slash::{
    FraudKind, FraudProofEnvelope, FraudStatement, StatementDeployment,
};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dreggference_wire::pq_receipt::{fraud_stmt_digest, fraud_stmt_digest_in, PqAttestation};
use dreggference_wire::receipt::{
    qauth_message, qauth_message_in, sha256, stream_attest_message, stream_attest_message_in,
    DeploymentDomain, QAUTH_DEPLOYMENT_MESSAGE_LEN, QAUTH_MESSAGE_LEN,
};

use crate::receipt_pq::ReceiptPqKey;

const COMMITMENT_SLOT_DOMAIN: &[u8] = b"DRGCHN/CSLOT/v1";

fn statement_deployment(domain: &DeploymentDomain) -> StatementDeployment {
    StatementDeployment::new(domain.program_id, domain.cluster_genesis)
}

use thiserror::Error;

/// Default bounded cache size for [`WorkerEd448Signer`] (`65_536` recent `(channel, seq)` slots).
pub const DEFAULT_SIGNER_CACHE_CAPACITY: usize = 65_536;

/// Default cap on the commitment slots a [`WorkerEd448Signer`] tracks (`262_144`; at `243 B` per
/// watermark frame, at most `~64 MB` of watermarks in a compacted journal).
pub const DEFAULT_MAX_TRACKED_SLOTS: usize = 262_144;

const JOURNAL_MAGIC: &[u8; 8] = b"DRGWSG02";
const JOURNAL_HEADER_LEN: usize = 8 + PUBLIC_KEY_LEN + 8 + 32 + 64; // 169 B
const RECORD_KIND_COMMITMENT: u8 = 1;
const RECORD_KIND_RETIRED: u8 = 2;
const JOURNAL_RECORD_PAYLOAD_LEN: usize = 1 + 32 + 8 + 8 + 32 + 32 + SIGNATURE_LEN; // 227 B
const JOURNAL_TAG_LEN: usize = 16;
const JOURNAL_RECORD_LEN: usize = JOURNAL_RECORD_PAYLOAD_LEN + JOURNAL_TAG_LEN; // 243 B

/// Shared `QAUTH` body: `channel || seq || query_root || ksk_root || min_slot || fee`.
const QAUTH_BODY_BYTES: usize = 32 + 8 + 32 + 32 + 8 + 8;
/// `QAUTH` wire size: 120-byte body, Ed448 client key at 120, signature at 177.
pub const WORKER_QAUTH_WIRE_BYTES: usize = QAUTH_BODY_BYTES + PUBLIC_KEY_LEN + SIGNATURE_LEN;
/// Domain of the worker receipt digest `SHA-256(domain || body)`.
pub const WORKER_STREAM_RECEIPT_DOMAIN: &[u8; 15] = b"DRGCHN/SRCPT/v2";
/// Worker stream receipt body size (ends with `SHA-256` of the `ML-DSA-44` key).
pub const WORKER_STREAM_RECEIPT_BODY_BYTES: usize = 32 + PUBLIC_KEY_LEN + 8 + 4 + 4 + 8 + 8 + 32 * 4 + 8 + 32;
/// Worker stream receipt wire size: body, Ed448 signature, `ML-DSA-44` key and signature.
pub const WORKER_STREAM_RECEIPT_WIRE_BYTES: usize =
    WORKER_STREAM_RECEIPT_BODY_BYTES + SIGNATURE_LEN + PqAttestation::LEN;
/// Compact wire on a connection that took the worker's `ML-DSA-44` key from `DPW_MSG_HELLO`: the full
/// wire without that key, which [`WorkerStreamReceipt::from_compact_bytes`] puts back.
pub const WORKER_STREAM_RECEIPT_COMPACT_WIRE_BYTES: usize =
    WORKER_STREAM_RECEIPT_WIRE_BYTES - MLDSA44_PK_LEN;

fn arr<const N: usize>(src: &[u8], off: usize) -> [u8; N] {
    src[off..off + N].try_into().expect("in bounds")
}

fn word(src: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(arr(src, off))
}

fn half(src: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(arr(src, off))
}

/// Client-signed pre-execution authorization of one stream query (Ed448 `DRGCHN/QAUTH/v1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerQueryAuth {
    pub channel: [u8; 32],
    pub seq: u64,
    pub query_root: [u8; 32],
    pub ksk_root: [u8; 32],
    pub min_slot: u64,
    pub fee: u64,
    pub client_pubkey: Ed448VerifyingKey,
    pub signature: Ed448Signature,
}

impl WorkerQueryAuth {
    pub fn sign(
        channel: [u8; 32],
        seq: u64,
        query_root: [u8; 32],
        ksk_root: [u8; 32],
        min_slot: u64,
        fee: u64,
        client_sk: &Ed448SigningKey,
    ) -> Self {
        let msg = qauth_message(&channel, seq, &query_root, &ksk_root, min_slot, fee);
        Self {
            channel,
            seq,
            query_root,
            ksk_root,
            min_slot,
            fee,
            client_pubkey: client_sk.verifying_key(),
            signature: client_sk.sign(&msg),
        }
    }

    pub fn message(&self) -> [u8; QAUTH_MESSAGE_LEN] {
        qauth_message(&self.channel, self.seq, &self.query_root, &self.ksk_root, self.min_slot, self.fee)
    }

    /// Sign the same authorization under `QAUTH/v2` in a verifier-pinned deployment.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_in(
        deployment: &DeploymentDomain,
        channel: [u8; 32],
        seq: u64,
        query_root: [u8; 32],
        ksk_root: [u8; 32],
        min_slot: u64,
        fee: u64,
        client_sk: &Ed448SigningKey,
    ) -> Self {
        let msg = qauth_message_in(deployment, &channel, seq, &query_root, &ksk_root, min_slot, fee);
        Self {
            channel,
            seq,
            query_root,
            ksk_root,
            min_slot,
            fee,
            client_pubkey: client_sk.verifying_key(),
            signature: client_sk.sign(&msg),
        }
    }

    pub fn message_in(&self, deployment: &DeploymentDomain) -> [u8; QAUTH_DEPLOYMENT_MESSAGE_LEN] {
        qauth_message_in(
            deployment,
            &self.channel,
            self.seq,
            &self.query_root,
            &self.ksk_root,
            self.min_slot,
            self.fee,
        )
    }

    pub fn verify_in(&self, deployment: &DeploymentDomain) -> bool {
        self.client_pubkey
            .verify_strict(&self.message_in(deployment), &self.signature)
            .is_ok()
    }

    pub fn verify(&self) -> bool {
        self.client_pubkey.verify_strict(&self.message(), &self.signature).is_ok()
    }

    pub fn to_bytes(&self) -> [u8; WORKER_QAUTH_WIRE_BYTES] {
        let mut out = [0u8; WORKER_QAUTH_WIRE_BYTES];
        out[0..32].copy_from_slice(&self.channel);
        out[32..40].copy_from_slice(&self.seq.to_le_bytes());
        out[40..72].copy_from_slice(&self.query_root);
        out[72..104].copy_from_slice(&self.ksk_root);
        out[104..112].copy_from_slice(&self.min_slot.to_le_bytes());
        out[112..120].copy_from_slice(&self.fee.to_le_bytes());
        out[120..177].copy_from_slice(self.client_pubkey.as_bytes());
        out[177..].copy_from_slice(self.signature.as_bytes());
        out
    }

    /// Decode, rejecting a wrong length and a non-canonical or small-order client key.
    pub fn from_bytes(src: &[u8]) -> Option<Self> {
        if src.len() != WORKER_QAUTH_WIRE_BYTES {
            return None;
        }
        Some(Self {
            channel: arr(src, 0),
            seq: word(src, 32),
            query_root: arr(src, 40),
            ksk_root: arr(src, 72),
            min_slot: word(src, 104),
            fee: word(src, 112),
            client_pubkey: Ed448VerifyingKey::from_bytes(arr(src, 120)).ok()?,
            signature: Ed448Signature(arr(src, 177)),
        })
    }
}

/// Worker-signed off-chain stream receipt (`DRGCHN/SRCPT/v2` + `DRGCHN/SATTS/v1`, Ed448 and `ML-DSA-44`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerStreamReceipt {
    pub channel: [u8; 32],
    pub worker: Ed448VerifyingKey,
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
    pub signature: Ed448Signature,
    /// The worker's `ML-DSA-44` key (its `SHA-256` is the last body field) and signature.
    pub pq: PqAttestation,
}

/// Why an off-chain worker receipt or its envelope is refused.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum WorkerReceiptError {
    #[error("worker Ed448 or ML-DSA-44 signature does not verify")]
    BadSignature,
    #[error("client QAUTH signature does not verify")]
    BadAuth,
    #[error("receipt does not bind the client's QAUTH")]
    AuthMismatch,
    #[error("y_root and b_star_root must be distinct and non-zero")]
    DegenerateRoots,
    #[error("b_star_root does not match the response")]
    BStarMismatch,
    #[error("issued_slot is outside the accepted window")]
    StaleSlot,
    #[error("envelope: {0:?}")]
    Envelope(dregg_id::IdError),
    #[error("envelope is not one CorruptStreamColumn statement over a signed receipt")]
    NotAReceiptCommitment,
    #[error("fraud-statement ML-DSA-44 attestation is missing, mismatched, or invalid")]
    BadFraudStatementPq,
}

impl WorkerStreamReceipt {
    pub fn body(&self) -> [u8; WORKER_STREAM_RECEIPT_BODY_BYTES] {
        let mut out = [0u8; WORKER_STREAM_RECEIPT_BODY_BYTES];
        out[0..32].copy_from_slice(&self.channel);
        out[32..89].copy_from_slice(self.worker.as_bytes());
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
        out[257..289].copy_from_slice(&self.mldsa44_pk_hash());
        out
    }

    /// The same body in the chain-independent wire crate, ready for
    /// `OpenBondDisputeArgs::from_worker_receipt` and an accepted `DRGMLJB1` job over `self.digest()`.
    pub fn court_body(&self) -> dreggference_wire::receipt::WorkerStreamReceiptBody {
        dreggference_wire::receipt::WorkerStreamReceiptBody::decode(&self.body())
            .expect("WorkerStreamReceipt::body has its canonical 289-byte length")
    }

    /// `SHA-256` of the worker's `ML-DSA-44` key, the value its operator pins on chain.
    pub fn mldsa44_pk_hash(&self) -> [u8; 32] {
        self.pq.pk_hash(sha256)
    }

    /// `SHA-256(DRGCHN/SRCPT/v2 || body)`.
    pub fn digest(&self) -> [u8; 32] {
        sha256(&[WORKER_STREAM_RECEIPT_DOMAIN, &self.body()])
    }

    pub fn digest_in(&self, deployment: &DeploymentDomain) -> [u8; 32] {
        self.court_body().digest_in(sha256, deployment)
    }

    pub fn sign_in(self, deployment: &DeploymentDomain, worker_sk: &Ed448SigningKey) -> Self {
        self.sign_with_in(deployment, worker_sk, &ReceiptPqKey::from_ed448(worker_sk))
    }

    pub fn sign_with_in(
        mut self,
        deployment: &DeploymentDomain,
        worker_sk: &Ed448SigningKey,
        pq_key: &ReceiptPqKey,
    ) -> Self {
        self.worker = worker_sk.verifying_key();
        self.pq.pk = *pq_key.pk();
        let digest = self.digest_in(deployment);
        self.signature = worker_sk.sign(&stream_attest_message_in(deployment, &digest));
        self.pq = pq_key.attest_in(deployment, &digest);
        self
    }

    /// [`Self::sign_with`] under the `ML-DSA-44` key derived from `worker_sk`.
    pub fn sign(self, worker_sk: &Ed448SigningKey) -> Self {
        self.sign_with(worker_sk, &ReceiptPqKey::from_ed448(worker_sk))
    }

    /// Fill in `worker` and the `ML-DSA-44` key, then sign `DRGCHN/SATTS/v1 || digest` with both keys.
    pub fn sign_with(mut self, worker_sk: &Ed448SigningKey, pq_key: &ReceiptPqKey) -> Self {
        self.worker = worker_sk.verifying_key();
        self.pq.pk = *pq_key.pk();
        let digest = self.digest();
        self.signature = worker_sk.sign(&stream_attest_message(&digest));
        self.pq = pq_key.attest(&digest);
        self
    }

    /// Both the Ed448 and the `ML-DSA-44` signature verify. Whether the `ML-DSA-44` key is the
    /// operator's pinned one is a separate check against [`Self::mldsa44_pk_hash`].
    pub fn verify_worker_sig(&self) -> bool {
        let digest = self.digest();
        self.worker.verify_strict(&stream_attest_message(&digest), &self.signature).is_ok()
            && self.pq.verify(&digest)
    }

    pub fn verify_worker_sig_in(&self, deployment: &DeploymentDomain) -> bool {
        let digest = self.digest_in(deployment);
        self.worker
            .verify_strict(&stream_attest_message_in(deployment, &digest), &self.signature)
            .is_ok()
            && self.pq.verify_in(deployment, &digest)
    }

    /// Client acceptance before paying or decrypting: worker signature, client `QAUTH`, the
    /// `QAUTH` binding, distinct non-zero roots, `b*` parity with the response, and slot freshness.
    pub fn verify_against_client_auth(
        &self,
        auth: &WorkerQueryAuth,
        response_b_star_root: &[u8; 32],
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), WorkerReceiptError> {
        if !self.verify_worker_sig() {
            return Err(WorkerReceiptError::BadSignature);
        }
        if !auth.verify() {
            return Err(WorkerReceiptError::BadAuth);
        }
        if (self.channel, self.seq, self.fee, self.query_root, self.ksk_root)
            != (auth.channel, auth.seq, auth.fee, auth.query_root, auth.ksk_root)
        {
            return Err(WorkerReceiptError::AuthMismatch);
        }
        if self.y_root == [0u8; 32] || self.b_star_root == [0u8; 32] || self.y_root == self.b_star_root {
            return Err(WorkerReceiptError::DegenerateRoots);
        }
        if &self.b_star_root != response_b_star_root {
            return Err(WorkerReceiptError::BStarMismatch);
        }
        if self.issued_slot < auth.min_slot
            || observed_slot > self.issued_slot.saturating_add(max_skew)
            || self.issued_slot > observed_slot.saturating_add(max_skew)
        {
            return Err(WorkerReceiptError::StaleSlot);
        }
        Ok(())
    }

    /// Deployment-bound client acceptance. Both signatures are checked in the same domain.
    pub fn verify_against_client_auth_in(
        &self,
        deployment: &DeploymentDomain,
        auth: &WorkerQueryAuth,
        response_b_star_root: &[u8; 32],
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), WorkerReceiptError> {
        if !self.verify_worker_sig_in(deployment) {
            return Err(WorkerReceiptError::BadSignature);
        }
        if !auth.verify_in(deployment) {
            return Err(WorkerReceiptError::BadAuth);
        }
        if (self.channel, self.seq, self.fee, self.query_root, self.ksk_root)
            != (auth.channel, auth.seq, auth.fee, auth.query_root, auth.ksk_root)
        {
            return Err(WorkerReceiptError::AuthMismatch);
        }
        if self.y_root == [0u8; 32] || self.b_star_root == [0u8; 32] || self.y_root == self.b_star_root {
            return Err(WorkerReceiptError::DegenerateRoots);
        }
        if &self.b_star_root != response_b_star_root {
            return Err(WorkerReceiptError::BStarMismatch);
        }
        if self.issued_slot < auth.min_slot
            || observed_slot > self.issued_slot.saturating_add(max_skew)
            || self.issued_slot > observed_slot.saturating_add(max_skew)
        {
            return Err(WorkerReceiptError::StaleSlot);
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> [u8; WORKER_STREAM_RECEIPT_WIRE_BYTES] {
        let mut out = [0u8; WORKER_STREAM_RECEIPT_WIRE_BYTES];
        out[..WORKER_STREAM_RECEIPT_BODY_BYTES].copy_from_slice(&self.body());
        let sig_end = WORKER_STREAM_RECEIPT_BODY_BYTES + SIGNATURE_LEN;
        out[WORKER_STREAM_RECEIPT_BODY_BYTES..sig_end].copy_from_slice(self.signature.as_bytes());
        self.pq.write(&mut out[sig_end..]);
        out
    }

    /// Decode, rejecting a wrong length, a non-canonical or small-order worker key, and a body
    /// whose `ML-DSA-44` key hash is not that of the attached key.
    pub fn from_bytes(src: &[u8]) -> Option<Self> {
        if src.len() != WORKER_STREAM_RECEIPT_WIRE_BYTES {
            return None;
        }
        let sig_end = WORKER_STREAM_RECEIPT_BODY_BYTES + SIGNATURE_LEN;
        let pq = PqAttestation::read(&src[sig_end..])?;
        if pq.pk_hash(sha256) != arr::<32>(src, 257) {
            return None;
        }
        Some(Self {
            channel: arr(src, 0),
            worker: Ed448VerifyingKey::from_bytes(arr(src, 32)).ok()?,
            model_id: word(src, 89),
            matrix_idx: half(src, 97),
            m_rows: half(src, 101),
            seq: word(src, 105),
            issued_slot: word(src, 113),
            query_root: arr(src, 121),
            ksk_root: arr(src, 153),
            y_root: arr(src, 185),
            b_star_root: arr(src, 217),
            fee: word(src, 249),
            signature: Ed448Signature(arr(src, WORKER_STREAM_RECEIPT_BODY_BYTES)),
            pq,
        })
    }

    /// The compact wire: [`Self::to_bytes`] without the `ML-DSA-44` key.
    pub fn to_compact_bytes(&self) -> [u8; WORKER_STREAM_RECEIPT_COMPACT_WIRE_BYTES] {
        let full = self.to_bytes();
        let sig_end = WORKER_STREAM_RECEIPT_BODY_BYTES + SIGNATURE_LEN;
        let mut out = [0u8; WORKER_STREAM_RECEIPT_COMPACT_WIRE_BYTES];
        out[..sig_end].copy_from_slice(&full[..sig_end]);
        out[sig_end..].copy_from_slice(&full[sig_end + MLDSA44_PK_LEN..]);
        out
    }

    /// Rebuild the self-contained receipt from its compact wire and the worker's `ML-DSA-44` key
    /// cached from `DPW_MSG_HELLO`, with the checks of [`Self::from_bytes`] (the body must commit to
    /// that key's hash).
    pub fn from_compact_bytes(src: &[u8], mldsa44_pk: &[u8; MLDSA44_PK_LEN]) -> Option<Self> {
        if src.len() != WORKER_STREAM_RECEIPT_COMPACT_WIRE_BYTES {
            return None;
        }
        let sig_end = WORKER_STREAM_RECEIPT_BODY_BYTES + SIGNATURE_LEN;
        let mut full = [0u8; WORKER_STREAM_RECEIPT_WIRE_BYTES];
        full[..sig_end].copy_from_slice(&src[..sig_end]);
        full[sig_end..sig_end + MLDSA44_PK_LEN].copy_from_slice(mldsa44_pk);
        full[sig_end + MLDSA44_PK_LEN..].copy_from_slice(&src[sig_end..]);
        Self::from_bytes(&full)
    }

    /// The `session_id` of this receipt's commitment: one slot per `(channel, matrix_idx)`, so
    /// the receipts a column-sharded worker signs for the limbs of one query (one per matrix,
    /// same channel and seq) are distinct slots, not an equivocation. Matrix `0` keeps the bare
    /// channel, which every commitment signed before limbs had slots of their own used.
    pub fn commitment_slot(&self) -> [u8; 32] {
        if self.matrix_idx == 0 {
            self.channel
        } else {
            sha256(&[COMMITMENT_SLOT_DOMAIN, &self.channel, &self.matrix_idx.to_le_bytes()])
        }
    }

    /// The `CorruptStreamColumn` statement committing the worker's staked operator
    /// (`OperatorId::derive(worker, pq_root)`) to this receipt at `epoch`.
    pub fn commitment(&self, epoch: u64, pq_root: &[u8; 32]) -> FraudStatement {
        FraudStatement {
            kind: FraudKind::CorruptStreamColumn,
            epoch,
            session_id: self.commitment_slot(),
            round_or_step: self.seq,
            accused_operator: OperatorId::derive(&self.worker, pq_root),
            payload_digest: self.digest(),
        }
    }

    pub fn commitment_in(
        &self,
        deployment: &DeploymentDomain,
        epoch: u64,
        pq_root: &[u8; 32],
    ) -> FraudStatement {
        FraudStatement {
            payload_digest: self.digest_in(deployment),
            ..self.commitment(epoch, pq_root)
        }
    }

    pub(crate) fn sign_commitment_in(
        &self,
        deployment: &DeploymentDomain,
        worker_sk: &Ed448SigningKey,
        epoch: u64,
        pq_root: &[u8; 32],
    ) -> Ed448Signature {
        self.commitment_in(deployment, epoch, pq_root)
            .sign_in(&statement_deployment(deployment), worker_sk)
    }

    /// The worker's slashable commitment signature over [`Self::commitment`].
    ///
    /// Restricted to `pub(crate)` so all external and engine callers MUST sign through
    /// [`WorkerEd448Signer::sign_commitment`], guaranteeing idempotent retries and preventing
    /// self-equivocation across changing `issued_slot` or `y_root`.
    pub(crate) fn sign_commitment(
        &self,
        worker_sk: &Ed448SigningKey,
        epoch: u64,
        pq_root: &[u8; 32],
    ) -> Ed448Signature {
        self.commitment(epoch, pq_root).sign(worker_sk)
    }

    /// The off-chain attribution envelope for this receipt's worker: `stmt_a` is its commitment
    /// and `aux_evidence` is the signed receipt followed by `fault_evidence`. No on-chain
    /// instruction takes it; see the module docs for the paths that slash.
    pub fn to_fraud_envelope(
        &self,
        epoch: u64,
        pq_root: [u8; 32],
        commitment_sig: Ed448Signature,
        fault_evidence: &[u8],
    ) -> FraudProofEnvelope {
        let mut aux_evidence = self.to_bytes().to_vec();
        aux_evidence.extend_from_slice(fault_evidence);
        FraudProofEnvelope {
            accused_pk: self.worker,
            pq_root,
            stmt_a: self.commitment(epoch, &pq_root),
            sig_a: commitment_sig,
            equivocation_b: None,
            aux_evidence,
        }
    }

    pub fn to_fraud_envelope_in(
        &self,
        deployment: &DeploymentDomain,
        epoch: u64,
        pq_root: [u8; 32],
        commitment_sig: Ed448Signature,
        fault_evidence: &[u8],
    ) -> FraudProofEnvelope {
        let mut aux_evidence = self.to_bytes().to_vec();
        aux_evidence.extend_from_slice(fault_evidence);
        FraudProofEnvelope {
            accused_pk: self.worker,
            pq_root,
            stmt_a: self.commitment_in(deployment, epoch, &pq_root),
            sig_a: commitment_sig,
            equivocation_b: None,
            aux_evidence,
        }
    }
}

/// Check a `CorruptStreamColumn` envelope's attribution off chain: it verifies, and its
/// `aux_evidence` opens with a worker-signed receipt by the accused key that `stmt_a` commits to.
/// Returns the receipt and the remaining fault evidence. The column itself is judged from the
/// receipt by `INSTANT_SCAN_COLUMN_SLASH` or the `Dispute58` court, never from this envelope.
pub fn verify_stream_column_envelope(
    env: &FraudProofEnvelope,
) -> Result<(WorkerStreamReceipt, &[u8]), WorkerReceiptError> {
    env.verify().map_err(WorkerReceiptError::Envelope)?;
    if env.stmt_a.kind != FraudKind::CorruptStreamColumn || env.equivocation_b.is_some() {
        return Err(WorkerReceiptError::NotAReceiptCommitment);
    }
    let (head, rest) = env
        .aux_evidence
        .split_at_checked(WORKER_STREAM_RECEIPT_WIRE_BYTES)
        .ok_or(WorkerReceiptError::NotAReceiptCommitment)?;
    let receipt = WorkerStreamReceipt::from_bytes(head).ok_or(WorkerReceiptError::NotAReceiptCommitment)?;
    if !receipt.verify_worker_sig() {
        return Err(WorkerReceiptError::BadSignature);
    }
    if receipt.worker != env.accused_pk || receipt.commitment(env.stmt_a.epoch, &env.pq_root) != env.stmt_a {
        return Err(WorkerReceiptError::NotAReceiptCommitment);
    }
    Ok((receipt, rest))
}

/// Deployment-bound form of [`verify_stream_column_envelope`].
pub fn verify_stream_column_envelope_in<'a>(
    deployment: &DeploymentDomain,
    env: &'a FraudProofEnvelope,
) -> Result<(WorkerStreamReceipt, &'a [u8]), WorkerReceiptError> {
    env.verify_in(&statement_deployment(deployment))
        .map_err(WorkerReceiptError::Envelope)?;
    if env.stmt_a.kind != FraudKind::CorruptStreamColumn || env.equivocation_b.is_some() {
        return Err(WorkerReceiptError::NotAReceiptCommitment);
    }
    let (head, rest) = env
        .aux_evidence
        .split_at_checked(WORKER_STREAM_RECEIPT_WIRE_BYTES)
        .ok_or(WorkerReceiptError::NotAReceiptCommitment)?;
    let receipt = WorkerStreamReceipt::from_bytes(head).ok_or(WorkerReceiptError::NotAReceiptCommitment)?;
    if !receipt.verify_worker_sig_in(deployment) {
        return Err(WorkerReceiptError::BadSignature);
    }
    if receipt.worker != env.accused_pk
        || receipt.commitment_in(deployment, env.stmt_a.epoch, &env.pq_root) != env.stmt_a
    {
        return Err(WorkerReceiptError::NotAReceiptCommitment);
    }
    Ok((receipt, rest))
}

/// A self-contained stream fraud proof with the `DRGMLJF1` attestation of every statement.
/// [`Self::for_equivocation`] carries two and is what `OPEN_ED448_FRAUD_SLASH` slashes;
/// [`Self::for_column`] carries one and is an off-chain attribution bundle only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttestedFraudProof {
    pub envelope: FraudProofEnvelope,
    pub pq_a: PqAttestation,
    pub pq_b: Option<PqAttestation>,
}

impl AttestedFraudProof {
    pub fn for_column(
        receipt: &WorkerStreamReceipt,
        epoch: u64,
        pq_root: [u8; 32],
        commitment_sig: Ed448Signature,
        commitment_pq: PqAttestation,
        fault_evidence: &[u8],
    ) -> Self {
        Self {
            envelope: receipt.to_fraud_envelope(epoch, pq_root, commitment_sig, fault_evidence),
            pq_a: commitment_pq,
            pq_b: None,
        }
    }

    pub fn for_column_in(
        deployment: &DeploymentDomain,
        receipt: &WorkerStreamReceipt,
        epoch: u64,
        pq_root: [u8; 32],
        commitment_sig: Ed448Signature,
        commitment_pq: PqAttestation,
        fault_evidence: &[u8],
    ) -> Self {
        Self {
            envelope: receipt.to_fraud_envelope_in(
                deployment,
                epoch,
                pq_root,
                commitment_sig,
                fault_evidence,
            ),
            pq_a: commitment_pq,
            pq_b: None,
        }
    }

    /// Retain two conflicting signed receipts as an equivocation proof. Each tuple is
    /// `(receipt, Ed448 commitment signature, ML-DSA-44 statement attestation)`.
    pub fn for_equivocation(
        epoch: u64,
        pq_root: [u8; 32],
        a: (&WorkerStreamReceipt, Ed448Signature, PqAttestation),
        b: (&WorkerStreamReceipt, Ed448Signature, PqAttestation),
    ) -> Self {
        let (rc_a, sig_a, pq_a) = a;
        let (rc_b, sig_b, pq_b) = b;
        let stmt_a = rc_a.commitment(epoch, &pq_root);
        let stmt_b = rc_b.commitment(epoch, &pq_root);
        let mut aux_evidence = Vec::with_capacity(2 * WORKER_STREAM_RECEIPT_WIRE_BYTES);
        aux_evidence.extend_from_slice(&rc_a.to_bytes());
        aux_evidence.extend_from_slice(&rc_b.to_bytes());
        Self {
            envelope: FraudProofEnvelope {
                accused_pk: rc_a.worker,
                pq_root,
                stmt_a,
                sig_a,
                equivocation_b: Some((stmt_b, sig_b)),
                aux_evidence,
            },
            pq_a,
            pq_b: Some(pq_b),
        }
    }

    pub fn for_equivocation_in(
        deployment: &DeploymentDomain,
        epoch: u64,
        pq_root: [u8; 32],
        a: (&WorkerStreamReceipt, Ed448Signature, PqAttestation),
        b: (&WorkerStreamReceipt, Ed448Signature, PqAttestation),
    ) -> Self {
        let (rc_a, sig_a, pq_a) = a;
        let (rc_b, sig_b, pq_b) = b;
        let stmt_a = rc_a.commitment_in(deployment, epoch, &pq_root);
        let stmt_b = rc_b.commitment_in(deployment, epoch, &pq_root);
        let mut aux_evidence = Vec::with_capacity(2 * WORKER_STREAM_RECEIPT_WIRE_BYTES);
        aux_evidence.extend_from_slice(&rc_a.to_bytes());
        aux_evidence.extend_from_slice(&rc_b.to_bytes());
        Self {
            envelope: FraudProofEnvelope {
                accused_pk: rc_a.worker,
                pq_root,
                stmt_a,
                sig_a,
                equivocation_b: Some((stmt_b, sig_b)),
                aux_evidence,
            },
            pq_a,
            pq_b: Some(pq_b),
        }
    }

    /// Verify the classical envelope, each statement's PQ attestation, and the signed receipt(s)
    /// whose keys must be reused by those attestations. No attestation can float free of its receipt.
    pub fn verify(&self) -> Result<(), WorkerReceiptError> {
        self.verify_inner(None)
    }

    pub fn verify_in(&self, deployment: &DeploymentDomain) -> Result<(), WorkerReceiptError> {
        self.verify_inner(Some(deployment))
    }

    fn verify_inner(
        &self,
        deployment: Option<&DeploymentDomain>,
    ) -> Result<(), WorkerReceiptError> {
        let pq_a_ok = match deployment {
            Some(domain) => self.pq_a.verify_fraud_statement_in(
                domain,
                &fraud_stmt_digest_in(sha256, domain, &self.envelope.stmt_a.to_bytes()),
            ),
            None => self
                .pq_a
                .verify_fraud_statement(&fraud_stmt_digest(sha256, &self.envelope.stmt_a.to_bytes())),
        };
        if !pq_a_ok {
            return Err(WorkerReceiptError::BadFraudStatementPq);
        }
        match (&self.envelope.equivocation_b, self.pq_b) {
            (None, None) => {
                let (receipt, _) = match deployment {
                    Some(domain) => verify_stream_column_envelope_in(domain, &self.envelope)?,
                    None => verify_stream_column_envelope(&self.envelope)?,
                };
                if receipt.pq.pk != self.pq_a.pk {
                    return Err(WorkerReceiptError::BadFraudStatementPq);
                }
            }
            (Some((stmt_b, _)), Some(pq_b)) => {
                match deployment {
                    Some(domain) => self
                        .envelope
                        .verify_in(&statement_deployment(domain))
                        .map_err(WorkerReceiptError::Envelope)?,
                    None => self.envelope.verify().map_err(WorkerReceiptError::Envelope)?,
                }
                let pq_b_ok = match deployment {
                    Some(domain) => pq_b.verify_fraud_statement_in(
                        domain,
                        &fraud_stmt_digest_in(sha256, domain, &stmt_b.to_bytes()),
                    ),
                    None => pq_b.verify_fraud_statement(&fraud_stmt_digest(sha256, &stmt_b.to_bytes())),
                };
                if self.envelope.stmt_a.kind != FraudKind::CorruptStreamColumn
                    || pq_b.pk != self.pq_a.pk
                    || !pq_b_ok
                {
                    return Err(WorkerReceiptError::BadFraudStatementPq);
                }
                let (a_raw, b_raw) = self
                    .envelope
                    .aux_evidence
                    .split_at_checked(WORKER_STREAM_RECEIPT_WIRE_BYTES)
                    .ok_or(WorkerReceiptError::NotAReceiptCommitment)?;
                if b_raw.len() != WORKER_STREAM_RECEIPT_WIRE_BYTES {
                    return Err(WorkerReceiptError::NotAReceiptCommitment);
                }
                let rc_a = WorkerStreamReceipt::from_bytes(a_raw)
                    .ok_or(WorkerReceiptError::NotAReceiptCommitment)?;
                let rc_b = WorkerStreamReceipt::from_bytes(b_raw)
                    .ok_or(WorkerReceiptError::NotAReceiptCommitment)?;
                let (sigs_ok, commitment_a, commitment_b) = match deployment {
                    Some(domain) => (
                        rc_a.verify_worker_sig_in(domain) && rc_b.verify_worker_sig_in(domain),
                        rc_a.commitment_in(domain, self.envelope.stmt_a.epoch, &self.envelope.pq_root),
                        rc_b.commitment_in(domain, stmt_b.epoch, &self.envelope.pq_root),
                    ),
                    None => (
                        rc_a.verify_worker_sig() && rc_b.verify_worker_sig(),
                        rc_a.commitment(self.envelope.stmt_a.epoch, &self.envelope.pq_root),
                        rc_b.commitment(stmt_b.epoch, &self.envelope.pq_root),
                    ),
                };
                if !sigs_ok
                    || rc_a.worker != self.envelope.accused_pk
                    || rc_b.worker != self.envelope.accused_pk
                    || commitment_a != self.envelope.stmt_a
                    || commitment_b != *stmt_b
                    || rc_a.pq.pk != self.pq_a.pk
                    || rc_b.pq.pk != pq_b.pk
                {
                    return Err(WorkerReceiptError::NotAReceiptCommitment);
                }
            }
            _ => return Err(WorkerReceiptError::BadFraudStatementPq),
        }
        Ok(())
    }
}
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum WorkerSignerError {
    #[error("receipt worker key does not match this signer")]
    WorkerKeyMismatch,
    #[error("refusing to equivocate on (channel, seq={seq})")]
    EquivocationRefused { channel: [u8; 32], seq: u64 },
    #[error("slot (channel, seq={seq}) was already retired through seq {retired_through}")]
    SlotRetired {
        channel: [u8; 32],
        seq: u64,
        retired_through: u64,
    },
    #[error("signer cache capacity must be >= 1")]
    ZeroCapacity,
    #[error("commitment journal I/O error: {0}")]
    Io(String),
    #[error("commitment journal is already exclusively locked by another signer process")]
    JournalLocked,
    #[error("corrupt or mismatched commitment journal")]
    CorruptJournal,
    #[error("Ed448 persistent signer is not configured on this worker")]
    SignerNotConfigured,
    /// A commitment on a slot the signer does not track yet, while it already tracks
    /// [`WorkerEd448Signer::max_tracked_slots`] slots. Nothing was signed.
    #[error("refusing a new commitment slot: {tracked} slots tracked, cap {max}")]
    TrackedSlotsFull {
        channel: [u8; 32],
        tracked: usize,
        max: usize,
    },
    /// The signer refused a statement outside its signing policy.
    #[error("signer refused: {0}")]
    Refused(String),
    /// The out-of-process signer could not be reached or answered malformed.
    #[error("signer transport: {0}")]
    Transport(String),
}

/// Cached commitment record for one `(channel, seq)` slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedCommitmentRecord {
    pub issued_slot: u64,
    pub y_root: [u8; 32],
    pub payload_digest: [u8; 32],
    pub signature: [u8; SIGNATURE_LEN],
}

fn journal_record_tag(payload: &[u8; JOURNAL_RECORD_PAYLOAD_LEN]) -> [u8; JOURNAL_TAG_LEN] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGWSG01/rec");
    h.update(payload);
    let mut tag = [0u8; JOURNAL_TAG_LEN];
    tag.copy_from_slice(&h.finalize().as_bytes()[..JOURNAL_TAG_LEN]);
    tag
}

fn encode_commitment_frame(
    channel: &[u8; 32],
    seq: u64,
    rec: &SignedCommitmentRecord,
) -> [u8; JOURNAL_RECORD_LEN] {
    let mut payload = [0u8; JOURNAL_RECORD_PAYLOAD_LEN];
    payload[0] = RECORD_KIND_COMMITMENT;
    payload[1..33].copy_from_slice(channel);
    payload[33..41].copy_from_slice(&seq.to_le_bytes());
    payload[41..49].copy_from_slice(&rec.issued_slot.to_le_bytes());
    payload[49..81].copy_from_slice(&rec.y_root);
    payload[81..113].copy_from_slice(&rec.payload_digest);
    payload[113..227].copy_from_slice(&rec.signature);
    let tag = journal_record_tag(&payload);
    let mut frame = [0u8; JOURNAL_RECORD_LEN];
    frame[..JOURNAL_RECORD_PAYLOAD_LEN].copy_from_slice(&payload);
    frame[JOURNAL_RECORD_PAYLOAD_LEN..].copy_from_slice(&tag);
    frame
}

fn encode_retired_frame(channel: &[u8; 32], retired_through: u64) -> [u8; JOURNAL_RECORD_LEN] {
    let mut payload = [0u8; JOURNAL_RECORD_PAYLOAD_LEN];
    payload[0] = RECORD_KIND_RETIRED;
    payload[1..33].copy_from_slice(channel);
    payload[33..41].copy_from_slice(&retired_through.to_le_bytes());
    let tag = journal_record_tag(&payload);
    let mut frame = [0u8; JOURNAL_RECORD_LEN];
    frame[..JOURNAL_RECORD_PAYLOAD_LEN].copy_from_slice(&payload);
    frame[JOURNAL_RECORD_PAYLOAD_LEN..].copy_from_slice(&tag);
    frame
}

#[cfg(unix)]
fn try_flock_exclusive(file: &File) -> Result<(), WorkerSignerError> {
    use std::os::unix::io::AsRawFd;
    let rc = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
    if rc == 0 {
        return Ok(());
    }
    let err = std::io::Error::last_os_error();
    if err.kind() == std::io::ErrorKind::WouldBlock
        || err.raw_os_error() == Some(libc::EWOULDBLOCK)
        || err.raw_os_error() == Some(libc::EAGAIN)
    {
        Err(WorkerSignerError::JournalLocked)
    } else {
        Err(WorkerSignerError::Io(err.to_string()))
    }
}

#[cfg(not(unix))]
fn try_flock_exclusive(_file: &File) -> Result<(), WorkerSignerError> {
    Ok(())
}

fn compact_tmp_path(path: &Path) -> PathBuf {
    let mut os = path.as_os_str().to_os_string();
    os.push(".compact.tmp");
    PathBuf::from(os)
}

fn remove_file_checked(path: &Path) -> Result<(), WorkerSignerError> {
    match std::fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(WorkerSignerError::Io(e.to_string())),
    }
}

#[cfg(unix)]
fn fsync_parent_dir(path: &Path) -> Result<(), WorkerSignerError> {
    let parent = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let dir = File::open(parent).map_err(|e| WorkerSignerError::Io(e.to_string()))?;
    dir.sync_all()
        .map_err(|e| WorkerSignerError::Io(e.to_string()))
}

#[cfg(not(unix))]
fn fsync_parent_dir(_path: &Path) -> Result<(), WorkerSignerError> {
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct JournalFrontier {
    per_channel_max_seq: BTreeMap<[u8; 32], u64>,
    per_channel_retired: BTreeMap<[u8; 32], u64>,
    global_max_seq: u64,
    entry_count: usize,
}

/// Bounded and optionally crash-persistent idempotent signing guard for worker
/// `CorruptStreamColumn` (`DRGSLSH1`) commitments.
///
/// Tracks `(channel, seq) -> (issued_slot, y_root, payload_digest, signature)` so:
/// - Identical retries for the same `(channel, seq)` return the cached `[u8; 114]` signature
///   without re-signing.
/// - Any retry whose `y_root`, `issued_slot`, or `payload_digest` differs from the previously
///   signed commitment is refused (`Err(WorkerSignerError::EquivocationRefused)`), preventing
///   retry-induced self-equivocation across Solana slot ticks or non-deterministic rebuilds.
/// - When bounded cache capacity is reached, the least-recently-used `(channel, seq)` entry is
///   evicted (a cached retry refreshes its recency), independent of its numeric sequence. Its
///   channel's `retired_through` watermark advances monotonically so evicted slots can never be
///   re-signed. Retirement watermarks are intentionally retained across compaction: discarding one
///   would reopen slots whose signatures are no longer in the bounded cache.
///
/// # Bounded slot table
///
/// Watermarks are never dropped per channel, not even after the channel's dispute window. The
/// on-chain equivocation slash has no deadline: `check_equivocation_pair` needs only matching
/// `(kind, epoch, session_id, round_or_step, accused_operator)` and the job reads no receipt slot.
/// And a channel address can come back: a `DRGTAB01` escrow lives at `[SEED_PQ_TAB, payer, nonce]`
/// and is closed when it expires, so its payer can reopen the same address and ask for an old
/// `seq` again. A forgotten watermark would let the worker sign a second commitment for that
/// slot, which the payer could pair with the first.
///
/// What is bounded is the number of tracked slots (slots with a watermark or a cached record):
/// at most [`Self::max_tracked_slots`] (default [`DEFAULT_MAX_TRACKED_SLOTS`]). A commitment on a
/// new slot past the cap is refused with [`WorkerSignerError::TrackedSlotsFull`] before anything
/// is signed; tracked slots keep being served, and refused, exactly as before. Eviction only moves
/// a tracked slot from the cache to the watermark table, so a journal compacted under the cap
/// holds at most `max_tracked_slots` watermark frames and `max_entries` commitment frames. A
/// journal replayed from beyond the cap keeps every watermark and admits no new slot. The journal
/// header binds the key and the epoch, and statements of two epochs never pair, so a journal for
/// a new epoch or a rotated key starts with an empty table.
pub struct WorkerEd448Signer {
    sk: Ed448SigningKey,
    pq_key: ReceiptPqKey,
    vk: Ed448VerifyingKey,
    epoch: u64,
    pq_root: [u8; 32],
    deployment: Option<DeploymentDomain>,
    max_entries: usize,
    records: BTreeMap<([u8; 32], u64), SignedCommitmentRecord>,
    evict_order: VecDeque<([u8; 32], u64)>,
    retired_through: BTreeMap<[u8; 32], u64>,
    /// Cached records per commitment slot, so a slot stays tracked while any record is cached.
    record_slots: BTreeMap<[u8; 32], usize>,
    max_tracked_slots: usize,
    journal: Option<File>,
    /// Sticky failure after a torn append: no further signature may escape until reopening the
    /// durable prefix, even if the in-memory record cache still contains an earlier signature.
    journal_broken: bool,
}

impl WorkerEd448Signer {
    /// Create an in-memory guarded signer with [`DEFAULT_SIGNER_CACHE_CAPACITY`].
    pub fn new(sk: Ed448SigningKey, epoch: u64, pq_root: [u8; 32]) -> Self {
        Self::with_capacity(sk, epoch, pq_root, DEFAULT_SIGNER_CACHE_CAPACITY)
            .expect("default capacity > 0")
    }

    /// Create an in-memory signer whose receipt, commitment, and PQ signatures bind `deployment`.
    pub fn new_in(
        deployment: DeploymentDomain,
        sk: Ed448SigningKey,
        epoch: u64,
        pq_root: [u8; 32],
    ) -> Self {
        Self::with_capacity_in(deployment, sk, epoch, pq_root, DEFAULT_SIGNER_CACHE_CAPACITY)
            .expect("default capacity > 0")
    }

    /// Create an in-memory guarded signer with explicit bounded cache capacity `max_entries >= 1`.
    pub fn with_capacity(
        sk: Ed448SigningKey,
        epoch: u64,
        pq_root: [u8; 32],
        max_entries: usize,
    ) -> Result<Self, WorkerSignerError> {
        Self::with_capacity_domain(None, sk, epoch, pq_root, max_entries)
    }

    pub fn with_capacity_in(
        deployment: DeploymentDomain,
        sk: Ed448SigningKey,
        epoch: u64,
        pq_root: [u8; 32],
        max_entries: usize,
    ) -> Result<Self, WorkerSignerError> {
        Self::with_capacity_domain(Some(deployment), sk, epoch, pq_root, max_entries)
    }

    fn with_capacity_domain(
        deployment: Option<DeploymentDomain>,
        sk: Ed448SigningKey,
        epoch: u64,
        pq_root: [u8; 32],
        max_entries: usize,
    ) -> Result<Self, WorkerSignerError> {
        if max_entries == 0 {
            return Err(WorkerSignerError::ZeroCapacity);
        }
        let vk = sk.verifying_key();
        Ok(Self {
            pq_key: ReceiptPqKey::from_ed448(&sk),
            sk,
            vk,
            epoch,
            pq_root,
            deployment,
            max_entries,
            records: BTreeMap::new(),
            evict_order: VecDeque::new(),
            retired_through: BTreeMap::new(),
            record_slots: BTreeMap::new(),
            max_tracked_slots: DEFAULT_MAX_TRACKED_SLOTS,
            journal: None,
            journal_broken: false,
        })
    }

    /// Open (or create) a crash-persistent append-only commitment journal at `path`, acquiring an
    /// exclusive non-blocking OS file lock (`flock`) on the open handle so two processes can never
    /// share a signing journal and self-equivocate, replaying all previously signed `(channel, seq)`
    /// records and retired watermarks, and compacting duplicate or retired entries on reload.
    pub fn open_persistent(
        sk: Ed448SigningKey,
        epoch: u64,
        pq_root: [u8; 32],
        path: impl AsRef<Path>,
        max_entries: usize,
    ) -> Result<Self, WorkerSignerError> {
        Self::open_persistent_domain(None, sk, epoch, pq_root, path, max_entries)
    }

    /// Open a persistent signer whose journal and all signatures bind `deployment`.
    pub fn open_persistent_in(
        deployment: DeploymentDomain,
        sk: Ed448SigningKey,
        epoch: u64,
        pq_root: [u8; 32],
        path: impl AsRef<Path>,
        max_entries: usize,
    ) -> Result<Self, WorkerSignerError> {
        Self::open_persistent_domain(Some(deployment), sk, epoch, pq_root, path, max_entries)
    }

    fn open_persistent_domain(
        deployment: Option<DeploymentDomain>,
        sk: Ed448SigningKey,
        epoch: u64,
        pq_root: [u8; 32],
        path: impl AsRef<Path>,
        max_entries: usize,
    ) -> Result<Self, WorkerSignerError> {
        if max_entries == 0 {
            return Err(WorkerSignerError::ZeroCapacity);
        }
        let path = path.as_ref();
        let vk = sk.verifying_key();
        let mut file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)
            .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
        // Acquire exclusive non-blocking OS lock BEFORE reading or mutating any bytes.
        try_flock_exclusive(&file)?;

        let mut expected_hdr = [0u8; JOURNAL_HEADER_LEN];
        expected_hdr[..8].copy_from_slice(JOURNAL_MAGIC);
        expected_hdr[8..8 + PUBLIC_KEY_LEN].copy_from_slice(vk.as_bytes());
        expected_hdr[8 + PUBLIC_KEY_LEN..8 + PUBLIC_KEY_LEN + 8]
            .copy_from_slice(&epoch.to_le_bytes());
        expected_hdr[8 + PUBLIC_KEY_LEN + 8..8 + PUBLIC_KEY_LEN + 8 + 32]
            .copy_from_slice(&pq_root);
        let (program_id, cluster_genesis) = deployment
            .map(|domain| (domain.program_id, domain.cluster_genesis))
            .unwrap_or(([0u8; 32], [0u8; 32]));
        expected_hdr[8 + PUBLIC_KEY_LEN + 8 + 32..8 + PUBLIC_KEY_LEN + 8 + 64]
            .copy_from_slice(&program_id);
        expected_hdr[8 + PUBLIC_KEY_LEN + 8 + 64..].copy_from_slice(&cluster_genesis);

        // Recover cleanly if a prior process crashed mid-compaction after syncing `.compact.tmp`.
        // Only promote `.compact.tmp` if the live journal is empty/corrupt OR `.compact.tmp`'s
        // frontier dominates the live journal on every channel, sequence, and retired watermark.
        let tmp_path = compact_tmp_path(path);
        if tmp_path.exists() {
            let mut live_raw = Vec::new();
            file.seek(SeekFrom::Start(0))
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
            file.read_to_end(&mut live_raw)
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
            let live_frontier = if live_raw.is_empty() {
                None
            } else {
                Self::parse_journal_frontier(&live_raw, &expected_hdr)
            };
            let tmp_frontier = std::fs::read(&tmp_path).ok().and_then(|b| {
                Self::parse_journal_frontier(&b, &expected_hdr).map(|f| (b, f))
            });
            if let Some((tmp_bytes, tmp_f)) = tmp_frontier {
                let promote = match &live_frontier {
                    None => true,
                    Some(live_f) => Self::frontier_dominates(&tmp_f, live_f),
                };
                if promote {
                    file.seek(SeekFrom::Start(0))
                        .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                    file.write_all(&tmp_bytes)
                        .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                    file.set_len(tmp_bytes.len() as u64)
                        .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                    file.sync_data()
                        .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                }
            }
            remove_file_checked(&tmp_path)?;
            fsync_parent_dir(path)?;
        }

        let file_len = file
            .metadata()
            .map_err(|e| WorkerSignerError::Io(e.to_string()))?
            .len() as usize;

        let mut signer = Self {
            pq_key: ReceiptPqKey::from_ed448(&sk),
            sk,
            vk,
            epoch,
            pq_root,
            deployment,
            max_entries,
            records: BTreeMap::new(),
            evict_order: VecDeque::new(),
            retired_through: BTreeMap::new(),
            record_slots: BTreeMap::new(),
            max_tracked_slots: DEFAULT_MAX_TRACKED_SLOTS,
            journal: None,
            journal_broken: false,
        };

        if file_len == 0 {
            file.seek(SeekFrom::Start(0))
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
            file.write_all(&expected_hdr)
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
            file.sync_data()
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
            fsync_parent_dir(path)?;
        } else {
            let mut raw = Vec::with_capacity(file_len);
            file.seek(SeekFrom::Start(0))
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
            file.read_to_end(&mut raw)
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
            if raw.len() < JOURNAL_HEADER_LEN || raw[..JOURNAL_HEADER_LEN] != expected_hdr {
                return Err(WorkerSignerError::CorruptJournal);
            }

            // A crash may leave a partial record, or a complete record whose tag was never fully
            // persisted. Only the final record may be discarded; corruption anywhere earlier is
            // still fatal because those commitments may already have reached a client.
            let complete_len = JOURNAL_HEADER_LEN
                + (raw.len() - JOURNAL_HEADER_LEN) / JOURNAL_RECORD_LEN * JOURNAL_RECORD_LEN;
            let mut valid_len = complete_len;
            if complete_len > JOURNAL_HEADER_LEN {
                let last = &raw[complete_len - JOURNAL_RECORD_LEN..complete_len];
                let payload: &[u8; JOURNAL_RECORD_PAYLOAD_LEN] =
                    last[..JOURNAL_RECORD_PAYLOAD_LEN].try_into().unwrap();
                if last[JOURNAL_RECORD_PAYLOAD_LEN..] != journal_record_tag(payload) {
                    valid_len -= JOURNAL_RECORD_LEN;
                }
            }
            if valid_len != raw.len() {
                file.set_len(valid_len as u64)
                    .and_then(|()| file.sync_data())
                    .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                raw.truncate(valid_len);
            }
            let raw_record_count = (raw.len() - JOURNAL_HEADER_LEN) / JOURNAL_RECORD_LEN;
            let mut needs_compact = false;
            for chunk in raw[JOURNAL_HEADER_LEN..].chunks_exact(JOURNAL_RECORD_LEN) {
                let payload: &[u8; JOURNAL_RECORD_PAYLOAD_LEN] =
                    chunk[..JOURNAL_RECORD_PAYLOAD_LEN].try_into().unwrap();
                let tag = &chunk[JOURNAL_RECORD_PAYLOAD_LEN..];
                if tag != journal_record_tag(payload) {
                    return Err(WorkerSignerError::CorruptJournal);
                }
                let kind = payload[0];
                let channel: [u8; 32] = arr(payload, 1);
                let seq = word(payload, 33);
                match kind {
                    RECORD_KIND_COMMITMENT => {
                        let rec = SignedCommitmentRecord {
                            issued_slot: word(payload, 41),
                            y_root: arr(payload, 49),
                            payload_digest: arr(payload, 81),
                            signature: arr(payload, 113),
                        };
                        if let Some(&retired) = signer.retired_through.get(&channel) {
                            if seq <= retired {
                                needs_compact = true;
                                continue;
                            }
                        }
                        if let Some(prev) = signer.records.get(&(channel, seq)) {
                            if *prev != rec {
                                return Err(WorkerSignerError::CorruptJournal);
                            }
                            needs_compact = true;
                            continue;
                        }
                        let evicted = signer.insert_record(channel, seq, rec);
                        if evicted {
                            needs_compact = true;
                        }
                    }
                    RECORD_KIND_RETIRED => {
                        let entry = signer.retired_through.entry(channel).or_insert(0);
                        if seq > *entry {
                            *entry = seq;
                        } else {
                            needs_compact = true;
                        }
                        // Drop any cached entries now at or below the retired watermark.
                        let retired_keys: Vec<([u8; 32], u64)> = signer
                            .records
                            .keys()
                            .copied()
                            .filter(|&(c, s)| c == channel && s <= seq)
                            .collect();
                        for (c, s) in retired_keys {
                            signer.forget_record(&(c, s));
                            signer.remove_lru_key(&(c, s));
                            needs_compact = true;
                        }
                    }
                    _ => return Err(WorkerSignerError::CorruptJournal),
                }
            }

            let compact_record_count = signer.retired_through.len() + signer.records.len();
            if needs_compact || raw_record_count > compact_record_count {
                // Build compacted image (retired watermarks + active records) and write crash-safely
                // in place on the locked inode so the OS `flock` stays bound to the exact same inode.
                let mut compacted =
                    Vec::with_capacity(JOURNAL_HEADER_LEN + compact_record_count * JOURNAL_RECORD_LEN);
                compacted.extend_from_slice(&expected_hdr);
                for (&ch, &retired_seq) in &signer.retired_through {
                    compacted.extend_from_slice(&encode_retired_frame(&ch, retired_seq));
                }
                for &(ch, seq) in &signer.evict_order {
                    let rec = signer
                        .records
                        .get(&(ch, seq))
                        .expect("every LRU key has an active commitment record");
                    compacted.extend_from_slice(&encode_commitment_frame(&ch, seq, rec));
                }
                {
                    let mut tmp = OpenOptions::new()
                        .create(true)
                        .write(true)
                        .truncate(true)
                        .open(&tmp_path)
                        .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                    tmp.write_all(&compacted)
                        .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                    tmp.sync_data()
                        .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                }
                fsync_parent_dir(path)?;
                file.seek(SeekFrom::Start(0))
                    .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                file.write_all(&compacted)
                    .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                file.set_len(compacted.len() as u64)
                    .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                file.sync_data()
                    .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
                remove_file_checked(&tmp_path)?;
                fsync_parent_dir(path)?;
            }
            file.seek(SeekFrom::End(0))
                .map_err(|e| WorkerSignerError::Io(e.to_string()))?;
        }

        signer.journal = Some(file);
        Ok(signer)
    }

    fn parse_journal_frontier(
        raw: &[u8],
        expected_hdr: &[u8; JOURNAL_HEADER_LEN],
    ) -> Option<JournalFrontier> {
        if raw.len() < JOURNAL_HEADER_LEN
            || (raw.len() - JOURNAL_HEADER_LEN) % JOURNAL_RECORD_LEN != 0
            || &raw[..JOURNAL_HEADER_LEN] != expected_hdr
        {
            return None;
        }
        let mut seen_commitments: BTreeMap<([u8; 32], u64), SignedCommitmentRecord> =
            BTreeMap::new();
        let mut per_channel_max_seq: BTreeMap<[u8; 32], u64> = BTreeMap::new();
        let mut per_channel_retired: BTreeMap<[u8; 32], u64> = BTreeMap::new();
        let mut global_max_seq = 0u64;

        for chunk in raw[JOURNAL_HEADER_LEN..].chunks_exact(JOURNAL_RECORD_LEN) {
            let payload: &[u8; JOURNAL_RECORD_PAYLOAD_LEN] =
                chunk[..JOURNAL_RECORD_PAYLOAD_LEN].try_into().unwrap();
            let tag = &chunk[JOURNAL_RECORD_PAYLOAD_LEN..];
            if tag != journal_record_tag(payload) {
                return None;
            }
            let kind = payload[0];
            let channel: [u8; 32] = arr(payload, 1);
            let seq = word(payload, 33);
            match kind {
                RECORD_KIND_COMMITMENT => {
                    let rec = SignedCommitmentRecord {
                        issued_slot: word(payload, 41),
                        y_root: arr(payload, 49),
                        payload_digest: arr(payload, 81),
                        signature: arr(payload, 113),
                    };
                    if let Some(prev) = seen_commitments.get(&(channel, seq)) {
                        if *prev != rec {
                            return None;
                        }
                    } else {
                        seen_commitments.insert((channel, seq), rec);
                    }
                    let max_e = per_channel_max_seq.entry(channel).or_insert(0);
                    if seq > *max_e {
                        *max_e = seq;
                    }
                    if seq > global_max_seq {
                        global_max_seq = seq;
                    }
                }
                RECORD_KIND_RETIRED => {
                    let ret_e = per_channel_retired.entry(channel).or_insert(0);
                    if seq > *ret_e {
                        *ret_e = seq;
                    }
                    let max_e = per_channel_max_seq.entry(channel).or_insert(0);
                    if seq > *max_e {
                        *max_e = seq;
                    }
                    if seq > global_max_seq {
                        global_max_seq = seq;
                    }
                }
                _ => return None,
            }
        }

        let active_count = seen_commitments
            .keys()
            .filter(|(ch, seq)| per_channel_retired.get(ch).is_none_or(|&r| *seq > r))
            .count();
        let entry_count = active_count + per_channel_retired.len();

        Some(JournalFrontier {
            per_channel_max_seq,
            per_channel_retired,
            global_max_seq,
            entry_count,
        })
    }

    fn frontier_dominates(cand: &JournalFrontier, live: &JournalFrontier) -> bool {
        if cand.global_max_seq < live.global_max_seq
            || cand.per_channel_max_seq.len() < live.per_channel_max_seq.len()
        {
            return false;
        }
        for (ch, &live_max) in &live.per_channel_max_seq {
            if !cand
                .per_channel_max_seq
                .get(ch)
                .is_some_and(|&cand_max| cand_max >= live_max)
            {
                return false;
            }
        }
        for (ch, &live_ret) in &live.per_channel_retired {
            if !cand
                .per_channel_retired
                .get(ch)
                .is_some_and(|&cand_ret| cand_ret >= live_ret)
            {
                return false;
            }
        }
        if cand.per_channel_retired == live.per_channel_retired
            && cand.entry_count < live.entry_count
        {
            return false;
        }
        true
    }

    pub fn verifying_key(&self) -> Ed448VerifyingKey {
        self.vk
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn pq_root(&self) -> [u8; 32] {
        self.pq_root
    }

    /// The record of commitment slot `slot` ([`WorkerStreamReceipt::commitment_slot`]) at `seq`.
    pub fn cached_record(&self, slot: &[u8; 32], seq: u64) -> Option<SignedCommitmentRecord> {
        self.records.get(&(*slot, seq)).copied()
    }

    /// The retirement watermark of commitment slot `slot` ([`WorkerStreamReceipt::commitment_slot`]).
    pub fn retired_through(&self, slot: &[u8; 32]) -> Option<u64> {
        self.retired_through.get(slot).copied()
    }

    /// Commitment slots with a retirement watermark or a cached record.
    pub fn tracked_slots(&self) -> usize {
        self.retired_through.len()
            + self
                .record_slots
                .keys()
                .filter(|slot| !self.retired_through.contains_key(*slot))
                .count()
    }

    /// The cap on [`Self::tracked_slots`] past which a new slot is refused.
    pub fn max_tracked_slots(&self) -> usize {
        self.max_tracked_slots
    }

    /// Set the cap on tracked slots (`>= 1`). A cap below [`Self::tracked_slots`] forgets
    /// nothing; it refuses every new slot.
    pub fn set_max_tracked_slots(&mut self, max: usize) -> Result<(), WorkerSignerError> {
        if max == 0 {
            return Err(WorkerSignerError::ZeroCapacity);
        }
        self.max_tracked_slots = max;
        Ok(())
    }

    fn forget_record(&mut self, key: &([u8; 32], u64)) {
        if self.records.remove(key).is_some() {
            if let Some(n) = self.record_slots.get_mut(&key.0) {
                *n -= 1;
                if *n == 0 {
                    self.record_slots.remove(&key.0);
                }
            }
        }
    }

    /// `receipt` with this signer's Ed448 and `ML-DSA-44` keys filled in, as
    /// [`WorkerStreamReceipt::sign_with`] would: its [`WorkerStreamReceipt::digest`] is then the
    /// digest the signed receipt will carry, so a caller can bind defense material to it before
    /// spending the receipt's commitment slot.
    pub fn bind_receipt_keys(&self, mut receipt: WorkerStreamReceipt) -> WorkerStreamReceipt {
        receipt.worker = self.vk;
        receipt.pq.pk = *self.pq_key.pk();
        receipt
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }

    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    fn remove_lru_key(&mut self, key: &([u8; 32], u64)) {
        if let Some(pos) = self.evict_order.iter().position(|candidate| candidate == key) {
            self.evict_order.remove(pos);
        }
    }

    fn touch_record(&mut self, key: ([u8; 32], u64)) {
        self.remove_lru_key(&key);
        self.evict_order.push_back(key);
    }

    fn insert_record(&mut self, channel: [u8; 32], seq: u64, rec: SignedCommitmentRecord) -> bool {
        if self.records.insert((channel, seq), rec).is_none() {
            *self.record_slots.entry(channel).or_insert(0) += 1;
        }
        self.evict_order.push_back((channel, seq));
        let mut evicted = false;
        while self.records.len() > self.max_entries {
            if let Some((ev_channel, ev_seq)) = self.evict_order.pop_front() {
                self.forget_record(&(ev_channel, ev_seq));
                let entry = self.retired_through.entry(ev_channel).or_insert(0);
                if ev_seq > *entry {
                    *entry = ev_seq;
                }
                evicted = true;
            } else {
                break;
            }
        }
        evicted
    }

    fn append_journal(
        &mut self,
        channel: [u8; 32],
        seq: u64,
        rec: &SignedCommitmentRecord,
    ) -> Result<(), WorkerSignerError> {
        if self.journal_broken {
            return Err(WorkerSignerError::Io(
                "commitment journal is broken after a failed append; reopen it before signing".into(),
            ));
        }
        let Some(file) = self.journal.as_mut() else {
            return Ok(());
        };
        let len_before = match file.metadata().and_then(|m| {
            let len = m.len();
            file.seek(SeekFrom::Start(len)).map(|_| len)
        }) {
            Ok(len) => len,
            Err(e) => {
                self.journal_broken = true;
                return Err(WorkerSignerError::Io(e.to_string()));
            }
        };
        let frame = encode_commitment_frame(&channel, seq, rec);
        if let Err(e) = file.write_all(&frame).and_then(|()| file.sync_data()) {
            let rollback = file
                .set_len(len_before)
                .and_then(|()| file.sync_data())
                .err()
                .map(|rollback| format!("; rollback failed: {rollback}"))
                .unwrap_or_default();
            self.journal_broken = true;
            return Err(WorkerSignerError::Io(format!(
                "journal append failed: {e}; restored length {len_before}{rollback}"
            )));
        }
        Ok(())
    }

    /// Sign a non-equivocating worker-identity statement (for example a `DRGWADV1` discovery
    /// advert) under the guarded Ed448 identity key. This is deliberately outside the commitment
    /// journal: adverts are mutable discovery metadata, not slashable per-`(channel, seq)`
    /// computational commitments, and their domain separation keeps the two signatures
    /// non-interchangeable.
    pub fn sign_identity_statement(&self, msg: &[u8], ctx: &[u8]) -> Ed448Signature {
        self.sk.sign_ctx(ctx, msg).expect("worker identity context is short")
    }

    /// The `ML-DSA-44` receipt key derived from this Ed448 identity.
    pub fn receipt_pq_key(&self) -> &ReceiptPqKey {
        &self.pq_key
    }

    pub fn deployment(&self) -> Option<DeploymentDomain> {
        self.deployment
    }

    /// Sign (or return the idempotently cached) `CorruptStreamColumn` commitment for `receipt`.
    ///
    /// - If `(receipt.channel, receipt.seq)` was already signed with identical `(issued_slot,
    ///   y_root, payload_digest)`, returns the cached signature.
    /// - If `(receipt.channel, receipt.seq)` was previously signed with any differing field
    ///   (`y_root`, `issued_slot`, or receipt digest), returns
    ///   [`WorkerSignerError::EquivocationRefused`].
    /// - If `receipt.seq` was already evicted into `retired_through[channel]`, returns
    ///   [`WorkerSignerError::SlotRetired`].
    /// - If the receipt's slot is not tracked yet and [`Self::max_tracked_slots`] slots already
    ///   are, returns [`WorkerSignerError::TrackedSlotsFull`].
    pub fn sign_commitment(
        &mut self,
        receipt: &WorkerStreamReceipt,
    ) -> Result<Ed448Signature, WorkerSignerError> {
        if receipt.worker != self.vk {
            return Err(WorkerSignerError::WorkerKeyMismatch);
        }
        if self.journal_broken {
            return Err(WorkerSignerError::Io(
                "commitment journal is broken after a failed append; reopen it before signing".into(),
            ));
        }
        let payload_digest = match &self.deployment {
            Some(domain) => receipt.digest_in(domain),
            None => receipt.digest(),
        };
        let slot = receipt.commitment_slot();
        let key = (slot, receipt.seq);
        if let Some(prev) = self.records.get(&key) {
            if prev.issued_slot == receipt.issued_slot
                && prev.y_root == receipt.y_root
                && prev.payload_digest == payload_digest
            {
                let signature = prev.signature;
                self.touch_record(key);
                return Ok(Ed448Signature(signature));
            }
            return Err(WorkerSignerError::EquivocationRefused {
                channel: receipt.channel,
                seq: receipt.seq,
            });
        }
        if let Some(&retired) = self.retired_through.get(&slot) {
            if receipt.seq <= retired {
                return Err(WorkerSignerError::SlotRetired {
                    channel: receipt.channel,
                    seq: receipt.seq,
                    retired_through: retired,
                });
            }
        } else if !self.record_slots.contains_key(&slot)
            && self.record_slots.len() + self.retired_through.len() >= self.max_tracked_slots
        {
            let tracked = self.tracked_slots();
            if tracked >= self.max_tracked_slots {
                return Err(WorkerSignerError::TrackedSlotsFull {
                    channel: receipt.channel,
                    tracked,
                    max: self.max_tracked_slots,
                });
            }
        }
        let sig = match &self.deployment {
            Some(domain) => receipt.sign_commitment_in(domain, &self.sk, self.epoch, &self.pq_root),
            None => receipt.sign_commitment(&self.sk, self.epoch, &self.pq_root),
        };
        let rec = SignedCommitmentRecord {
            issued_slot: receipt.issued_slot,
            y_root: receipt.y_root,
            payload_digest,
            signature: sig.0,
        };
        // Persist to disk BEFORE returning the signature so a crash cannot cause equivocation on restart.
        self.append_journal(slot, receipt.seq, &rec)?;
        self.insert_record(slot, receipt.seq, rec);
        Ok(sig)
    }

    /// [`Self::sign_commitment`] together with the `ML-DSA-44` attestation of the same
    /// commitment statement. The on-chain fraud court only accuses an operator of a statement
    /// carrying both, so this pair is what a counterparty must hold to slash on the commitment.
    /// The attestation is deterministic and is produced only for a commitment the `Ed448`
    /// journal accepted, so it inherits the journal's refusal to equivocate.
    pub fn sign_commitment_pq(
        &mut self,
        receipt: &WorkerStreamReceipt,
    ) -> Result<(Ed448Signature, dreggference_wire::pq_receipt::PqAttestation), WorkerSignerError> {
        let sig = self.sign_commitment(receipt)?;
        let attestation = match &self.deployment {
            Some(domain) => {
                let stmt = receipt.commitment_in(domain, self.epoch, &self.pq_root);
                self.pq_key.attest_fraud_statement_in(domain, &stmt)
            }
            None => {
                let stmt = receipt.commitment(self.epoch, &self.pq_root);
                self.pq_key.attest_fraud_statement(&stmt)
            }
        };
        Ok((sig, attestation))
    }

    /// Atomically sign a [`WorkerStreamReceipt`] (`DRGCHN/SATTS/v1`) AND its crash-persistent
    /// anti-equivocation `CorruptStreamColumn` commitment (`DRGSLSH1`) under this signer's key,
    /// returning the `DRGMLJF1` attestation that must accompany the commitment on the wire.
    pub fn sign_receipt_and_commitment(
        &mut self,
        receipt: WorkerStreamReceipt,
    ) -> Result<(WorkerStreamReceipt, Ed448Signature, PqAttestation), WorkerSignerError> {
        let signed_receipt = match &self.deployment {
            Some(domain) => receipt.sign_with_in(domain, &self.sk, &self.pq_key),
            None => receipt.sign_with(&self.sk, &self.pq_key),
        };
        let (commit_sig, commitment_pq) = self.sign_commitment_pq(&signed_receipt)?;
        Ok((signed_receipt, commit_sig, commitment_pq))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_id::slash::verify_equivocation;

    fn receipt(worker: &Ed448SigningKey, auth: &WorkerQueryAuth) -> WorkerStreamReceipt {
        WorkerStreamReceipt {
            channel: auth.channel,
            worker: worker.verifying_key(),
            model_id: 77,
            matrix_idx: 3,
            m_rows: 4,
            seq: auth.seq,
            issued_slot: 1_000,
            query_root: auth.query_root,
            ksk_root: auth.ksk_root,
            y_root: [0x11; 32],
            b_star_root: [0x22; 32],
            fee: auth.fee,
            signature: Ed448Signature([0; SIGNATURE_LEN]),
            pq: PqAttestation::UNSIGNED,
        }
        .sign(worker)
    }

    fn fixture() -> (Ed448SigningKey, Ed448SigningKey, WorkerQueryAuth, WorkerStreamReceipt) {
        let client = Ed448SigningKey::from_seed([0x31; 57]);
        let worker = Ed448SigningKey::from_seed([0x42; 57]);
        let auth = WorkerQueryAuth::sign([0xC1; 32], 9, [0xA1; 32], [0xA2; 32], 990, 5_000, &client);
        let rc = receipt(&worker, &auth);
        (client, worker, auth, rc)
    }

    #[test]
    fn deployment_qauth_and_receipt_refuse_cross_cluster_replay() {
        let domain_a = DeploymentDomain::new([0xA1; 32], [0xA2; 32]);
        let domain_b = DeploymentDomain::new([0xB1; 32], [0xB2; 32]);
        let client = Ed448SigningKey::from_seed([0x31; 57]);
        let worker = Ed448SigningKey::from_seed([0x42; 57]);
        let auth = WorkerQueryAuth::sign_in(
            &domain_a,
            [0xC1; 32],
            9,
            [0xA1; 32],
            [0xA2; 32],
            990,
            5_000,
            &client,
        );
        let unsigned = WorkerStreamReceipt {
            channel: auth.channel,
            worker: worker.verifying_key(),
            model_id: 77,
            matrix_idx: 3,
            m_rows: 4,
            seq: auth.seq,
            issued_slot: 1_000,
            query_root: auth.query_root,
            ksk_root: auth.ksk_root,
            y_root: [0x11; 32],
            b_star_root: [0x22; 32],
            fee: auth.fee,
            signature: Ed448Signature([0; SIGNATURE_LEN]),
            pq: PqAttestation::UNSIGNED,
        };
        let receipt = unsigned.sign_in(&domain_a, &worker);
        assert_eq!(
            receipt.verify_against_client_auth_in(&domain_a, &auth, &[0x22; 32], 1_001, 32),
            Ok(())
        );
        assert_eq!(
            receipt.verify_against_client_auth_in(&domain_b, &auth, &[0x22; 32], 1_001, 32),
            Err(WorkerReceiptError::BadSignature)
        );
        assert_eq!(
            receipt.verify_against_client_auth(&auth, &[0x22; 32], 1_001, 32),
            Err(WorkerReceiptError::BadSignature)
        );
    }

    #[test]
    fn qauth_and_receipt_have_the_locked_wire_layout_and_round_trip() {
        let (client, _, auth, rc) = fixture();
        assert_eq!((WORKER_QAUTH_WIRE_BYTES, WORKER_STREAM_RECEIPT_BODY_BYTES, WORKER_STREAM_RECEIPT_WIRE_BYTES), (291, 289, 4135));
        let qa = auth.to_bytes();
        assert_eq!(&qa[120..177], client.verifying_key().as_bytes());
        assert_eq!(&qa[..120], &auth.message()[15..], "the wire body is the signed QAUTH body");
        assert_eq!(WorkerQueryAuth::from_bytes(&qa), Some(auth));
        assert!(auth.verify());
        let wire = rc.to_bytes();
        assert_eq!(&wire[32..89], rc.worker.as_bytes());
        assert_eq!(word(&wire, 89), 77);
        assert_eq!((half(&wire, 97), half(&wire, 101)), (3, 4));
        assert_eq!((word(&wire, 105), word(&wire, 113), word(&wire, 249)), (9, 1_000, 5_000));
        assert_eq!((&wire[185..217], &wire[217..249]), (&[0x11; 32][..], &[0x22; 32][..]));
        assert_eq!(&wire[257..289], &rc.mldsa44_pk_hash());
        assert_eq!(rc.pq.pk, *ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed([0x42; 57])).pk());
        assert_eq!(WorkerStreamReceipt::from_bytes(&wire), Some(rc));
        assert_eq!(rc.court_body().digest(sha256), rc.digest());
        assert_eq!(rc.court_body().binding().ed448_pk, rc.worker.0);
        assert!(WorkerStreamReceipt::from_bytes(&wire[1..]).is_none());
        assert_eq!(rc.verify_against_client_auth(&auth, &[0x22; 32], 1_001, 32), Ok(()));
    }

    #[test]
    fn compact_receipt_drops_only_the_mldsa_key_and_rebuilds_the_signed_receipt() {
        let (_, _, auth, rc) = fixture();
        assert_eq!(WORKER_STREAM_RECEIPT_COMPACT_WIRE_BYTES, 2823);
        let compact = rc.to_compact_bytes();
        let full = rc.to_bytes();
        let sig_end = WORKER_STREAM_RECEIPT_BODY_BYTES + SIGNATURE_LEN;
        assert_eq!(&compact[..sig_end], &full[..sig_end]);
        assert_eq!(&compact[sig_end..], &full[sig_end + MLDSA44_PK_LEN..]);
        let rebuilt = WorkerStreamReceipt::from_compact_bytes(&compact, &rc.pq.pk).unwrap();
        assert_eq!(rebuilt, rc);
        assert_eq!(rebuilt.to_bytes(), full, "court evidence is the self-contained 4,135 B receipt");
        assert_eq!(rebuilt.verify_against_client_auth(&auth, &[0x22; 32], 1_001, 32), Ok(()));
        // A key other than the one the body commits to is refused before any signature check.
        let other = ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed([0x43; 57]));
        assert!(WorkerStreamReceipt::from_compact_bytes(&compact, other.pk()).is_none());
        assert!(WorkerStreamReceipt::from_compact_bytes(&full, &rc.pq.pk).is_none());
        let mut bad = compact;
        bad[sig_end + 7] ^= 1;
        let forged = WorkerStreamReceipt::from_compact_bytes(&bad, &rc.pq.pk).unwrap();
        assert!(!forged.verify_worker_sig(), "the ML-DSA-44 signature is still checked");
    }

    #[test]
    fn tampered_or_foreign_frames_are_refused() {
        let (_, worker, auth, rc) = fixture();
        let mut wire = auth.to_bytes();
        wire[40] ^= 1;
        assert!(!WorkerQueryAuth::from_bytes(&wire).unwrap().verify(), "query_root is signed");
        let mut wire = rc.to_bytes();
        wire[200] ^= 1;
        let bad = WorkerStreamReceipt::from_bytes(&wire).unwrap();
        assert_eq!(bad.verify_against_client_auth(&auth, &[0x22; 32], 1_001, 32), Err(WorkerReceiptError::BadSignature));
        let mut other = rc;
        other.worker = Ed448SigningKey::from_seed([0x43; 57]).verifying_key();
        assert!(!other.verify_worker_sig(), "a receipt does not verify under another worker key");
        // The wire binds the attached ML-DSA-44 key to the body's key hash.
        let mut wire = rc.to_bytes();
        wire[WORKER_STREAM_RECEIPT_BODY_BYTES + SIGNATURE_LEN] ^= 1;
        assert!(WorkerStreamReceipt::from_bytes(&wire).is_none());
        let foreign = WorkerQueryAuth::sign(auth.channel, 10, auth.query_root, auth.ksk_root, 990, 5_000, &worker);
        assert_eq!(rc.verify_against_client_auth(&foreign, &[0x22; 32], 1_001, 32), Err(WorkerReceiptError::AuthMismatch));
        assert_eq!(rc.verify_against_client_auth(&auth, &[0x23; 32], 1_001, 32), Err(WorkerReceiptError::BStarMismatch));
        assert_eq!(rc.verify_against_client_auth(&auth, &[0x22; 32], 2_000, 32), Err(WorkerReceiptError::StaleSlot));
    }

    /// A column-sharded worker answers every limb of one query (same channel and seq, one
    /// matrix each) with its own receipt. The signer must sign all of them, and their commitments
    /// must not form an on-chain equivocation pair; two receipts for one limb still are refused.
    #[test]
    fn limbs_of_one_query_are_distinct_commitment_slots() {
        let (_, worker, _, rc) = fixture();
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let mut signer = WorkerEd448Signer::new(worker.clone(), epoch, pq_root);
        let limb = |matrix_idx: u32| {
            let mut r = rc;
            r.matrix_idx = matrix_idx;
            r.y_root = [matrix_idx as u8 + 1; 32];
            r.sign(&worker)
        };
        let (a, b, first) = (limb(3), limb(4), limb(0));
        let sig_a = signer.sign_commitment(&a).unwrap();
        let sig_b = signer.sign_commitment(&b).unwrap();
        signer.sign_commitment(&first).unwrap();
        assert_eq!(first.commitment_slot(), first.channel);
        assert_ne!(a.commitment_slot(), b.commitment_slot());
        let (stmt_a, stmt_b) = (a.commitment(epoch, &pq_root), b.commitment(epoch, &pq_root));
        assert!(stmt_a.session_id != stmt_b.session_id);
        assert!(verify_equivocation(&worker.verifying_key(), &pq_root, &stmt_a, &sig_a, &stmt_b, &sig_b).is_err());

        let mut other = a;
        other.y_root = [0xEE; 32];
        let other = other.sign(&worker);
        assert_eq!(
            signer.sign_commitment(&other),
            Err(WorkerSignerError::EquivocationRefused { channel: rc.channel, seq: rc.seq })
        );
    }

    #[test]
    fn committed_receipt_becomes_a_corrupt_stream_column_envelope() {
        let (_, worker, _, rc) = fixture();
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let sig = rc.sign_commitment(&worker, epoch, &pq_root);
        let env = rc.to_fraud_envelope(epoch, pq_root, sig, b"column evidence");
        env.verify().unwrap();
        assert_eq!(env.stmt_a.kind, FraudKind::CorruptStreamColumn);
        assert_eq!(env.stmt_a.accused_operator, OperatorId::derive(&worker.verifying_key(), &pq_root));
        let env = FraudProofEnvelope::from_bytes(&env.to_bytes()).unwrap();
        assert_eq!(verify_stream_column_envelope(&env), Ok((rc, &b"column evidence"[..])));

        // The receipt's own signature is a different message scheme and is no commitment.
        let reused = rc.to_fraud_envelope(epoch, pq_root, rc.signature, &[]);
        assert!(matches!(verify_stream_column_envelope(&reused), Err(WorkerReceiptError::Envelope(_))));
        // A commitment by another key does not slash this worker.
        let stranger = Ed448SigningKey::from_seed([0x99; 57]);
        let forged = rc.to_fraud_envelope(epoch, pq_root, rc.sign_commitment(&stranger, epoch, &pq_root), &[]);
        assert!(matches!(verify_stream_column_envelope(&forged), Err(WorkerReceiptError::Envelope(_))));
        // The commitment must be to the receipt the evidence carries.
        let mut swapped = env.clone();
        let mut other = rc;
        other.y_root = [0x33; 32];
        swapped.aux_evidence[..WORKER_STREAM_RECEIPT_WIRE_BYTES].copy_from_slice(&other.sign(&worker).to_bytes());
        assert_eq!(verify_stream_column_envelope(&swapped), Err(WorkerReceiptError::NotAReceiptCommitment));

        // Two commitments to different receipts for one (channel, seq) are an equivocation proof.
        let other = other.sign(&worker);
        let sig_b = other.sign_commitment(&worker, epoch, &pq_root);
        verify_equivocation(&worker.verifying_key(), &pq_root, &rc.commitment(epoch, &pq_root), &sig, &other.commitment(epoch, &pq_root), &sig_b)
            .unwrap();
    }

    #[test]
    fn attested_column_and_equivocation_proofs_require_bound_pq_signatures() {
        let (_, worker, _, rc) = fixture();
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let pq_key = ReceiptPqKey::from_ed448(&worker);
        let sig_a = rc.sign_commitment(&worker, epoch, &pq_root);
        let pq_a = pq_key.attest_fraud_statement(&rc.commitment(epoch, &pq_root));
        let column = AttestedFraudProof::for_column(&rc, epoch, pq_root, sig_a, pq_a, b"fault");
        assert_eq!(column.verify(), Ok(()));
        let mut tampered = column.clone();
        tampered.pq_a.signature[11] ^= 1;
        assert_eq!(tampered.verify(), Err(WorkerReceiptError::BadFraudStatementPq));

        // A valid signature under another ML-DSA key is not an attestation by this receipt's key.
        let stranger = Ed448SigningKey::from_seed([0x99; 57]);
        let foreign_pq = ReceiptPqKey::from_ed448(&stranger)
            .attest_fraud_statement(&rc.commitment(epoch, &pq_root));
        let foreign = AttestedFraudProof::for_column(&rc, epoch, pq_root, sig_a, foreign_pq, b"fault");
        assert_eq!(foreign.verify(), Err(WorkerReceiptError::BadFraudStatementPq));

        let mut other = rc;
        other.y_root = [0x33; 32];
        let other = other.sign(&worker);
        let sig_b = other.sign_commitment(&worker, epoch, &pq_root);
        let pq_b = pq_key.attest_fraud_statement(&other.commitment(epoch, &pq_root));
        let equivocation = AttestedFraudProof::for_equivocation(
            epoch,
            pq_root,
            (&rc, sig_a, pq_a),
            (&other, sig_b, pq_b),
        );
        assert_eq!(equivocation.verify(), Ok(()));
        let mut missing = equivocation.clone();
        missing.pq_b = None;
        assert_eq!(missing.verify(), Err(WorkerReceiptError::BadFraudStatementPq));
        let mut mismatched = equivocation;
        mismatched.pq_b.as_mut().unwrap().signature[23] ^= 1;
        assert_eq!(mismatched.verify(), Err(WorkerReceiptError::BadFraudStatementPq));
    }

    #[test]
    fn signer_lru_does_not_retire_a_fresh_low_seq_channel_and_survives_compaction() {
        let (_, worker, _, base_rc) = fixture();
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("worker_lru_low_seq.log");
        let receipt_for = |channel: [u8; 32], seq: u64| {
            let mut r = base_rc;
            r.channel = channel;
            r.seq = seq;
            r.sign(&worker)
        };
        let (ch_a, ch_b, ch_fresh) = ([0xA0; 32], [0xB0; 32], [0xC0; 32]);
        let old_a = receipt_for(ch_a, 100);
        let old_b = receipt_for(ch_b, 200);
        let fresh = receipt_for(ch_fresh, 1);

        let fresh_sig = {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 2)
                    .unwrap();
            signer.sign_commitment(&old_a).unwrap();
            signer.sign_commitment(&old_b).unwrap();
            let sig = signer.sign_commitment(&fresh).unwrap();
            assert!(signer.cached_record(&fresh.commitment_slot(), 1).is_some());
            assert_eq!(signer.sign_commitment(&fresh).unwrap(), sig);
            assert_eq!(signer.retired_through(&old_a.commitment_slot()), Some(100));
            assert_eq!(
                signer.sign_commitment(&old_a),
                Err(WorkerSignerError::SlotRetired {
                    channel: ch_a,
                    seq: 100,
                    retired_through: 100,
                })
            );
            sig
        };

        // Replay and then reload the compacted image: the fresh low sequence remains cached,
        // while the retired channel stays closed even though its commitment frame is gone.
        for _ in 0..2 {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 2)
                    .unwrap();
            assert_eq!(signer.sign_commitment(&fresh).unwrap(), fresh_sig);
            assert_eq!(signer.retired_through(&old_a.commitment_slot()), Some(100));
            assert!(matches!(
                signer.sign_commitment(&old_a),
                Err(WorkerSignerError::SlotRetired { .. })
            ));
        }
    }

    #[test]
    fn tracked_slot_cap_refuses_new_slots_and_keeps_serving_tracked_ones() {
        let (_, worker, _, base_rc) = fixture();
        let receipt_for = |channel: [u8; 32], seq: u64| {
            let mut r = base_rc;
            r.channel = channel;
            r.seq = seq;
            r.sign(&worker)
        };
        let (ch_a, ch_b, ch_c) = ([0xA1; 32], [0xB1; 32], [0xC1; 32]);
        let mut signer =
            WorkerEd448Signer::with_capacity(worker.clone(), 4, [0x77; 32], 1).unwrap();
        assert_eq!(signer.max_tracked_slots(), DEFAULT_MAX_TRACKED_SLOTS);
        signer.set_max_tracked_slots(2).unwrap();
        signer.sign_commitment(&receipt_for(ch_a, 1)).unwrap();
        // Capacity 1: this evicts `(a, 1)` into a's watermark; a stays tracked.
        signer.sign_commitment(&receipt_for(ch_b, 1)).unwrap();
        assert_eq!(signer.tracked_slots(), 2);

        let new_slot = receipt_for(ch_c, 1);
        assert_eq!(
            signer.sign_commitment(&new_slot),
            Err(WorkerSignerError::TrackedSlotsFull { channel: ch_c, tracked: 2, max: 2 })
        );
        assert!(signer.cached_record(&new_slot.commitment_slot(), 1).is_none());
        assert_eq!(signer.retired_through(&new_slot.commitment_slot()), None);
        assert_eq!(signer.tracked_slots(), 2);

        // Tracked slots keep being served past the cap...
        signer.sign_commitment(&receipt_for(ch_a, 2)).unwrap();
        signer.sign_commitment(&receipt_for(ch_b, 2)).unwrap();
        assert_eq!(signer.tracked_slots(), 2);
        // ...and their retired sequences stay refused.
        assert!(matches!(
            signer.sign_commitment(&receipt_for(ch_a, 1)),
            Err(WorkerSignerError::SlotRetired { seq: 1, .. })
        ));
        assert_eq!(signer.set_max_tracked_slots(0), Err(WorkerSignerError::ZeroCapacity));
    }

    #[test]
    fn tracked_slot_cap_bounds_the_compacted_journal_across_reloads() {
        let (_, worker, _, base_rc) = fixture();
        let receipt_for = |channel: [u8; 32], seq: u64| {
            let mut r = base_rc;
            r.channel = channel;
            r.seq = seq;
            r.sign(&worker)
        };
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("worker_slot_cap.log");
        let (epoch, pq_root, cap, capacity) = (4u64, [0x77; 32], 3usize, 1usize);
        let bound = JOURNAL_HEADER_LEN + (cap + capacity) * JOURNAL_RECORD_LEN;
        let channels: Vec<[u8; 32]> = (0..8u8).map(|i| [0x40 + i; 32]).collect();
        for round in 0..4u64 {
            let mut signer = WorkerEd448Signer::open_persistent(
                worker.clone(),
                epoch,
                pq_root,
                &journal_path,
                capacity,
            )
            .unwrap();
            signer.set_max_tracked_slots(cap).unwrap();
            let journal_len = std::fs::metadata(&journal_path).unwrap().len() as usize;
            assert!(journal_len <= bound, "round {round}: {journal_len} B > {bound} B");
            for (i, ch) in channels.iter().enumerate() {
                let result = signer.sign_commitment(&receipt_for(*ch, round + 1));
                if i < cap {
                    result.unwrap();
                } else {
                    assert!(matches!(result, Err(WorkerSignerError::TrackedSlotsFull { .. })));
                }
            }
            assert_eq!(signer.tracked_slots(), cap);
            // Capacity 1: channel 0's record is already evicted into its watermark.
            let rc = receipt_for(channels[0], round + 1);
            assert_eq!(signer.retired_through(&rc.commitment_slot()), Some(round + 1));
            assert!(matches!(
                signer.sign_commitment(&rc),
                Err(WorkerSignerError::SlotRetired { .. })
            ));
        }
    }

    #[test]
    fn retired_watermark_outlives_the_dispute_window_against_a_reopened_channel() {
        use dreggference_wire::protocol::{
            COURT_WINDOW_SLOTS, DEFAULT_DISPUTE_OPEN_SLOTS, MAX_RECEIPT_FUTURE_SKEW_SLOTS,
        };
        let (_, worker, _, base_rc) = fixture();
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("worker_reopened_channel.log");
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let tab = [0x7A; 32];
        let mut first = base_rc;
        first.channel = tab;
        first.seq = 1;
        let first = first.sign(&worker);
        let mut other = base_rc;
        other.channel = [0x7B; 32];
        other.seq = 1;
        let other = other.sign(&worker);
        {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 1)
                    .unwrap();
            signer.sign_commitment(&first).unwrap();
            signer.sign_commitment(&other).unwrap();
            assert_eq!(signer.retired_through(&first.commitment_slot()), Some(1));
        }
        // Every window on `first` has closed when its payer reopens an escrow at the same address
        // and asks for seq 1 again: a second commitment would pair with the first on chain.
        let mut replay = first;
        replay.issued_slot = first.issued_slot
            + MAX_RECEIPT_FUTURE_SKEW_SLOTS
            + DEFAULT_DISPUTE_OPEN_SLOTS
            + COURT_WINDOW_SLOTS
            + 1;
        replay.y_root = [0x99; 32];
        let replay = replay.sign(&worker);
        let mut signer =
            WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 1)
                .unwrap();
        assert_eq!(
            signer.sign_commitment(&replay),
            Err(WorkerSignerError::SlotRetired { channel: tab, seq: 1, retired_through: 1 })
        );
    }

    #[test]
    fn signer_lru_cache_hit_refreshes_recency_across_channels() {
        let (_, worker, _, base_rc) = fixture();
        let receipt_for = |channel: [u8; 32], seq: u64| {
            let mut r = base_rc;
            r.channel = channel;
            r.seq = seq;
            r.sign(&worker)
        };
        let (ch_a, ch_b, ch_c) = ([0xA1; 32], [0xB1; 32], [0xC1; 32]);
        let a = receipt_for(ch_a, 10);
        let b = receipt_for(ch_b, 20);
        let c = receipt_for(ch_c, 1);
        let mut signer = WorkerEd448Signer::with_capacity(worker, 4, [0x77; 32], 2).unwrap();
        let a_sig = signer.sign_commitment(&a).unwrap();
        signer.sign_commitment(&b).unwrap();
        assert_eq!(signer.sign_commitment(&a).unwrap(), a_sig);
        signer.sign_commitment(&c).unwrap();

        assert!(signer.cached_record(&a.commitment_slot(), 10).is_some());
        assert!(signer.cached_record(&c.commitment_slot(), 1).is_some());
        assert_eq!(signer.retired_through(&b.commitment_slot()), Some(20));
        assert!(matches!(
            signer.sign_commitment(&b),
            Err(WorkerSignerError::SlotRetired { .. })
        ));
    }

    #[test]
    fn worker_ed448_signer_enforces_idempotence_refuses_equivocation_and_persists() {
        let (_, worker, auth, rc) = fixture();
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("worker_commitments.log");

        // 1. Fresh persistent signer signs once and returns identical signature on retry.
        let sig1 = {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 2)
                    .unwrap();
            let s1 = signer.sign_commitment(&rc).unwrap();
            let s2 = signer.sign_commitment(&rc).unwrap();
            assert_eq!(s1, s2, "idempotent retry must return cached signature");

            // Mutating issued_slot (e.g. retry on next Solana slot) MUST be refused!
            let mut next_slot_rc = rc;
            next_slot_rc.issued_slot += 1;
            let next_slot_rc = next_slot_rc.sign(&worker);
            assert_eq!(
                signer.sign_commitment(&next_slot_rc),
                Err(WorkerSignerError::EquivocationRefused {
                    channel: rc.channel,
                    seq: rc.seq,
                })
            );

            // Mutating y_root for the same (channel, seq) MUST be refused!
            let mut diff_y_rc = rc;
            diff_y_rc.y_root = [0x99; 32];
            let diff_y_rc = diff_y_rc.sign(&worker);
            assert_eq!(
                signer.sign_commitment(&diff_y_rc),
                Err(WorkerSignerError::EquivocationRefused {
                    channel: rc.channel,
                    seq: rc.seq,
                })
            );

            // Wrong worker key on receipt MUST be refused!
            let stranger = Ed448SigningKey::from_seed([0x88; 57]);
            let foreign_rc = receipt(&stranger, &auth);
            assert_eq!(
                signer.sign_commitment(&foreign_rc),
                Err(WorkerSignerError::WorkerKeyMismatch)
            );
            s1
        };

        // 2. Reopen journal after restart: seq=9 retry is still cached and mutations are still refused!
        let mut reopened =
            WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 2)
                .unwrap();
        assert_eq!(reopened.sign_commitment(&rc).unwrap(), sig1);
        let mut mutated_after_restart = rc;
        mutated_after_restart.issued_slot += 5;
        let mutated_after_restart = mutated_after_restart.sign(&worker);
        assert_eq!(
            reopened.sign_commitment(&mutated_after_restart),
            Err(WorkerSignerError::EquivocationRefused {
                channel: rc.channel,
                seq: rc.seq,
            })
        );

        // 3. Bounded eviction (cap=2): signing seq=10..=15 evicts seq=9..=13 and advances
        //    retired_through[channel] = 13, so retired slots can NEVER be re-signed!
        for next_seq in 10u64..=15 {
            let mut r = rc;
            r.seq = next_seq;
            let r = r.sign(&worker);
            reopened.sign_commitment(&r).unwrap();
        }
        assert_eq!(reopened.len(), 2);
        assert_eq!(reopened.retired_through(&rc.commitment_slot()), Some(13));
        assert_eq!(
            reopened.sign_commitment(&rc),
            Err(WorkerSignerError::SlotRetired {
                channel: rc.channel,
                seq: 9,
                retired_through: 13,
            })
        );

        // 4. L4: Exclusive OS file lock prevents a second concurrent signer from opening the same
        //    journal while `reopened` holds it!
        #[cfg(unix)]
        {
            assert_eq!(
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 2)
                    .err(),
                Some(WorkerSignerError::JournalLocked)
            );
        }

        let len_before_compact = std::fs::metadata(&journal_path).unwrap().len() as usize;
        assert_eq!(
            len_before_compact,
            JOURNAL_HEADER_LEN + 7 * JOURNAL_RECORD_LEN,
            "uncompacted journal holds all 7 appended records (seq 9..=15)"
        );
        drop(reopened);

        // 5. L4: Reloading compacts the journal to 1 retired watermark + 2 active records (3 total),
        //    AND a second reload after compaction STILL enforces `retired_through == 13`!
        let mut compacted =
            WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 2)
                .unwrap();
        let len_after_compact = std::fs::metadata(&journal_path).unwrap().len() as usize;
        assert_eq!(
            len_after_compact,
            JOURNAL_HEADER_LEN + 3 * JOURNAL_RECORD_LEN,
            "compaction must shrink 7 records down to 1 retired watermark + 2 active entries"
        );
        assert_eq!(compacted.retired_through(&rc.commitment_slot()), Some(13));
        assert_eq!(
            compacted.sign_commitment(&rc),
            Err(WorkerSignerError::SlotRetired {
                channel: rc.channel,
                seq: 9,
                retired_through: 13,
            })
        );
        drop(compacted);

        // Second reload after compaction still holds exact watermark and active cache.
        let mut reloaded_twice =
            WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 2)
                .unwrap();
        assert_eq!(reloaded_twice.len(), 2);
        assert_eq!(reloaded_twice.retired_through(&rc.commitment_slot()), Some(13));
        assert_eq!(
            reloaded_twice.sign_commitment(&rc),
            Err(WorkerSignerError::SlotRetired {
                channel: rc.channel,
                seq: 9,
                retired_through: 13,
            })
        );
    }

    #[test]
    fn stale_compact_tmp_does_not_roll_back_live_journal() {
        let (_, worker, _, base_rc) = fixture();
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("worker_stale_tmp.log");
        let tmp_path = compact_tmp_path(&journal_path);

        let mk_rc = |ch: [u8; 32], seq: u64, slot: u64| {
            let mut r = base_rc;
            r.channel = ch;
            r.seq = seq;
            r.issued_slot = slot;
            r.sign(&worker)
        };

        // 1. Sign seq 1..=2 and snapshot the valid journal image as a stale `.compact.tmp`.
        let mut sigs = Vec::new();
        {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 16)
                    .unwrap();
            for seq in 1u64..=2 {
                sigs.push(signer.sign_commitment(&mk_rc(base_rc.channel, seq, 1_000 + seq)).unwrap());
            }
        }
        let stale_tmp_bytes = std::fs::read(&journal_path).unwrap();

        // 2. Advance live journal through seq 3..=5, then drop a stale `.compact.tmp` from seq 1..=2.
        {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 16)
                    .unwrap();
            for seq in 3u64..=5 {
                sigs.push(signer.sign_commitment(&mk_rc(base_rc.channel, seq, 1_000 + seq)).unwrap());
            }
        }
        std::fs::write(&tmp_path, &stale_tmp_bytes).unwrap();
        assert!(tmp_path.exists());

        // 3. Reopening MUST delete the stale `.compact.tmp` WITHOUT rolling back seq 3..=5!
        let mut reopened =
            WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 16)
                .unwrap();
        assert!(!tmp_path.exists(), "stale .compact.tmp must be unlinked on open");
        assert_eq!(reopened.len(), 5, "all 5 live commitments must survive stale .compact.tmp");
        for seq in 1u64..=5 {
            let same = mk_rc(base_rc.channel, seq, 1_000 + seq);
            assert_eq!(reopened.sign_commitment(&same).unwrap(), sigs[(seq - 1) as usize]);
            let equiv = mk_rc(base_rc.channel, seq, 2_000 + seq);
            assert_eq!(
                reopened.sign_commitment(&equiv),
                Err(WorkerSignerError::EquivocationRefused {
                    channel: base_rc.channel,
                    seq,
                }),
                "seq {seq} must remain enforced against equivocation"
            );
        }

        // 4. Multi-channel dominance check: a `.compact.tmp` missing another live channel is
        //    also stale and must never roll back the live journal.
        let ch_b = [0xC2; 32];
        let sig_b1 = reopened.sign_commitment(&mk_rc(ch_b, 1, 1_500)).unwrap();
        drop(reopened);
        std::fs::write(&tmp_path, &stale_tmp_bytes).unwrap();
        let mut reopened2 =
            WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 16)
                .unwrap();
        assert!(!tmp_path.exists());
        assert_eq!(reopened2.sign_commitment(&mk_rc(ch_b, 1, 1_500)).unwrap(), sig_b1);
        assert_eq!(
            reopened2.sign_commitment(&mk_rc(ch_b, 1, 9_999)),
            Err(WorkerSignerError::EquivocationRefused {
                channel: ch_b,
                seq: 1,
            })
        );
    }

    #[test]
    fn torn_live_journal_recovers_cleanly_from_valid_compact_tmp() {
        let (_, worker, _, base_rc) = fixture();
        let (epoch, pq_root) = (4u64, [0x77; 32]);
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("worker_torn_live.log");
        let tmp_path = compact_tmp_path(&journal_path);

        let mk_rc = |seq: u64, slot: u64| {
            let mut r = base_rc;
            r.seq = seq;
            r.issued_slot = slot;
            r.sign(&worker)
        };

        let mut sigs = Vec::new();
        {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), epoch, pq_root, &journal_path, 16)
                    .unwrap();
            for seq in 1u64..=3 {
                sigs.push(signer.sign_commitment(&mk_rc(seq, 1_000 + seq)).unwrap());
            }
        }
        let valid_image = std::fs::read(&journal_path).unwrap();

        // Case A: live journal torn mid-frame (truncated) during compaction.
        std::fs::write(&tmp_path, &valid_image).unwrap();
        std::fs::write(&journal_path, &valid_image[..JOURNAL_HEADER_LEN + 17]).unwrap();
        {
            let mut recovered = WorkerEd448Signer::open_persistent(
                worker.clone(),
                epoch,
                pq_root,
                &journal_path,
                16,
            )
            .unwrap();
            assert!(!tmp_path.exists(), ".compact.tmp must be unlinked after promotion");
            assert_eq!(recovered.len(), 3);
            for seq in 1u64..=3 {
                assert_eq!(
                    recovered.sign_commitment(&mk_rc(seq, 1_000 + seq)).unwrap(),
                    sigs[(seq - 1) as usize]
                );
                assert_eq!(
                    recovered.sign_commitment(&mk_rc(seq, 9_000 + seq)),
                    Err(WorkerSignerError::EquivocationRefused {
                        channel: base_rc.channel,
                        seq,
                    })
                );
            }
        }

        // Case B: live journal has corrupted MAC tag byte while `.compact.tmp` is valid.
        let mut corrupt_live = valid_image.clone();
        let last = corrupt_live.len() - 1;
        corrupt_live[last] ^= 0xFF;
        std::fs::write(&journal_path, &corrupt_live).unwrap();
        std::fs::write(&tmp_path, &valid_image).unwrap();
        {
            let mut recovered = WorkerEd448Signer::open_persistent(
                worker.clone(),
                epoch,
                pq_root,
                &journal_path,
                16,
            )
            .unwrap();
            assert!(!tmp_path.exists());
            assert_eq!(recovered.len(), 3);
            assert_eq!(
                recovered.sign_commitment(&mk_rc(2, 1_002)).unwrap(),
                sigs[1]
            );
        }

        // Subsequent normal reload after recovery succeeds with the promoted live image.
        let reloaded =
            WorkerEd448Signer::open_persistent(worker, epoch, pq_root, &journal_path, 16).unwrap();
        assert_eq!(reloaded.len(), 3);
    }

    #[test]
    fn torn_tail_is_truncated_without_hiding_middle_corruption() {
        let (_, worker, _, base_rc) = fixture();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("worker_torn_tail.log");
        let mk_rc = |seq: u64| {
            let mut r = base_rc;
            r.seq = seq;
            r.sign(&worker)
        };
        {
            let mut signer =
                WorkerEd448Signer::open_persistent(worker.clone(), 4, [0x77; 32], &path, 16)
                    .unwrap();
            signer.sign_commitment(&mk_rc(1)).unwrap();
            signer.sign_commitment(&mk_rc(2)).unwrap();
        }
        let valid = std::fs::read(&path).unwrap();
        std::fs::write(&path, [&valid[..], &[0xA5; 19][..]].concat()).unwrap();
        {
            let recovered =
                WorkerEd448Signer::open_persistent(worker.clone(), 4, [0x77; 32], &path, 16)
                    .unwrap();
            assert_eq!(recovered.len(), 2);
        }
        assert_eq!(std::fs::metadata(&path).unwrap().len(), valid.len() as u64);

        // A bad final tag is the other shape of a torn tail; the valid prefix remains usable.
        let mut bad_tail = valid.clone();
        let last = bad_tail.len() - 1;
        bad_tail[last] ^= 1;
        std::fs::write(&path, &bad_tail).unwrap();
        {
            let recovered =
                WorkerEd448Signer::open_persistent(worker.clone(), 4, [0x77; 32], &path, 16)
                    .unwrap();
            assert_eq!(recovered.len(), 1);
        }

        // Corruption before the tail is not a crash-truncation candidate and must stay fatal.
        let mut bad_middle = valid;
        bad_middle[JOURNAL_HEADER_LEN + JOURNAL_RECORD_PAYLOAD_LEN] ^= 1;
        std::fs::write(&path, &bad_middle).unwrap();
        assert!(matches!(
            WorkerEd448Signer::open_persistent(worker, 4, [0x77; 32], &path, 16),
            Err(WorkerSignerError::CorruptJournal)
        ));
    }
}
