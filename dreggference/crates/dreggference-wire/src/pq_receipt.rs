// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `ML-DSA-44` half of a conjunctive stream-receipt signature, and the on-chain receipt
//! verification job that gates bond-direct `Dispute58` slashing.
//!
//! A receipt's classical signature (`Ed25519` for the L1 [`crate::receipt::StreamReceipt`], `Ed448`
//! for the off-chain worker receipt) and its [`PqAttestation`] sign the same 47-byte
//! `"DRGCHN/SATTS/v1" || digest` message; the `ML-DSA-44` signature uses the context
//! [`STREAM_RECEIPT_MLDSA44_CTX`]. Each operator pins `SHA-256(mldsa44_pk)` once, in its
//! `OperatorNodeIdentity`, and `OPEN_BOND_DISPUTE` only opens a case for a receipt whose
//! `ML-DSA-44` signature verified on chain under that pinned key. Forging the classical signature
//! alone (for example with a quantum computer) therefore cannot slash an operator's bond.
//!
//! A signed 4 KiB v1 packet can append `pk || signature` to OPEN, verify immediately and
//! retain only a terminal header and the verified key hash. Smaller transports may stage
//! the same attestation in the job PDA (`[SEED_MLDSA_JOB, receipt_digest, owner]`):
//! 1. `OPEN_MLDSA_RECEIPT_JOB` creates the job for `(operator, receipt_digest)`.
//! 2. `WRITE_MLDSA_RECEIPT_JOB` copies chunks of `pk || signature` into it.
//! 3. `STEP_MLDSA_RECEIPT_JOB` checks the key against the operator's pin on its first call, which
//!    only the owner may sign (a stranger stepping a half-written job would reject it), then
//!    anyone runs [`crate::mldsa44::Mldsa44Cursor`] a few rows per transaction until the job is
//!    `ACCEPTED` or `REJECTED`.
//! 4. `OPEN_BOND_DISPUTE` consumes an `ACCEPTED` job; `CLOSE_MLDSA_RECEIPT_JOB` refunds any other.

use crate::dregg_id::slash::FraudStatement;
use crate::mldsa44::{mldsa44_verify, MLDSA44_CURSOR_LEN, MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use crate::receipt::{
    stream_attest_message, stream_attest_message_in, DeploymentDomain, Hashv,
    STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN, STREAM_ATTEST_MESSAGE_LEN,
};
#[cfg(feature = "pq-sign")]
use crate::mldsa44::{derive_mldsa44_seed, WORKER_MLDSA44_SEED_DOMAIN};
#[cfg(feature = "pq-sign")]
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

/// `ML-DSA-44` context string of the stream-receipt attestation.
pub const STREAM_RECEIPT_MLDSA44_CTX: &[u8] = b"dreggference/stream-receipt";

/// `ML-DSA-44` context string of an operator's attestation of one of its own
/// [`FraudStatement`]s (`OPEN_ED448_FRAUD_SLASH` consumes one accepted job per statement).
pub const FRAUD_STMT_MLDSA44_CTX: &[u8] = b"dreggference/fraud-stmt";
/// Domain prefix of the attested fraud-statement message, the same length as
/// [`crate::receipt::STREAM_ATTEST_DOMAIN`].
pub const FRAUD_STMT_ATTEST_DOMAIN: &[u8; 15] = b"DRGCHN/FSTMT/v1";
pub const FRAUD_STMT_ATTEST_DEPLOYMENT_DOMAIN: &[u8; 15] = b"DRGCHN/FSTMT/v2";
/// Domain of [`fraud_stmt_digest`].
pub const FRAUD_STMT_DIGEST_DOMAIN: &[u8] = b"dreggference/fraud-stmt/digest/v1";
/// Domain of [`fraud_stmt_digest_in`].
pub const FRAUD_STMT_DIGEST_DEPLOYMENT_DOMAIN: &[u8] = b"dreggference/fraud-stmt/digest/v2";

/// `ML-DSA-44` context string of an operator's approval of a `DRGPOOL5` ledger effect: a retained
/// exit ticket or the spend that releases one ([`crate::pool5_ledger`]).
pub const LEDGER_MLDSA44_CTX: &[u8] = b"dreggference/pool5-ledger";
pub const LEDGER_ATTEST_DOMAIN: &[u8; 15] = b"DRGCHN/LEDGR/v1";
pub const LEDGER_ATTEST_DEPLOYMENT_DOMAIN: &[u8; 15] = b"DRGCHN/LEDGR/v2";

/// `ML-DSA-44` context string of an operator's receipt for one native-float matrix product
/// ([`crate::hop_slash::HopReceipt`]).
pub const LAYER_RECEIPT_MLDSA44_CTX: &[u8] = b"dreggference/layer-receipt";
pub const LAYER_ATTEST_DOMAIN: &[u8; 15] = b"DRGCHN/LAYER/v1";
pub const LAYER_ATTEST_DEPLOYMENT_DOMAIN: &[u8; 15] = b"DRGCHN/LAYER/v2";

/// `[SEED_MLDSA_JOB, digest, owner]`: a challenger's staged `ML-DSA-44` verification, where
/// `digest` is a receipt digest or a [`fraud_stmt_digest`] according to the job's
/// [`MldsaJobKind`].
pub const SEED_MLDSA_JOB: &[u8] = b"mldsajob";
/// Discriminator of a [`MldsaJobKind::StreamReceipt`] job.
pub const MLDSA_JOB_DISC: [u8; 8] = *b"DRGMLJB1";
/// Discriminator of a [`MldsaJobKind::FraudStatement`] job.
pub const MLDSA_FRAUD_JOB_DISC: [u8; 8] = *b"DRGMLJF1";
/// Discriminator of a [`MldsaJobKind::Ledger`] job.
pub const MLDSA_LEDGER_JOB_DISC: [u8; 8] = *b"DRGMLJL1";
/// Discriminator of a [`MldsaJobKind::LayerReceipt`] job.
pub const MLDSA_LAYER_JOB_DISC: [u8; 8] = *b"DRGMLJH1";

pub mod ix {
    pub const OPEN_MLDSA_RECEIPT_JOB: u8 = 30;
    pub const WRITE_MLDSA_RECEIPT_JOB: u8 = 31;
    pub const STEP_MLDSA_RECEIPT_JOB: u8 = 32;
    pub const CLOSE_MLDSA_RECEIPT_JOB: u8 = 33;
    /// Opens a [`super::MldsaJobKind::FraudStatement`] job; `WRITE`, `STEP` and `CLOSE` are shared.
    pub const OPEN_MLDSA_FRAUD_STMT_JOB: u8 = 34;
    pub const PREPARE_MLDSA_KEY: u8 = 113;
    pub const CLOSE_MLDSA_KEY: u8 = 114;
}

/// Cache of a public key expansion. Two PDAs each hold two rows so
/// each can be created in one resize. Contents are derived on SBF.
pub mod prepared {
    pub const MAGIC: &[u8; 8] = b"DRGMLKC1";
    pub const OWNER: usize = 8;
    pub const PIN: usize = OWNER + 32;
    pub const HALF: usize = PIN + 32;
    pub const DATA: usize = HALF + 8;
    pub const LEN: usize = DATA + crate::mldsa44::PREPARED_BYTES;
    const _: () = assert!(LEN <= 10_240);
}

/// What the `ML-DSA-44` signature staged in a job attests. The kind is the job account's
/// discriminator, so a signature accepted for one kind never gates the other: the two kinds sign
/// different messages under different contexts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MldsaJobKind {
    /// `"DRGCHN/SATTS/v1" || receipt_digest` under [`STREAM_RECEIPT_MLDSA44_CTX`].
    StreamReceipt,
    /// `"DRGCHN/FSTMT/v1" || fraud_stmt_digest` under [`FRAUD_STMT_MLDSA44_CTX`].
    FraudStatement,
    /// `"DRGCHN/LEDGR/v1" || digest` under [`LEDGER_MLDSA44_CTX`], where `digest` is a
    /// [`crate::pool5_ledger::retain_digest`] or [`crate::pool5_ledger::ticket_spend_digest`].
    Ledger,
    /// `"DRGCHN/LAYER/v1" || digest` under [`LAYER_RECEIPT_MLDSA44_CTX`], where `digest` is a
    /// [`crate::hop_slash::HopReceipt::digest_in`].
    LayerReceipt,
}

impl MldsaJobKind {
    pub const fn disc(self) -> [u8; 8] {
        match self {
            Self::StreamReceipt => MLDSA_JOB_DISC,
            Self::FraudStatement => MLDSA_FRAUD_JOB_DISC,
            Self::Ledger => MLDSA_LEDGER_JOB_DISC,
            Self::LayerReceipt => MLDSA_LAYER_JOB_DISC,
        }
    }

    pub fn from_disc(disc: &[u8]) -> Option<Self> {
        if disc == MLDSA_JOB_DISC {
            Some(Self::StreamReceipt)
        } else if disc == MLDSA_FRAUD_JOB_DISC {
            Some(Self::FraudStatement)
        } else if disc == MLDSA_LEDGER_JOB_DISC {
            Some(Self::Ledger)
        } else if disc == MLDSA_LAYER_JOB_DISC {
            Some(Self::LayerReceipt)
        } else {
            None
        }
    }

    /// The `ML-DSA-44` context string of this kind.
    pub const fn ctx(self) -> &'static [u8] {
        match self {
            Self::StreamReceipt => STREAM_RECEIPT_MLDSA44_CTX,
            Self::FraudStatement => FRAUD_STMT_MLDSA44_CTX,
            Self::Ledger => LEDGER_MLDSA44_CTX,
            Self::LayerReceipt => LAYER_RECEIPT_MLDSA44_CTX,
        }
    }

    /// The signed message of a job of this kind over `digest`.
    pub fn attest_message(self, digest: &[u8; 32]) -> [u8; STREAM_ATTEST_MESSAGE_LEN] {
        match self {
            Self::StreamReceipt => stream_attest_message(digest),
            Self::FraudStatement => fraud_stmt_attest_message(digest),
            Self::Ledger => framed(LEDGER_ATTEST_DOMAIN, digest),
            Self::LayerReceipt => framed(LAYER_ATTEST_DOMAIN, digest),
        }
    }

    pub fn attest_message_in(
        self,
        deployment: &DeploymentDomain,
        digest: &[u8; 32],
    ) -> [u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN] {
        match self {
            Self::StreamReceipt => stream_attest_message_in(deployment, digest),
            Self::FraudStatement => fraud_stmt_attest_message_in(deployment, digest),
            Self::Ledger => framed_in(LEDGER_ATTEST_DEPLOYMENT_DOMAIN, deployment, digest),
            Self::LayerReceipt => framed_in(LAYER_ATTEST_DEPLOYMENT_DOMAIN, deployment, digest),
        }
    }
}

fn framed(domain: &[u8; 15], digest: &[u8; 32]) -> [u8; STREAM_ATTEST_MESSAGE_LEN] {
    let mut out = [0u8; STREAM_ATTEST_MESSAGE_LEN];
    out[..15].copy_from_slice(domain);
    out[15..].copy_from_slice(digest);
    out
}

fn framed_in(
    domain: &[u8; 15],
    deployment: &DeploymentDomain,
    digest: &[u8; 32],
) -> [u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN] {
    let mut out = [0u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN];
    out[..15].copy_from_slice(domain);
    out[15..47].copy_from_slice(&deployment.program_id);
    out[47..79].copy_from_slice(&deployment.cluster_genesis);
    out[79..111].copy_from_slice(digest);
    out
}

/// `SHA-256("dreggference/fraud-stmt/digest/v1" || stmt)`: the digest of a [`FraudStatement`]'s
/// canonical wire bytes, which keys its job and is what the operator's `ML-DSA-44` key attests.
pub fn fraud_stmt_digest(h: Hashv, stmt_wire: &[u8; FraudStatement::WIRE_LEN]) -> [u8; 32] {
    h(&[FRAUD_STMT_DIGEST_DOMAIN, stmt_wire])
}

/// `SHA-256("dreggference/fraud-stmt/digest/v2" || program_id || cluster_genesis || stmt)`.
pub fn fraud_stmt_digest_in(
    h: Hashv,
    deployment: &DeploymentDomain,
    stmt_wire: &[u8; FraudStatement::WIRE_LEN],
) -> [u8; 32] {
    h(&[
        FRAUD_STMT_DIGEST_DEPLOYMENT_DOMAIN,
        &deployment.program_id,
        &deployment.cluster_genesis,
        stmt_wire,
    ])
}

/// `"DRGCHN/FSTMT/v1" || stmt_digest`.
pub fn fraud_stmt_attest_message(stmt_digest: &[u8; 32]) -> [u8; STREAM_ATTEST_MESSAGE_LEN] {
    let mut out = [0u8; STREAM_ATTEST_MESSAGE_LEN];
    out[..15].copy_from_slice(FRAUD_STMT_ATTEST_DOMAIN);
    out[15..].copy_from_slice(stmt_digest);
    out
}

/// `"DRGCHN/FSTMT/v2" || program_id || cluster_genesis || stmt_digest`.
pub fn fraud_stmt_attest_message_in(
    deployment: &DeploymentDomain,
    stmt_digest: &[u8; 32],
) -> [u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN] {
    let mut out = [0u8; STREAM_ATTEST_DEPLOYMENT_MESSAGE_LEN];
    out[..15].copy_from_slice(FRAUD_STMT_ATTEST_DEPLOYMENT_DOMAIN);
    out[15..47].copy_from_slice(&deployment.program_id);
    out[47..79].copy_from_slice(&deployment.cluster_genesis);
    out[79..111].copy_from_slice(stmt_digest);
    out
}

pub mod job_state {
    /// `pk || signature` is being written.
    pub const WRITING: u8 = 0;
    /// The key matched the operator's pin; the cursor is running.
    pub const RUNNING: u8 = 1;
    pub const ACCEPTED: u8 = 2;
    pub const REJECTED: u8 = 3;
}

/// Byte offsets of the job account.
pub mod job {
    pub const STATE: usize = 8;
    pub const BUMP: usize = 9;
    pub const OWNER: usize = 10;
    pub const OPERATOR: usize = 42;
    pub const RECEIPT_DIGEST: usize = 74;
    /// Nonzero for deployment-bound (`v2`) jobs; all-zero for legacy (`v1`) jobs.
    pub const CLUSTER_GENESIS: usize = 106;
    pub const CURSOR: usize = 138;
    /// `pk || signature` ([`super::PqAttestation::LEN`] bytes).
    pub const PAYLOAD: usize = CURSOR + super::MLDSA44_CURSOR_LEN;
    pub const LEN: usize = PAYLOAD + super::PqAttestation::LEN;
    /// Atomic jobs never persist a cursor, key or signature. Keep the pin
    /// for downstream checks against the correct key rotation window.
    pub const TERMINAL_LEN: usize = CURSOR + 32;
}

/// Chunk limit for the staged fallback.
pub const MAX_WRITE_CHUNK: usize = 1000;
/// Most cursor rows one `STEP_MLDSA_RECEIPT_JOB` may run.
pub const MAX_STEP_ROWS: u8 = crate::mldsa44::MLDSA44_ROWS as u8;

/// The `ML-DSA-44` public key and its signature over a receipt attestation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqAttestation {
    pub pk: [u8; MLDSA44_PK_LEN],
    pub signature: [u8; MLDSA44_SIG_LEN],
}

impl PqAttestation {
    pub const LEN: usize = MLDSA44_PK_LEN + MLDSA44_SIG_LEN;
    /// Placeholder of a receipt that has not been signed yet.
    pub const UNSIGNED: Self = Self {
        pk: [0; MLDSA44_PK_LEN],
        signature: [0; MLDSA44_SIG_LEN],
    };

    /// `SHA-256(pk)`, the value an operator pins.
    pub fn pk_hash(&self, h: Hashv) -> [u8; 32] {
        h(&[&self.pk])
    }

    /// `ML-DSA-44` verification over the attestation of `receipt_digest`.
    pub fn verify(&self, receipt_digest: &[u8; 32]) -> bool {
        self.verify_kind(MldsaJobKind::StreamReceipt, receipt_digest)
    }

    pub fn verify_in(&self, deployment: &DeploymentDomain, receipt_digest: &[u8; 32]) -> bool {
        self.verify_kind_in(MldsaJobKind::StreamReceipt, deployment, receipt_digest)
    }

    /// `ML-DSA-44` verification over the attestation of the fraud statement with digest
    /// `stmt_digest` ([`fraud_stmt_digest`]).
    pub fn verify_fraud_statement(&self, stmt_digest: &[u8; 32]) -> bool {
        self.verify_kind(MldsaJobKind::FraudStatement, stmt_digest)
    }

    pub fn verify_fraud_statement_in(
        &self,
        deployment: &DeploymentDomain,
        stmt_digest: &[u8; 32],
    ) -> bool {
        self.verify_kind_in(MldsaJobKind::FraudStatement, deployment, stmt_digest)
    }

    /// `ML-DSA-44` verification of the message and context of `kind` over `digest`.
    pub fn verify_kind(&self, kind: MldsaJobKind, digest: &[u8; 32]) -> bool {
        mldsa44_verify(&self.pk, &kind.attest_message(digest), kind.ctx(), &self.signature)
    }

    pub fn verify_kind_in(
        &self,
        kind: MldsaJobKind,
        deployment: &DeploymentDomain,
        digest: &[u8; 32],
    ) -> bool {
        mldsa44_verify(
            &self.pk,
            &kind.attest_message_in(deployment, digest),
            kind.ctx(),
            &self.signature,
        )
    }

    pub fn write(&self, out: &mut [u8]) {
        out[..MLDSA44_PK_LEN].copy_from_slice(&self.pk);
        out[MLDSA44_PK_LEN..Self::LEN].copy_from_slice(&self.signature);
    }

    pub fn read(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN {
            return None;
        }
        Some(Self {
            pk: src[..MLDSA44_PK_LEN].try_into().ok()?,
            signature: src[MLDSA44_PK_LEN..Self::LEN].try_into().ok()?,
        })
    }
}

#[cfg(feature = "alloc")]
impl crate::dregg_id::slash::FraudStatementPqAttestation for PqAttestation {
    fn verify_fraud_statement(&self, stmt: &FraudStatement) -> bool {
        PqAttestation::verify_fraud_statement(
            self,
            &fraud_stmt_digest(crate::receipt::sha256, &stmt.to_bytes()),
        )
    }
}

#[cfg(feature = "alloc")]
impl crate::dregg_id::slash::DeploymentFraudStatementPqAttestation for PqAttestation {
    fn verify_fraud_statement_in(
        &self,
        deployment: &crate::dregg_id::slash::StatementDeployment,
        stmt: &FraudStatement,
    ) -> bool {
        let domain = DeploymentDomain::new(deployment.program_id, deployment.cluster_genesis);
        PqAttestation::verify_fraud_statement_in(
            self,
            &domain,
            &fraud_stmt_digest_in(crate::receipt::sha256, &domain, &stmt.to_bytes()),
        )
    }
}

/// An operator's cached `ML-DSA-44` fraud-statement co-signing key. Derived from the Ed448
/// identity seed exactly like the worker receipt key pinned by `REGISTER_OPERATOR_NODE_ID`.
#[cfg(feature = "pq-sign")]
pub struct FraudStatementPqKey {
    pk: [u8; MLDSA44_PK_LEN],
    sk: MlDsaSigningKey,
}

#[cfg(feature = "pq-sign")]
impl FraudStatementPqKey {
    pub fn from_xi(xi: &[u8; 32]) -> Self {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, xi);
        Self {
            pk: pk.try_into().expect("ML-DSA-44 public key is 1312 B"),
            sk,
        }
    }

    pub fn from_ed448(sk: &crate::dregg_id::ed448::Ed448SigningKey) -> Self {
        Self::from_xi(&derive_mldsa44_seed(WORKER_MLDSA44_SEED_DOMAIN, sk.as_seed()))
    }

    pub fn pk(&self) -> &[u8; MLDSA44_PK_LEN] {
        &self.pk
    }

    pub fn pk_hash(&self) -> [u8; 32] {
        crate::receipt::sha256(&[&self.pk])
    }

    /// Sign `"DRGCHN/FSTMT/v1" || SHA-256("dreggference/fraud-stmt/digest/v1" || stmt_wire)`
    /// under context `"dreggference/fraud-stmt"`.
    pub fn attest(&self, stmt: &FraudStatement) -> PqAttestation {
        let digest = fraud_stmt_digest(crate::receipt::sha256, &stmt.to_bytes());
        let kind = MldsaJobKind::FraudStatement;
        let signature = ml_dsa_sign_deterministic(&self.sk, &kind.attest_message(&digest), kind.ctx())
            .expect("short ML-DSA-44 context");
        PqAttestation {
            pk: self.pk,
            signature: signature.try_into().expect("ML-DSA-44 signature is 2420 B"),
        }
    }

    /// Attest a fraud statement in a verifier-pinned deployment.
    pub fn attest_in(&self, deployment: &DeploymentDomain, stmt: &FraudStatement) -> PqAttestation {
        let digest = fraud_stmt_digest_in(crate::receipt::sha256, deployment, &stmt.to_bytes());
        let kind = MldsaJobKind::FraudStatement;
        let signature = ml_dsa_sign_deterministic(
            &self.sk,
            &kind.attest_message_in(deployment, &digest),
            kind.ctx(),
        )
        .expect("short ML-DSA-44 context");
        PqAttestation {
            pk: self.pk,
            signature: signature.try_into().expect("ML-DSA-44 signature is 2420 B"),
        }
    }
}

/// Header of a job account (everything before the cursor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MldsaJobHeader {
    /// What the staged signature attests; stored as the account discriminator.
    pub kind: MldsaJobKind,
    pub state: u8,
    pub bump: u8,
    pub owner: [u8; 32],
    pub operator: [u8; 32],
    /// The receipt digest or the [`fraud_stmt_digest`], according to `kind`.
    pub receipt_digest: [u8; 32],
    /// Nonzero cluster genesis for deployment-bound (`v2`) envelopes; `[0u8; 32]` for `v1`.
    pub cluster_genesis: [u8; 32],
}

impl MldsaJobHeader {
    /// Verifier-pinned deployment domain when `cluster_genesis` is nonzero (`v2` envelope).
    pub fn deployment(&self, program_id: [u8; 32]) -> Option<DeploymentDomain> {
        (self.cluster_genesis != [0u8; 32])
            .then_some(DeploymentDomain::new(program_id, self.cluster_genesis))
    }

    fn valid_len(state: u8, len: usize) -> bool {
        match state {
            job_state::WRITING | job_state::RUNNING => len == job::LEN,
            job_state::ACCEPTED | job_state::REJECTED => matches!(len, job::LEN | job::TERMINAL_LEN),
            _ => false,
        }
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if !Self::valid_len(self.state, dst.len()) {
            return None;
        }
        dst[..8].copy_from_slice(&self.kind.disc());
        dst[job::STATE] = self.state;
        dst[job::BUMP] = self.bump;
        dst[job::OWNER..job::OWNER + 32].copy_from_slice(&self.owner);
        dst[job::OPERATOR..job::OPERATOR + 32].copy_from_slice(&self.operator);
        dst[job::RECEIPT_DIGEST..job::RECEIPT_DIGEST + 32].copy_from_slice(&self.receipt_digest);
        dst[job::CLUSTER_GENESIS..job::CLUSTER_GENESIS + 32].copy_from_slice(&self.cluster_genesis);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if !Self::valid_len(*src.get(job::STATE)?, src.len()) {
            return None;
        }
        Some(Self {
            kind: MldsaJobKind::from_disc(&src[..8])?,
            state: src[job::STATE],
            bump: src[job::BUMP],
            owner: src[job::OWNER..job::OWNER + 32].try_into().ok()?,
            operator: src[job::OPERATOR..job::OPERATOR + 32].try_into().ok()?,
            receipt_digest: src[job::RECEIPT_DIGEST..job::RECEIPT_DIGEST + 32].try_into().ok()?,
            cluster_genesis: src[job::CLUSTER_GENESIS..job::CLUSTER_GENESIS + 32].try_into().ok()?,
        })
    }
}

/// Decode `OPEN_MLDSA_RECEIPT_JOB` / `OPEN_MLDSA_FRAUD_STMT_JOB` body:
/// - `32 B`: legacy `v1` `digest` (`cluster_genesis = [0u8; 32]`);
/// - `64 B`: deployment-bound `v2` `digest || cluster_genesis` (requires `cluster_genesis != [0u8; 32]`).
pub fn decode_open_job(body: &[u8]) -> Option<([u8; 32], [u8; 32])> {
    match body.len() {
        32 => Some((body.try_into().ok()?, [0u8; 32])),
        64 => {
            let digest: [u8; 32] = body[..32].try_into().ok()?;
            let genesis: [u8; 32] = body[32..64].try_into().ok()?;
            (genesis != [0u8; 32]).then_some((digest, genesis))
        }
        _ => None,
    }
}

/// Encode `opcode || digest || cluster_genesis` (`65 B`) for a deployment-bound `v2` ML-DSA job.
pub fn encode_open_job_in(
    opcode: u8,
    digest: &[u8; 32],
    cluster_genesis: &[u8; 32],
) -> Option<[u8; 65]> {
    if *cluster_genesis == [0u8; 32] {
        return None;
    }
    let mut out = [0u8; 65];
    out[0] = opcode;
    out[1..33].copy_from_slice(digest);
    out[33..65].copy_from_slice(cluster_genesis);
    Some(out)
}

/// `WRITE_MLDSA_RECEIPT_JOB` body: `offset_le2 || bytes` into the `pk || signature` payload.
pub fn decode_write(body: &[u8]) -> Option<(usize, &[u8])> {
    if body.len() < 3 || body.len() - 2 > MAX_WRITE_CHUNK {
        return None;
    }
    let offset = u16::from_le_bytes([body[0], body[1]]) as usize;
    let bytes = &body[2..];
    (offset + bytes.len() <= PqAttestation::LEN).then_some((offset, bytes))
}

#[cfg(all(test, feature = "pq-sign"))]
mod tests {
    use super::*;
    use crate::dregg_id::node::OperatorId;
    use crate::dregg_id::slash::FraudKind;

    #[test]
    fn deployment_attestation_refuses_cross_cluster_replay() {
        let domain_a = DeploymentDomain::new([0xA1; 32], [0xA2; 32]);
        let domain_b = DeploymentDomain::new([0xB1; 32], [0xB2; 32]);
        let stmt = FraudStatement {
            kind: FraudKind::CorruptStreamColumn,
            epoch: 7,
            session_id: [0x11; 32],
            round_or_step: 9,
            accused_operator: OperatorId([0x22; 32]),
            payload_digest: [0x33; 32],
        };
        let key = FraudStatementPqKey::from_xi(&[0x44; 32]);
        let attestation = key.attest_in(&domain_a, &stmt);
        let digest_a = fraud_stmt_digest_in(crate::receipt::sha256, &domain_a, &stmt.to_bytes());
        let digest_b = fraud_stmt_digest_in(crate::receipt::sha256, &domain_b, &stmt.to_bytes());
        assert_ne!(digest_a, digest_b);
        assert!(attestation.verify_fraud_statement_in(&domain_a, &digest_a));
        assert!(!attestation.verify_fraud_statement_in(&domain_b, &digest_b));
        assert!(!attestation.verify_fraud_statement(&digest_a));
    }

    #[test]
    fn mldsa_cursor_agrees_with_v1_and_v2_envelopes_for_both_job_kinds() {
        use crate::mldsa44::{Mldsa44Cursor, MLDSA44_ROWS};

        let domain_a = DeploymentDomain::new([0xA1; 32], [0xA2; 32]);
        let domain_b = DeploymentDomain::new([0xA1; 32], [0xB2; 32]);
        let wrong_prog = DeploymentDomain::new([0xC1; 32], [0xA2; 32]);
        let key = FraudStatementPqKey::from_xi(&[0x55; 32]);

        let run_cursor = |att: &PqAttestation, msg: &[u8], ctx: &[u8]| -> bool {
            let Some(mut cur) = Mldsa44Cursor::begin(&att.pk, msg, ctx, &att.signature) else {
                return false;
            };
            cur.step_rows(&att.pk, &att.signature, MLDSA44_ROWS);
            let valid = cur.finish_in_place(&att.signature);
            let mut lo = [0; crate::mldsa44::PREPARED_BYTES];
            let mut hi = [0; crate::mldsa44::PREPARED_BYTES];
            crate::mldsa44::prepare_key_half(&att.pk, 0, &mut lo).unwrap();
            crate::mldsa44::prepare_key_half(&att.pk, 1, &mut hi).unwrap();
            assert_eq!(Mldsa44Cursor::verify_prepared([&lo, &hi], msg, ctx, &att.signature), valid);
            valid
        };

        // 1. FraudStatement v1 & v2 cursor round-trip + wrong-deployment / version-mismatch rejection.
        let stmt = FraudStatement {
            kind: FraudKind::CorruptStreamColumn,
            epoch: 11,
            session_id: [0x12; 32],
            round_or_step: 4,
            accused_operator: OperatorId([0x23; 32]),
            payload_digest: [0x34; 32],
        };
        let f_v1_digest = fraud_stmt_digest(crate::receipt::sha256, &stmt.to_bytes());
        let f_v1_att = key.attest(&stmt);
        assert!(run_cursor(
            &f_v1_att,
            &MldsaJobKind::FraudStatement.attest_message(&f_v1_digest),
            MldsaJobKind::FraudStatement.ctx(),
        ));
        assert!(!run_cursor(
            &f_v1_att,
            &MldsaJobKind::FraudStatement.attest_message_in(&domain_a, &f_v1_digest),
            MldsaJobKind::FraudStatement.ctx(),
        ));

        let f_v2_digest = fraud_stmt_digest_in(crate::receipt::sha256, &domain_a, &stmt.to_bytes());
        let f_v2_att = key.attest_in(&domain_a, &stmt);
        assert!(run_cursor(
            &f_v2_att,
            &MldsaJobKind::FraudStatement.attest_message_in(&domain_a, &f_v2_digest),
            MldsaJobKind::FraudStatement.ctx(),
        ));
        // Initializing the cursor with v1 `attest_message` on a v2 signature MUST reject.
        assert!(!run_cursor(
            &f_v2_att,
            &MldsaJobKind::FraudStatement.attest_message(&f_v2_digest),
            MldsaJobKind::FraudStatement.ctx(),
        ));
        assert!(!run_cursor(
            &f_v2_att,
            &MldsaJobKind::FraudStatement.attest_message_in(&domain_b, &f_v2_digest),
            MldsaJobKind::FraudStatement.ctx(),
        ));
        assert!(!run_cursor(
            &f_v2_att,
            &MldsaJobKind::FraudStatement.attest_message_in(&wrong_prog, &f_v2_digest),
            MldsaJobKind::FraudStatement.ctx(),
        ));

        // 2. StreamReceipt v1 & v2 cursor round-trip + open-body / header codec parity.
        let r_digest = [0x7E; 32];
        let (_, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x66; 32]);
        let sign_receipt = |msg: &[u8]| PqAttestation {
            pk: *FraudStatementPqKey::from_xi(&[0x66; 32]).pk(),
            signature: ml_dsa_sign_deterministic(&sk, msg, MldsaJobKind::StreamReceipt.ctx())
                .unwrap()
                .try_into()
                .unwrap(),
        };
        let r_v1_att = sign_receipt(&MldsaJobKind::StreamReceipt.attest_message(&r_digest));
        let r_v2_att = sign_receipt(&MldsaJobKind::StreamReceipt.attest_message_in(&domain_a, &r_digest));
        assert!(run_cursor(
            &r_v1_att,
            &MldsaJobKind::StreamReceipt.attest_message(&r_digest),
            MldsaJobKind::StreamReceipt.ctx(),
        ));
        assert!(run_cursor(
            &r_v2_att,
            &MldsaJobKind::StreamReceipt.attest_message_in(&domain_a, &r_digest),
            MldsaJobKind::StreamReceipt.ctx(),
        ));
        assert!(!run_cursor(
            &r_v2_att,
            &MldsaJobKind::StreamReceipt.attest_message(&r_digest),
            MldsaJobKind::StreamReceipt.ctx(),
        ));
        assert!(!run_cursor(
            &r_v2_att,
            &MldsaJobKind::StreamReceipt.attest_message_in(&domain_b, &r_digest),
            MldsaJobKind::StreamReceipt.ctx(),
        ));

        assert_eq!(decode_open_job(&r_digest), Some((r_digest, [0u8; 32])));
        assert_eq!(encode_open_job_in(ix::OPEN_MLDSA_RECEIPT_JOB, &r_digest, &[0u8; 32]), None);
        let enc = encode_open_job_in(ix::OPEN_MLDSA_RECEIPT_JOB, &r_digest, &domain_a.cluster_genesis).unwrap();
        assert_eq!(decode_open_job(&enc[1..]), Some((r_digest, domain_a.cluster_genesis)));
        let mut zero_v2 = [0u8; 64];
        zero_v2[..32].copy_from_slice(&r_digest);
        assert_eq!(decode_open_job(&zero_v2), None);

        let hdr = MldsaJobHeader {
            kind: MldsaJobKind::StreamReceipt,
            state: job_state::WRITING,
            bump: 253,
            owner: [1; 32],
            operator: [2; 32],
            receipt_digest: r_digest,
            cluster_genesis: domain_a.cluster_genesis,
        };
        assert_eq!(hdr.deployment(domain_a.program_id), Some(domain_a));
        let mut acct = [0u8; job::LEN];
        hdr.pack(&mut acct).unwrap();
        assert_eq!(MldsaJobHeader::unpack(&acct), Some(hdr));
        let mut compact = [0; job::TERMINAL_LEN];
        assert!(hdr.pack(&mut compact).is_none());
        for state in [job_state::ACCEPTED, job_state::REJECTED] {
            let verdict = MldsaJobHeader { state, ..hdr };
            verdict.pack(&mut compact).unwrap();
            assert_eq!(MldsaJobHeader::unpack(&compact), Some(verdict));
        }
        compact[job::STATE] = job_state::RUNNING;
        assert!(MldsaJobHeader::unpack(&compact).is_none());
    }
}
