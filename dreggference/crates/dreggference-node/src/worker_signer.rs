// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The keys a serving worker signs with, behind one interface.
//!
//! A [`crate::http_node::WorkerHttpServer`] signs through an `Arc<dyn WorkerSigner>`: either a
//! [`LocalWorkerSigner`] holding the operator's keys in the worker process, or (Unix)
//! [`crate::signer_daemon::RemoteUnixWorkerSigner`], which reaches a `signer-daemon` process over a
//! Unix socket so the internet-facing worker holds no private key.
//!
//! Every operation is semantic: the backend receives the statement (a stream receipt, a `DRGD58OP1`
//! open body, a discovery advert, an Ed448 receipt, a Solana transaction message) and derives the
//! signed bytes and their domain itself, so no operation signs caller-chosen bytes under a key.

use std::path::PathBuf;
use std::sync::{Arc, Mutex};

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey};
use dreggference_wire::col_dispute::dispute58::host::sha256v;
use dreggference_wire::col_dispute::dispute58::{open_statement_message, OPEN_STMT_BODY_LEN};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dreggference_wire::pq_receipt::PqAttestation;
use dreggference_wire::receipt::{sha256, StreamReceipt};
use ed25519_dalek::{Signer as _, SigningKey};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use crate::receipt_pq::ReceiptPqKey;
use crate::stream_dispute::SignedStreamReceipt;
use crate::worker_discovery::{
    worker_advert_signing_bytes, SignedWorkerAdvert, WorkerAdvertPayload, WORKER_ADVERT_ED448_CTX,
    WORKER_ADVERT_MLDSA44_CTX,
};
use crate::worker_ed448::{WorkerEd448Signer, WorkerSignerError, WorkerStreamReceipt};

/// Byte offset of the `worker` Ed25519 key inside a `DRGD58OP1` open-statement body.
pub const OPEN_STMT_BODY_WORKER_OFFSET: usize = 34;

/// Persistent Ed448 anti-equivocation signer configuration.
pub struct WorkerEd448PersistentConfig {
    pub signing_key: Ed448SigningKey,
    pub epoch: u64,
    pub pq_root: [u8; 32],
    pub journal_path: PathBuf,
    pub max_entries: usize,
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

impl std::fmt::Debug for WorkerEd448PersistentConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkerEd448PersistentConfig")
            .field("verifying_key", &hex(self.signing_key.verifying_key().as_bytes()))
            .field("signing_key", &"<redacted>")
            .field("epoch", &self.epoch)
            .field("pq_root", &hex(&self.pq_root))
            .field("journal_path", &self.journal_path)
            .field("max_entries", &self.max_entries)
            .finish()
    }
}

/// The Ed448 operator identity a signer holds, with the commitment parameters it signs under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ed448Identity {
    pub verifying_key: Ed448VerifyingKey,
    pub epoch: u64,
    pub pq_root: [u8; 32],
}

/// Public halves of every key a worker signer holds.
#[derive(Clone, PartialEq, Eq)]
pub struct WorkerPublicKeys {
    /// The operator's Ed25519 key, which is also its Solana address.
    pub ed25519: [u8; 32],
    /// The `ML-DSA-44` receipt key.
    pub mldsa44_pk: [u8; MLDSA44_PK_LEN],
    pub ed448: Option<Ed448Identity>,
}

impl std::fmt::Debug for WorkerPublicKeys {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkerPublicKeys")
            .field("ed25519", &hex(&self.ed25519))
            .field("mldsa44_pk_hash", &hex(&self.mldsa44_pk_hash()))
            .field("ed448", &self.ed448)
            .finish()
    }
}

impl WorkerPublicKeys {
    pub fn address(&self) -> Address {
        Address::new_from_array(self.ed25519)
    }

    /// `SHA-256` of the `ML-DSA-44` key, as `OperatorNodeIdentity` pins it.
    pub fn mldsa44_pk_hash(&self) -> [u8; 32] {
        sha256(&[&self.mldsa44_pk])
    }

    /// `receipt` with this signer's Ed448 and `ML-DSA-44` keys filled in: its
    /// [`WorkerStreamReceipt::digest`] is then the digest the signed receipt will carry.
    pub fn bind_receipt_keys(
        &self,
        mut receipt: WorkerStreamReceipt,
    ) -> Result<WorkerStreamReceipt, WorkerSignerError> {
        let id = self.ed448.ok_or(WorkerSignerError::SignerNotConfigured)?;
        receipt.worker = id.verifying_key;
        receipt.pq.pk = self.mldsa44_pk;
        Ok(receipt)
    }
}

/// The signing interface of a serving worker.
pub trait WorkerSigner: Send + Sync {
    fn public_keys(&self) -> &WorkerPublicKeys;

    /// Sign a `StreamReceipt` (`DRGCHN/SATTS/v1`) with the Ed25519 and `ML-DSA-44` keys. The
    /// receipt must name this signer's Ed25519 key.
    fn sign_stream_receipt(
        &self,
        receipt: StreamReceipt,
    ) -> Result<SignedStreamReceipt, WorkerSignerError>;

    /// Ed25519 signatures of the `DRGD58OP1` open statements of `bodies` under court program
    /// `court`. Every body must name this signer's Ed25519 key as its worker.
    fn sign_packed_row_opens(
        &self,
        court: &Address,
        bodies: &[[u8; OPEN_STMT_BODY_LEN]],
    ) -> Result<Vec<[u8; 64]>, WorkerSignerError>;

    /// Dual-sign a `DRGWADV1` discovery advert under the Ed448 identity and the `ML-DSA-44` key.
    /// The advert must name this signer's Ed25519 key as its operator.
    fn sign_worker_advert(
        &self,
        payload: WorkerAdvertPayload,
    ) -> Result<SignedWorkerAdvert, WorkerSignerError>;

    /// [`WorkerEd448Signer::sign_receipt_and_commitment`]: the journal's anti-equivocation
    /// decision is the signer's.
    fn sign_receipt_and_commitment(
        &self,
        receipt: WorkerStreamReceipt,
    ) -> Result<(WorkerStreamReceipt, Ed448Signature, PqAttestation), WorkerSignerError>;

    /// [`WorkerEd448Signer::sign_commitment`].
    fn sign_commitment(
        &self,
        receipt: &WorkerStreamReceipt,
    ) -> Result<Ed448Signature, WorkerSignerError>;

    /// The Solana signer of the operator key (fee payer of claims, settlements, pool opens and
    /// court moves).
    fn solana_signer(&self) -> Arc<dyn Signer + Send + Sync>;
}

/// The `DRGD58OP1` signature of each body under `court` by `sk`.
pub fn sign_packed_row_opens_with(
    sk: &SigningKey,
    court: &Address,
    bodies: &[[u8; OPEN_STMT_BODY_LEN]],
) -> Result<Vec<[u8; 64]>, WorkerSignerError> {
    let worker = sk.verifying_key().to_bytes();
    bodies
        .iter()
        .map(|body| {
            if body[OPEN_STMT_BODY_WORKER_OFFSET..OPEN_STMT_BODY_WORKER_OFFSET + 32] != worker {
                return Err(WorkerSignerError::Refused(
                    "DRGD58OP1 open statement names another worker".into(),
                ));
            }
            let msg = open_statement_message(sha256v, court.as_array(), body);
            Ok(sk.sign(&msg).to_bytes())
        })
        .collect()
}

/// The operator's keys held in this process.
pub struct LocalWorkerSigner {
    keypair: Arc<Keypair>,
    ed25519: SigningKey,
    receipt_pq: ReceiptPqKey,
    ed448: Option<Mutex<WorkerEd448Signer>>,
    public: WorkerPublicKeys,
}

impl LocalWorkerSigner {
    /// Hold `keypair` and, if given, open the persistent Ed448 signer on its journal (taking the
    /// journal's exclusive lock). The `ML-DSA-44` receipt key derives from the Ed448 seed when an
    /// Ed448 identity is configured, from the Ed25519 seed otherwise.
    pub fn open(
        keypair: Keypair,
        ed448: Option<WorkerEd448PersistentConfig>,
    ) -> Result<Self, WorkerSignerError> {
        let seed: [u8; 32] = keypair.to_bytes()[..32].try_into().expect("32-byte Ed25519 seed");
        let ed25519 = SigningKey::from_bytes(&seed);
        let receipt_pq = match ed448.as_ref() {
            Some(cfg) => ReceiptPqKey::from_ed448(&cfg.signing_key),
            None => ReceiptPqKey::from_ed25519(&ed25519),
        };
        let ed448 = match ed448 {
            Some(cfg) => Some(WorkerEd448Signer::open_persistent(
                cfg.signing_key,
                cfg.epoch,
                cfg.pq_root,
                &cfg.journal_path,
                cfg.max_entries,
            )?),
            None => None,
        };
        let public = WorkerPublicKeys {
            ed25519: ed25519.verifying_key().to_bytes(),
            mldsa44_pk: *receipt_pq.pk(),
            ed448: ed448.as_ref().map(|s| Ed448Identity {
                verifying_key: s.verifying_key(),
                epoch: s.epoch(),
                pq_root: s.pq_root(),
            }),
        };
        if let Some(s) = ed448.as_ref() {
            if s.receipt_pq_key().pk() != receipt_pq.pk() {
                return Err(WorkerSignerError::Refused(
                    "Ed448 signer and receipt ML-DSA-44 keys diverged".into(),
                ));
            }
        }
        Ok(Self {
            keypair: Arc::new(keypair),
            ed25519,
            receipt_pq,
            ed448: ed448.map(Mutex::new),
            public,
        })
    }

    fn ed448(&self) -> Result<std::sync::MutexGuard<'_, WorkerEd448Signer>, WorkerSignerError> {
        let m = self.ed448.as_ref().ok_or(WorkerSignerError::SignerNotConfigured)?;
        Ok(m.lock().unwrap_or_else(|e| e.into_inner()))
    }
}

impl WorkerSigner for LocalWorkerSigner {
    fn public_keys(&self) -> &WorkerPublicKeys {
        &self.public
    }

    fn sign_stream_receipt(
        &self,
        receipt: StreamReceipt,
    ) -> Result<SignedStreamReceipt, WorkerSignerError> {
        if receipt.worker != self.public.ed25519 {
            return Err(WorkerSignerError::WorkerKeyMismatch);
        }
        Ok(SignedStreamReceipt::sign_with(receipt, &self.ed25519, &self.receipt_pq))
    }

    fn sign_packed_row_opens(
        &self,
        court: &Address,
        bodies: &[[u8; OPEN_STMT_BODY_LEN]],
    ) -> Result<Vec<[u8; 64]>, WorkerSignerError> {
        sign_packed_row_opens_with(&self.ed25519, court, bodies)
    }

    fn sign_worker_advert(
        &self,
        payload: WorkerAdvertPayload,
    ) -> Result<SignedWorkerAdvert, WorkerSignerError> {
        if payload.operator_pubkey != self.public.ed25519 {
            return Err(WorkerSignerError::Refused(
                "worker advert names another operator".into(),
            ));
        }
        let signer = self.ed448()?;
        let ed448_pk = signer.verifying_key().0;
        let mldsa44_pk = *signer.receipt_pq_key().pk();
        let msg = worker_advert_signing_bytes(&payload, &ed448_pk, &mldsa44_pk);
        let ed448_signature = signer.sign_identity_statement(&msg, WORKER_ADVERT_ED448_CTX).0;
        let mldsa44_signature = signer
            .receipt_pq_key()
            .sign_message(&msg, WORKER_ADVERT_MLDSA44_CTX)
            .ok_or_else(|| WorkerSignerError::Refused("worker advert ML-DSA-44 context".into()))?;
        SignedWorkerAdvert::from_parts(payload, ed448_pk, mldsa44_pk, ed448_signature, mldsa44_signature)
            .map_err(|e| WorkerSignerError::Refused(format!("worker advert: {e:?}")))
    }

    fn sign_receipt_and_commitment(
        &self,
        receipt: WorkerStreamReceipt,
    ) -> Result<(WorkerStreamReceipt, Ed448Signature, PqAttestation), WorkerSignerError> {
        self.ed448()?.sign_receipt_and_commitment(receipt)
    }

    fn sign_commitment(
        &self,
        receipt: &WorkerStreamReceipt,
    ) -> Result<Ed448Signature, WorkerSignerError> {
        self.ed448()?.sign_commitment(receipt)
    }

    fn solana_signer(&self) -> Arc<dyn Signer + Send + Sync> {
        Arc::clone(&self.keypair) as Arc<dyn Signer + Send + Sync>
    }
}
