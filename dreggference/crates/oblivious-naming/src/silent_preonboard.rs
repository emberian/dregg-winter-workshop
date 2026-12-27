// SPDX-License-Identifier: AGPL-3.0-or-later
//! Silent `pqtr-sched` pre-onboarding (`Mode E` `ek_R`-sealed seed release), `Rule 1`
//! approve-time incarnation advance, `Rule P` durable leaf puncture, zero-NIZK `dk_R` public
//! blame, and atomic `DRGPOOL5` + `ObliviousDirectory` self-custody graduation.
//!
//! Replaces interactive all-seat `GateSlot::new` (`SlotAssignment` signatures at send time) and
//! legacy `Letters` ring buffers with Pillar IV.3 of `docs/design/oblivious-naming-and-custody.md`,
//! modeled in Lean `PanZk.Bushel.SilentPreOnboarding` and
//! `Dreggference.ObliviousNaming.preonboardClaimCircuit` (`ObliviousNamingCircuits.lean`).

mod claim;
mod wal;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use dregg_belt::{BeltLatchRecord, BeltLatchState, FsBeltWal, LedgerCheckpoint};
use dsig_realcrypto::mldsa65;
use dsig_realcrypto::mlkem1024::{
    self, MlKem1024DecapsKey, CT_BYTES as MLKEM1024_CT_BYTES, EK_BYTES as MLKEM1024_EK_BYTES,
};
use dsig_sheetpan::sorted_gap_nft::Digest50;
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed, B32};
use pqtr_sched::{Access, Commitment, Epoch, FraudProof, Master, PublishedKey, Release, Tag};
use zeroize::Zeroizing;

use crate::{
    tshake32, tshake50, tshake_into, validate_canonical_name, NamingError, XofRng, ZeroRevealProofBackend,
    ZeroRevealTx,
};

/// Exact wire byte length of a per-seat `pqtr_sched::Commitment` (`4 + 8 + 8 + 4 + 32 = 56 B`).
pub const SCHEDULE_COMMITMENT_BYTES: usize = 56;

/// Exact wire byte length of the compact L1 pre-onboarding envelope anchor (`64 B`).
pub const PREONBOARD_L1_ANCHOR_BYTES: usize = 64;

/// Number of committee `SlotAssignment` signatures required at send time (`0`).
pub const SEND_TIME_COMMITTEE_SIGNATURES: usize = 0;

/// Domain tag for the 153-byte preimage in `ObliviousNamingCircuits.claimPolicyTag`.
pub const PREONBOARD_POLICY_TAG: &[u8; 17] = b"DRGPONB/POLICY/v2";
/// Domain tag for the 95-byte preimage in `ObliviousNamingCircuits.claimNfTag`.
pub const PREONBOARD_NF_TAG: &[u8; 13] = b"DRGPONB/NF/v2";
/// Domain tag for the 111-byte preimage in `ObliviousNamingCircuits.claimDestTag`.
pub const PREONBOARD_DEST_TAG: &[u8; 15] = b"DRGPONB/DEST/v2";
/// Domain tag for the 183-byte preimage in `ObliviousNamingCircuits.claimFactTag`.
pub const PREONBOARD_FACT_TAG: &[u8; 15] = b"DRGPONB/FACT/v2";

const PREONBOARD_EKR_TAG: &[u8] = b"DRGPONB/EKR/v2";
const PREONBOARD_NOTE_CM_TAG: &[u8] = b"DRGPONB/POOL5-NOTE-CM/v2";
const PREONBOARD_CT_DA_TAG: &[u8] = b"DRGPONB/CT-DA/v2";
const PREONBOARD_L1_PACK_TAG: &[u8] = b"DRGPONB/L1-ANCHOR64/v2";
const MODEE_HEADER_TAG: &[u8] = b"DRGPONB/MODEE-HDR/v2";
const MODEE_SIV_TAG: &[u8] = b"DRGPONB/MODEE-SIV/v2";
const MODEE_STREAM_TAG: &[u8] = b"DRGPONB/MODEE-STREAM/v2";
const MODEE_SIG_TAG: &[u8] = b"DRGPONB/MODEE-SIG/v2";
/// FIPS 204 context string for `Mode E` sealed share signatures.
pub const MODEE_SEAT_SIG_CTX: &[u8] = b"dregg/silent-preonboard/mode-e/v2";

/// Errors returned by silent `pqtr-sched` pre-onboarding, `Mode E` release, blame, and graduation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SilentPreOnboardError {
    InvalidOrigin(&'static str),
    Naming(NamingError),
    InvalidScheduleParameters(&'static str),
    Schedule(pqtr_sched::Error),
    InvalidEphemeralKemKey(String),
    ClaimNullifierMismatch,
    PolicyProofRejected(&'static str),
    IncarnationMismatch { expected: u64, got: u64 },
    SlotAlreadyConsumed,
    EscrowNotFound,
    EscrowExpired,
    EscrowNotExpired,
    EscrowMismatch,
    ClockRegression,
    IncarnationExhausted,
    InvalidApproval,
    EscrowAlreadySwept,
    ClaimNotFound,
    ClaimAlreadyApproved,
    SlotAlreadyPunctured,
    DurableWal(String),
    SeatSignatureFailed,
    UnauthenticatedSeatShare { seat: u32 },
    EphemeralKeyMismatch,
    IdentifiableBadSeat { seat: u32 },
    InsufficientValidShares { need: usize, got: usize },
    NoteCommitmentMismatch,
}

impl From<NamingError> for SilentPreOnboardError {
    fn from(e: NamingError) -> Self {
        Self::Naming(e)
    }
}

impl From<pqtr_sched::Error> for SilentPreOnboardError {
    fn from(e: pqtr_sched::Error) -> Self {
        Self::Schedule(e)
    }
}

/// Canonical 56-byte serialization of a `pqtr_sched::Commitment`
/// (`member:u32 || chain_id:u64 || epoch:u64 || count:u32 || root:[u8;32]`).
pub fn encode_schedule_commitment_56(c: &Commitment) -> [u8; SCHEDULE_COMMITMENT_BYTES] {
    let mut out = [0u8; SCHEDULE_COMMITMENT_BYTES];
    out[0..4].copy_from_slice(&c.member.to_le_bytes());
    out[4..12].copy_from_slice(&c.chain_id.to_le_bytes());
    out[12..20].copy_from_slice(&c.epoch.to_le_bytes());
    out[20..24].copy_from_slice(&c.count.to_le_bytes());
    out[24..56].copy_from_slice(&c.root);
    out
}

/// Decode a 56-byte `pqtr_sched::Commitment`.
pub fn decode_schedule_commitment_56(bytes: &[u8; SCHEDULE_COMMITMENT_BYTES]) -> Commitment {
    Commitment {
        member: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        chain_id: u64::from_le_bytes(bytes[4..12].try_into().unwrap()),
        epoch: u64::from_le_bytes(bytes[12..20].try_into().unwrap()),
        count: u32::from_le_bytes(bytes[20..24].try_into().unwrap()),
        root: bytes[24..56].try_into().unwrap(),
    }
}

/// Attested web origin classes supported by `pqtlsn` `X25519MLKEM768` pre-onboarding graduation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum WebOrigin {
    /// DNS/HTTPS domain origin (e.g. `"ember.software"`).
    Domain(String),
    /// GitHub identity / scope (e.g. `"github.com"`).
    Github(String),
    /// Bluesky ATProto PDS host (e.g. `"bsky.network"`).
    BlueskyPds(String),
}

impl WebOrigin {
    /// Same tag byte and length frame as Bushel WebOrigin.encode.
    pub fn encode_canonical_bytes(&self) -> Vec<u8> {
        let kind = match self {
            Self::Domain(_) => 0,
            Self::Github(_) => 1,
            Self::BlueskyPds(_) => 2,
        };
        let host = self.host_str().as_bytes();
        let mut bytes = vec![kind];
        bytes.extend_from_slice(&(host.len() as u64).to_le_bytes());
        bytes.extend_from_slice(host);
        bytes
    }

    pub fn origin_host_digest(&self) -> [u8; 32] {
        tshake32(&[b"DRGPONB/ORIGIN/v2", &self.encode_canonical_bytes()])
    }

    pub fn host_str(&self) -> &str {
        match self {
            Self::Domain(s) | Self::Github(s) | Self::BlueskyPds(s) => s.as_str(),
        }
    }

    pub fn validate(&self) -> Result<(), SilentPreOnboardError> {
        let h = self.host_str();
        if h.is_empty() || h.len() > 253 {
            return Err(SilentPreOnboardError::InvalidOrigin(
                "origin host must be 1..=253 bytes",
            ));
        }
        if h.bytes()
            .any(|b| !matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.'))
            || h.split('.').any(|label| {
                label.is_empty() || label.len() > 63 || label.starts_with('-') || label.ends_with('-')
            })
        {
            return Err(SilentPreOnboardError::InvalidOrigin(
                "origin host must be canonical lowercase ASCII hostname",
            ));
        }
        Ok(())
    }
}

/// Sender's private pre-onboarding policy opening `(origin, canonical_handle, sender_salt)`.
///
/// Only the 50-byte [`Self::claim_policy_commit`] touches the chain at send time; neither `origin`
/// nor `canonical_handle` appears on-ledger prior to the recipient's ZK graduation proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SilentPreOnboardPolicy {
    pub origin: WebOrigin,
    pub canonical_handle: String,
    pub sender_salt: [u8; 32],
}

impl SilentPreOnboardPolicy {
    pub fn new(
        origin: WebOrigin,
        canonical_handle: impl Into<String>,
        sender_salt: [u8; 32],
    ) -> Result<Self, SilentPreOnboardError> {
        origin.validate()?;
        let canonical_handle = canonical_handle.into();
        validate_canonical_name(canonical_handle.as_bytes())?;
        Ok(Self {
            origin,
            canonical_handle,
            sender_salt,
        })
    }

    /// Zero-padded 64-byte canonical handle buffer matching `ObliviousNaming.IsCanonicalPadded64`.
    pub fn padded_handle_64(&self) -> [u8; 64] {
        let mut buf = [0u8; 64];
        let raw = self.canonical_handle.as_bytes();
        buf[..raw.len()].copy_from_slice(raw);
        buf
    }

    /// TurboSHAKE256 over the canonical 153-byte policy preimage.
    pub fn claim_policy_commit(&self) -> Digest50 {
        tshake50(&[
            PREONBOARD_POLICY_TAG,
            &self.origin.origin_host_digest(),
            &(self.canonical_handle.len() as u64).to_le_bytes(),
            &self.padded_handle_64(),
            &self.sender_salt,
        ])
    }

    /// The notary authenticates this salted statement after checking account
    /// control. A different recipient key changes the fact, never the nullifier.
    pub fn derive_notary_fact_digest(
        &self,
        claim_nullifier: &[u8; 32],
        new_principal_pin: &[u8; 32],
        ek_r_digest: &[u8; 32],
    ) -> [u8; 32] {
        let dest = tshake32(&[
            PREONBOARD_DEST_TAG,
            claim_nullifier,
            new_principal_pin,
            ek_r_digest,
        ]);
        tshake32(&[
            PREONBOARD_FACT_TAG,
            &self.origin.origin_host_digest(),
            &(self.canonical_handle.len() as u64).to_le_bytes(),
            &self.padded_handle_64(),
            &self.sender_salt,
            &dest,
        ])
    }
}

pub fn derive_ek_r_digest(ek_r: &[u8; MLKEM1024_EK_BYTES]) -> [u8; 32] {
    tshake32(&[PREONBOARD_EKR_TAG, ek_r])
}

pub fn derive_tag_digest32(
    tag: Tag,
    gate: &[u8; 32],
    incarnation: u64,
    ct_da_digest: &[u8; 32],
    note_cm: &[u8; 32],
) -> [u8; 32] {
    let wire: [u8; 41] = tag.encode();
    tshake32(&[
        b"DRGPONB/TAG/v2",
        &wire,
        gate,
        &incarnation.to_le_bytes(),
        ct_da_digest,
        note_cm,
    ])
}

pub fn derive_claim_nullifier(tag_digest32: &[u8; 32], policy: &Digest50) -> [u8; 32] {
    tshake32(&[PREONBOARD_NF_TAG, tag_digest32, policy])
}

/// Derive the shielded `DRGPOOL5` stealth note commitment locked to `drgpool5_note_seed` and `value`.
pub fn derive_drgpool5_preonboard_note_cm(
    drgpool5_note_seed: &[u8; 32],
    claim_policy_commit: &Digest50,
    value: u64,
) -> [u8; 32] {
    tshake32(&[
        PREONBOARD_NOTE_CM_TAG,
        drgpool5_note_seed,
        claim_policy_commit,
        &value.to_le_bytes(),
    ])
}

/// On-ledger pre-onboarding anchor emitted at send time (`0` committee signatures, `0` handle leak).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SilentPreOnboardAnchor {
    pub slot_tag: Tag,
    pub claim_policy_commit: Digest50,
    pub ct_da_digest: [u8; 32],
    pub drgpool5_note_cm: [u8; 32],
    pub value: u64,
}

impl SilentPreOnboardAnchor {
    /// Pack into a compact 64-byte L1 anchor (`le8(slot_round) || policy_prefix_24B || anchor_fold_32B`).
    pub fn to_l1_anchor_64(&self) -> [u8; PREONBOARD_L1_ANCHOR_BYTES] {
        let fold = tshake32(&[
            PREONBOARD_L1_PACK_TAG,
            &self.slot_tag.encode(),
            &self.claim_policy_commit,
            &self.ct_da_digest,
            &self.drgpool5_note_cm,
            &self.value.to_le_bytes(),
        ]);
        let mut out = [0u8; PREONBOARD_L1_ANCHOR_BYTES];
        out[0..8].copy_from_slice(&self.slot_tag.slot.round.to_le_bytes());
        out[8..32].copy_from_slice(&self.claim_policy_commit[0..24]);
        out[32..64].copy_from_slice(&fold);
        out
    }
}

/// Non-interactive `(t, N)` pre-onboarding escrow over `pqtr_sched::{Commitment, Access, PublishedKey, Tag}`.
///
/// Unlike `GateSlot::new`, [`SilentPreOnboardEscrow::new`] requires **zero** `SlotAssignment`
/// signatures or send-time interaction with any committee seat: each seat's `PublishedKey` is
/// verified offline against its 56-byte epoch `Commitment`, and `claim_policy_commit` is bound as
/// the authenticated `Access` context.
pub struct SilentPreOnboardEscrow {
    slot_tag: Tag,
    threshold: usize,
    claim_policy_commit: Digest50,
    commitments: Vec<Commitment>,
    access: Access,
}

impl SilentPreOnboardEscrow {
    /// Construct a non-interactive `(threshold, N)` pre-onboarding escrow for `slot_tag`, verifying
    /// every seat's `PublishedKey` against its 56-byte `pqtr_sched::Commitment`.
    pub fn new(
        slot_tag: Tag,
        threshold: usize,
        claim_policy_commit: Digest50,
        seats: Vec<(Commitment, PublishedKey)>,
    ) -> Result<Self, SilentPreOnboardError> {
        if threshold == 0 || threshold > seats.len() {
            return Err(SilentPreOnboardError::InvalidScheduleParameters(
                "threshold must satisfy 1 <= t <= N",
            ));
        }
        let distinct_members: BTreeSet<u32> = seats.iter().map(|(c, _)| c.member).collect();
        if distinct_members.len() != seats.len() {
            return Err(SilentPreOnboardError::InvalidScheduleParameters(
                "duplicate seat member in committee",
            ));
        }
        let access = Access::threshold(slot_tag, threshold, &seats)?;
        let commitments = seats.into_iter().map(|(c, _)| c).collect();
        Ok(Self {
            slot_tag,
            threshold,
            claim_policy_commit,
            commitments,
            access,
        })
    }

    pub const fn slot_tag(&self) -> Tag {
        self.slot_tag
    }

    pub const fn threshold(&self) -> usize {
        self.threshold
    }

    pub const fn claim_policy_commit(&self) -> &Digest50 {
        &self.claim_policy_commit
    }

    pub fn commitments(&self) -> &[Commitment] {
        &self.commitments
    }

    /// Non-interactively encrypt `drgpool5_note_seed` to `(t, N)` seats for `slot_tag` under
    /// context `claim_policy_commit`, returning the public on-ledger anchor and DA ciphertext.
    pub fn seal_note_seed(
        &self,
        drgpool5_note_seed: &[u8; 32],
        value: u64,
    ) -> Result<(SilentPreOnboardAnchor, Vec<u8>), SilentPreOnboardError> {
        let ciphertext = self
            .access
            .encrypt(&self.claim_policy_commit, drgpool5_note_seed)?;
        let ct_da_digest = tshake32(&[PREONBOARD_CT_DA_TAG, &ciphertext]);
        let drgpool5_note_cm =
            derive_drgpool5_preonboard_note_cm(drgpool5_note_seed, &self.claim_policy_commit, value);
        let anchor = SilentPreOnboardAnchor {
            slot_tag: self.slot_tag,
            claim_policy_commit: self.claim_policy_commit,
            ct_da_digest,
            drgpool5_note_cm,
            value,
        };
        Ok((anchor, ciphertext))
    }

    /// Reconstruct `drgpool5_note_seed` from any `t` valid `pqtr_sched::Release`s for `slot_tag`.
    pub fn open_note_seed(
        &self,
        ciphertext: &[u8],
        releases: &[Release],
    ) -> Result<Zeroizing<[u8; 32]>, SilentPreOnboardError> {
        let plain = Zeroizing::new(
            self.access
                .decrypt(&self.claim_policy_commit, ciphertext, releases)?,
        );
        if plain.len() != 32 {
            return Err(SilentPreOnboardError::InvalidScheduleParameters(
                "decrypted pre-onboard secret is not 32 bytes",
            ));
        }
        let mut seed = Zeroizing::new([0u8; 32]);
        seed.copy_from_slice(&plain);
        Ok(seed)
    }
}

/// Only this digest, a signature and the opening proof are sent to the verifier.
/// The notary checks the canonical host, handle and destination before signing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreOnboardZkWitness {
    pub notary_fact_digest: [u8; 32],
    pub notary_signature: Vec<u8>,
    pub proof_bytes: Vec<u8>,
}

/// The integrating ledger chooses the verifier independently of the request.
/// Its commitment is covered by the approval certificate and recomputed
/// by each releasing seat before a share leaves the seat.
pub trait OriginVerifier {
    fn pin(&self) -> [u8; 32];
    fn verify_authorization(&self, req: &ModeEClaimRequest) -> Result<(), SilentPreOnboardError>;
}

/// Legacy ML-DSA-65 authority for standalone users of this crate.
#[derive(Clone)]
pub struct NotaryFactVerifier {
    pk: Vec<u8>,
}

impl NotaryFactVerifier {
    pub fn new(pk: Vec<u8>) -> Result<Self, SilentPreOnboardError> {
        if pk.len() != mldsa65::PK_BYTES {
            return Err(SilentPreOnboardError::PolicyProofRejected("invalid notary key"));
        }
        Ok(Self { pk })
    }

}

impl OriginVerifier for NotaryFactVerifier {
    fn pin(&self) -> [u8; 32] { seat_pk_digest(&self.pk) }

    fn verify_authorization(&self, req: &ModeEClaimRequest) -> Result<(), SilentPreOnboardError> {
        let w = &req.zk_witness;
        if !mldsa65::verify(
            &self.pk,
            &w.notary_fact_digest,
            PREONBOARD_FACT_TAG,
            &w.notary_signature,
        ) {
            return Err(SilentPreOnboardError::PolicyProofRejected(
                "invalid notary signature",
            ));
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModeEClaimRequest {
    pub gate_key: [u8; 32],
    pub incarnation: u64,
    pub slot_tag: Tag,
    pub claim_policy_commit: Digest50,
    pub ct_da_digest: [u8; 32],
    pub note_cm: [u8; 32],
    pub ek_r: [u8; MLKEM1024_EK_BYTES],
    pub new_principal_pin: [u8; 32],
    pub claim_nullifier: [u8; 32],
    pub zk_witness: PreOnboardZkWitness,
}

impl ModeEClaimRequest {
    /// Prepare the proof. The notary must independently compute and sign the
    /// same fact and the caller must attach that signature before submission.
    pub fn build(
        gate_key: [u8; 32],
        incarnation: u64,
        anchor: &SilentPreOnboardAnchor,
        policy: &SilentPreOnboardPolicy,
        ek_r: [u8; MLKEM1024_EK_BYTES],
        new_principal_pin: [u8; 32],
    ) -> Result<Self, SilentPreOnboardError> {
        policy.origin.validate()?;
        validate_canonical_name(policy.canonical_handle.as_bytes())?;
        mlkem1024::validate_ek(&ek_r)
            .map_err(|e| SilentPreOnboardError::InvalidEphemeralKemKey(format!("{e}")))?;
        let claim_policy_commit = policy.claim_policy_commit();
        if claim_policy_commit != anchor.claim_policy_commit {
            return Err(SilentPreOnboardError::EscrowMismatch);
        }
        let tag = derive_tag_digest32(
            anchor.slot_tag,
            &gate_key,
            incarnation,
            &anchor.ct_da_digest,
            &anchor.drgpool5_note_cm,
        );
        let claim_nullifier = derive_claim_nullifier(&tag, &claim_policy_commit);
        let notary_fact_digest = policy.derive_notary_fact_digest(
            &claim_nullifier,
            &new_principal_pin,
            &derive_ek_r_digest(&ek_r),
        );
        let mut req = Self {
            gate_key,
            incarnation,
            slot_tag: anchor.slot_tag,
            claim_policy_commit,
            ct_da_digest: anchor.ct_da_digest,
            note_cm: anchor.drgpool5_note_cm,
            ek_r,
            new_principal_pin,
            claim_nullifier,
            zk_witness: PreOnboardZkWitness {
                notary_fact_digest,
                notary_signature: Vec::new(),
                proof_bytes: Vec::new(),
            },
        };
        req.zk_witness.proof_bytes = req.prove_policy(policy)?;
        Ok(req)
    }

    pub fn tag_digest32(&self) -> [u8; 32] {
        derive_tag_digest32(
            self.slot_tag,
            &self.gate_key,
            self.incarnation,
            &self.ct_da_digest,
            &self.note_cm,
        )
    }

    pub fn verify_mode_e_claim(&self, verifier: &impl OriginVerifier) -> Result<(), SilentPreOnboardError> {
        verifier.verify_authorization(self)?;
        self.verify_policy_proof()
    }

    pub fn validate_well_formed(&self) -> Result<(), SilentPreOnboardError> {
        mlkem1024::validate_ek(&self.ek_r)
            .map_err(|e| SilentPreOnboardError::InvalidEphemeralKemKey(format!("{e}")))?;
        if self.claim_nullifier != derive_claim_nullifier(&self.tag_digest32(), &self.claim_policy_commit) {
            return Err(SilentPreOnboardError::ClaimNullifierMismatch);
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApprovedModeEClaim {
    pub request: ModeEClaimRequest,
    pub retry_attempt: u32,
    notary: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockedPreOnboardEscrow {
    pub gate_key: [u8; 32],
    pub incarnation: u64,
    pub anchor: SilentPreOnboardAnchor,
    pub refund: Option<RefundTerms>,
    swept: bool,
}

/// Bound when the sender funds the lock. The gate may be derived from the
/// note seed, so it is not an address for returning funds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefundTerms {
    pub sender: [u8; 32],
    pub expires_at: u64,
}

impl LockedPreOnboardEscrow {
    fn expired(&self, now: u64) -> bool {
        self.refund.is_some_and(|r| r.expires_at <= now)
    }

    fn refund_bytes(&self) -> [u8; 41] {
        let mut out = [0u8; 41];
        if let Some(r) = self.refund {
            out[0] = 1;
            out[1..33].copy_from_slice(&r.sender);
            out[33..].copy_from_slice(&r.expires_at.to_le_bytes());
        }
        out
    }

    fn check(&self, r: &ModeEClaimRequest) -> Result<(), SilentPreOnboardError> {
        if self.swept {
            return Err(SilentPreOnboardError::EscrowAlreadySwept);
        }
        if self.gate_key != r.gate_key
            || self.incarnation != r.incarnation
            || self.anchor.slot_tag != r.slot_tag
            || self.anchor.claim_policy_commit != r.claim_policy_commit
            || self.anchor.ct_da_digest != r.ct_da_digest
            || self.anchor.drgpool5_note_cm != r.note_cm
        {
            return Err(SilentPreOnboardError::EscrowMismatch);
        }
        Ok(())
    }
}

/// ML-DSA-65 context for a finalized, outstanding ledger approval, distinct
/// from the web notary's assertion and the seat's packet signature.
pub const APPROVAL_CTX: &[u8] = b"DRGPONB/LEDGER-APPROVAL/v2";

/// Borrow both records from the board. The board cannot sweep or refund
/// while a certificate is in use. Only the ledger signature travels on the wire.
pub struct ApprovedClaimCertificate<'a> {
    escrow: &'a LockedPreOnboardEscrow,
    approved: &'a ApprovedModeEClaim,
    ledger_signature: &'a [u8],
}

impl ApprovedClaimCertificate<'_> {
    fn digest(&self) -> [u8; 32] {
        tshake32(&[
            APPROVAL_CTX,
            &self.escrow.anchor.to_l1_anchor_64(),
            &self.escrow.refund_bytes(),
            &self.approved.notary,
            &self.approved.request.authorization_digest(),
        ])
    }

    fn verify(&self, ledger_pk: &[u8], verifier: &impl OriginVerifier) -> Result<(), SilentPreOnboardError> {
        let req = &self.approved.request;
        self.escrow.check(req)?;
        if self.approved.notary != verifier.pin()
            || !mldsa65::verify(ledger_pk, &self.digest(), APPROVAL_CTX, self.ledger_signature)
        {
            return Err(SilentPreOnboardError::InvalidApproval);
        }
        req.verify_mode_e_claim(verifier)
    }
}

#[derive(Clone, Default)]
pub struct PreOnboardIncarnationBoard {
    next_incarnations: BTreeMap<([u8; 32], Tag), u64>,
    consumed_slots: BTreeSet<Tag>,
    escrows: BTreeMap<Tag, LockedPreOnboardEscrow>,
    approved_by_nf: BTreeMap<[u8; 32], ApprovedModeEClaim>,
    now: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub struct SenderRefund {
    pub sender: [u8; 32],
    pub value: u64,
    pub note_cm: [u8; 32],
}

impl PreOnboardIncarnationBoard {
    /// Advance from the ledger clock, never a claimant-supplied time.
    pub fn advance_clock(&mut self, slot: u64) -> Result<(), SilentPreOnboardError> {
        if slot < self.now {
            return Err(SilentPreOnboardError::ClockRegression);
        }
        self.now = slot;
        Ok(())
    }

    pub fn next_incarnation(&self, gate_key: &[u8; 32], tag: Tag) -> u64 {
        self.next_incarnations
            .get(&(*gate_key, tag))
            .copied()
            .unwrap_or(0)
    }

    pub fn is_slot_consumed(&self, tag: Tag) -> bool {
        self.consumed_slots.contains(&tag)
    }

    /// Use the refund terms authenticated by the funding transaction. A
    /// non-refundable invoice has no expiration and cannot be timed out.
    pub fn lock_escrow(
        &mut self,
        gate_key: [u8; 32],
        incarnation: u64,
        anchor: SilentPreOnboardAnchor,
        refund: Option<RefundTerms>,
    ) -> Result<(), SilentPreOnboardError> {
        let expected = self.next_incarnation(&gate_key, anchor.slot_tag);
        if incarnation != expected {
            return Err(SilentPreOnboardError::IncarnationMismatch {
                expected,
                got: incarnation,
            });
        }
        if refund.is_some_and(|r| r.expires_at <= self.now) {
            return Err(SilentPreOnboardError::EscrowExpired);
        }
        if self.consumed_slots.contains(&anchor.slot_tag) || self.escrows.contains_key(&anchor.slot_tag) {
            return Err(SilentPreOnboardError::SlotAlreadyConsumed);
        }
        self.escrows.insert(
            anchor.slot_tag,
            LockedPreOnboardEscrow {
                gate_key,
                incarnation,
                anchor,
                refund,
                swept: false,
            },
        );
        Ok(())
    }

    fn consume(&mut self, gate: [u8; 32], tag: Tag) -> Result<(), SilentPreOnboardError> {
        let next = self
            .next_incarnation(&gate, tag)
            .checked_add(1)
            .ok_or(SilentPreOnboardError::IncarnationExhausted)?;
        if !self.consumed_slots.insert(tag) {
            return Err(SilentPreOnboardError::SlotAlreadyConsumed);
        }
        self.next_incarnations.insert((gate, tag), next);
        Ok(())
    }

    /// The ledger applies the returned credit in the same transaction. No
    /// caller chooses the refund address and no approved slot is refundable.
    pub fn refund_expired(&mut self, tag: Tag) -> Result<SenderRefund, SilentPreOnboardError> {
        let entry = self
            .escrows
            .get(&tag)
            .ok_or(SilentPreOnboardError::EscrowNotFound)?;
        if !entry.expired(self.now) {
            return Err(SilentPreOnboardError::EscrowNotExpired);
        }
        let refund = SenderRefund {
            sender: entry
                .refund
                .ok_or(SilentPreOnboardError::EscrowNotExpired)?
                .sender,
            value: entry.anchor.value,
            note_cm: entry.anchor.drgpool5_note_cm,
        };
        self.consume(entry.gate_key, tag)?;
        self.escrows.remove(&tag);
        Ok(refund)
    }

    pub fn approve_claim(
        &mut self,
        req: ModeEClaimRequest,
        verifier: &impl OriginVerifier,
    ) -> Result<ApprovedModeEClaim, SilentPreOnboardError> {
        let entry = self
            .escrows
            .get(&req.slot_tag)
            .ok_or(SilentPreOnboardError::EscrowNotFound)?;
        entry.check(&req)?;
        if entry.expired(self.now) {
            return Err(SilentPreOnboardError::EscrowExpired);
        }
        if self.is_slot_consumed(req.slot_tag) || self.approved_by_nf.contains_key(&req.claim_nullifier) {
            return Err(SilentPreOnboardError::ClaimAlreadyApproved);
        }
        let expected = self.next_incarnation(&req.gate_key, req.slot_tag);
        if expected != req.incarnation {
            return Err(SilentPreOnboardError::IncarnationMismatch {
                expected,
                got: req.incarnation,
            });
        }
        req.verify_mode_e_claim(verifier)?;
        self.consume(req.gate_key, req.slot_tag)?;
        let approved = ApprovedModeEClaim {
            request: req,
            retry_attempt: 1,
            notary: verifier.pin(),
        };
        self.approved_by_nf
            .insert(approved.request.claim_nullifier, approved.clone());
        Ok(approved)
    }

    /// A ledger signer computes this only from authenticated, finalized state.
    pub fn approval_digest(&self, nf: &[u8; 32]) -> Result<[u8; 32], SilentPreOnboardError> {
        Ok(self.approved_certificate(nf, &[])?.digest())
    }

    /// Use the current finalized ledger view, including on retries. A
    /// restarted board first replays its authenticated lock and approval
    /// records. A seat checkpoint alone is never authorization to deliver.
    pub fn approved_certificate<'a>(
        &'a self,
        nf: &[u8; 32],
        ledger_signature: &'a [u8],
    ) -> Result<ApprovedClaimCertificate<'a>, SilentPreOnboardError> {
        let approved = self
            .approved_by_nf
            .get(nf)
            .ok_or(SilentPreOnboardError::ClaimNotFound)?;
        let req = &approved.request;
        let escrow = self
            .escrows
            .get(&req.slot_tag)
            .ok_or(SilentPreOnboardError::EscrowNotFound)?;
        escrow.check(req)?;
        if req.claim_nullifier != *nf
            || !self.is_slot_consumed(req.slot_tag)
            || req.incarnation.checked_add(1) != Some(self.next_incarnation(&req.gate_key, req.slot_tag))
        {
            return Err(SilentPreOnboardError::InvalidApproval);
        }
        Ok(ApprovedClaimCertificate {
            escrow,
            approved,
            ledger_signature,
        })
    }

    /// `Rule 4`: paid delivery retry on an already-approved unswept claim reuses `ek_r` without
    /// advancing `next_incarnation` again.
    pub fn retry_claim(
        &mut self,
        claim_nullifier: &[u8; 32],
    ) -> Result<ApprovedModeEClaim, SilentPreOnboardError> {
        let approved = self
            .approved_by_nf
            .get_mut(claim_nullifier)
            .ok_or(SilentPreOnboardError::ClaimNotFound)?;
        let entry = self
            .escrows
            .get(&approved.request.slot_tag)
            .ok_or(SilentPreOnboardError::EscrowNotFound)?;
        if entry.swept {
            return Err(SilentPreOnboardError::EscrowAlreadySwept);
        }
        approved.retry_attempt = approved.retry_attempt.saturating_add(1);
        Ok(approved.clone())
    }

    /// Mark the escrow swept upon atomic `DRGPOOL5` + `ObliviousDirectory` graduation.
    pub fn mark_swept(&mut self, claim_nullifier: &[u8; 32]) -> Result<(), SilentPreOnboardError> {
        let approved = self
            .approved_by_nf
            .get(claim_nullifier)
            .ok_or(SilentPreOnboardError::ClaimNotFound)?;
        let entry = self
            .escrows
            .get_mut(&approved.request.slot_tag)
            .ok_or(SilentPreOnboardError::EscrowNotFound)?;
        if entry.swept {
            return Err(SilentPreOnboardError::EscrowAlreadySwept);
        }
        entry.swept = true;
        Ok(())
    }
}

fn mode_e_siv_tag(key: &[u8; 32], header: &[u8; 32], plaintext: &[u8]) -> [u8; 32] {
    tshake32(&[MODEE_SIV_TAG, key, header, plaintext])
}

fn mode_e_xor_stream(key: &[u8; 32], header: &[u8; 32], siv: &[u8; 32], input: &[u8]) -> Vec<u8> {
    let mut stream = Zeroizing::new(vec![0u8; input.len()]);
    tshake_into(&[MODEE_STREAM_TAG, key, header, siv], &mut stream);
    input.iter().zip(stream.iter()).map(|(&a, &b)| a ^ b).collect()
}

pub fn seat_pk_digest(pk: &[u8]) -> [u8; 32] {
    tshake32(&[b"DRGPONB/SEAT-PK/v2", pk])
}

/// One seat's `Mode E` sealed `pqtr_sched::Release` share addressed to `ek_r` and signed under
/// the seat's FIPS 204 `ML-DSA-65` authentication key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModeESealedShare {
    pub seat: u32,
    pub commitment_56: [u8; 56],
    pub seat_mldsa_pk_digest: [u8; 32],
    pub slot_tag: Tag,
    pub claim_policy_commit: Digest50,
    pub claim_nullifier: [u8; 32],
    pub ek_r: [u8; MLKEM1024_EK_BYTES],
    pub kem_ct: [u8; MLKEM1024_CT_BYTES],
    pub siv: [u8; 32],
    pub body: Vec<u8>,
    pub signature: Vec<u8>,
}

impl ModeESealedShare {
    pub fn header_digest(&self) -> [u8; 32] {
        Self::compute_header(
            self.seat,
            self.slot_tag,
            &self.claim_policy_commit,
            &self.claim_nullifier,
            &self.ek_r,
            &self.kem_ct,
            &self.commitment_56,
            &self.seat_mldsa_pk_digest,
        )
    }

    fn compute_header(
        seat: u32,
        slot_tag: Tag,
        claim_policy_commit: &Digest50,
        claim_nullifier: &[u8; 32],
        ek_r: &[u8; MLKEM1024_EK_BYTES],
        kem_ct: &[u8; MLKEM1024_CT_BYTES],
        commitment: &[u8; 56],
        pk_digest: &[u8; 32],
    ) -> [u8; 32] {
        tshake32(&[
            MODEE_HEADER_TAG,
            &seat.to_le_bytes(),
            &slot_tag.encode(),
            claim_policy_commit,
            claim_nullifier,
            ek_r,
            kem_ct,
            commitment,
            pk_digest,
        ])
    }

    pub fn signed_digest(&self) -> [u8; 32] {
        Self::compute_signed_digest(&self.header_digest(), &self.siv, &self.body)
    }

    fn compute_signed_digest(header: &[u8; 32], siv: &[u8; 32], body: &[u8]) -> [u8; 32] {
        tshake32(&[
            MODEE_SIG_TAG,
            header,
            &(body.len() as u64).to_le_bytes(),
            siv,
            body,
        ])
    }

    /// Verify the seat's `ML-DSA-65` signature and request binding.
    pub fn verify_signature(
        &self,
        seat_auth_pk: &[u8],
        expected_tag: Tag,
        expected_policy: &Digest50,
        expected_ek_r: &[u8; MLKEM1024_EK_BYTES],
    ) -> Result<(), SilentPreOnboardError> {
        if self.seat_mldsa_pk_digest != seat_pk_digest(seat_auth_pk)
            || self.slot_tag != expected_tag
            || self.claim_policy_commit != *expected_policy
            || self.ek_r != *expected_ek_r
            || !mldsa65::verify(
                seat_auth_pk,
                &self.signed_digest(),
                MODEE_SEAT_SIG_CTX,
                &self.signature,
            )
        {
            return Err(SilentPreOnboardError::UnauthenticatedSeatShare { seat: self.seat });
        }
        Ok(())
    }

    /// Unseal with the claimant's single-use `MlKem1024DecapsKey` and verify the `pqtr_sched::Release`
    /// against `seat_commitment` (including `FraudProof` key-derivation consistency).
    pub fn unseal_and_verify(
        &self,
        dk_r: &MlKem1024DecapsKey,
        seat_commitment: &Commitment,
        seat_auth_pk: &[u8],
        expected_tag: Tag,
        expected_policy: &Digest50,
    ) -> Result<Release, SilentPreOnboardError> {
        if dk_r.encapsulation_key() != &self.ek_r {
            return Err(SilentPreOnboardError::EphemeralKeyMismatch);
        }
        if self.seat != seat_commitment.member
            || self.commitment_56 != encode_schedule_commitment_56(seat_commitment)
        {
            return Err(SilentPreOnboardError::UnauthenticatedSeatShare { seat: self.seat });
        }
        self.verify_signature(seat_auth_pk, expected_tag, expected_policy, &self.ek_r)?;
        let bad_seat = SilentPreOnboardError::IdentifiableBadSeat { seat: self.seat };
        let shared_key = Zeroizing::new(dk_r.decapsulate(&self.kem_ct).map_err(|_| bad_seat.clone())?);
        let header = self.header_digest();
        let plain = Zeroizing::new(mode_e_xor_stream(&shared_key, &header, &self.siv, &self.body));
        let expected_siv = mode_e_siv_tag(&shared_key, &header, &plain);
        if expected_siv != self.siv {
            return Err(bad_seat);
        }
        let release = Release::decode(&plain).map_err(|_| bad_seat.clone())?;
        if release.verify(seat_commitment, expected_tag).is_err()
            || FraudProof(release.clone()).verify(seat_commitment).is_ok()
        {
            return Err(bad_seat);
        }
        Ok(release)
    }
}

fn seat_keypair(seed: &[u8; 32]) -> (Vec<u8>, ExpandedSigningKey<MlDsa65>) {
    let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from(*seed));
    (sk.verifying_key().encode().to_vec(), sk)
}

fn sign_seat_digest(
    sk: &ExpandedSigningKey<MlDsa65>,
    digest: &[u8; 32],
    randomness: &[u8; 32],
) -> Result<Vec<u8>, SilentPreOnboardError> {
    // sign_internal takes the framed FIPS 204 message, including the same context used by verify.
    let message = mldsa65::format_message(digest, MODEE_SEAT_SIG_CTX)
        .ok_or(SilentPreOnboardError::SeatSignatureFailed)?;
    Ok(sk
        .sign_internal(&[&message], &B32::from(*randomness))
        .encode()
        .to_vec())
}

/// Provision the ledger verification key independently of claimants. Keep the
/// returned WAL checkpoint outside the seat disk to detect full disk rollback.
pub struct SilentPreOnboardSeat {
    member: u32,
    master: Master,
    epoch: Epoch,
    auth_pk: Vec<u8>,
    auth_sk: ExpandedSigningKey<MlDsa65>,
    wal: FsBeltWal,
    master_store_path: PathBuf,
    ledger_pk: Vec<u8>,
    cache: BTreeMap<Tag, ([u8; 32], ModeESealedShare)>,
    failed: bool,
}

impl SilentPreOnboardSeat {
    /// Provision a fresh seat with durable `FsBeltWal` + punctured-master store under `dir`.
    pub fn provision(
        member: u32,
        master: Master,
        tags: &[Tag],
        keypair_seed: [u8; 32],
        dir: impl AsRef<Path>,
        wal_key: [u8; 32],
        ledger_pk: Vec<u8>,
    ) -> Result<Self, SilentPreOnboardError> {
        if ledger_pk.len() != mldsa65::PK_BYTES {
            return Err(SilentPreOnboardError::InvalidApproval);
        }
        fs::create_dir_all(dir.as_ref()).map_err(|e| SilentPreOnboardError::DurableWal(e.to_string()))?;
        let epoch = master.commit(member, tags)?;
        let (auth_pk, auth_sk) = seat_keypair(&keypair_seed);
        let wal_path = dir.as_ref().join(format!("seat-{member}.belt.wal"));
        let master_store_path = dir.as_ref().join(format!("seat-{member}.master.bin"));
        let wal = FsBeltWal::provision_genesis(&wal_path, wal_key)
            .map_err(|e| SilentPreOnboardError::DurableWal(format!("{e:?}")))?;
        let mut seat = Self {
            ledger_pk,
            cache: BTreeMap::new(),
            failed: false,
            member,
            master,
            epoch,
            auth_pk,
            auth_sk,
            wal,
            master_store_path,
        };
        seat.persist()?;
        Ok(seat)
    }

    /// Restore a seat after crash/restart from its durable `FsBeltWal` floor and persisted punctured
    /// `Master`, passing the pre-committed public `epoch` schedule.
    pub fn restore_with_epoch(
        member: u32,
        epoch: Epoch,
        keypair_seed: [u8; 32],
        dir: impl AsRef<Path>,
        wal_key: [u8; 32],
        ledger_pk: Vec<u8>,
        floor: LedgerCheckpoint,
    ) -> Result<Self, SilentPreOnboardError> {
        if epoch.commitment().member != member {
            return Err(SilentPreOnboardError::InvalidScheduleParameters(
                "epoch commitment member mismatch on restore",
            ));
        }
        let wal_path = dir.as_ref().join(format!("seat-{member}.belt.wal"));
        let master_store_path = dir.as_ref().join(format!("seat-{member}.master.bin"));
        let wal = FsBeltWal::open_existing_at_least(&wal_path, wal_key, floor)
            .map_err(|e| SilentPreOnboardError::DurableWal(format!("{e:?}")))?;
        let (auth_pk, auth_sk) = seat_keypair(&keypair_seed);
        let (master, cache) = Self::recover(&wal, &master_store_path, &epoch, &auth_pk, &ledger_pk)?;
        Ok(Self {
            member,
            master,
            epoch,
            auth_pk,
            auth_sk,
            wal,
            master_store_path,
            ledger_pk,
            cache,
            failed: false,
        })
    }

    pub const fn member(&self) -> u32 {
        self.member
    }

    pub fn commitment(&self) -> Commitment {
        self.epoch.commitment()
    }

    pub fn commitment_bytes_56(&self) -> [u8; SCHEDULE_COMMITMENT_BYTES] {
        encode_schedule_commitment_56(&self.epoch.commitment())
    }

    pub fn epoch(&self) -> &Epoch {
        &self.epoch
    }

    pub fn auth_pk_bytes(&self) -> &[u8] {
        &self.auth_pk
    }

    pub fn checkpoint(&self) -> LedgerCheckpoint {
        self.wal.checkpoint()
    }

    pub fn publish_slot_key(&self, tag: Tag) -> Result<PublishedKey, SilentPreOnboardError> {
        Ok(self.epoch.publish(tag)?)
    }

    pub fn is_slot_live(&self, tag: Tag) -> bool {
        self.master.covers(tag)
    }

    /// Verify the signed ledger lock, proof and notary before touching even
    /// the retry cache. The approved request is read directly from the board.
    pub fn seal_mode_e_release(
        &mut self,
        certificate: &ApprovedClaimCertificate<'_>,
        verifier: &impl OriginVerifier,
        rng: &mut XofRng,
    ) -> Result<ModeESealedShare, SilentPreOnboardError> {
        if self.failed {
            return Err(SilentPreOnboardError::DurableWal(
                "reopen after storage failure".into(),
            ));
        }
        certificate.verify(&self.ledger_pk, verifier)?;
        let req = &certificate.approved.request;
        let id = certificate.digest();
        if let Some((cached, packet)) = self.cache.get(&req.slot_tag) {
            if *cached != id || packet.ek_r != req.ek_r {
                return Err(SilentPreOnboardError::SlotAlreadyPunctured);
            }
            return Ok(packet.clone());
        }
        if !self.master.covers(req.slot_tag) {
            return Err(SilentPreOnboardError::SlotAlreadyPunctured);
        }
        let mut release = self.master.release(&self.epoch, req.slot_tag)?;
        let encoded = release.encode();
        release.seed.fill(0);
        let encoded_release = Zeroizing::new(encoded?);
        let commitment_56 = self.commitment_bytes_56();
        let seat_mldsa_pk_digest = seat_pk_digest(&self.auth_pk);
        let mut encaps_coins = Zeroizing::new([0u8; 32]);
        rng.fill(&mut encaps_coins[..]);
        let (kem_ct, shared_key_raw) = mlkem1024::encapsulate_deterministic(&req.ek_r, &encaps_coins)
            .map_err(|e| SilentPreOnboardError::InvalidEphemeralKemKey(format!("{e}")))?;
        let shared_key = Zeroizing::new(shared_key_raw);
        let header = ModeESealedShare::compute_header(
            self.member,
            req.slot_tag,
            &req.claim_policy_commit,
            &req.claim_nullifier,
            &req.ek_r,
            &kem_ct,
            &commitment_56,
            &seat_mldsa_pk_digest,
        );
        let siv = mode_e_siv_tag(&shared_key, &header, &encoded_release);
        let body = mode_e_xor_stream(&shared_key, &header, &siv, &encoded_release);
        let signed_digest = ModeESealedShare::compute_signed_digest(&header, &siv, &body);
        let mut sign_rnd = Zeroizing::new([0u8; 32]);
        rng.fill(&mut sign_rnd[..]);
        let signature = sign_seat_digest(&self.auth_sk, &signed_digest, &sign_rnd)?;

        let packet = ModeESealedShare {
            seat: self.member,
            commitment_56,
            seat_mldsa_pk_digest,
            slot_tag: req.slot_tag,
            claim_policy_commit: req.claim_policy_commit,
            claim_nullifier: req.claim_nullifier,
            ek_r: req.ek_r,
            kem_ct,
            siv,
            body,
            signature,
        };
        drop(encoded_release);
        self.master.puncture(req.slot_tag);
        if self.master.covers(req.slot_tag) {
            self.failed = true;
            return Err(SilentPreOnboardError::DurableWal("puncture failed".into()));
        }
        self.cache.insert(req.slot_tag, (id, packet.clone()));
        self.persist()?;
        Ok(packet)
    }
}

/// Verdict of [`ModeEBlameJudge::verify_blame`] when a claimant reveals single-use `dk_r_seed`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlameVerdict {
    /// The seat's signed share unsealed to a valid `pqtr_sched::Release` matching its 56 B commitment.
    ValidShare(Release),
    /// Deterministic conviction: the seat signed a malformed KEM/SIV ciphertext, unparseable release,
    /// wrong Merkle leaf, or `FraudProof` seed against its 56 B `Commitment`.
    ConvictedSeat { seat: u32 },
    /// Unsigned/tampered message, wrong request header, or `dk_r_seed` does not generate `expected_ek_r`:
    /// nobody is convicted.
    InvalidComplaint,
}

/// Zero-NIZK public blame judge for `Mode E` sealed seed releases.
pub struct ModeEBlameJudge;

impl ModeEBlameJudge {
    /// Deterministically evaluate a public blame complaint from the 64-byte seed `d || z` of the
    /// claimant's single-use `ML-KEM-1024` key `expected_ek_r`.
    pub fn verify_blame(
        dk_r_seed: &[u8; 64],
        expected_ek_r: &[u8; MLKEM1024_EK_BYTES],
        expected_tag: Tag,
        expected_policy: &Digest50,
        seat_commitment: &Commitment,
        seat_auth_pk: &[u8],
        share: &ModeESealedShare,
    ) -> BlameVerdict {
        let d: &[u8; 32] = dk_r_seed[0..32].try_into().unwrap();
        let z: &[u8; 32] = dk_r_seed[32..64].try_into().unwrap();
        let dk = MlKem1024DecapsKey::keygen_from_seed(d, z);
        if dk.encapsulation_key() != expected_ek_r || share.seat != seat_commitment.member {
            return BlameVerdict::InvalidComplaint;
        }
        if share
            .verify_signature(seat_auth_pk, expected_tag, expected_policy, expected_ek_r)
            .is_err()
        {
            return BlameVerdict::InvalidComplaint;
        }
        match share.unseal_and_verify(&dk, seat_commitment, seat_auth_pk, expected_tag, expected_policy) {
            Ok(rel) => BlameVerdict::ValidShare(rel),
            Err(SilentPreOnboardError::IdentifiableBadSeat { seat }) => BlameVerdict::ConvictedSeat { seat },
            Err(_) => BlameVerdict::InvalidComplaint,
        }
    }
}

/// Self-custodied principal descriptor produced upon atomic pre-onboarding graduation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraduatedPrincipalDescriptor {
    pub origin: WebOrigin,
    pub canonical_handle: String,
    pub principal_pin: [u8; 32],
    pub record_seq: u64,
}

/// Output of claiming a `SilentPreOnboardEscrow` and graduating into `DRGPOOL5` + `ObliviousDirectory`.
pub struct GraduatedClaimOutput {
    pub drgpool5_note_seed: Zeroizing<[u8; 32]>,
    pub drgpool5_note_cm: [u8; 32],
    pub value: u64,
    pub claim_nullifier: [u8; 32],
    pub principal: GraduatedPrincipalDescriptor,
}

impl GraduatedClaimOutput {
    /// Unseal `shares` with `dk_r`, reconstruct `drgpool5_note_seed` from `>= t` valid seats,
    /// verify conservation against `anchor.drgpool5_note_cm`, and bind `principal_pin` (`record_seq = 1`).
    pub fn claim_and_graduate(
        escrow: &SilentPreOnboardEscrow,
        anchor: &SilentPreOnboardAnchor,
        ciphertext: &[u8],
        req: &ModeEClaimRequest,
        dk_r: &MlKem1024DecapsKey,
        policy: &SilentPreOnboardPolicy,
        seat_directory: &[(Commitment, &[u8])],
        shares: &[ModeESealedShare],
    ) -> Result<Self, SilentPreOnboardError> {
        req.validate_well_formed()?;
        policy.origin.validate()?;
        validate_canonical_name(policy.canonical_handle.as_bytes())?;
        if anchor.slot_tag != escrow.slot_tag()
            || anchor.slot_tag != req.slot_tag
            || anchor.claim_policy_commit != policy.claim_policy_commit()
            || anchor.claim_policy_commit != *escrow.claim_policy_commit()
            || anchor.claim_policy_commit != req.claim_policy_commit
            || anchor.ct_da_digest != req.ct_da_digest
            || anchor.ct_da_digest != tshake32(&[PREONBOARD_CT_DA_TAG, ciphertext])
            || anchor.drgpool5_note_cm != req.note_cm
            || dk_r.encapsulation_key() != &req.ek_r
            || req.zk_witness.notary_fact_digest
                != policy.derive_notary_fact_digest(
                    &req.claim_nullifier,
                    &req.new_principal_pin,
                    &derive_ek_r_digest(&req.ek_r),
                )
        {
            return Err(SilentPreOnboardError::EscrowMismatch);
        }
        let mut releases = Vec::with_capacity(shares.len());
        let mut seen_seats = BTreeSet::new();
        for sh in shares {
            if sh.claim_nullifier != req.claim_nullifier || !seen_seats.insert(sh.seat) {
                continue;
            }
            let Some((commit, auth_pk)) = seat_directory.iter().find(|(c, _)| c.member == sh.seat) else {
                continue;
            };
            let rel = sh.unseal_and_verify(
                dk_r,
                commit,
                auth_pk,
                anchor.slot_tag,
                &anchor.claim_policy_commit,
            )?;
            releases.push(rel);
        }
        if releases.len() < escrow.threshold() {
            return Err(SilentPreOnboardError::InsufficientValidShares {
                need: escrow.threshold(),
                got: releases.len(),
            });
        }
        let drgpool5_note_seed = escrow.open_note_seed(ciphertext, &releases)?;
        let expected_cm = derive_drgpool5_preonboard_note_cm(
            &drgpool5_note_seed,
            &anchor.claim_policy_commit,
            anchor.value,
        );
        if expected_cm != anchor.drgpool5_note_cm {
            return Err(SilentPreOnboardError::NoteCommitmentMismatch);
        }
        Ok(Self {
            drgpool5_note_seed,
            drgpool5_note_cm: expected_cm,
            value: anchor.value,
            claim_nullifier: req.claim_nullifier,
            principal: GraduatedPrincipalDescriptor {
                origin: policy.origin.clone(),
                canonical_handle: policy.canonical_handle.clone(),
                principal_pin: req.new_principal_pin,
                record_seq: 1,
            },
        })
    }

    /// Build a 1-step `ZeroRevealTx` registering the newly graduated self-custodied handle in
    /// [`crate::ObliviousDirectory`].
    pub fn build_graduation_zero_reveal_tx(
        &self,
        job: &crate::job::Job,
        backend: ZeroRevealProofBackend,
    ) -> Result<ZeroRevealTx, NamingError> {
        ZeroRevealTx::of_job(job, backend)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pqtr_sched::{Kind, Slot};

    fn test_slot(round: u64) -> Tag {
        Tag::new(
            Kind::OwnChain,
            Slot {
                chain_id: 42,
                epoch: 7,
                round,
                outcome: 0,
            },
        )
    }

    fn keygen_ephemeral(seed_byte: u8) -> ([u8; 64], MlKem1024DecapsKey, [u8; MLKEM1024_EK_BYTES]) {
        let mut seed64 = [0u8; 64];
        for (i, b) in seed64.iter_mut().enumerate() {
            *b = seed_byte.wrapping_add(i as u8);
        }
        let d: [u8; 32] = seed64[0..32].try_into().unwrap();
        let z: [u8; 32] = seed64[32..64].try_into().unwrap();
        let dk = MlKem1024DecapsKey::keygen_from_seed(&d, &z);
        let ek = *dk.encapsulation_key();
        (seed64, dk, ek)
    }

    const GATE: [u8; 32] = [9; 32];

    fn terms(expires_at: u64) -> Option<RefundTerms> {
        Some(RefundTerms {
            sender: [0x8f; 32],
            expires_at,
        })
    }

    fn sign(seed: u8, ctx: &[u8], digest: &[u8]) -> Vec<u8> {
        let (_, sk) = seat_keypair(&[seed; 32]);
        let m = mldsa65::format_message(digest, ctx).unwrap();
        sk.sign_internal(&[&m], &B32::from([0x56; 32])).encode().to_vec()
    }

    fn ledger_pk() -> Vec<u8> {
        seat_keypair(&[0x61; 32]).0
    }

    fn notary() -> NotaryFactVerifier {
        NotaryFactVerifier::new(seat_keypair(&[0x62; 32]).0).unwrap()
    }

    fn request(
        policy: &SilentPreOnboardPolicy,
        anchor: &SilentPreOnboardAnchor,
        ek: [u8; MLKEM1024_EK_BYTES],
    ) -> ModeEClaimRequest {
        let mut r = ModeEClaimRequest::build(GATE, 0, anchor, policy, ek, [0x45; 32]).unwrap();
        r.zk_witness.notary_signature = sign(0x62, PREONBOARD_FACT_TAG, &r.zk_witness.notary_fact_digest);
        r
    }

    fn approval(board: &PreOnboardIncarnationBoard, nf: &[u8; 32]) -> Vec<u8> {
        sign(0x61, APPROVAL_CTX, &board.approval_digest(nf).unwrap())
    }

    fn policy(host: &str) -> SilentPreOnboardPolicy {
        SilentPreOnboardPolicy::new(WebOrigin::Domain(host.into()), "bob", [0x55; 32]).unwrap()
    }

    fn anchor(p: &SilentPreOnboardPolicy, tag: Tag) -> SilentPreOnboardAnchor {
        SilentPreOnboardAnchor {
            slot_tag: tag,
            claim_policy_commit: p.claim_policy_commit(),
            ct_da_digest: [1; 32],
            drgpool5_note_cm: [2; 32],
            value: 75,
        }
    }

    // Independent TurboSHAKE256 vectors (domain 31), including both rate boundaries.
    #[test]
    fn canonical_origin_and_full_tag_known_answers() {
        let p = policy("ember.software");
        let a = anchor(&p, test_slot(7));
        let tag = derive_tag_digest32(a.slot_tag, &GATE, 0, &a.ct_da_digest, &a.drgpool5_note_cm);
        let nf = derive_claim_nullifier(&tag, &a.claim_policy_commit);
        let fact = p.derive_notary_fact_digest(&nf, &[0x45; 32], &[0x21; 32]);
        assert_eq!(
            p.origin.origin_host_digest(),
            [
                120, 77, 181, 224, 144, 242, 89, 197, 228, 57, 245, 211, 102, 228, 229, 70, 93, 154, 74, 93,
                48, 93, 208, 66, 74, 63, 216, 213, 76, 37, 15, 179
            ]
        );
        assert_eq!(
            tag,
            [
                202, 183, 98, 77, 156, 37, 128, 21, 33, 207, 132, 69, 235, 193, 207, 118, 20, 51, 84, 251,
                80, 13, 134, 219, 194, 30, 240, 183, 167, 147, 188, 130
            ]
        );
        assert_eq!(
            a.claim_policy_commit,
            [
                195, 180, 145, 93, 35, 99, 228, 75, 156, 233, 148, 130, 163, 220, 21, 8, 96, 206, 225, 242,
                44, 151, 165, 28, 127, 29, 26, 83, 213, 44, 233, 183, 80, 106, 209, 116, 184, 198, 177, 206,
                190, 170, 231, 254, 35, 56, 72, 119, 97, 180
            ]
        );
        assert_eq!(
            nf,
            [
                142, 136, 199, 135, 146, 164, 228, 202, 206, 185, 74, 238, 15, 38, 241, 11, 239, 80, 70, 166,
                34, 127, 34, 145, 103, 121, 174, 241, 15, 140, 16, 52
            ]
        );
        assert_eq!(
            fact,
            [
                131, 96, 60, 253, 11, 136, 102, 82, 178, 113, 59, 8, 252, 6, 30, 41, 104, 20, 96, 5, 226, 1,
                0, 27, 142, 40, 24, 218, 117, 230, 87, 241
            ]
        );
    }

    #[test]
    fn policy_proof_round_trip_and_mutations() {
        let p = policy("ember.software");
        let other = policy("evil.example");
        assert_ne!(p.claim_policy_commit(), other.claim_policy_commit());
        assert_ne!(
            p.origin.origin_host_digest(),
            WebOrigin::Github("ember.software".into()).origin_host_digest()
        );
        for host in ["a..com", "a.-b", "abc-.com", "UPPER.example"] {
            assert!(WebOrigin::Domain(host.into()).validate().is_err());
        }
        let a = anchor(&p, test_slot(7));
        let r = request(&p, &a, keygen_ephemeral(0x43).2);
        r.verify_mode_e_claim(&notary()).unwrap();
        let mut bad = r.clone();
        bad.zk_witness.notary_signature.clear();
        assert!(bad.verify_mode_e_claim(&notary()).is_err());
        assert!(r
            .verify_mode_e_claim(&NotaryFactVerifier::new(ledger_pk()).unwrap())
            .is_err());
        let mut different_key = request(&p, &a, keygen_ephemeral(0x44).2);
        assert_eq!(r.claim_nullifier, different_key.claim_nullifier);
        assert_ne!(
            r.zk_witness.notary_fact_digest,
            different_key.zk_witness.notary_fact_digest
        );
        different_key.zk_witness.notary_signature = r.zk_witness.notary_signature.clone();
        assert!(different_key.verify_mode_e_claim(&notary()).is_err());
        // Even a proof freshly produced against the wrong public fact must fail.
        let mut substituted = r.clone();
        substituted.zk_witness.notary_fact_digest = other.derive_notary_fact_digest(
            &r.claim_nullifier,
            &r.new_principal_pin,
            &derive_ek_r_digest(&r.ek_r),
        );
        assert_ne!(
            substituted.zk_witness.notary_fact_digest,
            r.zk_witness.notary_fact_digest
        );
        if let Ok(proof) = substituted.prove_policy(&p) {
            substituted.zk_witness.proof_bytes = proof;
            assert!(substituted.verify_policy_proof().is_err());
        }
        for change in 0..16 {
            let mut bad = r.clone();
            match change {
                0 => bad.claim_policy_commit[49] ^= 1,
                1 => bad.slot_tag = test_slot(8),
                2 => bad.ek_r = different_key.ek_r,
                3 => bad.new_principal_pin[0] ^= 1,
                4 => bad.claim_nullifier[31] ^= 1,
                5 => bad.incarnation += 1,
                6 => bad.zk_witness.notary_fact_digest[0] ^= 1,
                7 => bad.zk_witness.proof_bytes.push(0),
                8 => bad.zk_witness.proof_bytes[100] ^= 1,
                9 => bad.slot_tag.kind = Kind::Clock,
                10 => bad.slot_tag.slot.chain_id += 1,
                11 => bad.slot_tag.slot.epoch += 1,
                12 => bad.slot_tag.slot.outcome += 1,
                13 => bad.ct_da_digest[31] ^= 1,
                14 => bad.note_cm[0] ^= 1,
                _ => bad.gate_key[31] ^= 1,
            }
            assert!(bad.verify_policy_proof().is_err(), "mutation {change}");
        }
    }

    #[test]
    fn expired_lock_refunds_only_the_sender_once() {
        let mut b = PreOnboardIncarnationBoard::default();
        let a = anchor(&policy("example.org"), test_slot(0));
        b.lock_escrow(GATE, 0, a, terms(5)).unwrap();
        b.advance_clock(4).unwrap();
        assert_eq!(
            b.refund_expired(a.slot_tag),
            Err(SilentPreOnboardError::EscrowNotExpired)
        );
        b.advance_clock(5).unwrap();
        assert!(b.advance_clock(3).is_err());
        assert_eq!(
            b.refund_expired(a.slot_tag).unwrap(),
            SenderRefund {
                sender: [0x8f; 32],
                value: a.value,
                note_cm: a.drgpool5_note_cm
            }
        );
        assert!(b.refund_expired(a.slot_tag).is_err());
        assert!(b.lock_escrow(GATE, 1, a, terms(10)).is_err());
        assert_eq!(b.next_incarnation(&GATE, a.slot_tag), 1);
    }

    #[test]
    fn wire_sizes_and_zero_signature_preonboard_to_graduation_e2e() {
        let tmp = tempfile::tempdir().unwrap();
        let tags = [test_slot(0), test_slot(1)];
        let mut seats: Vec<_> = (0..3)
            .map(|i| {
                let m = Master::from_secret(Zeroizing::new([0x10 + i as u8; 32]));
                SilentPreOnboardSeat::provision(
                    i,
                    m,
                    &tags,
                    [0x40 + i as u8; 32],
                    tmp.path(),
                    [0x80 + i as u8; 32],
                    ledger_pk(),
                )
                .unwrap()
            })
            .collect();
        for s in &seats {
            assert_eq!(
                decode_schedule_commitment_56(&s.commitment_bytes_56()),
                s.commitment()
            );
        }
        assert_eq!(SEND_TIME_COMMITTEE_SIGNATURES, 0);
        let p = policy("ember.software");
        let published = seats
            .iter()
            .map(|s| (s.commitment(), s.publish_slot_key(tags[0]).unwrap()))
            .collect();
        let escrow = SilentPreOnboardEscrow::new(tags[0], 2, p.claim_policy_commit(), published).unwrap();
        let seed = [0xA7; 32];
        let (a, ciphertext) = escrow.seal_note_seed(&seed, 50_000_000).unwrap();
        assert_eq!(a.to_l1_anchor_64().len(), 64);
        let mut board = PreOnboardIncarnationBoard::default();
        let carol =
            SilentPreOnboardPolicy::new(WebOrigin::Github("github.com".into()), "carol", [6; 32]).unwrap();
        let a2 = anchor(&carol, tags[1]);
        board.lock_escrow(GATE, 0, a, terms(100)).unwrap();
        board.lock_escrow(GATE, 0, a2, terms(100)).unwrap();
        let (_, dk, ek) = keygen_ephemeral(0xc1);
        let req = request(&p, &a, ek);
        let req2 = request(&carol, &a2, keygen_ephemeral(0xc2).2);
        let v = notary();
        board.approve_claim(req.clone(), &v).unwrap();
        assert!(board.lock_escrow(GATE, 1, a, terms(101)).is_err());
        assert_eq!(board.next_incarnation(&GATE, tags[0]), 1);
        assert_eq!(board.next_incarnation(&GATE, tags[1]), 0);
        board.approve_claim(req2.clone(), &v).unwrap();
        board.advance_clock(100).unwrap();
        assert!(board.refund_expired(tags[0]).is_err());
        let sig = approval(&board, &req.claim_nullifier);
        assert_eq!(board.retry_claim(&req.claim_nullifier).unwrap().retry_attempt, 2);
        let cert = board.approved_certificate(&req.claim_nullifier, &sig).unwrap();
        let mut rng = XofRng::from_seed([0x77; 32]);
        let sh0 = seats[0].seal_mode_e_release(&cert, &v, &mut rng).unwrap();
        let sh2 = seats[2].seal_mode_e_release(&cert, &v, &mut rng).unwrap();
        assert!(!seats[0].is_slot_live(tags[0]));
        assert!(seats[0].is_slot_live(tags[1]));
        let sig2 = approval(&board, &req2.claim_nullifier);
        let cert2 = board.approved_certificate(&req2.claim_nullifier, &sig2).unwrap();
        seats[0].seal_mode_e_release(&cert2, &v, &mut rng).unwrap();
        assert_eq!(seats[0].seal_mode_e_release(&cert, &v, &mut rng).unwrap(), sh0);
        let seat_dir: Vec<_> = seats
            .iter()
            .map(|s| (s.commitment(), s.auth_pk_bytes()))
            .collect();
        let graduated = GraduatedClaimOutput::claim_and_graduate(
            &escrow,
            &a,
            &ciphertext,
            &req,
            &dk,
            &p,
            &seat_dir,
            &[sh0, sh2],
        )
        .unwrap();
        assert_eq!(*graduated.drgpool5_note_seed, seed);
        assert_eq!(graduated.value, a.value);
        assert_eq!(graduated.principal.principal_pin, req.new_principal_pin);
        assert_eq!(graduated.principal.record_seq, 1);
        board.mark_swept(&req.claim_nullifier).unwrap();
        assert!(board.approved_certificate(&req.claim_nullifier, &sig).is_err());
        assert!(board.mark_swept(&req.claim_nullifier).is_err());
    }

    #[test]
    fn rule_p_durable_puncture_blocks_cross_policy_slot_reuse_across_restart() {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let tags = [test_slot(0), test_slot(1)];
        let master = || Master::from_secret(Zeroizing::new([0x11; 32]));
        let mut seat =
            SilentPreOnboardSeat::provision(0, master(), &tags, [0x41; 32], dir, [0x81; 32], ledger_pk())
                .unwrap();
        let restore = |floor| {
            SilentPreOnboardSeat::restore_with_epoch(
                0,
                master().commit(0, &tags).unwrap(),
                [0x41; 32],
                dir,
                [0x81; 32],
                ledger_pk(),
                floor,
            )
        };
        let path = dir.join("seat-0.master.bin");
        let wal = dir.join("seat-0.belt.wal");
        let prepared = path.with_extension("prepared");
        let original = fs::read(&path).unwrap();
        let old_wal = fs::read(&wal).unwrap();
        let v = notary();
        let mut rng = XofRng::from_seed([0x99; 32]);
        let mut b = PreOnboardIncarnationBoard::default();
        let p = policy("ember.software");
        let a = anchor(&p, tags[0]);
        let r = request(&p, &a, keygen_ephemeral(0x21).2);
        let nf = r.claim_nullifier;
        assert!(b.approve_claim(r.clone(), &v).is_err());
        b.lock_escrow(GATE, 0, a, terms(100)).unwrap();
        assert!(b.approved_certificate(&nf, &[]).is_err());
        for field in 0..3 {
            let mut wrong = r.clone();
            match field {
                0 => wrong.ct_da_digest[0] ^= 1,
                1 => wrong.note_cm[0] ^= 1,
                _ => wrong.claim_policy_commit[0] ^= 1,
            }
            assert_eq!(
                b.approve_claim(wrong, &v),
                Err(SilentPreOnboardError::EscrowMismatch)
            );
        }
        let mut expired = b.clone();
        expired.advance_clock(100).unwrap();
        assert_eq!(
            expired.approve_claim(r.clone(), &v),
            Err(SilentPreOnboardError::EscrowExpired)
        );
        let mut fork = b.clone();
        let r2 = request(&p, &a, keygen_ephemeral(0x22).2);
        b.approve_claim(r.clone(), &v).unwrap();
        fork.approve_claim(r2.clone(), &v).unwrap();
        assert_eq!(
            b.approve_claim(r2, &v),
            Err(SilentPreOnboardError::ClaimAlreadyApproved)
        );
        let sig = approval(&b, &nf);
        let fork_sig = approval(&fork, &nf);
        let wrong = fork.approved_certificate(&nf, &sig).unwrap();
        assert_eq!(
            seat.seal_mode_e_release(&wrong, &v, &mut rng),
            Err(SilentPreOnboardError::InvalidApproval)
        );
        assert!(seat.is_slot_live(tags[0]));
        let first = seat
            .seal_mode_e_release(&b.approved_certificate(&nf, &sig).unwrap(), &v, &mut rng)
            .unwrap();
        let floor = seat.checkpoint();
        let competing = fork.approved_certificate(&nf, &fork_sig).unwrap();
        assert_eq!(
            seat.seal_mode_e_release(&competing, &v, &mut rng),
            Err(SilentPreOnboardError::SlotAlreadyPunctured)
        );
        let mut other = PreOnboardIncarnationBoard::default();
        let other_policy = policy("evil.example");
        let other_anchor = anchor(&other_policy, tags[0]);
        let other_req = request(&other_policy, &other_anchor, r.ek_r);
        let other_nf = other_req.claim_nullifier;
        other.lock_escrow(GATE, 0, other_anchor, terms(100)).unwrap();
        other.approve_claim(other_req, &v).unwrap();
        let other_sig = approval(&other, &other_nf);
        let wrong_policy = other.approved_certificate(&other_nf, &other_sig).unwrap();
        assert_eq!(
            seat.seal_mode_e_release(&wrong_policy, &v, &mut rng),
            Err(SilentPreOnboardError::SlotAlreadyPunctured)
        );
        b.retry_claim(&nf).unwrap();
        let retry = b.approved_certificate(&nf, &sig).unwrap();
        assert_eq!(seat.seal_mode_e_release(&retry, &v, &mut rng).unwrap(), first);
        assert_eq!(seat.checkpoint(), floor);
        drop(seat);
        assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o600);
        let committed = fs::read(&path).unwrap();
        let new_wal = fs::read(&wal).unwrap();
        // A stale master alone cannot reopen the puncture. Replaying both
        // files is detected with the independently held checkpoint.
        fs::write(&path, &original).unwrap();
        assert!(restore(floor).is_err());
        fs::write(&wal, &old_wal).unwrap();
        assert!(restore(floor).is_err());
        fs::write(&wal, &new_wal).unwrap();
        // Crash between committing the WAL and installing the prepared snapshot.
        fs::write(&prepared, &committed).unwrap();
        fs::set_permissions(&prepared, fs::Permissions::from_mode(0o600)).unwrap();
        let mut seat = restore(floor).unwrap();
        drop(b);
        let mut replay = PreOnboardIncarnationBoard::default();
        assert!(replay.approved_certificate(&nf, &sig).is_err());
        replay.lock_escrow(GATE, 0, a, terms(100)).unwrap();
        replay.approve_claim(r, &v).unwrap();
        let retry = replay.approved_certificate(&nf, &sig).unwrap();
        assert!(!seat.is_slot_live(tags[0]));
        assert!(seat.is_slot_live(tags[1]));
        assert_eq!(seat.seal_mode_e_release(&retry, &v, &mut rng).unwrap(), first);
        assert_eq!(
            seat.seal_mode_e_release(&competing, &v, &mut rng),
            Err(SilentPreOnboardError::SlotAlreadyPunctured)
        );
        assert_eq!(seat.checkpoint(), floor);
        assert_eq!(
            seat.seal_mode_e_release(&wrong_policy, &v, &mut rng),
            Err(SilentPreOnboardError::SlotAlreadyPunctured)
        );
        assert!(!prepared.exists());
        drop(seat);
        // Crash before the next WAL commit, with an incomplete prepared file.
        fs::write(&prepared, b"partial write").unwrap();
        let mut seat = restore(floor).unwrap();
        assert!(!prepared.exists());
        assert_eq!(seat.seal_mode_e_release(&retry, &v, &mut rng).unwrap(), first);
        let sibling = anchor(&p, tags[1]);
        let next = request(&p, &sibling, keygen_ephemeral(0x23).2);
        let next_nf = next.claim_nullifier;
        replay.lock_escrow(GATE, 0, sibling, terms(100)).unwrap();
        replay.approve_claim(next, &v).unwrap();
        let next_sig = approval(&replay, &next_nf);
        let next_cert = replay.approved_certificate(&next_nf, &next_sig).unwrap();
        let second = seat.seal_mode_e_release(&next_cert, &v, &mut rng).unwrap();
        let floor = seat.checkpoint();
        drop(seat);
        let mut seat = restore(floor).unwrap();
        let retry = replay.approved_certificate(&nf, &sig).unwrap();
        assert_eq!(seat.seal_mode_e_release(&retry, &v, &mut rng).unwrap(), first);
        assert_eq!(seat.seal_mode_e_release(&next_cert, &v, &mut rng).unwrap(), second);
        drop(seat);
        fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap();
        assert!(restore(floor).is_err());
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
        fs::write(&path, &committed[..committed.len() - 1]).unwrap();
        assert!(restore(floor).is_err());
    }

    #[test]
    fn mode_e_blame_judge_convicts_bad_seed_and_never_frames_honest_seat() {
        let tmp = tempfile::tempdir().unwrap();
        let tags = [test_slot(0), test_slot(1)];
        let (auth_pk, auth_sk) = seat_keypair(&[0x66; 32]);
        let master = Master::from_secret(Zeroizing::new([0x25; 32]));
        let epoch_ref = master.commit(0, &tags).unwrap();
        let mut seat = SilentPreOnboardSeat::provision(
            0,
            master,
            &tags,
            [0x66; 32],
            tmp.path(),
            [0x88; 32],
            ledger_pk(),
        )
        .unwrap();
        let policy = policy("ember.software");
        let policy_commit = policy.claim_policy_commit();
        let a = anchor(&policy, tags[0]);
        let (dk_seed, _, ek_r) = keygen_ephemeral(0x51);
        let (wrong_dk_seed, _, _) = keygen_ephemeral(0x52);
        let req = request(&policy, &a, ek_r);
        let mut board = PreOnboardIncarnationBoard::default();
        board.lock_escrow(GATE, 0, a, terms(100)).unwrap();
        board.approve_claim(req.clone(), &notary()).unwrap();
        let sig = approval(&board, &req.claim_nullifier);
        let cert = board.approved_certificate(&req.claim_nullifier, &sig).unwrap();
        let mut rng = XofRng::from_seed([0xab; 32]);
        let honest_share = seat.seal_mode_e_release(&cert, &notary(), &mut rng).unwrap();
        let mut other = seat.commitment();
        other.root[0] ^= 1;
        for (commit, pk) in [(other, &auth_pk), (seat.commitment(), &ledger_pk())] {
            assert_eq!(
                ModeEBlameJudge::verify_blame(
                    &dk_seed,
                    &ek_r,
                    tags[0],
                    &policy_commit,
                    &commit,
                    pk,
                    &honest_share
                ),
                BlameVerdict::InvalidComplaint
            );
        }
        // 1. Honest share is exonerated (`ValidShare`), never convicted
        assert!(matches!(
            ModeEBlameJudge::verify_blame(
                &dk_seed,
                &ek_r,
                test_slot(0),
                &policy_commit,
                &seat.commitment(),
                &auth_pk,
                &honest_share,
            ),
            BlameVerdict::ValidShare(_)
        ));

        // 2. Framing attempt A: claimant publishes wrong `dk_r_seed` -> `InvalidComplaint`
        assert_eq!(
            ModeEBlameJudge::verify_blame(
                &wrong_dk_seed,
                &ek_r,
                test_slot(0),
                &policy_commit,
                &seat.commitment(),
                &auth_pk,
                &honest_share,
            ),
            BlameVerdict::InvalidComplaint
        );

        // 3. Framing attempt B: claimant flips ciphertext bits on honest share -> `InvalidComplaint`
        let mut tampered = honest_share.clone();
        tampered.body[0] ^= 0xFF;
        assert_eq!(
            ModeEBlameJudge::verify_blame(
                &dk_seed,
                &ek_r,
                test_slot(0),
                &policy_commit,
                &seat.commitment(),
                &auth_pk,
                &tampered,
            ),
            BlameVerdict::InvalidComplaint
        );

        // 4. Byzantine seat signs a share sealing a corrupted seed / garbage body -> `ConvictedSeat`!
        let forge_signed_bad_share = |bad_plain: &[u8], rng: &mut XofRng| -> ModeESealedShare {
            let mut coins = [0u8; 32];
            rng.fill(&mut coins);
            let (kem_ct, shared_key) = mlkem1024::encapsulate_deterministic(&ek_r, &coins).unwrap();
            let header = ModeESealedShare::compute_header(
                0,
                test_slot(0),
                &policy_commit,
                &req.claim_nullifier,
                &ek_r,
                &kem_ct,
                &seat.commitment_bytes_56(),
                &seat_pk_digest(&auth_pk),
            );
            let siv = mode_e_siv_tag(&shared_key, &header, bad_plain);
            let body = mode_e_xor_stream(&shared_key, &header, &siv, bad_plain);
            let digest = ModeESealedShare::compute_signed_digest(&header, &siv, &body);
            let signature = sign_seat_digest(&auth_sk, &digest, &[0x19; 32]).unwrap();
            ModeESealedShare {
                seat: 0,
                commitment_56: seat.commitment_bytes_56(),
                seat_mldsa_pk_digest: seat_pk_digest(&auth_pk),
                slot_tag: test_slot(0),
                claim_policy_commit: policy_commit,
                claim_nullifier: req.claim_nullifier,
                ek_r,
                kem_ct,
                siv,
                body,
                signature,
            }
        };

        // Wrong-slot release (slot 1 instead of slot 0) signed by seat 0:
        let wrong_slot_rel = Master::from_secret(Zeroizing::new([0x25; 32]))
            .release(&epoch_ref, test_slot(1))
            .unwrap()
            .encode()
            .unwrap();
        for bad_payload in [&wrong_slot_rel[..], b"malformed-release-bytes"] {
            let bad_share = forge_signed_bad_share(bad_payload, &mut rng);
            assert_eq!(
                ModeEBlameJudge::verify_blame(
                    &dk_seed,
                    &ek_r,
                    test_slot(0),
                    &policy_commit,
                    &seat.commitment(),
                    &auth_pk,
                    &bad_share,
                ),
                BlameVerdict::ConvictedSeat { seat: 0 }
            );
        }
    }
}
