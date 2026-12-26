// SPDX-License-Identifier: AGPL-3.0-or-later
//! Silent `pqtr-sched` pre-onboarding (`Mode E` `ek_R`-sealed seed release), `Rule 1`
//! approve-time incarnation advance, `Rule P` durable leaf puncture, zero-NIZK `dk_R` public
//! blame, and atomic `DRGPOOL5` + `ObliviousDirectory` self-custody graduation.
//!
//! Replaces interactive all-seat `GateSlot::new` (`SlotAssignment` signatures at send time) and
//! legacy `Letters` ring buffers with Pillar IV.3 of `docs/design/oblivious-naming-and-custody.md`,
//! aligned byte-for-byte with Lean `PanZk.Bushel.SilentPreOnboarding` and
//! `Dreggference.ObliviousNaming.preonboardClaimCircuit` (`ObliviousNamingCircuits.lean`).

mod claim;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use dregg_belt::{BeltLatchRecord, BeltLatchState, FsBeltWal, LedgerCheckpoint};
use dsig_realcrypto::mldsa65;
use dsig_realcrypto::mlkem1024::{
    self, CT_BYTES as MLKEM1024_CT_BYTES, EK_BYTES as MLKEM1024_EK_BYTES, MlKem1024DecapsKey,
};
use dsig_sheetpan::sorted_gap_nft::Digest50;
use ml_dsa::{B32, ExpandedSigningKey, MlDsa65, Seed};
use pqtr_core::keccak;
use pqtr_sched::{
    Access, Commitment, Epoch, FraudProof, Master, PublishedKey, Release, Tag,
};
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

/// Single-block (`129 B <= 135 B`) domain tag matching `ObliviousNamingCircuits.claimPolicyTag`.
pub const PREONBOARD_POLICY_TAG: &[u8; 17] = b"DRGPONB/POLICY/v2";
/// Single-block (`103 B <= 135 B`) domain tag matching `ObliviousNamingCircuits.claimNfTag`.
pub const PREONBOARD_NF_TAG: &[u8; 13] = b"DRGPONB/NF/v2";
/// Single-block (`79 B <= 135 B`) domain tag matching `ObliviousNamingCircuits.claimDestTag`.
pub const PREONBOARD_DEST_TAG: &[u8; 15] = b"DRGPONB/DEST/v2";
/// Single-block (`127 B <= 135 B`) domain tag matching `ObliviousNamingCircuits.claimFactTag`.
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
    /// DNS/HTTPS domain origin (e.g. `"ember.software"`), `origin_code = 0`.
    Domain(String),
    /// GitHub identity / scope (e.g. `"github.com"`), `origin_code = 1`.
    Github(String),
    /// Bluesky ATProto PDS host (e.g. `"bsky.network"`), `origin_code = 2`.
    BlueskyPds(String),
}

impl WebOrigin {
    /// Numeric code absorbed into the 1-block `DRGPONB/POLICY/v2` circuit preimage.
    pub const fn origin_code(&self) -> u64 {
        match self {
            Self::Domain(_) => 0,
            Self::Github(_) => 1,
            Self::BlueskyPds(_) => 2,
        }
    }

    pub fn host_str(&self) -> &str {
        match self {
            Self::Domain(s) | Self::Github(s) | Self::BlueskyPds(s) => s.as_str(),
        }
    }

    pub fn validate(&self) -> Result<(), SilentPreOnboardError> {
        let h = self.host_str();
        if h.is_empty() || h.len() > 253 {
            return Err(SilentPreOnboardError::InvalidOrigin("origin host must be 1..=253 bytes"));
        }
        if h.bytes()
            .any(|b| !matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.'))
            || h.starts_with('.')
            || h.ends_with('.')
            || h.starts_with('-')
            || h.ends_with('-')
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

    /// Single-block (`17 + 8 + 8 + 64 + 32 = 129 B <= 135 B`) 50-byte policy commitment:
    /// `TurboSHAKE256("DRGPONB/POLICY/v2" || le8(originCode) || le8(L) || canonHandle64 || senderSalt32, 0x1F)[0..50]`.
    ///
    /// Matches Lean `Dreggference.ObliviousNaming.deriveClaimPolicy` and
    /// `PanZk.Bushel.SilentPreOnboarding.claimPolicyCommit50` byte-for-byte.
    pub fn claim_policy_commit(&self) -> Digest50 {
        let origin_le = self.origin.origin_code().to_le_bytes();
        let len_le = (self.canonical_handle.len() as u64).to_le_bytes();
        let handle64 = self.padded_handle_64();
        debug_assert_eq!(
            PREONBOARD_POLICY_TAG.len() + 8 + 8 + handle64.len() + self.sender_salt.len(),
            129
        );
        tshake50(&[
            PREONBOARD_POLICY_TAG,
            &origin_le,
            &len_le,
            &handle64,
            &self.sender_salt,
        ])
    }

    /// Single-block (`127 B <= 135 B`) notary fact digest bound inside `preonboardClaimCircuit`
    /// (`ObliviousNamingCircuits.deriveClaimFact`), tying `(origin, handle)` to `(claim_nullifier, new_principal_pin)`.
    pub fn derive_notary_fact_digest(
        &self,
        claim_nullifier: &[u8; 32],
        new_principal_pin: &[u8; 32],
    ) -> [u8; 32] {
        let dest = tshake32(&[PREONBOARD_DEST_TAG, claim_nullifier, new_principal_pin]);
        let origin_le = self.origin.origin_code().to_le_bytes();
        let len_le = (self.canonical_handle.len() as u64).to_le_bytes();
        let handle64 = self.padded_handle_64();
        tshake32(&[
            PREONBOARD_FACT_TAG,
            &origin_le,
            &len_le,
            &handle64,
            &dest,
        ])
    }
}

/// 32-byte digest of the claimant's fresh one-time `ML-KEM-1024` encapsulation key `ek_R`.
pub fn derive_ek_r_digest(ek_r: &[u8; MLKEM1024_EK_BYTES]) -> [u8; 32] {
    tshake32(&[PREONBOARD_EKR_TAG, ek_r])
}

/// Single-block (`13 + 8 + 50 + 32 = 103 B <= 135 B`) 32-byte claim nullifier:
/// `TurboSHAKE256("DRGPONB/NF/v2" || le8(slot_round) || claimPolicyCommit50 || ekRDigest32, 0x1F)[0..32]`.
///
/// Matches Lean `Dreggference.ObliviousNaming.deriveClaimNullifier` byte-for-byte.
pub fn derive_claim_nullifier(
    slot_round: u64,
    claim_policy_commit: &Digest50,
    ek_r_digest: &[u8; 32],
) -> [u8; 32] {
    let slot_le = slot_round.to_le_bytes();
    debug_assert_eq!(
        PREONBOARD_NF_TAG.len() + 8 + claim_policy_commit.len() + ek_r_digest.len(),
        103
    );
    let full50 = tshake50(&[PREONBOARD_NF_TAG, &slot_le, claim_policy_commit, ek_r_digest]);
    full50[..32].try_into().unwrap()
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
        let drgpool5_note_cm = derive_drgpool5_preonboard_note_cm(
            drgpool5_note_seed,
            &self.claim_policy_commit,
            value,
        );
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
        let plain = Zeroizing::new(self.access.decrypt(
            &self.claim_policy_commit,
            ciphertext,
            releases,
        )?);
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

/// ZK policy + `pqtlsn` notary witness envelope carried by [`ModeEClaimRequest`].
///
/// The public circuit inputs `(claim_policy_commit, slot_round, ek_r_digest, new_principal_pin, claim_nullifier)`
/// match the 20 public words of `Dreggference.ObliviousNaming.preonboardClaimCircuit`; neither the
/// handle nor the origin appears in public fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreOnboardZkWitness {
    /// Commitment to the notarized `(origin, handle, dest)` statement (`DRGPONB/FACT/v2`).
    pub notary_fact_digest: [u8; 32],
    /// Serialized slab proof of the committed policy opening.
    pub proof_bytes: Vec<u8>,
}

/// Independent notary authorization of the *whole* request. The board and
/// each releasing seat also enforce the slab proof, regardless of this hook.
pub trait PreOnboardClaimVerifier: Send + Sync {
    fn verify_authorization(&self, req: &ModeEClaimRequest) -> Result<(), SilentPreOnboardError>;
}

/// Offline allowlist of independently verified ModeEClaimRequest::authorization_digest
/// values. Populate only after checking the notarized origin, handle, policy and
/// destination. A digest supplied by the claimant is not an endorsement.
pub struct DeterministicFactVerifier {
    approved: BTreeSet<[u8; 32]>,
}

impl DeterministicFactVerifier {
    pub fn new(authorizations: impl IntoIterator<Item = [u8; 32]>) -> Self {
        Self { approved: authorizations.into_iter().collect() }
    }
}

impl PreOnboardClaimVerifier for DeterministicFactVerifier {
    fn verify_authorization(&self, req: &ModeEClaimRequest) -> Result<(), SilentPreOnboardError> {
        if !self.approved.contains(&req.authorization_digest()) {
            return Err(SilentPreOnboardError::PolicyProofRejected("missing notary authorization"));
        }
        Ok(())
    }
}

/// Private Mode E release request carrying the recipient key and a policy opening proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModeEClaimRequest {
    pub gate_key: [u8; 32],
    pub incarnation: u64,
    pub slot_tag: Tag,
    pub claim_policy_commit: Digest50,
    pub ek_r: [u8; MLKEM1024_EK_BYTES],
    pub new_principal_pin: [u8; 32],
    pub claim_nullifier: [u8; 32],
    pub zk_witness: PreOnboardZkWitness,
}

impl ModeEClaimRequest {
    /// Build a `Mode E` claim request from the claimant's private policy opening and fresh `ek_r`.
    pub fn build(
        gate_key: [u8; 32],
        incarnation: u64,
        slot_tag: Tag,
        policy: &SilentPreOnboardPolicy,
        ek_r: [u8; MLKEM1024_EK_BYTES],
        new_principal_pin: [u8; 32],
    ) -> Result<Self, SilentPreOnboardError> {
        policy.origin.validate()?;
        validate_canonical_name(policy.canonical_handle.as_bytes())?;
        mlkem1024::validate_ek(&ek_r)
            .map_err(|e| SilentPreOnboardError::InvalidEphemeralKemKey(format!("{e}")))?;
        let claim_policy_commit = policy.claim_policy_commit();
        let ek_r_digest = derive_ek_r_digest(&ek_r);
        let claim_nullifier =
            derive_claim_nullifier(slot_tag.slot.round, &claim_policy_commit, &ek_r_digest);
        let notary_fact_digest =
            policy.derive_notary_fact_digest(&claim_nullifier, &new_principal_pin);
        let mut req = Self {
            gate_key,
            incarnation,
            slot_tag,
            claim_policy_commit,
            ek_r,
            new_principal_pin,
            claim_nullifier,
            zk_witness: PreOnboardZkWitness {
                notary_fact_digest,
                proof_bytes: Vec::new(),
            },
        };
        req.zk_witness.proof_bytes = req.prove_policy(policy)?;
        Ok(req)
    }

    pub fn verify_mode_e_claim(&self, verifier: &dyn PreOnboardClaimVerifier) -> Result<(), SilentPreOnboardError> {
        self.verify_policy_proof()?;
        verifier.verify_authorization(self)
    }

    /// Validate FIPS 203 `ML-KEM-1024` modulus bounds on `ek_r` and 1-block `claim_nullifier` consistency.
    pub fn validate_well_formed(&self) -> Result<(), SilentPreOnboardError> {
        mlkem1024::validate_ek(&self.ek_r)
            .map_err(|e| SilentPreOnboardError::InvalidEphemeralKemKey(format!("{e}")))?;
        let ek_r_digest = derive_ek_r_digest(&self.ek_r);
        let expected_nf = derive_claim_nullifier(
            self.slot_tag.slot.round,
            &self.claim_policy_commit,
            &ek_r_digest,
        );
        if self.claim_nullifier != expected_nf {
            return Err(SilentPreOnboardError::ClaimNullifierMismatch);
        }
        Ok(())
    }
}

/// Board-approved `Mode E` claim ticket after `Rule 1` incarnation advance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApprovedModeEClaim {
    pub request: ModeEClaimRequest,
    pub retry_attempt: u32,
}

#[derive(Clone, Debug)]
struct BoardEscrowEntry {
    gate_key: [u8; 32],
    incarnation: u64,
    anchor: SilentPreOnboardAnchor,
    swept: bool,
}

/// On-ledger pre-onboarding board enforcing **`Rule 1` approve-time incarnation advance**:
/// `next_incarnation[gate_key]` advances to `incarnation + 1` and `slot_tag` enters `consumed_slots`
/// **immediately upon claim approval**, before any committee seat seals its `pqtr_sched::Release`.
#[derive(Clone, Default)]
pub struct PreOnboardIncarnationBoard {
    next_incarnations: BTreeMap<[u8; 32], u64>,
    consumed_slots: BTreeSet<Tag>,
    escrows: BTreeMap<Tag, BoardEscrowEntry>,
    approved_by_nf: BTreeMap<[u8; 32], ApprovedModeEClaim>,
    approved_slots: BTreeSet<Tag>,
}

impl PreOnboardIncarnationBoard {
    pub fn next_incarnation(&self, gate_key: &[u8; 32]) -> u64 {
        self.next_incarnations.get(gate_key).copied().unwrap_or(0)
    }

    pub fn is_slot_consumed(&self, tag: Tag) -> bool {
        self.consumed_slots.contains(&tag)
    }

    /// Lock a non-interactive pre-onboarding anchor onto `(gate_key, incarnation)`.
    pub fn lock_escrow(
        &mut self,
        gate_key: [u8; 32],
        incarnation: u64,
        anchor: SilentPreOnboardAnchor,
    ) -> Result<(), SilentPreOnboardError> {
        let expected = self.next_incarnation(&gate_key);
        if incarnation != expected {
            return Err(SilentPreOnboardError::IncarnationMismatch {
                expected,
                got: incarnation,
            });
        }
        if self.consumed_slots.contains(&anchor.slot_tag)
            || self.escrows.contains_key(&anchor.slot_tag)
        {
            return Err(SilentPreOnboardError::SlotAlreadyConsumed);
        }
        self.escrows.insert(
            anchor.slot_tag,
            BoardEscrowEntry {
                gate_key,
                incarnation,
                anchor,
                swept: false,
            },
        );
        Ok(())
    }

    /// Verify `req` and enforce **`Rule 1` approve-time incarnation advance** before share delivery.
    pub fn approve_claim(
        &mut self,
        req: ModeEClaimRequest,
        verifier: &dyn PreOnboardClaimVerifier,
    ) -> Result<ApprovedModeEClaim, SilentPreOnboardError> {
        req.validate_well_formed()?;
        let entry = self
            .escrows
            .get(&req.slot_tag)
            .ok_or(SilentPreOnboardError::EscrowNotFound)?;
        if entry.swept {
            return Err(SilentPreOnboardError::EscrowAlreadySwept);
        }
        if entry.gate_key != req.gate_key || entry.anchor.claim_policy_commit != req.claim_policy_commit
        {
            return Err(SilentPreOnboardError::PolicyProofRejected(
                "claim request mismatches locked escrow gate or policy commitment",
            ));
        }
        let expected_inc = self.next_incarnation(&req.gate_key);
        if req.incarnation != expected_inc || entry.incarnation != expected_inc {
            return Err(SilentPreOnboardError::IncarnationMismatch {
                expected: expected_inc,
                got: req.incarnation,
            });
        }
        if self.consumed_slots.contains(&req.slot_tag)
            || self.approved_slots.contains(&req.slot_tag)
            || self.approved_by_nf.contains_key(&req.claim_nullifier)
        {
            return Err(SilentPreOnboardError::ClaimAlreadyApproved);
        }
        req.verify_mode_e_claim(verifier)?;

        // Rule 1: advance incarnation counter and consume slot AT APPROVAL TIME (before any share
        // leaves any seat), blocking private-reconstruction quiet-stall attacks.
        self.next_incarnations
            .insert(req.gate_key, expected_inc.checked_add(1).unwrap());
        self.consumed_slots.insert(req.slot_tag);
        self.approved_slots.insert(req.slot_tag);
        let approved = ApprovedModeEClaim {
            request: req.clone(),
            retry_attempt: 1,
        };
        self.approved_by_nf
            .insert(req.claim_nullifier, approved.clone());
        Ok(approved)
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
    input
        .iter()
        .zip(stream.iter())
        .map(|(&a, &b)| a ^ b)
        .collect()
}

/// One seat's `Mode E` sealed `pqtr_sched::Release` share addressed to `ek_r` and signed under
/// the seat's FIPS 204 `ML-DSA-65` authentication key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModeESealedShare {
    pub seat: u32,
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
        )
    }

    fn compute_header(
        seat: u32,
        slot_tag: Tag,
        claim_policy_commit: &Digest50,
        claim_nullifier: &[u8; 32],
        ek_r: &[u8; MLKEM1024_EK_BYTES],
        kem_ct: &[u8; MLKEM1024_CT_BYTES],
    ) -> [u8; 32] {
        tshake32(&[
            MODEE_HEADER_TAG,
            &seat.to_le_bytes(),
            &slot_tag.encode(),
            claim_policy_commit,
            claim_nullifier,
            ek_r,
            kem_ct,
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
        if self.slot_tag != expected_tag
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
    Ok(sk.sign_internal(&[&message], &B32::from(*randomness)).encode().to_vec())
}

/// Committee seat executing **`Rule P` durable leaf puncture** before emitting any `Mode E`
/// `ek_R`-sealed `pqtr_sched::Release`.
///
/// The punctured [`Master`] export and monotonic [`FsBeltWal`] latch record are both fsynced to
/// disk **before** encapsulating to `ek_r` or returning a [`ModeESealedShare`], so neither live
/// memory nor a crash-restarted seat can ever emit slot `tag` for a second policy.
pub struct SilentPreOnboardSeat {
    member: u32,
    master: Master,
    epoch: Epoch,
    auth_pk: Vec<u8>,
    auth_sk: ExpandedSigningKey<MlDsa65>,
    wal: FsBeltWal,
    master_store_path: PathBuf,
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
    ) -> Result<Self, SilentPreOnboardError> {
        fs::create_dir_all(dir.as_ref())
            .map_err(|e| SilentPreOnboardError::DurableWal(e.to_string()))?;
        let epoch = master.commit(member, tags)?;
        let (auth_pk, auth_sk) = seat_keypair(&keypair_seed);
        let wal_path = dir.as_ref().join(format!("seat-{member}.belt.wal"));
        let master_store_path = dir.as_ref().join(format!("seat-{member}.master.bin"));
        let wal = FsBeltWal::provision_genesis(&wal_path, wal_key)
            .map_err(|e| SilentPreOnboardError::DurableWal(format!("{e:?}")))?;
        Self::atomic_persist_master(&master_store_path, &master)?;
        Ok(Self {
            member,
            master,
            epoch,
            auth_pk,
            auth_sk,
            wal,
            master_store_path,
        })
    }

    /// Restore a seat after crash/restart from its durable `FsBeltWal` floor and persisted punctured
    /// `Master`, passing the pre-committed public `epoch` schedule.
    pub fn restore_with_epoch(
        member: u32,
        epoch: Epoch,
        keypair_seed: [u8; 32],
        dir: impl AsRef<Path>,
        wal_key: [u8; 32],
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
        let raw = Zeroizing::new(
            fs::read(&master_store_path)
                .map_err(|e| SilentPreOnboardError::DurableWal(e.to_string()))?,
        );
        let master = Master::import(&raw)?;
        let (auth_pk, auth_sk) = seat_keypair(&keypair_seed);
        Ok(Self {
            member,
            master,
            epoch,
            auth_pk,
            auth_sk,
            wal,
            master_store_path,
        })
    }

    fn atomic_persist_master(path: &Path, master: &Master) -> Result<(), SilentPreOnboardError> {
        let exported = master.export();
        let tmp = path.with_extension("bin.tmp");
        {
            use std::io::Write;
            let mut f = fs::File::create(&tmp)
                .map_err(|e| SilentPreOnboardError::DurableWal(e.to_string()))?;
            f.write_all(&exported)
                .map_err(|e| SilentPreOnboardError::DurableWal(e.to_string()))?;
            f.sync_all()
                .map_err(|e| SilentPreOnboardError::DurableWal(e.to_string()))?;
        }
        fs::rename(&tmp, path).map_err(|e| SilentPreOnboardError::DurableWal(e.to_string()))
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

    /// Verify `approved`, **durably puncture `slot_tag` in `Master` + `FsBeltWal` (`Rule P`)**, and
    /// seal the 64-byte `pqtr_sched::Release` seed under `approved.request.ek_r`.
    pub fn seal_mode_e_release(
        &mut self,
        approved: &ApprovedModeEClaim,
        verifier: &dyn PreOnboardClaimVerifier,
        rng: &mut XofRng,
    ) -> Result<ModeESealedShare, SilentPreOnboardError> {
        let req = &approved.request;
        req.verify_mode_e_claim(verifier)?;

        if !self.master.covers(req.slot_tag) {
            return Err(SilentPreOnboardError::SlotAlreadyPunctured);
        }
        let mut release = self.master.release(&self.epoch, req.slot_tag)?;
        let encoded_release = Zeroizing::new(release.encode()?);
        release.seed.fill(0);

        // Rule P: puncture GGM leaf in memory AND persist punctured Master + FsBeltWal latch to
        // durable storage BEFORE encapsulating or signing any outgoing share bytes!
        self.master.puncture(req.slot_tag);
        debug_assert!(!self.master.covers(req.slot_tag));
        Self::atomic_persist_master(&self.master_store_path, &self.master)?;

        let state = self
            .wal
            .load()
            .map_err(|e| SilentPreOnboardError::DurableWal(format!("{e:?}")))?;
        let msg_digest = keccak(&[
            b"dregg/silent-preonboard/rule-p/v2",
            &req.slot_tag.encode(),
            &req.claim_policy_commit,
            &req.claim_nullifier,
        ]);
        let next_wal = BeltLatchState::latched(BeltLatchRecord {
            epoch: state.next_epoch,
            msg_digest,
            retry_salt: [0u8; 32],
        })
        .ok_or_else(|| SilentPreOnboardError::DurableWal("WAL epoch exhausted".into()))?;
        self.wal
            .sync_persist(&next_wal)
            .map_err(|e| SilentPreOnboardError::DurableWal(format!("{e:?}")))?;

        let mut encaps_coins = Zeroizing::new([0u8; 32]);
        rng.fill(&mut encaps_coins[..]);
        let (kem_ct, shared_key_raw) =
            mlkem1024::encapsulate_deterministic(&req.ek_r, &encaps_coins)
                .map_err(|e| SilentPreOnboardError::InvalidEphemeralKemKey(format!("{e}")))?;
        let shared_key = Zeroizing::new(shared_key_raw);
        let header = ModeESealedShare::compute_header(
            self.member,
            req.slot_tag,
            &req.claim_policy_commit,
            &req.claim_nullifier,
            &req.ek_r,
            &kem_ct,
        );
        let siv = mode_e_siv_tag(&shared_key, &header, &encoded_release);
        let body = mode_e_xor_stream(&shared_key, &header, &siv, &encoded_release);
        let signed_digest = ModeESealedShare::compute_signed_digest(&header, &siv, &body);
        let mut sign_rnd = Zeroizing::new([0u8; 32]);
        rng.fill(&mut sign_rnd[..]);
        let signature = sign_seat_digest(&self.auth_sk, &signed_digest, &sign_rnd)?;

        Ok(ModeESealedShare {
            seat: self.member,
            slot_tag: req.slot_tag,
            claim_policy_commit: req.claim_policy_commit,
            claim_nullifier: req.claim_nullifier,
            ek_r: req.ek_r,
            kem_ct,
            siv,
            body,
            signature,
        })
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
        match share.unseal_and_verify(
            &dk,
            seat_commitment,
            seat_auth_pk,
            expected_tag,
            expected_policy,
        ) {
            Ok(rel) => BlameVerdict::ValidShare(rel),
            Err(SilentPreOnboardError::IdentifiableBadSeat { seat }) => {
                BlameVerdict::ConvictedSeat { seat }
            }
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
        let mut releases = Vec::with_capacity(shares.len());
        let mut seen_seats = BTreeSet::new();
        for sh in shares {
            if !seen_seats.insert(sh.seat) {
                continue;
            }
            let Some((commit, auth_pk)) = seat_directory
                .iter()
                .find(|(c, _)| c.member == sh.seat)
            else {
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

    #[test]
    fn policy_proof_round_trip_and_mutations() {
        let policy = SilentPreOnboardPolicy::new(WebOrigin::Github("github.com".into()),
            "one-block-handles", [0x51; 32]).unwrap();
        let (_, _, ek) = keygen_ephemeral(0x43);
        let req = ModeEClaimRequest::build([2; 32], 15, test_slot(7), &policy, ek, [0x45; 32]).unwrap();
        req.verify_policy_proof().unwrap();
        let verifier = DeterministicFactVerifier::new([req.authorization_digest()]);
        req.verify_mode_e_claim(&verifier).unwrap();
        assert!(req.verify_mode_e_claim(&DeterministicFactVerifier::new([req.zk_witness.notary_fact_digest])).is_err());
        for change in 0..9 {
            let mut bad = req.clone();
            match change {
                0 => bad.claim_policy_commit[49] ^= 1,
                1 => bad.slot_tag = test_slot(8),
                2 => bad.ek_r = keygen_ephemeral(0x44).2,
                3 => bad.new_principal_pin[0] ^= 1,
                4 => bad.claim_nullifier[31] ^= 1,
                5 => bad.incarnation += 1,
                6 => bad.zk_witness.notary_fact_digest[0] ^= 1,
                7 => bad.zk_witness.proof_bytes.push(0),
                _ => bad.zk_witness.proof_bytes[100] ^= 1,
            }
            assert!(bad.verify_policy_proof().is_err(), "mutation {change}");
        }
    }

    #[test]
    fn wire_sizes_and_zero_signature_preonboard_to_graduation_e2e() {
        let tmp = tempfile::tempdir().unwrap();
        let tags = [test_slot(0), test_slot(1)];
        let mut seats: Vec<SilentPreOnboardSeat> = (0..3u32)
            .map(|i| {
                let master = Master::from_secret(Zeroizing::new([0x10 + i as u8; 32]));
                SilentPreOnboardSeat::provision(
                    i,
                    master,
                    &tags,
                    [0x40 + i as u8; 32],
                    tmp.path().join(format!("s{i}")),
                    [0x80 + i as u8; 32],
                )
                .unwrap()
            })
            .collect();

        // 56-byte commitment roundtrip measurement
        for s in &seats {
            let b56 = s.commitment_bytes_56();
            assert_eq!(b56.len(), 56);
            assert_eq!(decode_schedule_commitment_56(&b56), s.commitment());
        }
        assert_eq!(SEND_TIME_COMMITTEE_SIGNATURES, 0);

        // Alice sends to unregistered Bluesky handle `bob-aurora` with ZERO committee interaction!
        let policy = SilentPreOnboardPolicy::new(
            WebOrigin::BlueskyPds("bsky.network".into()),
            "bob-aurora",
            [0x55; 32],
        )
        .unwrap();
        let policy_commit = policy.claim_policy_commit();
        assert_eq!(policy_commit.len(), 50);

        let published: Vec<(Commitment, PublishedKey)> = seats
            .iter()
            .map(|s| (s.commitment(), s.publish_slot_key(test_slot(0)).unwrap()))
            .collect();
        let escrow =
            SilentPreOnboardEscrow::new(test_slot(0), 2, policy_commit, published).unwrap();
        let note_seed = [0xA7; 32];
        let (anchor, ciphertext) = escrow.seal_note_seed(&note_seed, 50_000_000).unwrap();
        assert_eq!(anchor.to_l1_anchor_64().len(), 64);

        let gate_key = [0x09; 32];
        let mut board = PreOnboardIncarnationBoard::default();
        board.lock_escrow(gate_key, 0, anchor).unwrap();

        // Bob arrives, runs pqtlsn notarization + fresh Mode E ek_R, and claims!
        let (_dk_seed, dk_r, ek_r) = keygen_ephemeral(0xC1);
        let bob_pin = [0xB0; 32];
        let claim_req =
            ModeEClaimRequest::build(gate_key, 0, test_slot(0), &policy, ek_r, bob_pin).unwrap();
        let verifier = DeterministicFactVerifier::new([claim_req.authorization_digest()]);

        // Rule 1: board advances incarnation 0 -> 1 AT APPROVAL TIME (before share delivery!)
        let approved = board.approve_claim(claim_req.clone(), &verifier).unwrap();
        assert_eq!(board.next_incarnation(&gate_key), 1);
        assert!(board.is_slot_consumed(test_slot(0)));

        // Paid retry (Rule 4) works while unswept without advancing next_incarnation past 1!
        let retried = board.retry_claim(&claim_req.claim_nullifier).unwrap();
        assert_eq!(retried.retry_attempt, 2);
        assert_eq!(board.next_incarnation(&gate_key), 1);

        // Quiet-stall attempt: locking another escrow at incarnation 0 OR on slot 0 is refused!
        let (_, _, other_anchor_same_inc) = {
            let pub1: Vec<_> = seats
                .iter()
                .map(|s| (s.commitment(), s.publish_slot_key(test_slot(1)).unwrap()))
                .collect();
            let esc1 =
                SilentPreOnboardEscrow::new(test_slot(1), 2, policy_commit, pub1).unwrap();
            let (a1, ct1) = esc1.seal_note_seed(&[0x11; 32], 100).unwrap();
            (esc1, ct1, a1)
        };
        assert_eq!(
            board.lock_escrow(gate_key, 0, other_anchor_same_inc),
            Err(SilentPreOnboardError::IncarnationMismatch {
                expected: 1,
                got: 0
            })
        );

        // Two seats (0 and 2) emit Mode E shares (Rule P punctures slot 0 durably before emission)
        let mut rng = XofRng::from_seed([0x77; 32]);
        let sh0 = seats[0]
            .seal_mode_e_release(&approved, &verifier, &mut rng)
            .unwrap();
        let sh2 = seats[2]
            .seal_mode_e_release(&approved, &verifier, &mut rng)
            .unwrap();
        assert!(!seats[0].is_slot_live(test_slot(0)));
        assert!(seats[0].is_slot_live(test_slot(1)));

        let seat_dir: Vec<(Commitment, &[u8])> = seats
            .iter()
            .map(|s| (s.commitment(), s.auth_pk_bytes()))
            .collect();
        let graduated = GraduatedClaimOutput::claim_and_graduate(
            &escrow,
            &anchor,
            &ciphertext,
            &claim_req,
            &dk_r,
            &policy,
            &seat_dir,
            &[sh0, sh2],
        )
        .unwrap();
        assert_eq!(*graduated.drgpool5_note_seed, note_seed);
        assert_eq!(graduated.value, 50_000_000);
        assert_eq!(graduated.principal.principal_pin, bob_pin);
        assert_eq!(graduated.principal.record_seq, 1);

        board.mark_swept(&claim_req.claim_nullifier).unwrap();
        assert_eq!(
            board.mark_swept(&claim_req.claim_nullifier),
            Err(SilentPreOnboardError::EscrowAlreadySwept)
        );
    }

    #[test]
    fn rule_p_durable_puncture_blocks_cross_policy_slot_reuse_across_restart() {
        let tmp = tempfile::tempdir().unwrap();
        let tags = [test_slot(0), test_slot(1)];
        let seat_dir = tmp.path().join("seat0");
        let seed_kp = [0x41; 32];
        let wal_key = [0x81; 32];
        let master = Master::from_secret(Zeroizing::new([0x11; 32]));
        let epoch_copy = master.commit(0, &tags).unwrap();
        let mut seat =
            SilentPreOnboardSeat::provision(0, master, &tags, seed_kp, &seat_dir, wal_key).unwrap();

        let policy_a = SilentPreOnboardPolicy::new(
            WebOrigin::Github("github.com".into()),
            "alice-dev",
            [0xA1; 32],
        )
        .unwrap();
        let policy_b = SilentPreOnboardPolicy::new(
            WebOrigin::Domain("ember.software".into()),
            "ember-ops",
            [0xB2; 32],
        )
        .unwrap();
        let (_, _, ek_a) = keygen_ephemeral(0x21);
        let (_, _, ek_b) = keygen_ephemeral(0x22);
        let req_a =
            ModeEClaimRequest::build([1; 32], 0, test_slot(0), &policy_a, ek_a, [0xAA; 32])
                .unwrap();
        let req_b =
            ModeEClaimRequest::build([2; 32], 0, test_slot(0), &policy_b, ek_b, [0xBB; 32])
                .unwrap();
        let verifier = DeterministicFactVerifier::new([
            req_a.authorization_digest(),
            req_b.authorization_digest(),
        ]);

        let mut rng = XofRng::from_seed([0x99; 32]);
        let approved_a = ApprovedModeEClaim {
            request: req_a,
            retry_attempt: 1,
        };
        let approved_b = ApprovedModeEClaim {
            request: req_b,
            retry_attempt: 1,
        };
        assert!(seat
            .seal_mode_e_release(&approved_a, &verifier, &mut rng)
            .is_ok());

        // Cross-policy request on the SAME slot 0 is refused immediately in memory:
        assert_eq!(
            seat.seal_mode_e_release(&approved_b, &verifier, &mut rng),
            Err(SilentPreOnboardError::SlotAlreadyPunctured)
        );

        // Simulate process crash and disk restart: punctured leaf 0 stays permanently gone!
        let floor = seat.checkpoint();
        drop(seat);
        let mut restored = SilentPreOnboardSeat::restore_with_epoch(
            0, epoch_copy, seed_kp, &seat_dir, wal_key, floor,
        )
        .unwrap();
        assert!(!restored.is_slot_live(test_slot(0)));
        assert!(restored.is_slot_live(test_slot(1)));
        assert_eq!(
            restored.seal_mode_e_release(&approved_b, &verifier, &mut rng),
            Err(SilentPreOnboardError::SlotAlreadyPunctured)
        );
    }

    #[test]
    fn mode_e_blame_judge_convicts_bad_seed_and_never_frames_honest_seat() {
        let tmp = tempfile::tempdir().unwrap();
        let tags = [test_slot(0), test_slot(1)];
        let kp_seed = [0x66; 32];
        let (auth_pk, auth_sk) = seat_keypair(&kp_seed);
        let master = Master::from_secret(Zeroizing::new([0x25; 32]));
        let epoch_ref = master.commit(0, &tags).unwrap();
        let mut seat = SilentPreOnboardSeat::provision(
            0,
            master,
            &tags,
            kp_seed,
            tmp.path().join("blame0"),
            [0x88; 32],
        )
        .unwrap();

        let policy = SilentPreOnboardPolicy::new(
            WebOrigin::Domain("ember.software".into()),
            "aurora-node",
            [0x33; 32],
        )
        .unwrap();
        let policy_commit = policy.claim_policy_commit();
        let (dk_seed, _dk_r, ek_r) = keygen_ephemeral(0x51);
        let (wrong_dk_seed, _, _) = keygen_ephemeral(0x52);
        let req =
            ModeEClaimRequest::build([7; 32], 0, test_slot(0), &policy, ek_r, [0xCC; 32]).unwrap();
        let verifier = DeterministicFactVerifier::new([req.authorization_digest()]);
        let approved = ApprovedModeEClaim {
            request: req.clone(),
            retry_attempt: 1,
        };
        let mut rng = XofRng::from_seed([0xAB; 32]);
        let honest_share = seat
            .seal_mode_e_release(&approved, &verifier, &mut rng)
            .unwrap();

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
            let (kem_ct, shared_key) =
                mlkem1024::encapsulate_deterministic(&ek_r, &coins).unwrap();
            let header = ModeESealedShare::compute_header(
                0,
                test_slot(0),
                &policy_commit,
                &req.claim_nullifier,
                &ek_r,
                &kem_ct,
            );
            let siv = mode_e_siv_tag(&shared_key, &header, bad_plain);
            let body = mode_e_xor_stream(&shared_key, &header, &siv, bad_plain);
            let digest = ModeESealedShare::compute_signed_digest(&header, &siv, &body);
            let signature = sign_seat_digest(&auth_sk, &digest, &[0x19; 32]).unwrap();
            ModeESealedShare {
                seat: 0,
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
