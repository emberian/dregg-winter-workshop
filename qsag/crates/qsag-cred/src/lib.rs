#![no_std]
#![forbid(unsafe_code)]
#![allow(clippy::chunks_exact_to_as_chunks)]
//! Threshold cryptographic building blocks and accumulator-based credentials.
//!
//! [`voprf`] evaluates a Poseidon2/cSHAKE PRF using threshold Shamir-SPDZ custody.
//!
//! [`blind_vc`] enrolls issuer-approved attribute commitments in an issuer-managed
//! Merkle accumulator. Issuance discloses the attributes and commitment to the
//! issuer while hiding the holder blind. Presentations prove selective disclosure
//! and membership against an issuer-signed root, which verifiers must authenticate
//! and apply an epoch policy to. Verification consumes a challenge from the verifier's
//! [`presentation_challenge`] ledger, so a captured presentation is accepted once.
//! There is no independent publicly verifiable
//! signature on each credential. Fresh presentation entropy avoids an intentional
//! stable pseudonym; attributes and application metadata may still link holders.
//!
//! The crate also implements standard-verifier FIPS 204 ML-DSA and dealerless
//! threshold ML-DSA. These are separate from the symmetric OPRF construction.
extern crate alloc;
#[cfg(any(test, feature = "std"))]
extern crate std;
pub mod blind_vc;
#[cfg(feature = "cap-fold")]
pub mod cap_fold;
pub mod capability;
pub mod fips204_ntt;
pub mod presentation;
pub mod presentation_challenge;
pub mod rss_mpc;
pub mod tab;
pub mod threshold_mldsa;
pub mod threshold_mldsa_shamir;
pub mod voprf_spdz;
pub use tab::{
    ALLOWANCE_WIRE_MAGIC, Allowance, AllowanceId, AllowancePayeeVerifier, AllowancePayer,
    AllowanceScope, CloseKind, ClosedAllowanceRecord, ClosedSubTabRecord, DEFAULT_MAX_STEP_TICKS,
    Digest32, EARLY_CLOSE_WIRE_MAGIC, ESCROW_WIRE_MAGIC, EarlyCloseReceipt, EquivocationEvidence,
    EraRevocationSet, EscrowAllowanceRecord, FANOUT_SLOTS, FANOUT_SUBTREES, FANOUT_TOTAL_SIGNATURES,
    FANOUT_TREE_HEIGHT, IntervalKind, MAX_ALLOWANCE_TICKS, MIN_CLAIM_GRACE_ERAS, MlDsaAuthorityKey,
    PartitionedCounterBook, PartyId, PqScheme, PqSignature, PqVerifierKey, ProgressMilestone,
    ProgressVerifier, ReclaimSettlement, RegisteredInterval, RequestContext, RevocationCheck,
    RollingLeasePolicy, SUBTAB_WIRE_MAGIC, SignedAllowance, SignedMilestoneVerifier,
    SignedRevocation, SignedSubTabGrant, SiloCounter, SiloId, SiloSlice, SlashSettlement,
    SubTabCloseKind, SubTabEscrowRecord, SubTabGrant, SubTabRelease, SubTabScopeCeiling,
    SubTabSettlement, TAB_TICK_WIRE_MAGIC, TAB_VOUCHER_WIRE_MAGIC, TAB_WIRE_MAGIC, Tab,
    TabAuthorityKey, TabError, TabEscrowState, TabEscrowTerms, TabId, TabSigner, TabTickFrame,
    TabTickVoucher, TickVerifyLimits, WotsFanoutSig, WotsLeafSig, WotsSlotStore,
    canonical_tool_allowlist, derive_allowance_id, derive_payword_domain, derive_sub_tab_id,
    derive_tab_id, payword_iterate, payword_step, tool_allowlist_digest, verify_delegation_chain,
    verify_wots_fanout64,
};
#[cfg(any(test, feature = "std"))]
pub use tab::FileSlotStore;
#[cfg(any(test, feature = "volatile-slot-store"))]
pub use tab::InMemorySlotStore;
pub use fips204_ntt::{
    MLDSA_D, MLDSA_N, MLDSA_Q, MlDsaLevel, MlDsaParams, MlDsaSigningKey, Poly256,
    ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, ml_dsa_verify, pk_decode, pk_encode,
    sig_decode, sig_encode,
};
pub use rss_mpc::{
    MpcError, MpcStats, MpcTransport, MpcTransportError, RoundInbox, RoundInfo, RoundKind,
};
#[cfg(feature = "std")]
pub use threshold_mldsa::FsNonceBurnStore;
pub use threshold_mldsa::{
    DEFAULT_MAX_REJECTION_ATTEMPTS, MAX_THRESHOLD_MLDSA_PARTIES, NonceBurnPersistence,
    ThresholdMlDsaDkgConfig, ThresholdMlDsaError, ThresholdMlDsaSignerShare, ThresholdPolicyGate,
    ThresholdSignOutput, ThresholdSignSession, ThresholdVerificationPack,
    threshold_mldsa_dkg_party, threshold_sign_mldsa_party, threshold_sign_mldsa_party_policy_gated,
};
pub use threshold_mldsa_shamir::threshold_mldsa_shamir_expand_party;
pub use voprf_spdz as voprf;
