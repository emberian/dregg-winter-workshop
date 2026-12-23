// SPDX-License-Identifier: AGPL-3.0-or-later
//! Names that are registered without showing them, and looked up without saying which.
//!
//! **Registering.** A directory's keys are digests of names. One proof, of the circuit that Lean emits ([`OBLIVIOUS_NAME_SLBC`],
//! `Dreggference.ObliviousNaming.obliviousNameCircuit`), says that the key is of a well-formed name, and that whoever made the proof holds the secret of
//! the owner root it is registered under. So there is no second step in which the name is shown. The record is sealed under a key that is
//! made of the name. [`ObliviousDirectory`] applies such transactions; what waits in its forced queue past its window keeps the next epoch from closing.
//!
//! **What that hides.** The name of a [`NamingScopeMode::GlobalHandle`] is in no transaction, but its key is a public function of it: whoever guesses a name can
//! test the guess, and read its record. Only a [`NamingScopeMode::ScopedSecret`] has a salt that keeps a dictionary from working.
//!
//! **Looking up.** A name is there, or the gap between two neighbours shows that it is not; either opens under the directory's root. A reader takes the whole directory
//! ([`WholeDirectory`]) or asks by private information retrieval: its bucket of gaps, and then a slot of the record table, the dummy slot where
//! there is nothing to read ([`remote`] over a network, [`EpochPirMirror`] in one process).
//!
//! **Pins.** A [`PetnameBook`] keeps what a person calls somebody, with the owner and key it was when they said so. It refuses a petname that looks like another,
//! and says when a name has come to another owner.
//!
//! **Principals.** The record of a scoped name pins an Authmesh principal ([`PrincipalPin`]), and only on that principal's authority is it replaced
//! ([`ObliviousDirectory::update_scoped`]). A global handle names no principal: its owner's proof replaces it. A web-attested domain goes by its
//! attestation, a graduated gate by its escrow.
//!
//! A reader takes on trust the root it looks up against, the era it passes, and its own book.

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::OnceLock;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    BsgsPrestagedMasks, BsgsPublicMask, BsgsSubringConfig, BsgsSubringLayerParams,
    BsgsSubringResponse, BsgsSubringServerLayer, BsgsSubringSession, BsgsSubringSketch,
    StreamError, StreamReject,
};
use dark_pouw::xof::{Digest as PouwDigest, SeedSource};
use dregg_authmesh::{
    compact_index, host_bound_message, AuthFailure, BushelId, CallAuthority, CallEvidence,
    ConsumedDischarges, GrantScope, IdCommit, Mldsa44Keyring, ObjectName, PolicyGate, Presentation,
    PrincipalGenesis, PrincipalId, Target, Verifier, UNBOUND_HOST_ID,
};
use dregg_onion::hornet::{
    AffineSurbEnvelope, AffineSurbMode, AFFINE_SURB_LEN_1MAC, AFFINE_SURB_LEN_2MAC,
};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dsig_binfield::BinZkProfile;
use dsig_dark_coord::cuckoo_module_ble::{
    BleDirectoryRoot, BleError, CuckooBleCiphertext, CuckooBleContext, DaEscrowReceipt,
    DaIntermediatedBleEscrow, OnChainBleAnchor,
};
use dsig_dark_coord::gate_slot::{GateSlot, Tag};
use dsig_dark_coord::sec_gated_release::{GateCondition, GateReleaseError};
use dsig_field::keccak::{
    cmp_digest50, digest50_to_words, hash_leaf, hash_node, round, turboshake256, State,
    DIGEST_BYTES, RC12,
};
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem1024::{
    self, CT_BYTES as MLKEM1024_CT_BYTES, DK_BYTES as MLKEM1024_DK_BYTES,
    EK_BYTES as MLKEM1024_EK_BYTES,
};
pub use dsig_realcrypto::mlkem_diversified::Address as PaymentAddress;
use dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES as PAYMENT_ADDRESS_BYTES;
use dsig_realcrypto::sha256::sha256;
use dsig_sheetpan::sorted_gap_nft::{
    merkle_root_from_path, nft_state_digest, Digest50, GapLeaf, GapNftError, NftStateDigest, SortedGapTree, KEY_MAX,
    KEY_MIN,
};
use dsig_slab::micro_voleith::{
    MicroVoleithError, MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver,
};
use dsig_slab::slab_circuit::{
    prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof,
};
use panzk_passkey::prf_custody::{
    compute_dir_id, compute_owner_root, derive_pk_prf, seal_note_discovery, NoteDiscoveryEnvelope,
};
use panzk_zktls::pqtlsn_https::NotarizedJsonCall;
use zeroize::Zeroizing;

// ------------------------------------------------------------------------------------------------
// Pinned Single-Source Lean Circuit & Protocol Constants
// ------------------------------------------------------------------------------------------------

/// Single-source Lean-emitted `SLBC` binary for `Dreggference.ObliviousNaming.obliviousNameCircuit`
/// (`1,976` words, `33` public I/O words, `1,993` AND rows, `0` mul/shout rows).
pub const OBLIVIOUS_NAME_SLBC: &[u8] = include_bytes!("../artifacts/oblivious_name_v1.slbc");

/// Pinned SHA-256 digest of [`OBLIVIOUS_NAME_SLBC`] emitted directly by Lean 4.
pub const OBLIVIOUS_NAME_SLBC_SHA256: [u8; 32] = [
    0x63, 0x03, 0x2f, 0xde, 0x40, 0x24, 0x6c, 0x52, 0xfb, 0x1a, 0x9a, 0x45, 0xfb, 0x79, 0xed, 0x78,
    0x72, 0x63, 0xf7, 0x21, 0xa2, 0x03, 0xc2, 0x37, 0xdb, 0xaa, 0xad, 0x5c, 0x96, 0x4c, 0xc6, 0x50,
];

/// Exact total witness word count of `obliviousNameCircuit`.
pub const OBLIVIOUS_NAME_NUM_WORDS: usize = 1_976;
/// Exact public I/O word count of `obliviousNameCircuit`.
pub const OBLIVIOUS_NAME_PUB_WORDS: usize = 33;

/// Minimum canonical name length in ASCII bytes (`3`).
pub const NAME_MIN_LEN: usize = 3;
/// Maximum canonical name length in ASCII bytes (`63`).
pub const NAME_MAX_LEN: usize = 63;

/// RFC 9861 `TurboSHAKE256` domain separation byte shared with Lean `Dreggference.ObliviousNaming`.
pub const NAMING_TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Domain tag for the 50-byte (`Digest50`) directory key (`14 + 8 + 64 = 86 B <= 135 B`).
pub const NAME_KEY_TAG: &[u8; 14] = b"DRGNAME/KEY/v1";
/// Domain tag for the 32-byte private AEAD record key (`15 + 8 + 64 = 87 B <= 135 B`).
pub const NAME_AEAD_TAG: &[u8; 15] = b"DRGNAME/AEAD/v1";
/// Domain tag for FaceID-PRF `pk_prf` (matches `panzk_passkey::prf_custody::PK_PRF_TAG`).
pub const PK_PRF_TAG: &[u8; 14] = b"DRGPOOL5/PK/v1";
/// Domain tag for two-branch `owner_auth_root` (matches `panzk_passkey::prf_custody::OWNER_ROOT_TAG`).
pub const OWNER_ROOT_TAG: &[u8; 9] = b"DRGOWN/v1";
/// Domain tag for single-use fee nullifier (`16 + 112 = 128 B <= 135 B`).
pub const FEE_NULLIFIER_TAG: &[u8; 16] = b"DRGNAME/FEENF/v1";
/// Domain tag for tamper-proof action digest (`14 + 112 = 126 B <= 135 B`).
pub const ACTION_DIGEST_TAG: &[u8; 14] = b"DRGNAME/ACT/v1";

const AEAD_KS_TAG: &[u8] = b"DRGNAME/AEAD-KS/v1";
const AEAD_TAG_TAG: &[u8] = b"DRGNAME/AEAD-TAG/v1";
const AEAD_AD_TAG: &[u8] = b"DRGNAME/AEAD-AD/v1";
const CT_DIGEST_TAG: &[u8] = b"DRGNAME/CTDIG/v1";
const RECORD_LEAF_TAG: &[u8] = b"DRGNAME/RLEAF/v1";
const DIR_ROOT_TAG: &[u8] = b"DRGNAME/ROOT/v2";
const FORCED_QUEUE_TAG: &[u8] = b"DRGNAME/FORCED/v1";
const CIRCUIT_CONTEXT_TAG: &[u8] = b"dreggference/oblivious-naming/v1";
const RECORD_WIRE_MAGIC: &[u8; 8] = b"DRGNREC2";
const SCOPED_SECRET_KEY_TAG: &[u8] = b"DRGNAME/SCOPED-SECRET-KEY/v1";
const SCOPED_SECRET_AEAD_TAG: &[u8] = b"DRGNAME/SCOPED-SECRET-AEAD/v1";
const SCOPED_PUBLIC_KEY_TAG: &[u8] = b"DRGNAME/SCOPED-PUBLIC-KEY/v1";
const SCOPED_PUBLIC_READER_TAG: &[u8] = b"DRGNAME/SCOPED-PUBLIC-READER/v1";
const WEB_ATTESTED_KEY_TAG: &[u8] = b"DRGNAME/WEB-ATTESTED-KEY/v1";
const WEB_ATTESTED_AEAD_TAG: &[u8] = b"DRGNAME/WEB-ATTESTED-AEAD/v1";
const CONTROLLER_TAG: &[u8] = b"DRGNAME/CONTROLLER/v1";
const GATE_CONDITION_TAG: &[u8] = b"DRGNAME/WIBE-GATE-CONDITION/v1";
const GATE_KEY_TAG: &[u8] = b"DRGNAME/WIBE-GATE-KEY/v2";
const GATE_AEAD_TAG: &[u8] = b"DRGNAME/WIBE-GATE-AEAD/v2";
const UPDATE_ACTION_TAG: &[u8] = b"dreggference.naming.update.v1";

/// Fixed nonce length (`24 B`, 192-bit OS entropy) for `AEAD_{K_enc(name)}`.
pub const NAMING_AEAD_NONCE_BYTES: usize = 24;
/// Fixed authentication tag length (`32 B`, 256-bit post-quantum MAC) for `AEAD_{K_enc(name)}`.
pub const NAMING_AEAD_TAG_BYTES: usize = 32;
/// Constant-width padded plaintext cell size (`2,048 B`, ) eliminating length side
/// channels across ALL `NamingRecord` ciphertexts while comfortably fitting `ML-KEM-1024`
/// (`1,568 B`) + fixed metadata (`91 B`) + both `1-MAC` (`180 B`) and `2-MAC` (`276 B`) SURBs.
pub const RECORD_PLAINTEXT_BYTES: usize = 2_048;

/// Compile-time guard verifying Dual-MAC `276 B` SURBs always fit inside [`RECORD_PLAINTEXT_BYTES`].
const _: () = assert!(
    8 + MLKEM1024_EK_BYTES + 32 + 32 + 8 + 8 + 1 + 2 + SOLANA2_BYTES + AFFINE_SURB_LEN_2MAC
        <= RECORD_PLAINTEXT_BYTES
);

/// Maximum number of pending items allowed in the L1 forced-inclusion box.
pub const MAX_FORCED_BOX_LEN: usize = 4_096;

/// Action kind constant for 1-Step Zero-Reveal Registration.
pub const ACTION_REGISTER: u64 = 0;
/// Action kind constant for 1-Step Unlinkable Record Update / Ownership Rotation.
pub const ACTION_UPDATE: u64 = 1;

const MASK01: u64 = 0x0101_0101_0101_0101;

/// Unified error type for oblivious naming, ZK proofs, directory transitions, EpochPIR, and petnames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NamingError {
    InvalidCanonicalName(&'static str),
    InvalidMlKemKey(String),
    InvalidOnionSurb(String),
    RecordTooLarge,
    OsEntropyUnavailable(String),
    CircuitDescriptor(&'static str),
    CircuitWitness(SlabCircuitError),
    MicroVoleith(MicroVoleithError),
    ProofVerificationFailed(String),
    InvalidActionKind(u64),
    ScopeMismatch,
    ActionDigestMismatch,
    RegisterOwnerMismatch,
    FeeNullifierAlreadySpent,
    NameAlreadyRegistered,
    NameNotRegistered,
    OwnerAuthMismatch,
    ExpectedRecordSeqMismatch {
        expected: u64,
        got: u64,
    },
    RecordSeqOverflow,
    LeaseEraRegression { previous: u64, got: u64 },
    CiphertextDigestMismatch,
    AeadAuthFailed,
    MalformedRecord(&'static str),
    InvalidScopeMode(&'static str),
    WebAttestationFailed(String),
    DeliveryFallbackUnavailable(&'static str),
    GateSealFailed(GateReleaseError),
    BleEscrowFailed(BleError),
    GapTree(GapNftError),
    ForcedInclusionOverdue {
        enqueued_slot: u64,
        deadline_slot: u64,
        attempted_slot: u64,
    },
    SlotRegression {
        current_slot: u64,
        attempted_slot: u64,
    },
    ForcedBoxEmpty,
    ForcedBoxFull,
    PirConfig(&'static str),
    PirStream(StreamError),
    PirSketchRejected(StreamReject),
    PirDecodeFailed(&'static str),
    LyingMirror(String),
    Petname(PetnameError),
    /// A name of a namespace whose records do not name an Authmesh principal (a global handle,
    /// a web-attested domain, a graduated gate), or an entry with no controller.
    NotAPrincipalName,
    /// A presented verifying key that is not the one the name pins.
    PrincipalKeyMismatch,
    /// A scoped entry whose published controller is not the one its record pins.
    ControllerMismatch,
    /// The Authmesh verifier refused the presentation of a name operation.
    Authmesh(AuthFailure),
    /// The presentation verified, but its grant does not let the caller do this operation on
    /// this name for the name's controller.
    NotAuthorized,
}

impl From<SlabCircuitError> for NamingError {
    fn from(e: SlabCircuitError) -> Self {
        Self::CircuitWitness(e)
    }
}

impl From<MicroVoleithError> for NamingError {
    fn from(e: MicroVoleithError) -> Self {
        Self::MicroVoleith(e)
    }
}

impl From<GapNftError> for NamingError {
    fn from(e: GapNftError) -> Self {
        Self::GapTree(e)
    }
}

impl From<StreamError> for NamingError {
    fn from(e: StreamError) -> Self {
        Self::PirStream(e)
    }
}

impl From<PetnameError> for NamingError {
    fn from(e: PetnameError) -> Self {
        Self::Petname(e)
    }
}

/// Errors returned by the Sprague–Miller [`PetnameBook`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PetnameError {
    EmptyPetname,
    ForbiddenControlOrBidiChar(char),
    ConfusableSkeletonCollision {
        proposed: String,
        existing: String,
        skeleton: String,
    },
    DuplicateOwnerAuthRoot {
        existing_petname: String,
    },
    DuplicatePinnedNameKey {
        existing_petname: String,
    },
    UnknownPetname(String),
    NameKeyMismatch,
    PinnedOwnerMismatch {
        petname: String,
        expected_owner: [u8; 32],
        resolved_owner: [u8; 32],
    },
    RecordSequenceRollback {
        petname: String,
        min_seq: u64,
        got_seq: u64,
    },
    EpochRollback {
        petname: String,
        min_epoch: u64,
        got_epoch: u64,
    },
}

// ------------------------------------------------------------------------------------------------
// Low-Level Cryptographic & Bitwise Helpers
// ------------------------------------------------------------------------------------------------

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

#[inline]
fn bytes32_to_words(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

#[inline]
fn tshake_into(parts: &[&[u8]], out: &mut [u8]) {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Zeroizing::new(Vec::with_capacity(total));
    for p in parts {
        buf.extend_from_slice(p);
    }
    turboshake256(&buf, NAMING_TURBOSHAKE_DOMAIN, out);
}

#[inline]
fn tshake32(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    tshake_into(parts, &mut out);
    out
}

#[inline]
fn tshake50(parts: &[&[u8]]) -> Digest50 {
    let mut out = [0u8; DIGEST_BYTES];
    tshake_into(parts, &mut out);
    out
}

fn fresh_random_bytes<const N: usize>() -> Result<Zeroizing<[u8; N]>, NamingError> {
    let mut out = Zeroizing::new([0u8; N]);
    let mut rng = XofRng::from_os().map_err(|e| NamingError::OsEntropyUnavailable(e.to_string()))?;
    rng.fill(&mut out[..]);
    Ok(out)
}

/// Load and cache the pinned single-source Lean `oblivious_name_v1.slbc` circuit (verifying its
/// SHA-256 pin against [`OBLIVIOUS_NAME_SLBC_SHA256`] on first load).
pub fn oblivious_name_circuit() -> Result<&'static LoadedSlabCircuit, NamingError> {
    static LOADED: OnceLock<Result<LoadedSlabCircuit, &'static str>> = OnceLock::new();
    let res = LOADED.get_or_init(|| {
        if sha256(OBLIVIOUS_NAME_SLBC) != OBLIVIOUS_NAME_SLBC_SHA256 {
            return Err("OBLIVIOUS_NAME_SLBC SHA-256 pin mismatch");
        }
        let c = LoadedSlabCircuit::from_slbc_bytes(OBLIVIOUS_NAME_SLBC)
            .map_err(|_| "failed to decode pinned OBLIVIOUS_NAME_SLBC")?;
        if c.num_words() != OBLIVIOUS_NAME_NUM_WORDS || c.pub_io_len() != OBLIVIOUS_NAME_PUB_WORDS {
            return Err("OBLIVIOUS_NAME_SLBC dimensions mismatch");
        }
        Ok(c)
    });
    res.as_ref().map_err(|&msg| NamingError::CircuitDescriptor(msg))
}

// ------------------------------------------------------------------------------------------------
// 1. Canonical Name Validation & Zero-Reveal Cryptographic Derivations
// ------------------------------------------------------------------------------------------------

/// Validate canonical name syntax matching Lean `Dreggference.ObliviousNaming.IsCanonicalName`:
/// - length `3..=63` bytes,
/// - every byte strictly in `[a-z0-9-]` (zero uppercase, zero control bytes, zero non-ASCII),
/// - first byte `!= b'-'` and last byte `!= b'-'`.
pub fn validate_canonical_name(name: &[u8]) -> Result<(), NamingError> {
    if name.len() < NAME_MIN_LEN {
        return Err(NamingError::InvalidCanonicalName("name shorter than 3 bytes"));
    }
    if name.len() > NAME_MAX_LEN {
        return Err(NamingError::InvalidCanonicalName("name longer than 63 bytes"));
    }
    if name[0] == b'-' {
        return Err(NamingError::InvalidCanonicalName("leading hyphen forbidden"));
    }
    if name[name.len() - 1] == b'-' {
        return Err(NamingError::InvalidCanonicalName("trailing hyphen forbidden"));
    }
    for &b in name {
        let ok = matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-');
        if !ok {
            return Err(NamingError::InvalidCanonicalName(
                "byte outside lowercase ASCII [a-z0-9-]",
            ));
        }
    }
    Ok(())
}

/// Pack a `<= 64`-byte buffer into 8 little-endian `u64` words zero-padded to 64 bytes.
fn pack_name_words_raw(name: &[u8]) -> [u64; 8] {
    let mut padded = [0u8; 64];
    let n = name.len().min(64);
    padded[..n].copy_from_slice(&name[..n]);
    core::array::from_fn(|i| u64::from_le_bytes(padded[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Derive the 400-bit (`Digest50`) [`SortedGapTree`] directory key for `canonical_name`:
/// `TurboSHAKE256("DRGNAME/KEY/v1" || le8(len) || pad64(name), 0x1F)[0..50]`.
///
/// Bit-identical to Lean `Dreggference.ObliviousNaming.deriveNameKeyWords`.
pub fn derive_name_key(canonical_name: &str) -> Result<Digest50, NamingError> {
    let bytes = canonical_name.as_bytes();
    validate_canonical_name(bytes)?;
    let key = derive_name_key_unchecked(bytes);
    if cmp_digest50(&key, &KEY_MIN) != Ordering::Greater
        || cmp_digest50(&key, &KEY_MAX) != Ordering::Less
    {
        return Err(NamingError::InvalidCanonicalName(
            "name_key hit sentinel boundary",
        ));
    }
    Ok(key)
}

fn derive_name_key_unchecked(raw_bytes: &[u8]) -> Digest50 {
    let mut padded = [0u8; 64];
    let n = raw_bytes.len().min(64);
    padded[..n].copy_from_slice(&raw_bytes[..n]);
    let len_le = (raw_bytes.len() as u64).to_le_bytes();
    tshake50(&[NAME_KEY_TAG, &len_le, &padded])
}

/// Derive the private 256-bit AEAD record key `K_enc(canonical_name)` (never published on-chain.):
/// `TurboSHAKE256("DRGNAME/AEAD/v1" || le8(len) || pad64(name), 0x1F)[0..32]`.
pub fn derive_name_aead_key(canonical_name: &str) -> Result<Zeroizing<[u8; 32]>, NamingError> {
    let bytes = canonical_name.as_bytes();
    validate_canonical_name(bytes)?;
    let mut padded = [0u8; 64];
    padded[..bytes.len()].copy_from_slice(bytes);
    let len_le = (bytes.len() as u64).to_le_bytes();
    let mut out = Zeroizing::new([0u8; 32]);
    tshake_into(&[NAME_AEAD_TAG, &len_le, &padded], &mut out[..]);
    Ok(out)
}

/// Derive the two-branch FaceID-PRF ownership auth root matching `panzk-passkey` and Lean:
/// `owner_auth_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root, 0x1F)[0..32]`.
pub fn derive_owner_auth_root(sk_spend: &[u8; 32], guardian_policy_root: &[u8; 32]) -> [u8; 32] {
    let pk_prf = derive_pk_prf(sk_spend);
    compute_owner_root(&pk_prf, guardian_policy_root)
}

/// Derive the single-use `32 B` fee/registration nullifier matching Lean `deriveFeeNullifier`.
pub fn derive_fee_nullifier(
    sk_spend: &[u8; 32],
    directory_scope: &[u8; 32],
    name_key: &Digest50,
    fee_nonce: u64,
    action_kind: u64,
) -> [u8; 32] {
    tshake32(&[
        FEE_NULLIFIER_TAG,
        sk_spend,
        directory_scope,
        &name_key[..32],
        &fee_nonce.to_le_bytes(),
        &action_kind.to_le_bytes(),
    ])
}

/// Derive the tamper-proof `32 B` action binding digest matching Lean `deriveActionDigest`.
pub fn derive_action_digest(
    record_ct_digest: &[u8; 32],
    new_owner_auth_root: &[u8; 32],
    fee_nullifier: &[u8; 32],
    lease_era: u64,
    action_kind: u64,
) -> [u8; 32] {
    tshake32(&[
        ACTION_DIGEST_TAG,
        record_ct_digest,
        new_owner_auth_root,
        fee_nullifier,
        &lease_era.to_le_bytes(),
        &action_kind.to_le_bytes(),
    ])
}

// ------------------------------------------------------------------------------------------------
// 2. Single-Source Lean `SLBC` Witness Builder + Dual `MicroVoleith` / `UniformPlan` Prover/Verifier
// ------------------------------------------------------------------------------------------------

/// Public 33-word statement for a 1-Step Zero-Reveal Registration or Unlinkable Update proof
/// (`0` cleartext name bytes.).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroRevealStatement {
    pub name_key: Digest50,
    pub auth_root: [u8; 32],
    pub new_owner_auth_root: [u8; 32],
    pub directory_scope: [u8; 32],
    pub fee_nullifier: [u8; 32],
    pub record_ct_digest: [u8; 32],
    pub lease_era: u64,
    pub action_kind: u64,
    pub action_digest: [u8; 32],
}

impl ZeroRevealStatement {
    /// Encode the exact 33 public `u64` words matching Lean `mkNamingPubIo`.
    pub fn to_pub_io(&self) -> [u64; OBLIVIOUS_NAME_PUB_WORDS] {
        let nk = digest50_to_words(&self.name_key);
        let auth = bytes32_to_words(&self.auth_root);
        let new_own = bytes32_to_words(&self.new_owner_auth_root);
        let scope = bytes32_to_words(&self.directory_scope);
        let nf = bytes32_to_words(&self.fee_nullifier);
        let ct = bytes32_to_words(&self.record_ct_digest);
        let act = bytes32_to_words(&self.action_digest);

        let mut out = [0u64; OBLIVIOUS_NAME_PUB_WORDS];
        out[0..7].copy_from_slice(&nk);
        out[7..11].copy_from_slice(&auth);
        out[11..15].copy_from_slice(&new_own);
        out[15..19].copy_from_slice(&scope);
        out[19..23].copy_from_slice(&nf);
        out[23..27].copy_from_slice(&ct);
        out[27] = self.lease_era;
        out[28] = self.action_kind;
        out[29..33].copy_from_slice(&act);
        out
    }

    /// Canonical statement context bytes bound into Fiat-Shamir transcripts.
    pub fn context_bytes(&self) -> Vec<u8> {
        let mut ctx = Vec::with_capacity(CIRCUIT_CONTEXT_TAG.len() + 32 + 8);
        ctx.extend_from_slice(CIRCUIT_CONTEXT_TAG);
        ctx.extend_from_slice(&self.directory_scope);
        ctx.extend_from_slice(&self.action_kind.to_le_bytes());
        ctx
    }
}

/// Private witness inputs for a 1-Step Zero-Reveal Registration or Unlinkable Update proof.
#[derive(Clone)]
pub struct ZeroRevealWitnessInput {
    pub canonical_name: Zeroizing<Vec<u8>>,
    pub sk_spend: Zeroizing<[u8; 32]>,
    pub guardian_policy_root: [u8; 32],
    pub directory_scope: [u8; 32],
    pub new_owner_auth_root: [u8; 32],
    pub record_ct_digest: [u8; 32],
    pub fee_nonce: u64,
    pub lease_era: u64,
    pub action_kind: u64,
}

/// Proof backend selection for 1-Step Zero-Reveal Naming proofs (both run the exact same
/// Lean-emitted `OBLIVIOUS_NAME_SLBC` circuit).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroRevealProofBackend {
    /// Sub-millisecond / low-ms symmetric PQ Half-Tree VOLEitH + QuickSilver (`dsig-slab`).
    MicroVoleith(MicroVoleithProfile),
    /// Hiding `J = 16` coset `BinPcs` `UniformPlan` (`dsig-slab::slab_circuit`).
    UniformPlan(BinZkProfile),
}

/// Zero-knowledge 1-step registration/update proof over [`OBLIVIOUS_NAME_SLBC`].
#[derive(Clone, Debug)]
pub enum ZeroRevealProof {
    MicroVoleith {
        profile: MicroVoleithProfile,
        proof: MicroVoleithProof,
    },
    UniformPlan {
        profile: BinZkProfile,
        proof: SlabCircuitProof,
    },
}

impl ZeroRevealProof {
    pub fn byte_len(&self) -> usize {
        match self {
            Self::MicroVoleith { proof, .. } => proof.byte_len(),
            Self::UniformPlan { proof, .. } => proof.byte_len(),
        }
    }
}

#[inline]
fn carry_word_u64(a: u64, b: u64, cin: bool) -> u64 {
    let mut c = 0u64;
    let mut carry = u64::from(cin);
    for i in 0..64 {
        let ai = (a >> i) & 1;
        let bi = (b >> i) & 1;
        let out = (ai & bi) | (carry & (ai ^ bi));
        c |= out << i;
        carry = out;
    }
    c
}

/// Push all `13 * 25 = 325` `Keccak-p[1600,12]` state words for 1-block `TurboSHAKE256(tag || LE(words))`
/// into `trace` and return the 25 output state limbs.
fn push_keccak_block_words(trace: &mut Vec<u64>, tag: &[u8], words: &[u64]) -> [u64; 25] {
    let mut block = [0u8; 136];
    let mut pos = tag.len();
    block[..pos].copy_from_slice(tag);
    for &w in words {
        block[pos..pos + 8].copy_from_slice(&w.to_le_bytes());
        pos += 8;
    }
    assert!(pos <= 135, "1-block TurboSHAKE256 preimage exceeded 135 B");
    block[pos] ^= NAMING_TURBOSHAKE_DOMAIN;
    block[135] ^= 0x80;

    let mut st: State = [0u64; 25];
    for i in 0..17 {
        st[i] = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    trace.extend_from_slice(&st);
    for &rc in &RC12 {
        round(&mut st, rc);
        trace.extend_from_slice(&st);
    }
    st
}

/// Push the 31 scratch words of `checkNameWordW` for word `x` into `trace`, matching Lean allocation order.
fn push_check_name_word_witness(trace: &mut Vec<u64>, x: u64) {
    let q0 = x & MASK01;
    let q1 = (x >> 1) & MASK01;
    let q2 = (x >> 2) & MASK01;
    let q3 = (x >> 3) & MASK01;
    let q4 = (x >> 4) & MASK01;
    let q5 = (x >> 5) & MASK01;
    let q6 = (x >> 6) & MASK01;
    let q7 = (x >> 7) & MASK01;
    // Digit `'0'..'9'`
    let n7n6 = (q7 ^ MASK01) & (q6 ^ MASK01);
    let q5q4 = q5 & q4;
    let d_hi = n7n6 & q5q4;
    let n2n1 = (q2 ^ MASK01) & (q1 ^ MASK01);
    let d_lo_bad = q3 & (n2n1 ^ MASK01);
    let is_digit = d_hi & (d_lo_bad ^ MASK01);
    // Lowercase `'a'..'z'`
    let n7q6 = (q7 ^ MASK01) & q6;
    let l_hi = n7q6 & q5;
    let n3n2 = (q3 ^ MASK01) & (q2 ^ MASK01);
    let n1n0 = (q1 ^ MASK01) & (q0 ^ MASK01);
    let lo_zero = n3n2 & n1n0;
    let bad60 = (q4 ^ MASK01) & lo_zero;
    let q1q0 = q1 & q0;
    let ok7x_hi = (q2 ^ MASK01) & (q1q0 ^ MASK01);
    let gt10 = q3 & (ok7x_hi ^ MASK01);
    let bad7x = q4 & gt10;
    let bad_lower = bad60 ^ bad7x;
    let is_lower = l_hi & (bad_lower ^ MASK01);
    // Hyphen `'-'`
    let q5n4 = q5 & (q4 ^ MASK01);
    let h_hi = n7n6 & q5n4;
    let q3q2 = q3 & q2;
    let n1q0 = (q1 ^ MASK01) & q0;
    let h_lo = q3q2 & n1q0;
    let is_hyphen = h_hi & h_lo;

    trace.extend_from_slice(&[
        q0, q1, q2, q3, q4, q5, q6, q7, n7n6, q5q4, d_hi, n2n1, d_lo_bad, is_digit, n7q6, l_hi,
        n3n2, n1n0, lo_zero, bad60, q1q0, ok7x_hi, gt10, bad7x, is_lower, q5n4, h_hi, q3q2, n1q0,
        h_lo, is_hyphen,
    ]);
}

/// Construct the exact 1,976-word witness trace and 33-word [`ZeroRevealStatement`] matching
/// `Dreggference.ObliviousNaming.obliviousNameCircuit`.
///
/// Exposed as `pub` (without pre-rejecting malformed names) when `allow_raw_for_negative_test` is
/// false via [`build_zero_reveal_witness`] (validates cleanly) and [`build_raw_witness_unchecked`]
/// (for negative ZK circuit refutation tests proving malformed names fail in-circuit constraints).
pub fn build_raw_witness_unchecked(
    input: &ZeroRevealWitnessInput,
) -> (ZeroRevealStatement, Vec<u64>) {
    let name_len = input.canonical_name.len() as u64;
    let name_words = pack_name_words_raw(&input.canonical_name);
    let name_key = derive_name_key_unchecked(&input.canonical_name);
    let auth_root = derive_owner_auth_root(&input.sk_spend, &input.guardian_policy_root);
    let fee_nullifier = derive_fee_nullifier(
        &input.sk_spend,
        &input.directory_scope,
        &name_key,
        input.fee_nonce,
        input.action_kind,
    );
    let action_digest = derive_action_digest(
        &input.record_ct_digest,
        &input.new_owner_auth_root,
        &fee_nullifier,
        input.lease_era,
        input.action_kind,
    );

    let stmt = ZeroRevealStatement {
        name_key,
        auth_root,
        new_owner_auth_root: input.new_owner_auth_root,
        directory_scope: input.directory_scope,
        fee_nullifier,
        record_ct_digest: input.record_ct_digest,
        lease_era: input.lease_era,
        action_kind: input.action_kind,
        action_digest,
    };

    let pub_io = stmt.to_pub_io();
    let sk_words = bytes32_to_words(&input.sk_spend);
    let guard_words = bytes32_to_words(&input.guardian_policy_root);
    let scope_words = bytes32_to_words(&input.directory_scope);
    let new_own_words = bytes32_to_words(&input.new_owner_auth_root);
    let ct_words = bytes32_to_words(&input.record_ct_digest);
    let nf_words = bytes32_to_words(&fee_nullifier);
    let nk_words = digest50_to_words(&name_key);
    let is_update_mask = if input.action_kind == ACTION_UPDATE {
        u64::MAX
    } else {
        0u64
    };

    let mut trace = Vec::with_capacity(OBLIVIOUS_NAME_NUM_WORDS);
    // 0..33: public I/O
    trace.extend_from_slice(&pub_io);
    // 33..52: private primary witnesses
    trace.extend_from_slice(&name_words);
    trace.push(name_len);
    trace.extend_from_slice(&sk_words);
    trace.extend_from_slice(&guard_words);
    trace.push(input.fee_nonce);
    trace.push(is_update_mask);

    // 52..350: `checkNameSyntax64W`
    let mut actives = [0u64; 8];
    for t in 0..8 {
        let mut a = 0u64;
        for j in 0..8 {
            if (8 * t + j) < (name_len as usize) {
                a |= 1u64 << (8 * j);
            }
        }
        actives[t] = a;
    }
    let mut carries = [0u64; 7];
    let mut lasts = [0u64; 8];
    for t in 0..7 {
        carries[t] = actives[t + 1] & 1;
        lasts[t] = actives[t] ^ (actives[t] >> 8) ^ (carries[t] << 56);
    }
    lasts[7] = actives[7] ^ (actives[7] >> 8);
    trace.extend_from_slice(&actives);
    trace.extend_from_slice(&carries);
    trace.extend_from_slice(&lasts);

    for t in 0..8 {
        push_check_name_word_witness(&mut trace, name_words[t]);
    }

    let last_any =
        lasts[0] ^ lasts[1] ^ lasts[2] ^ lasts[3] ^ lasts[4] ^ lasts[5] ^ lasts[6] ^ lasts[7];
    let m0 = last_any & 0x0100_0100_0100_0100;
    let m1 = last_any & 0x0101_0000_0101_0000;
    let m2 = last_any & 0x0101_0101_0000_0000;
    let m3 = lasts[1] ^ lasts[3] ^ lasts[5] ^ lasts[7];
    let m4 = lasts[2] ^ lasts[3] ^ lasts[6] ^ lasts[7];
    let m5 = lasts[4] ^ lasts[5] ^ lasts[6] ^ lasts[7];
    trace.extend_from_slice(&[last_any, m0, m1, m2, m3, m4, m5]);

    let ms = [m0, m1, m2, m3, m4, m5];
    let mut bs = [0u64; 6];
    for (k, &mv) in ms.iter().enumerate() {
        let c = carry_word_u64(mv, u64::MAX, false);
        let mask = ((c as i64) >> 63) as u64;
        bs[k] = mask;
        trace.push(c);
        trace.push(mask);
    }
    let p0 = bs[0] & 1;
    let p1 = bs[1] & 2;
    let p2 = bs[2] & 4;
    let p3 = bs[3] & 8;
    let p4 = bs[4] & 16;
    let p5 = bs[5] & 32;
    let l_minus_1 = p0 ^ p1 ^ p2 ^ p3 ^ p4 ^ p5;
    trace.extend_from_slice(&[p0, p1, p2, p3, p4, p5, l_minus_1, 1u64]);

    // 350..1976: 5 Keccak-p[1600,12] blocks + nkTail
    let mut name_msg = [0u64; 9];
    name_msg[0] = name_len;
    name_msg[1..9].copy_from_slice(&name_words);
    let nk_st = push_keccak_block_words(&mut trace, NAME_KEY_TAG, &name_msg);
    trace.push(nk_st[6] & 0xFFFF);

    let pk_st = push_keccak_block_words(&mut trace, PK_PRF_TAG, &sk_words);
    let pk_words = [pk_st[0], pk_st[1], pk_st[2], pk_st[3]];

    let mut own_msg = [0u64; 8];
    own_msg[0..4].copy_from_slice(&pk_words);
    own_msg[4..8].copy_from_slice(&guard_words);
    let _auth_st = push_keccak_block_words(&mut trace, OWNER_ROOT_TAG, &own_msg);

    let mut nf_msg = [0u64; 14];
    nf_msg[0..4].copy_from_slice(&sk_words);
    nf_msg[4..8].copy_from_slice(&scope_words);
    nf_msg[8..12].copy_from_slice(&nk_words[0..4]);
    nf_msg[12] = input.fee_nonce;
    nf_msg[13] = input.action_kind;
    let _nf_st = push_keccak_block_words(&mut trace, FEE_NULLIFIER_TAG, &nf_msg);

    let mut act_msg = [0u64; 14];
    act_msg[0..4].copy_from_slice(&ct_words);
    act_msg[4..8].copy_from_slice(&new_own_words);
    act_msg[8..12].copy_from_slice(&nf_words);
    act_msg[12] = input.lease_era;
    act_msg[13] = input.action_kind;
    let _act_st = push_keccak_block_words(&mut trace, ACTION_DIGEST_TAG, &act_msg);

    debug_assert_eq!(trace.len(), OBLIVIOUS_NAME_NUM_WORDS);
    (stmt, trace)
}

/// Prove a 1-Step Zero-Reveal Registration or Unlinkable Update against the pinned Lean-emitted
/// [`OBLIVIOUS_NAME_SLBC`] circuit using fresh OS entropy.
pub fn prove_zero_reveal_action(
    input: &ZeroRevealWitnessInput,
    backend: ZeroRevealProofBackend,
) -> Result<(ZeroRevealStatement, ZeroRevealProof), NamingError> {
    let mut rng = XofRng::from_os().map_err(|e| NamingError::OsEntropyUnavailable(e.to_string()))?;
    prove_zero_reveal_action_with_rng(input, backend, &mut rng)
}

/// Prove a 1-Step Zero-Reveal Registration or Unlinkable Update using a caller-supplied [`XofRng`].
pub fn prove_zero_reveal_action_with_rng(
    input: &ZeroRevealWitnessInput,
    backend: ZeroRevealProofBackend,
    rng: &mut XofRng,
) -> Result<(ZeroRevealStatement, ZeroRevealProof), NamingError> {
    validate_canonical_name(&input.canonical_name)?;
    if input.action_kind != ACTION_REGISTER && input.action_kind != ACTION_UPDATE {
        return Err(NamingError::InvalidActionKind(input.action_kind));
    }
    let circuit = oblivious_name_circuit()?;
    let (stmt, witness) = build_raw_witness_unchecked(input);
    if input.action_kind == ACTION_REGISTER && !ct_eq_32(&stmt.new_owner_auth_root, &stmt.auth_root)
    {
        return Err(NamingError::RegisterOwnerMismatch);
    }
    let pub_io = stmt.to_pub_io();
    let ctx = stmt.context_bytes();

    circuit.check_witness(&pub_io, &witness)?;

    let proof = match backend {
        ZeroRevealProofBackend::MicroVoleith(profile) => {
            let sys = circuit.word_system();
            let pub_pairs: Vec<(usize, u64)> = circuit
                .pub_io_words()
                .iter()
                .copied()
                .zip(pub_io.iter().copied())
                .collect();
            let mut stmt_bytes = circuit.statement_bytes(&pub_io, &ctx);
            stmt_bytes.extend_from_slice(circuit.digest50());
            let mv_proof = MicroVoleithProver::prove_word_system_with_rng(
                profile,
                sys,
                &pub_pairs,
                &witness,
                &stmt_bytes,
                rng,
            )?;
            ZeroRevealProof::MicroVoleith {
                profile,
                proof: mv_proof,
            }
        }
        ZeroRevealProofBackend::UniformPlan(profile) => {
            let slab_proof = prove_slab_circuit(
                circuit,
                &pub_io,
                &witness,
                &ctx,
                profile,
                dsig_binfield::Destination::Offchain,
                rng,
            )?;
            ZeroRevealProof::UniformPlan {
                profile,
                proof: slab_proof,
            }
        }
    };
    Ok((stmt, proof))
}

impl ZeroRevealTx {
    /// Make the transaction of a [`job::Job`]: its record, sealed, and the proof.
    pub fn of_job(j: &job::Job, backend: ZeroRevealProofBackend) -> Result<Self, NamingError> {
        let owner = derive_owner_auth_root(&j.secret, &j.guardians);
        let (index, ek) = j.payment.split_at(PAYMENT_INDEX_BYTES);
        let record = NamingRecord {
            ek_mlkem1024: ek.try_into().expect("an encapsulation key"),
            pk_prf: derive_pk_prf(&j.secret),
            onion_intro_surb: vec![],
            onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: j.guardians,
            lease_era: 0,
            record_seq: j.replaces.map_or(0, |n| n + 1),
            solana2: Some(Solana2Endpoints { account: j.account, solana: j.solana, payment_index: index.try_into().expect("an index") }),
        };
        let mut rng = XofRng::bound(j.random, b"oblivious-naming/job/v1", &[&j.scope, j.name.as_bytes()], &[]);
        let nonce: Vec<u8> = (0..NAMING_AEAD_NONCE_BYTES / 8).flat_map(|_| rng.next_u64().to_le_bytes()).collect();
        let sealed_record = SealedNamingRecord::seal_with_nonce(&j.name, &j.scope, &owner, &record, nonce.try_into().expect("a nonce"))?;
        let input = ZeroRevealWitnessInput {
            canonical_name: Zeroizing::new(j.name.as_bytes().to_vec()),
            sk_spend: Zeroizing::new(j.secret),
            guardian_policy_root: j.guardians,
            directory_scope: j.scope,
            new_owner_auth_root: owner,
            record_ct_digest: sealed_record.ct_digest(),
            fee_nonce: rng.next_u64(),
            lease_era: record.lease_era,
            action_kind: if j.replaces.is_some() { ACTION_UPDATE } else { ACTION_REGISTER },
        };
        let (statement, proof) = prove_zero_reveal_action_with_rng(&input, backend, &mut rng)?;
        Ok(Self { statement, sealed_record, proof, expected_record_seq: j.replaces.unwrap_or(0) })
    }
}

/// Verify a 1-Step Zero-Reveal Registration or Unlinkable Update proof against the pinned Lean
/// [`OBLIVIOUS_NAME_SLBC`] circuit.
pub fn verify_zero_reveal_action(
    stmt: &ZeroRevealStatement,
    proof: &ZeroRevealProof,
) -> Result<(), NamingError> {
    if stmt.action_kind != ACTION_REGISTER && stmt.action_kind != ACTION_UPDATE {
        return Err(NamingError::InvalidActionKind(stmt.action_kind));
    }
    if stmt.action_kind == ACTION_REGISTER && !ct_eq_32(&stmt.new_owner_auth_root, &stmt.auth_root)
    {
        return Err(NamingError::RegisterOwnerMismatch);
    }
    let expected_act = derive_action_digest(
        &stmt.record_ct_digest,
        &stmt.new_owner_auth_root,
        &stmt.fee_nullifier,
        stmt.lease_era,
        stmt.action_kind,
    );
    if !ct_eq_32(&expected_act, &stmt.action_digest) {
        return Err(NamingError::ActionDigestMismatch);
    }
    let circuit = oblivious_name_circuit()?;
    let pub_io = stmt.to_pub_io();
    let ctx = stmt.context_bytes();

    match proof {
        ZeroRevealProof::MicroVoleith { profile, proof } => {
            let sys = circuit.word_system();
            let pub_pairs: Vec<(usize, u64)> = circuit
                .pub_io_words()
                .iter()
                .copied()
                .zip(pub_io.iter().copied())
                .collect();
            let mut stmt_bytes = circuit.statement_bytes(&pub_io, &ctx);
            stmt_bytes.extend_from_slice(circuit.digest50());
            MicroVoleithProver::verify_word_system(*profile, sys, &pub_pairs, &stmt_bytes, proof)
                .map_err(|e| NamingError::ProofVerificationFailed(format!("MicroVoleith: {e:?}")))
        }
        ZeroRevealProof::UniformPlan { profile, proof } => {
            verify_slab_circuit(circuit, &pub_io, &ctx, *profile, dsig_binfield::Destination::Offchain, proof)
                .map_err(|e| NamingError::ProofVerificationFailed(format!("UniformPlan: {e:?}")))
        }
    }
}

// ------------------------------------------------------------------------------------------------
// 3. Constant-Width Post-Quantum `AEAD_{K_enc(name)}` Record Sealing
// ------------------------------------------------------------------------------------------------

/// Plaintext oblivious directory record decrypted only by readers who already know `canonical_name`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamingRecord {
    /// Recipient's FIPS 203 `ML-KEM-1024` encapsulation key (`1,568 B`).
    pub ek_mlkem1024: [u8; MLKEM1024_EK_BYTES],
    /// Recipient's FaceID-PRF spend public key `pk_prf` (`32 B`) for `DRGDISC2` / `dir_id` binding.
    pub pk_prf: [u8; 32],
    /// Serialized `dregg-onion` [`AffineSurbEnvelope`] intro SURB (`180 B` 1-MAC or `276 B` 2-MAC).
    pub onion_intro_surb: Vec<u8>,
    /// Mode byte of `onion_intro_surb` (`AffineSurbMode::SingleMac` or `DualMac`).
    pub onion_surb_mode: AffineSurbMode,
    /// Post-quantum capability / delegation policy root commitment (`32 B`).
    pub owner_cap_commit: [u8; 32],
    /// Lease era bound to this record.
    pub lease_era: u64,
    /// Monotonic update sequence number (starts at `0`, increments by `1` on each update).
    pub record_seq: u64,
    /// Where the name is paid on a Solana² ledger.
    pub solana2: Option<Solana2Endpoints>,
}

/// Where a name is paid on a Solana² ledger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Solana2Endpoints {
    /// The address of its account on the ledger.
    pub account: [u8; 32],
    /// Its address on Solana, where what leaves the ledger is paid.
    pub solana: [u8; 32],
    /// The index of its `DRGPOOL5` payment address, whose encapsulation key is the record's
    /// [`NamingRecord::ek_mlkem1024`]: together they are the address ([`NamingRecord::payment_address`]).
    pub payment_index: [u8; PAYMENT_INDEX_BYTES],
}

const PAYMENT_INDEX_BYTES: usize = PAYMENT_ADDRESS_BYTES - MLKEM1024_EK_BYTES;
/// A flag, and the endpoints or zeros.
const SOLANA2_BYTES: usize = 1 + 32 + 32 + PAYMENT_INDEX_BYTES;

impl NamingRecord {
    /// The diversified ML-KEM-1024 address that notes to this name are paid to, and that payment links are sealed to.
    pub fn payment_address(&self) -> Option<PaymentAddress> {
        let mut a = [0; PAYMENT_ADDRESS_BYTES];
        a[..PAYMENT_INDEX_BYTES].copy_from_slice(&self.solana2?.payment_index);
        a[PAYMENT_INDEX_BYTES..].copy_from_slice(&self.ek_mlkem1024);
        Some(PaymentAddress(a))
    }

    /// Validate `ek_mlkem1024` (FIPS 203 modulus check) and `onion_intro_surb` (exact SURB wire format).
    pub fn validate(&self) -> Result<(), NamingError> {
        mlkem1024::validate_ek(&self.ek_mlkem1024)
            .map_err(|e| NamingError::InvalidMlKemKey(format!("{e}")))?;
        // A name that is reached without the onion network has no introduction.
        if self.onion_intro_surb.is_empty() {
            return Ok(());
        }
        let want_len = match self.onion_surb_mode {
            AffineSurbMode::SingleMac => AFFINE_SURB_LEN_1MAC,
            AffineSurbMode::DualMac => AFFINE_SURB_LEN_2MAC,
        };
        if self.onion_intro_surb.len() != want_len {
            return Err(NamingError::InvalidOnionSurb(format!(
                "expected {want_len} B SURB for {:?}, got {} B",
                self.onion_surb_mode,
                self.onion_intro_surb.len()
            )));
        }
        AffineSurbEnvelope::from_bytes(self.onion_surb_mode, &self.onion_intro_surb)
            .map_err(|e| NamingError::InvalidOnionSurb(format!("{e:?}")))?;
        Ok(())
    }

    /// Derive the compact `32 B` `DRGPOOL5` directory handle `dir_id` matching `panzk-passkey`.
    pub fn dir_id(&self) -> [u8; 32] {
        compute_dir_id(&self.pk_prf, &self.ek_mlkem1024)
    }

    /// Encode into the constant-width [`RECORD_PLAINTEXT_BYTES`] (`1,920 B`) padded frame.
    pub fn encode_padded(&self) -> Result<[u8; RECORD_PLAINTEXT_BYTES], NamingError> {
        self.validate()?;
        let mut buf = [0u8; RECORD_PLAINTEXT_BYTES];
        let mut p = 0usize;
        buf[p..p + 8].copy_from_slice(RECORD_WIRE_MAGIC);
        p += 8;
        buf[p..p + MLKEM1024_EK_BYTES].copy_from_slice(&self.ek_mlkem1024);
        p += MLKEM1024_EK_BYTES;
        buf[p..p + 32].copy_from_slice(&self.pk_prf);
        p += 32;
        buf[p..p + 32].copy_from_slice(&self.owner_cap_commit);
        p += 32;
        buf[p..p + 8].copy_from_slice(&self.lease_era.to_le_bytes());
        p += 8;
        buf[p..p + 8].copy_from_slice(&self.record_seq.to_le_bytes());
        p += 8;
        buf[p] = self.onion_surb_mode as u8;
        p += 1;
        let surb_len = u16::try_from(self.onion_intro_surb.len())
            .map_err(|_| NamingError::RecordTooLarge)?;
        buf[p..p + 2].copy_from_slice(&surb_len.to_le_bytes());
        p += 2;
        if let Some(e) = &self.solana2 {
            buf[p] = 1;
            buf[p + 1..p + 33].copy_from_slice(&e.account);
            buf[p + 33..p + 65].copy_from_slice(&e.solana);
            buf[p + 65..p + SOLANA2_BYTES].copy_from_slice(&e.payment_index);
        }
        p += SOLANA2_BYTES;
        if p + self.onion_intro_surb.len() > RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::RecordTooLarge);
        }
        buf[p..p + self.onion_intro_surb.len()].copy_from_slice(&self.onion_intro_surb);
        Ok(buf)
    }

    /// Decode from a decrypted constant-width [`RECORD_PLAINTEXT_BYTES`] frame, enforcing strict
    /// trailing zero padding, FIPS 203 `ML-KEM-1024` validity, and `AffineSurbEnvelope` validity.
    pub fn decode_padded(buf: &[u8; RECORD_PLAINTEXT_BYTES]) -> Result<Self, NamingError> {
        if &buf[0..8] != RECORD_WIRE_MAGIC {
            return Err(NamingError::MalformedRecord("bad NamingRecord magic"));
        }
        let mut p = 8usize;
        let mut ek_mlkem1024 = [0u8; MLKEM1024_EK_BYTES];
        ek_mlkem1024.copy_from_slice(&buf[p..p + MLKEM1024_EK_BYTES]);
        p += MLKEM1024_EK_BYTES;
        let mut pk_prf = [0u8; 32];
        pk_prf.copy_from_slice(&buf[p..p + 32]);
        p += 32;
        let mut owner_cap_commit = [0u8; 32];
        owner_cap_commit.copy_from_slice(&buf[p..p + 32]);
        p += 32;
        let lease_era = u64::from_le_bytes(buf[p..p + 8].try_into().unwrap());
        p += 8;
        let record_seq = u64::from_le_bytes(buf[p..p + 8].try_into().unwrap());
        p += 8;
        let onion_surb_mode = AffineSurbMode::from_u8(buf[p])
            .ok_or(NamingError::MalformedRecord("invalid AffineSurbMode byte"))?;
        p += 1;
        let surb_len = u16::from_le_bytes(buf[p..p + 2].try_into().unwrap()) as usize;
        p += 2;
        let ends = &buf[p..p + SOLANA2_BYTES];
        let solana2 = match ends[0] {
            0 if ends.iter().all(|b| *b == 0) => None,
            1 => Some(Solana2Endpoints {
                account: ends[1..33].try_into().unwrap(),
                solana: ends[33..65].try_into().unwrap(),
                payment_index: ends[65..].try_into().unwrap(),
            }),
            _ => return Err(NamingError::MalformedRecord("Solana² endpoints")),
        };
        p += SOLANA2_BYTES;
        if p + surb_len > RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::MalformedRecord("SURB length exceeds cell"));
        }
        let onion_intro_surb = buf[p..p + surb_len].to_vec();
        p += surb_len;
        if buf[p..].iter().any(|&b| b != 0) {
            return Err(NamingError::MalformedRecord("non-zero trailing padding"));
        }
        let rec = Self {
            ek_mlkem1024,
            pk_prf,
            onion_intro_surb,
            onion_surb_mode,
            owner_cap_commit,
            lease_era,
            record_seq,
            solana2,
        };
        rec.validate()?;
        Ok(rec)
    }

    /// The Authmesh principal this record names: the first eight bytes of
    /// [`Self::owner_cap_commit`]. Meaningful for scoped records only (see
    /// [`NameNamespace::names_a_principal`]).
    pub fn principal_id(&self) -> PrincipalId {
        pinned_principal(&self.owner_cap_commit)
    }

    /// The principal and full commitment of `verifying_key` when its commitment starts with
    /// the record's pin; `None` for any other key.
    pub fn principal(&self, verifying_key: &[u8]) -> Option<(PrincipalId, IdCommit)> {
        let commit = PrincipalGenesis::of_key(verifying_key).commit();
        let pin: &PrincipalPin = commit[..32].try_into().expect("32 of 50 bytes");
        ct_eq_32(pin, &self.owner_cap_commit).then(|| (compact_index(&commit), commit))
    }
}

// ------------------------------------------------------------------------------------------------
// 3A. A Scoped Name Is an Authmesh Principal
// ------------------------------------------------------------------------------------------------

/// The 32 bytes a scoped record carries in [`NamingRecord::owner_cap_commit`]: the first 32
/// bytes of the Authmesh commitment of the verifying key the name stands for
/// ([`PrincipalGenesis::of_key`]). Its first eight bytes are that principal's [`PrincipalId`],
/// so a resolved record gives the id with no key, and a presented key is checked against all
/// 256 bits.
pub type PrincipalPin = [u8; 32];

/// The pin of the principal whose ML-DSA-44 verifying key has canonical bytes `verifying_key`.
pub fn principal_pin(verifying_key: &[u8]) -> PrincipalPin {
    PrincipalGenesis::of_key(verifying_key).commit()[..32]
        .try_into()
        .expect("32 of 50 bytes")
}

/// The [`PrincipalId`] a pin names: its first eight bytes, little-endian, as
/// [`compact_index`] reads every Authmesh commitment.
pub fn pinned_principal(pin: &PrincipalPin) -> PrincipalId {
    u64::from_le_bytes(pin[..8].try_into().expect("eight bytes"))
}

/// The Authmesh bushel whose objects are the names of a directory. Grants about names are
/// scoped `Bushel(NAMING_BUSHEL)` (every name of a directory) or to one name, the object
/// [`name_target`] names. Tags are bound to one directory by its scope, which is the
/// directory verifier's [`dregg_authmesh::HostId`], so the bushel id is the same everywhere.
pub const NAMING_BUSHEL: BushelId = u64::from_le_bytes(*b"DRGNAME1");
/// Operation bit: replace a scoped name's record, keeping its controller.
pub const NAME_UPDATE: u32 = 0;
/// Operation bit: replace a scoped name's record and its controller (a key rotation or a
/// transfer of the name).
pub const NAME_ROTATE: u32 = 1;

/// The Authmesh object a name is: its whole 50-byte `name_key`, in [`NAMING_BUSHEL`]. Two names
/// of one directory are one object only when their keys are equal.
pub fn name_target(name_key: &Digest50) -> Target {
    Target::new(NAMING_BUSHEL, ObjectName(*name_key))
}

/// What a directory entry publishes about the principal that controls a scoped name: the pin,
/// hashed with the directory scope and the name key, so two names with one controller publish
/// unrelated values until an update shows the key.
pub fn name_controller(
    directory_scope: &[u8; 32],
    name_key: &Digest50,
    pin: &PrincipalPin,
) -> [u8; 32] {
    tshake32(&[CONTROLLER_TAG, directory_scope, name_key, pin])
}

/// A new record for a registered scoped name, sealed by whoever writes it (the owner, or a
/// principal holding the owner's grant and the name's opening secret: the salt of a
/// `ScopedSecret` name, the reader key of a `ScopedPublic` one).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopedUpdate {
    pub name_key: Digest50,
    /// The record sequence the update replaces; the new record carries the next one.
    pub expected_record_seq: u64,
    pub owner_auth_root: [u8; 32],
    pub lease_era: u64,
    /// The controller after the update ([`name_controller`] of the new record's pin). The same
    /// as the entry's for [`NAME_UPDATE`]; another for [`NAME_ROTATE`].
    pub controller: [u8; 32],
    pub sealed_record: SealedNamingRecord,
    /// The reader encapsulation of a re-sealed `ScopedPublic` record; `None` for `ScopedSecret`.
    pub reader_kem_ct: Option<[u8; MLKEM1024_CT_BYTES]>,
}

impl ScopedUpdate {
    fn new(
        name_key: Digest50,
        directory_scope: &[u8; 32],
        owner_auth_root: [u8; 32],
        record: &NamingRecord,
        sealed_record: SealedNamingRecord,
        reader_kem_ct: Option<[u8; MLKEM1024_CT_BYTES]>,
    ) -> Result<Self, NamingError> {
        let expected_record_seq = record.record_seq.checked_sub(1).ok_or(
            NamingError::ExpectedRecordSeqMismatch { expected: 1, got: record.record_seq },
        )?;
        Ok(Self {
            name_key,
            expected_record_seq,
            owner_auth_root,
            lease_era: record.lease_era,
            controller: name_controller(directory_scope, &name_key, &record.owner_cap_commit),
            sealed_record,
            reader_kem_ct,
        })
    }

    /// The update replacing a `ScopedSecret` record with `record`, whose `record_seq` is the
    /// next one and whose `owner_cap_commit` pins the controller after the update.
    pub fn scoped_secret(
        secret_salt: &[u8; 32],
        label: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: [u8; 32],
        record: &NamingRecord,
    ) -> Result<Self, NamingError> {
        let sealed = SealedNamingRecord::seal_for_scoped_secret(
            secret_salt,
            label,
            directory_scope,
            &owner_auth_root,
            record,
        )?;
        let name_key = derive_scoped_secret_name_key(secret_salt, label)?;
        Self::new(name_key, directory_scope, owner_auth_root, record, sealed, None)
    }

    /// The update replacing a `ScopedPublic` record with `record`, sealed again to the reader.
    pub fn scoped_public(
        owner_root: &[u8; 32],
        label: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: [u8; 32],
        reader_ek_mlkem1024: &[u8; MLKEM1024_EK_BYTES],
        record: &NamingRecord,
    ) -> Result<Self, NamingError> {
        let (sealed, kem_ct) = SealedNamingRecord::seal_for_reader_kem(
            owner_root,
            label,
            directory_scope,
            &owner_auth_root,
            reader_ek_mlkem1024,
            record,
        )?;
        let name_key = derive_scoped_public_name_key(owner_root, label)?;
        Self::new(name_key, directory_scope, owner_auth_root, record, sealed, Some(kem_ct))
    }

    /// The digest of what the update does, the action of its Authmesh presentation.
    pub fn action(&self, directory_scope: &[u8; 32]) -> Digest50 {
        let kem: &[u8] = self.reader_kem_ct.as_ref().map_or(&[], |c| &c[..]);
        dregg_authmesh::digest50(
            UPDATE_ACTION_TAG,
            &[
                directory_scope,
                &self.name_key,
                &self.expected_record_seq.to_le_bytes(),
                &self.owner_auth_root,
                &self.lease_era.to_le_bytes(),
                &self.controller,
                &self.sealed_record.ct_digest(),
                kem,
            ],
        )
    }

    /// The presentation of this update by `caller`, acting for the name's controller `owner`
    /// under `authority`. The caller tags [`Presentation::message`] with its ML-DSA-44 key, under
    /// [`dregg_authmesh::MLDSA44_AUTH_CONTEXT`], over
    /// `host_bound_message(directory_scope, message)`.
    pub fn presentation<'a>(
        &self,
        directory_scope: &[u8; 32],
        caller: PrincipalId,
        owner: PrincipalId,
        authority: &'a CallAuthority<core::convert::Infallible>,
        evidence: &'a CallEvidence,
    ) -> Presentation<'a, core::convert::Infallible> {
        Presentation {
            caller,
            root: owner,
            target: name_target(&self.name_key),
            action: self.action(directory_scope),
            authority,
            evidence,
        }
    }
}

/// The 50 bytes a principal signs to tag `message` for the directory of `directory_scope`.
pub fn naming_tag_message(directory_scope: &[u8; 32], message: &Digest50) -> Digest50 {
    host_bound_message(directory_scope, message)
}

/// Constant-width AEAD-sealed naming record stored publicly in the directory (`0` cleartext name or
/// key material leaked to zone scrapers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedNamingRecord {
    pub nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    pub tag: [u8; NAMING_AEAD_TAG_BYTES],
    pub ciphertext: Vec<u8>,
}

/// Exact serialized wire byte length of a [`SealedNamingRecord`] (`24 + 32 + 1920 = 1,976 B`).
pub const SEALED_RECORD_WIRE_BYTES: usize =
    NAMING_AEAD_NONCE_BYTES + NAMING_AEAD_TAG_BYTES + RECORD_PLAINTEXT_BYTES;

fn record_aead_ad_hash(
    directory_scope: &[u8; 32],
    name_key: &Digest50,
    owner_auth_root: &[u8; 32],
    lease_era: u64,
    record_seq: u64,
) -> [u8; 32] {
    tshake32(&[
        AEAD_AD_TAG,
        directory_scope,
        name_key,
        owner_auth_root,
        &lease_era.to_le_bytes(),
        &record_seq.to_le_bytes(),
    ])
}

impl SealedNamingRecord {
    /// Seal `record` under `K_enc(canonical_name)` using fresh 192-bit OS entropy and associated
    /// data binding `(directory_scope, name_key, owner_auth_root, lease_era, record_seq)`.
    pub fn seal(
        canonical_name: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        record: &NamingRecord,
    ) -> Result<Self, NamingError> {
        let nonce = *fresh_random_bytes::<NAMING_AEAD_NONCE_BYTES>()?;
        Self::seal_with_nonce(canonical_name, directory_scope, owner_auth_root, record, nonce)
    }

    /// Deterministic sealing helper given an explicit fresh 24-byte `nonce`.
    pub fn seal_with_nonce(
        canonical_name: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        record: &NamingRecord,
        nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    ) -> Result<Self, NamingError> {
        let name_key = derive_name_key(canonical_name)?;
        let k_enc = derive_name_aead_key(canonical_name)?;
        let pt = record.encode_padded()?;
        let ad_hash = record_aead_ad_hash(
            directory_scope,
            &name_key,
            owner_auth_root,
            record.lease_era,
            record.record_seq,
        );

        let mut ks = Zeroizing::new(vec![0u8; RECORD_PLAINTEXT_BYTES]);
        tshake_into(&[AEAD_KS_TAG, &k_enc[..], &nonce, &ad_hash], &mut ks[..]);
        let mut ciphertext = vec![0u8; RECORD_PLAINTEXT_BYTES];
        for i in 0..RECORD_PLAINTEXT_BYTES {
            ciphertext[i] = pt[i] ^ ks[i];
        }
        let tag = tshake32(&[AEAD_TAG_TAG, &k_enc[..], &nonce, &ad_hash, &ciphertext]);
        Ok(Self {
            nonce,
            tag,
            ciphertext,
        })
    }

    /// Authenticate tag in constant time BEFORE decrypting under `K_enc(canonical_name)`.
    pub fn open(
        &self,
        canonical_name: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        lease_era: u64,
        record_seq: u64,
    ) -> Result<NamingRecord, NamingError> {
        if self.ciphertext.len() != RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::AeadAuthFailed);
        }
        let name_key = derive_name_key(canonical_name)?;
        let k_enc = derive_name_aead_key(canonical_name)?;
        let ad_hash = record_aead_ad_hash(
            directory_scope,
            &name_key,
            owner_auth_root,
            lease_era,
            record_seq,
        );
        let expected_tag = tshake32(&[
            AEAD_TAG_TAG,
            &k_enc[..],
            &self.nonce,
            &ad_hash,
            &self.ciphertext,
        ]);
        if !ct_eq_32(&expected_tag, &self.tag) {
            return Err(NamingError::AeadAuthFailed);
        }

        let mut ks = Zeroizing::new(vec![0u8; RECORD_PLAINTEXT_BYTES]);
        tshake_into(&[AEAD_KS_TAG, &k_enc[..], &self.nonce, &ad_hash], &mut ks[..]);
        let mut pt = Zeroizing::new([0u8; RECORD_PLAINTEXT_BYTES]);
        for i in 0..RECORD_PLAINTEXT_BYTES {
            pt[i] = self.ciphertext[i] ^ ks[i];
        }
        let rec = NamingRecord::decode_padded(&pt)?;
        if rec.lease_era != lease_era || rec.record_seq != record_seq {
            return Err(NamingError::AeadAuthFailed);
        }
        Ok(rec)
    }

    /// Seal a [`NamingRecord`] under an explicit 32-byte AEAD key and 24-byte nonce.
    pub fn seal_with_key_and_nonce(
        name_key: &Digest50,
        k_enc: &[u8; 32],
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        record: &NamingRecord,
        nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    ) -> Result<Self, NamingError> {
        let pt = record.encode_padded()?;
        let ad_hash = record_aead_ad_hash(
            directory_scope,
            name_key,
            owner_auth_root,
            record.lease_era,
            record.record_seq,
        );
        let mut ks = Zeroizing::new(vec![0u8; RECORD_PLAINTEXT_BYTES]);
        tshake_into(&[AEAD_KS_TAG, &k_enc[..], &nonce, &ad_hash], &mut ks[..]);
        let mut ciphertext = vec![0u8; RECORD_PLAINTEXT_BYTES];
        for i in 0..RECORD_PLAINTEXT_BYTES {
            ciphertext[i] = pt[i] ^ ks[i];
        }
        let tag = tshake32(&[AEAD_TAG_TAG, &k_enc[..], &nonce, &ad_hash, &ciphertext]);
        Ok(Self {
            nonce,
            tag,
            ciphertext,
        })
    }

    /// Authenticate tag in constant time BEFORE decrypting under an explicit 32-byte AEAD key.
    pub fn open_with_key(
        &self,
        name_key: &Digest50,
        k_enc: &[u8; 32],
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        lease_era: u64,
        record_seq: u64,
    ) -> Result<NamingRecord, NamingError> {
        if self.ciphertext.len() != RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::AeadAuthFailed);
        }
        let ad_hash = record_aead_ad_hash(
            directory_scope,
            name_key,
            owner_auth_root,
            lease_era,
            record_seq,
        );
        let expected_tag = tshake32(&[
            AEAD_TAG_TAG,
            &k_enc[..],
            &self.nonce,
            &ad_hash,
            &self.ciphertext,
        ]);
        if !ct_eq_32(&expected_tag, &self.tag) {
            return Err(NamingError::AeadAuthFailed);
        }
        let mut ks = Zeroizing::new(vec![0u8; RECORD_PLAINTEXT_BYTES]);
        tshake_into(&[AEAD_KS_TAG, &k_enc[..], &self.nonce, &ad_hash], &mut ks[..]);
        let mut pt = Zeroizing::new([0u8; RECORD_PLAINTEXT_BYTES]);
        for i in 0..RECORD_PLAINTEXT_BYTES {
            pt[i] = self.ciphertext[i] ^ ks[i];
        }
        let rec = NamingRecord::decode_padded(&pt)?;
        if rec.lease_era != lease_era || rec.record_seq != record_seq {
            return Err(NamingError::AeadAuthFailed);
        }
        Ok(rec)
    }

    /// **Mode 1 (`ScopedSecret`):** Seal `record` under `K_enc(secret_salt, label)` feeding 256-bit
    /// uniform salt entropy into both `name_key` and `K_enc`.
    pub fn seal_for_scoped_secret(
        secret_salt: &[u8; 32],
        label: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        record: &NamingRecord,
    ) -> Result<Self, NamingError> {
        let nonce = *fresh_random_bytes::<NAMING_AEAD_NONCE_BYTES>()?;
        let name_key = derive_scoped_secret_name_key(secret_salt, label)?;
        let k_enc = derive_scoped_secret_aead_key(secret_salt, label)?;
        Self::seal_with_key_and_nonce(&name_key, &k_enc, directory_scope, owner_auth_root, record, nonce)
    }

    /// **Mode 1 (`ScopedSecret`):** Authenticate and decrypt using `(secret_salt, label)`.
    pub fn open_for_scoped_secret(
        &self,
        secret_salt: &[u8; 32],
        label: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        lease_era: u64,
        record_seq: u64,
    ) -> Result<NamingRecord, NamingError> {
        let name_key = derive_scoped_secret_name_key(secret_salt, label)?;
        let k_enc = derive_scoped_secret_aead_key(secret_salt, label)?;
        self.open_with_key(&name_key, &k_enc, directory_scope, owner_auth_root, lease_era, record_seq)
    }

    /// **Mode 2 (`ScopedPublic`):** Seal `record` under an authorized reader's FIPS 203
    /// `ML-KEM-1024` encapsulation key (NOT the bare public label. — ), returning
    /// `(SealedNamingRecord, kem_ciphertext)`.
    pub fn seal_for_reader_kem(
        owner_root: &[u8; 32],
        label: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        reader_ek_mlkem1024: &[u8; MLKEM1024_EK_BYTES],
        record: &NamingRecord,
    ) -> Result<(Self, [u8; MLKEM1024_CT_BYTES]), NamingError> {
        let seed = fresh_random_bytes::<32>()?;
        let nonce = *fresh_random_bytes::<NAMING_AEAD_NONCE_BYTES>()?;
        Self::seal_for_reader_kem_with_seed(
            owner_root,
            label,
            directory_scope,
            owner_auth_root,
            reader_ek_mlkem1024,
            record,
            &seed,
            nonce,
        )
    }

    /// Deterministic `ML-KEM-1024` reader-key sealing helper for `ScopedPublic`.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_for_reader_kem_with_seed(
        owner_root: &[u8; 32],
        label: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        reader_ek_mlkem1024: &[u8; MLKEM1024_EK_BYTES],
        record: &NamingRecord,
        encaps_seed: &[u8; 32],
        nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    ) -> Result<(Self, [u8; MLKEM1024_CT_BYTES]), NamingError> {
        let name_key = derive_scoped_public_name_key(owner_root, label)?;
        mlkem1024::validate_ek(reader_ek_mlkem1024)
            .map_err(|e| NamingError::InvalidMlKemKey(format!("{e}")))?;
        let (kem_ct, ss_raw) =
            mlkem1024::encapsulate_deterministic(reader_ek_mlkem1024, encaps_seed)
                .map_err(|e| NamingError::InvalidMlKemKey(format!("{e}")))?;
        let ss = Zeroizing::new(ss_raw);
        let mut k_enc = Zeroizing::new([0u8; 32]);
        tshake_into(
            &[SCOPED_PUBLIC_READER_TAG, &ss[..], &name_key, &kem_ct],
            &mut k_enc[..],
        );
        let sealed = Self::seal_with_key_and_nonce(
            &name_key,
            &k_enc,
            directory_scope,
            owner_auth_root,
            record,
            nonce,
        )?;
        Ok((sealed, kem_ct))
    }

    /// **Mode 2 (`ScopedPublic`):** Decapsulate `kem_ct` with the authorized reader's `ML-KEM-1024`
    /// decapsulation key and open the sealed record.
    #[allow(clippy::too_many_arguments)]
    pub fn open_with_reader_dk(
        &self,
        owner_root: &[u8; 32],
        label: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        lease_era: u64,
        record_seq: u64,
        reader_dk_mlkem1024: &[u8; MLKEM1024_DK_BYTES],
        kem_ct: &[u8; MLKEM1024_CT_BYTES],
    ) -> Result<NamingRecord, NamingError> {
        let name_key = derive_scoped_public_name_key(owner_root, label)?;
        let ss = Zeroizing::new(
            mlkem1024::MlKem1024DecapsKey::from_bytes(reader_dk_mlkem1024)
                .and_then(|dk| dk.decapsulate(kem_ct))
                .map_err(|_| NamingError::AeadAuthFailed)?,
        );
        let mut k_enc = Zeroizing::new([0u8; 32]);
        tshake_into(
            &[SCOPED_PUBLIC_READER_TAG, &ss[..], &name_key, kem_ct],
            &mut k_enc[..],
        );
        self.open_with_key(&name_key, &k_enc, directory_scope, owner_auth_root, lease_era, record_seq)
    }

    /// **Mode 3 (`WebAttested`):** Seal `record` for a `panzk-zktls` TLS 1.3 attested web domain.
    pub fn seal_for_web_domain(
        domain: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        record: &NamingRecord,
    ) -> Result<Self, NamingError> {
        let nonce = *fresh_random_bytes::<NAMING_AEAD_NONCE_BYTES>()?;
        let name_key = derive_web_attested_name_key(domain)?;
        let k_enc = derive_web_attested_aead_key(domain)?;
        Self::seal_with_key_and_nonce(&name_key, &k_enc, directory_scope, owner_auth_root, record, nonce)
    }

    /// **Mode 3 (`WebAttested`):** Open a web-attested record for `domain`.
    pub fn open_for_web_domain(
        &self,
        domain: &str,
        directory_scope: &[u8; 32],
        owner_auth_root: &[u8; 32],
        lease_era: u64,
        record_seq: u64,
    ) -> Result<NamingRecord, NamingError> {
        let name_key = derive_web_attested_name_key(domain)?;
        let k_enc = derive_web_attested_aead_key(domain)?;
        self.open_with_key(&name_key, &k_enc, directory_scope, owner_auth_root, lease_era, record_seq)
    }

    /// Canonical `32 B` ciphertext digest committed inside the 1-step ZK proof.
    pub fn ct_digest(&self) -> [u8; 32] {
        tshake32(&[CT_DIGEST_TAG, &self.nonce, &self.tag, &self.ciphertext])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        assert_eq!(
            self.ciphertext.len(),
            RECORD_PLAINTEXT_BYTES,
            "SealedNamingRecord ciphertext length must equal RECORD_PLAINTEXT_BYTES"
        );
        let mut out = Vec::with_capacity(SEALED_RECORD_WIRE_BYTES);
        out.extend_from_slice(&self.nonce);
        out.extend_from_slice(&self.tag);
        out.extend_from_slice(&self.ciphertext);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, NamingError> {
        if bytes.len() != SEALED_RECORD_WIRE_BYTES {
            return Err(NamingError::PirDecodeFailed("bad SealedNamingRecord length"));
        }
        let mut nonce = [0u8; NAMING_AEAD_NONCE_BYTES];
        nonce.copy_from_slice(&bytes[0..NAMING_AEAD_NONCE_BYTES]);
        let mut tag = [0u8; NAMING_AEAD_TAG_BYTES];
        tag.copy_from_slice(
            &bytes[NAMING_AEAD_NONCE_BYTES..NAMING_AEAD_NONCE_BYTES + NAMING_AEAD_TAG_BYTES],
        );
        let ciphertext = bytes[NAMING_AEAD_NONCE_BYTES + NAMING_AEAD_TAG_BYTES..].to_vec();
        Ok(Self {
            nonce,
            tag,
            ciphertext,
        })
    }
}

// ------------------------------------------------------------------------------------------------
// 4. Coordinator-Free `SortedGapTree` Directory + Slot-Aligned Record Tree + L1 Forced-Inclusion Box
// ------------------------------------------------------------------------------------------------

/// Public directory leaf committed at `slot_idx` in the slot-aligned record Merkle tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedDirectoryEntry {
    pub slot_idx: u64,
    pub name_key: Digest50,
    /// For a scoped name, [`name_controller`] of the principal its record pins: whom
    /// [`ObliviousDirectory::update_scoped`] decides for. Zero for the other namespaces, whose
    /// updates are authorized by the zero-knowledge proof or by the gate that registered them.
    pub controller: [u8; 32],
    pub owner_auth_root: [u8; 32],
    pub lease_era: u64,
    pub record_seq: u64,
    pub sealed_record: SealedNamingRecord,
}

/// Fixed wire size of a serialized [`SealedDirectoryEntry`] (`8 + 50 + 32 + 32 + 8 + 8 + 1976 = 2,114 B`).
pub const SEALED_ENTRY_WIRE_BYTES: usize =
    8 + DIGEST_BYTES + 32 + 32 + 8 + 8 + SEALED_RECORD_WIRE_BYTES;

impl SealedDirectoryEntry {
    /// 400-bit (`Digest50`) canonical leaf commitment for the record Merkle tree.
    pub fn leaf_hash(&self) -> Digest50 {
        let ct_dig = self.sealed_record.ct_digest();
        let mut pre = Vec::with_capacity(
            RECORD_LEAF_TAG.len() + 8 + DIGEST_BYTES + 32 + 32 + 32 + 8 + 8,
        );
        pre.extend_from_slice(RECORD_LEAF_TAG);
        pre.extend_from_slice(&self.slot_idx.to_le_bytes());
        pre.extend_from_slice(&self.name_key);
        pre.extend_from_slice(&self.controller);
        pre.extend_from_slice(&self.owner_auth_root);
        pre.extend_from_slice(&ct_dig);
        pre.extend_from_slice(&self.lease_era.to_le_bytes());
        pre.extend_from_slice(&self.record_seq.to_le_bytes());
        hash_leaf(&pre)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SEALED_ENTRY_WIRE_BYTES);
        out.extend_from_slice(&self.slot_idx.to_le_bytes());
        out.extend_from_slice(&self.name_key);
        out.extend_from_slice(&self.controller);
        out.extend_from_slice(&self.owner_auth_root);
        out.extend_from_slice(&self.lease_era.to_le_bytes());
        out.extend_from_slice(&self.record_seq.to_le_bytes());
        out.extend_from_slice(&self.sealed_record.to_bytes());
        debug_assert_eq!(out.len(), SEALED_ENTRY_WIRE_BYTES);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, NamingError> {
        if bytes.len() != SEALED_ENTRY_WIRE_BYTES {
            return Err(NamingError::PirDecodeFailed(
                "bad SealedDirectoryEntry length",
            ));
        }
        let mut p = 0usize;
        let slot_idx = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let mut name_key = [0u8; DIGEST_BYTES];
        name_key.copy_from_slice(&bytes[p..p + DIGEST_BYTES]);
        p += DIGEST_BYTES;
        let mut controller = [0u8; 32];
        controller.copy_from_slice(&bytes[p..p + 32]);
        p += 32;
        let mut owner_auth_root = [0u8; 32];
        owner_auth_root.copy_from_slice(&bytes[p..p + 32]);
        p += 32;
        let lease_era = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let record_seq = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let sealed_record = SealedNamingRecord::from_bytes(&bytes[p..])?;
        Ok(Self {
            slot_idx,
            name_key,
            controller,
            owner_auth_root,
            lease_era,
            record_seq,
            sealed_record,
        })
    }
}

/// Self-verifying 1-Step Zero-Reveal transaction (`Register` or `Update`), containing ZERO
/// cleartext name bytes, binding `expected_record_seq` for strict compare-and-swap update ordering
///, and requiring ZERO privileged coordinator signature.
#[derive(Clone, Debug)]
pub struct ZeroRevealTx {
    pub statement: ZeroRevealStatement,
    pub sealed_record: SealedNamingRecord,
    pub proof: ZeroRevealProof,
    /// Required sequence guard (`0` for `ACTION_REGISTER`, `old_entry.record_seq` for `ACTION_UPDATE`).
    pub expected_record_seq: u64,
}

impl ZeroRevealTx {
    /// Digest identifying this transaction inside the L1 forced-inclusion queue commitment.
    pub fn tx_digest(&self) -> [u8; 32] {
        tshake32(&[
            FORCED_QUEUE_TAG,
            &self.statement.name_key,
            &self.statement.fee_nullifier,
            &self.statement.action_digest,
            &self.expected_record_seq.to_le_bytes(),
        ])
    }
}

// ------------------------------------------------------------------------------------------------
// 3B. Explicit 4-Mode PKI Naming (`C1`: ScopedSecret / ScopedPublic / WebAttested / GlobalHandle)
// ------------------------------------------------------------------------------------------------

/// Explicit 4-mode PKI & privacy model for DreggOS oblivious naming.
///
/// Explicitly separates:
/// 1. [`NamingScopeMode::ScopedSecret`] — secret-salted dead-drop / private rendezvous
///    (*"registered by Alice — you gotta know her 256-bit salt!"*): genuinely realizes
///    `directory_zone_non_enumerable_pRHL` against offline dictionary attackers.
/// 2. [`NamingScopeMode::ScopedPublic`] — SDSI relative namespace keyed by `(owner_root, label)`
///    whose record is encrypted under the recipient's `ML-KEM-1024` / reader key rather than the
///    bare public label.
/// 3. [`NamingScopeMode::WebAttested`] — WebPKI domain (e.g. `ember.software`, `*.github.io`,
///    `gist.githubusercontent.com`, `*.bsky.network`) gated by a live `panzk-zktls` TLS 1.3
///    `X25519MLKEM768` ownership proof (`VerifiedWebAttestation`).
/// 4. [`NamingScopeMode::GlobalHandle`] — pseudonymous public-existence global handle with
///    0-leak 2-phase `EpochPIR` reads and ClockWheel lease expiry (`lease_era`), explicitly
///    documented as testable by offline dictionary search (zero false non-enumerability claims.).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NamingScopeMode {
    ScopedSecret {
        secret_salt: [u8; 32],
        label: String,
    },
    ScopedPublic {
        owner_root: [u8; 32],
        label: String,
    },
    WebAttested {
        domain: String,
    },
    GlobalHandle {
        handle: String,
    },
}

/// The four namespaces of [`NamingScopeMode`], without their secrets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameNamespace {
    ScopedSecret,
    ScopedPublic,
    WebAttested,
    GlobalHandle,
}

impl NameNamespace {
    /// Whether a record of this namespace names an Authmesh principal: the scoped ones, whose
    /// `owner_cap_commit` is a [`PrincipalPin`]. A global handle's and a web-attested domain's
    /// `owner_cap_commit` is the guardian policy root inside their owner root.
    pub const fn names_a_principal(self) -> bool {
        matches!(self, Self::ScopedSecret | Self::ScopedPublic)
    }
}

impl NamingScopeMode {
    pub const fn namespace(&self) -> NameNamespace {
        match self {
            Self::ScopedSecret { .. } => NameNamespace::ScopedSecret,
            Self::ScopedPublic { .. } => NameNamespace::ScopedPublic,
            Self::WebAttested { .. } => NameNamespace::WebAttested,
            Self::GlobalHandle { .. } => NameNamespace::GlobalHandle,
        }
    }

    /// Returns `true` ONLY for [`NamingScopeMode::ScopedSecret`], which injects 256-bit secret salt
    /// entropy against offline dictionary attacks.
    pub const fn has_offline_dictionary_resistance(&self) -> bool {
        matches!(self, Self::ScopedSecret { .. })
    }

    /// Derive the canonical 400-bit (`Digest50`) directory key for this naming mode.
    pub fn derive_name_key(&self) -> Result<Digest50, NamingError> {
        match self {
            Self::ScopedSecret { secret_salt, label } => {
                derive_scoped_secret_name_key(secret_salt, label)
            }
            Self::ScopedPublic { owner_root, label } => {
                derive_scoped_public_name_key(owner_root, label)
            }
            Self::WebAttested { domain } => derive_web_attested_name_key(domain),
            Self::GlobalHandle { handle } => derive_name_key(handle),
        }
    }

    /// Canonical display/hint string identifying this mode's label/domain/handle.
    pub fn display_label(&self) -> String {
        match self {
            Self::ScopedSecret { label, .. } => format!("secret:{label}"),
            Self::ScopedPublic { label, .. } => format!("sdsi:{label}"),
            Self::WebAttested { domain } => format!("web:{domain}"),
            Self::GlobalHandle { handle } => handle.clone(),
        }
    }
}

fn clamp_digest50_open_domain(mut out: Digest50) -> Digest50 {
    if out == KEY_MIN {
        out[49] = 1;
    } else if out == KEY_MAX {
        out[49] = 0xFE;
    }
    out
}

/// Validate a canonical lowercase DNS domain for [`NamingScopeMode::WebAttested`]
/// (e.g. `ember.software`, `alice.github.io`, `gist.githubusercontent.com`, `alice.bsky.network`).
pub fn validate_web_domain(domain: &str) -> Result<(), NamingError> {
    let bytes = domain.as_bytes();
    if bytes.len() < 4 || bytes.len() > 253 {
        return Err(NamingError::InvalidScopeMode("web domain length must be 4..=253 bytes"));
    }
    if bytes.starts_with(b".") || bytes.ends_with(b".") || !bytes.contains(&b'.') {
        return Err(NamingError::InvalidScopeMode(
            "web domain must contain at least one dot and no leading/trailing dot",
        ));
    }
    for label in domain.split('.') {
        let lb = label.as_bytes();
        if lb.is_empty() || lb.len() > 63 {
            return Err(NamingError::InvalidScopeMode("web domain label length must be 1..=63"));
        }
        if lb[0] == b'-' || lb[lb.len() - 1] == b'-' {
            return Err(NamingError::InvalidScopeMode("web domain label cannot start/end with '-'"));
        }
        if !lb
            .iter()
            .all(|&b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-'))
        {
            return Err(NamingError::InvalidScopeMode(
                "web domain must be canonical lowercase [a-z0-9.-]",
            ));
        }
    }
    Ok(())
}

/// Returns `true` if `domain` is a recognized WebPKI / GitHub Pages / GitHub Gist / Bluesky origin
/// eligible for a pre-onboarding escrow on EpochPIR miss.
pub fn is_web_miss_domain(domain: &str) -> bool {
    validate_web_domain(domain).is_ok()
        && (domain.ends_with(".github.io")
            || domain == "gist.githubusercontent.com"
            || domain.ends_with(".bsky.network")
            || domain.ends_with(".bsky.social")
            || domain.contains('.'))
}

/// Mode 1 (`ScopedSecret`): derive 400-bit directory key from 256-bit uniform `secret_salt` + `label`.
pub fn derive_scoped_secret_name_key(
    secret_salt: &[u8; 32],
    label: &str,
) -> Result<Digest50, NamingError> {
    if ct_eq_32(secret_salt, &[0u8; 32]) {
        return Err(NamingError::InvalidScopeMode(
            "ScopedSecret requires non-zero 256-bit secret_salt",
        ));
    }
    validate_canonical_name(label.as_bytes())?;
    let mut pad64 = [0u8; 64];
    pad64[..label.len()].copy_from_slice(label.as_bytes());
    let len_le = (label.len() as u64).to_le_bytes();
    Ok(clamp_digest50_open_domain(tshake50(&[
        SCOPED_SECRET_KEY_TAG,
        secret_salt,
        &len_le,
        &pad64,
    ])))
}

/// Mode 1 (`ScopedSecret`): derive 256-bit AEAD record key from 256-bit `secret_salt` + `label`.
pub fn derive_scoped_secret_aead_key(
    secret_salt: &[u8; 32],
    label: &str,
) -> Result<Zeroizing<[u8; 32]>, NamingError> {
    if ct_eq_32(secret_salt, &[0u8; 32]) {
        return Err(NamingError::InvalidScopeMode(
            "ScopedSecret requires non-zero 256-bit secret_salt",
        ));
    }
    validate_canonical_name(label.as_bytes())?;
    let mut pad64 = [0u8; 64];
    pad64[..label.len()].copy_from_slice(label.as_bytes());
    let len_le = (label.len() as u64).to_le_bytes();
    let mut k = Zeroizing::new([0u8; 32]);
    tshake_into(&[SCOPED_SECRET_AEAD_TAG, secret_salt, &len_le, &pad64], &mut k[..]);
    Ok(k)
}

/// Mode 2 (`ScopedPublic`): derive 400-bit SDSI relative namespace key from `(owner_root, label)`.
pub fn derive_scoped_public_name_key(
    owner_root: &[u8; 32],
    label: &str,
) -> Result<Digest50, NamingError> {
    if ct_eq_32(owner_root, &[0u8; 32]) {
        return Err(NamingError::InvalidScopeMode(
            "ScopedPublic requires non-zero owner_root",
        ));
    }
    validate_canonical_name(label.as_bytes())?;
    let mut pad64 = [0u8; 64];
    pad64[..label.len()].copy_from_slice(label.as_bytes());
    let len_le = (label.len() as u64).to_le_bytes();
    Ok(clamp_digest50_open_domain(tshake50(&[
        SCOPED_PUBLIC_KEY_TAG,
        owner_root,
        &len_le,
        &pad64,
    ])))
}

/// Mode 3 (`WebAttested`): derive 400-bit directory key from a canonical lowercase DNS domain.
pub fn derive_web_attested_name_key(domain: &str) -> Result<Digest50, NamingError> {
    validate_web_domain(domain)?;
    let len_le = (domain.len() as u64).to_le_bytes();
    Ok(clamp_digest50_open_domain(tshake50(&[
        WEB_ATTESTED_KEY_TAG,
        &len_le,
        domain.as_bytes(),
    ])))
}

/// Mode 3 (`WebAttested`): derive 256-bit AEAD record key from a canonical lowercase DNS domain.
pub fn derive_web_attested_aead_key(domain: &str) -> Result<Zeroizing<[u8; 32]>, NamingError> {
    validate_web_domain(domain)?;
    let len_le = (domain.len() as u64).to_le_bytes();
    let mut k = Zeroizing::new([0u8; 32]);
    tshake_into(&[WEB_ATTESTED_AEAD_TAG, &len_le, domain.as_bytes()], &mut k[..]);
    Ok(k)
}

fn hex_decode_32(bytes: &[u8]) -> Option<[u8; 32]> {
    let trimmed = if bytes.len() == 66 && bytes[0] == b'"' && bytes[65] == b'"' {
        &bytes[1..65]
    } else if bytes.len() == 64 {
        bytes
    } else {
        return None;
    };
    let mut out = [0u8; 32];
    let nibble = |b: u8| -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            b'A'..=b'F' => Some(b - b'A' + 10),
            _ => None,
        }
    };
    for i in 0..32 {
        out[i] = (nibble(trimmed[2 * i])? << 4) | nibble(trimmed[2 * i + 1])?;
    }
    Some(out)
}

/// A web domain's attestation of its owner, from a `pqtlsn` receipt of one call to the domain
///.
///
/// The only constructor is [`Self::verify_receipt`]: the receipt verifies under the verifier's
/// pinned notary seats, its certificate chain validates for `domain` to the verifier's roots, the
/// seats checked the certificate and SNI against `domain`, the request is
/// `GET <well_known_path>`, and the JSON response states `owner_auth_root`. The response is read
/// from the plaintext opened under the disclosed `SATS_0` ([`panzk_zktls::pqtlsn_https`]); that
/// disclosure is temporary: the witnessed-call proof replaces it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedWebAttestation {
    domain: String,
    owner_auth_root: [u8; 32],
    named_group: u16,
    statement_digest: [u8; 32],
    attestation_nullifier: [u8; 32],
}

impl VerifiedWebAttestation {
    /// Check `receipt` under `seat_pins` (SHA3-256 of each seat's ML-DSA-87 key, seat by seat), its
    /// certificate chain validated for `domain` to one of `trust_anchors` (DER roots the verifier
    /// pins), as `https://<domain><well_known_path>` serving `owner_auth_root` as the 64-hex JSON string at
    /// the top-level member `owner_json_key`, notarized at or after `not_before_unix`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_receipt(
        domain: &str,
        owner_auth_root: [u8; 32],
        receipt: &[u8],
        seat_pins: &[[u8; 32]],
        trust_anchors: &[Vec<u8>],
        well_known_path: &str,
        owner_json_key: &str,
        not_before_unix: u64,
    ) -> Result<Self, NamingError> {
        validate_web_domain(domain)?;
        let fail = |e: panzk_zktls::ZkTlsError| NamingError::WebAttestationFailed(format!("pqtlsn receipt: {e:?}"));
        let request_prefix = format!("GET {well_known_path} HTTP/1.1\r\n");
        let call = NotarizedJsonCall::read(receipt, seat_pins, trust_anchors, request_prefix.as_bytes()).map_err(fail)?;
        if call.verified.server_name != domain.as_bytes() {
            return Err(NamingError::WebAttestationFailed(
                "the notarized server is not the claimed domain".into(),
            ));
        }
        let core = &call.verified.statement.core;
        if core.time_unix < not_before_unix {
            return Err(NamingError::WebAttestationFailed("the notarization is older than allowed".into()));
        }
        let claimed_root = hex_decode_32(call.json_str(owner_json_key).map_err(fail)?.as_bytes()).ok_or_else(|| {
            NamingError::WebAttestationFailed("owner_auth_root JSON value is not 64-char hex".into())
        })?;
        if !ct_eq_32(&claimed_root, &owner_auth_root) {
            return Err(NamingError::WebAttestationFailed(
                "the domain states another owner_auth_root".into(),
            ));
        }
        let statement_digest = call.statement_digest();
        let attestation_nullifier = tshake32(&[
            b"DRGNAME/WEB-ATTEST-NF/v2",
            domain.as_bytes(),
            &owner_auth_root,
            &statement_digest,
        ]);
        Ok(Self {
            domain: domain.to_string(),
            owner_auth_root,
            named_group: core.group,
            statement_digest,
            attestation_nullifier,
        })
    }

    pub fn domain(&self) -> &str {
        &self.domain
    }

    pub fn owner_auth_root(&self) -> [u8; 32] {
        self.owner_auth_root
    }

    /// The TLS `NamedGroup` of the notarized session (one of pqtlsn's post-quantum groups,
    /// `pqtlsn_wire::table::Group`).
    pub fn named_group(&self) -> u16 {
        self.named_group
    }

    /// Keccak-256 of the signed statement.
    pub fn statement_digest(&self) -> [u8; 32] {
        self.statement_digest
    }

    pub fn attestation_nullifier(&self) -> [u8; 32] {
        self.attestation_nullifier
    }
}

/// An item queued directly into the L1 forced-inclusion box at `enqueued_slot`.
#[derive(Clone, Debug)]
pub struct ForcedInclusionItem {
    pub tx: ZeroRevealTx,
    pub enqueued_slot: u64,
    pub deadline_slot: u64,
}

/// Auditable outcome of draining one item from the L1 forced-inclusion box.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ForcedDrainOutcome {
    Included {
        name_key: Digest50,
        slot_idx: u64,
        action_kind: u64,
    },
    Rejected {
        name_key: Digest50,
        reason: NamingError,
    },
}

/// Public consensus commitment of the oblivious directory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirectoryRoot {
    pub directory_scope: [u8; 32],
    pub depth: usize,
    pub gap_root: Digest50,
    pub next_free_idx: u64,
    pub gap_state_digest: NftStateDigest,
    pub record_root: Digest50,
    pub forced_queue_root: [u8; 32],
    pub epoch: u64,
    pub current_slot: u64,
    pub root_digest: [u8; 32],
}

impl DirectoryRoot {
    #[allow(clippy::too_many_arguments)]
    fn of_parts(
        directory_scope: [u8; 32],
        depth: usize,
        gap_root: Digest50,
        next_free_idx: u64,
        record_root: Digest50,
        forced_queue_root: [u8; 32],
        epoch: u64,
        current_slot: u64,
    ) -> Self {
        let gap_state_digest = nft_state_digest(&gap_root, next_free_idx);
        let root_digest = tshake32(&[
            DIR_ROOT_TAG,
            &(depth as u64).to_le_bytes(),
            &directory_scope,
            &gap_state_digest,
            &record_root,
            &forced_queue_root,
            &epoch.to_le_bytes(),
            &current_slot.to_le_bytes(),
        ]);
        Self { directory_scope, depth, gap_root, next_free_idx, gap_state_digest, record_root, forced_queue_root, epoch, current_slot, root_digest }
    }
}

/// Sparse depth-`D` binary `TurboSHAKE256` (`Digest50`) Merkle tree aligned with `SortedGapTree` slots.
#[derive(Clone, Debug)]
struct SlotRecordMerkleTree {
    depth: usize,
    zero_hashes: Vec<Digest50>,
    nodes: HashMap<(usize, u64), Digest50>,
}

impl SlotRecordMerkleTree {
    fn new(depth: usize) -> Self {
        let mut zero_hashes = Vec::with_capacity(depth + 1);
        zero_hashes.push(hash_leaf(&[0u8; 64]));
        for _ in 0..depth {
            let prev = *zero_hashes.last().unwrap();
            zero_hashes.push(hash_node(&prev, &prev));
        }
        Self {
            depth,
            zero_hashes,
            nodes: HashMap::new(),
        }
    }

    fn node(&self, level: usize, idx: u64) -> Digest50 {
        self.nodes
            .get(&(level, idx))
            .copied()
            .unwrap_or(self.zero_hashes[level])
    }

    fn root(&self) -> Digest50 {
        self.node(self.depth, 0)
    }

    fn set_leaf(&mut self, mut idx: u64, mut cur: Digest50) {
        self.nodes.insert((0, idx), cur);
        for level in 0..self.depth {
            let sib = self.node(level, idx ^ 1);
            cur = if (idx & 1) == 1 {
                hash_node(&sib, &cur)
            } else {
                hash_node(&cur, &sib)
            };
            idx >>= 1;
            self.nodes.insert((level + 1, idx), cur);
        }
    }

    fn merkle_path(&self, mut idx: u64) -> Vec<Digest50> {
        let mut out = Vec::with_capacity(self.depth);
        for level in 0..self.depth {
            out.push(self.node(level, idx ^ 1));
            idx >>= 1;
        }
        out
    }
}

/// A graduated gate's directory key and record key. Both come from the gate's condition, which a
/// payer to the gate states, and not from `gate_id`, which is public: the seats sign it
/// in every slot assignment and every release. Who may find and read the record is whoever knows
/// the condition, as a global handle's record is readable by whoever knows the handle.
struct GateRecordKeys {
    name_key: Digest50,
    aead_key: Zeroizing<[u8; 32]>,
}

impl GateRecordKeys {
    fn of(condition: &GateCondition) -> Self {
        let secret = gate_condition_digest(condition);
        let mut aead_key = Zeroizing::new([0u8; 32]);
        tshake_into(&[GATE_AEAD_TAG, &secret[..]], &mut aead_key[..]);
        Self {
            name_key: clamp_digest50_open_domain(tshake50(&[GATE_KEY_TAG, &secret[..]])),
            aead_key,
        }
    }
}

/// Every field `GateCondition::gate_id` absorbs, normalized as it normalizes them, each length
/// prefixed, so two conditions with one `gate_id` have one record. The match names every field,
/// so a field added to a condition does not compile until it is keyed here too.
fn gate_condition_digest(condition: &GateCondition) -> Zeroizing<[u8; 64]> {
    fn put(pre: &mut Vec<u8>, bytes: &[u8]) {
        pre.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        pre.extend_from_slice(bytes);
    }
    fn put_notary(pre: &mut Vec<u8>, seat_pins: &[[u8; 32]], trust_anchors: &[Vec<u8>]) {
        pre.extend_from_slice(&(seat_pins.len() as u64).to_le_bytes());
        for pin in seat_pins {
            put(pre, pin);
        }
        pre.extend_from_slice(&(trust_anchors.len() as u64).to_le_bytes());
        for anchor in trust_anchors {
            put(pre, anchor);
        }
    }
    let mut pre = Zeroizing::new(Vec::new());
    put(&mut pre, GATE_CONDITION_TAG);
    put(&mut pre, &[condition.kind_tag()]);
    match condition {
        GateCondition::TheoremVerified { env_root, goal_expr_hash, required_vk_or_cert_anchor } => {
            put(&mut pre, env_root);
            put(&mut pre, goal_expr_hash);
            put(&mut pre, required_vk_or_cert_anchor);
        }
        GateCondition::AttestedWebFact { notary_quorum_root, predicate_digest, required_notary_anchor } => {
            put(&mut pre, notary_quorum_root);
            put(&mut pre, predicate_digest);
            put(&mut pre, required_notary_anchor);
        }
        GateCondition::TemporalEpoch { beacon_scope, epoch } => {
            put(&mut pre, beacon_scope);
            put(&mut pre, &epoch.to_le_bytes());
        }
        GateCondition::PqtlsnGithubHandle { handle_lc, seat_pins, trust_anchors } => {
            put(&mut pre, handle_lc.to_ascii_lowercase().as_bytes());
            put_notary(&mut pre, seat_pins, trust_anchors);
        }
        GateCondition::PqtlsnDnsOrigin { domain_lc, well_known_path, seat_pins, trust_anchors } => {
            put(&mut pre, domain_lc.to_ascii_lowercase().as_bytes());
            put(&mut pre, well_known_path.as_bytes());
            put_notary(&mut pre, seat_pins, trust_anchors);
        }
        GateCondition::AttestedEmail { email_lc, attestor } => {
            put(&mut pre, email_lc.to_ascii_lowercase().as_bytes());
            put(&mut pre, attestor);
        }
        GateCondition::AuthmeshPolicy(gate) => put(&mut pre, &gate.bytes()),
    }
    let mut out = Zeroizing::new([0u8; 64]);
    turboshake256(&pre, NAMING_TURBOSHAKE_DOMAIN, &mut out[..]);
    out
}

/// Coordinator-free Oblivious Naming Directory backed by [`SortedGapTree`], a slot-aligned record
/// Merkle tree, single-use fee nullifiers, and an L1 forced-inclusion anti-censorship queue.
#[derive(Clone, Debug)]
pub struct ObliviousDirectory {
    directory_scope: [u8; 32],
    gap_tree: SortedGapTree,
    record_tree: SlotRecordMerkleTree,
    entries_by_slot: BTreeMap<u64, SealedDirectoryEntry>,
    slot_by_name_key: BTreeMap<Digest50, u64>,
    scoped_public_kem_ct: BTreeMap<u64, [u8; MLKEM1024_CT_BYTES]>,
    spent_fee_nullifiers: BTreeSet<[u8; 32]>,
    /// One-shot Authmesh discharges consumed by scoped-name operations.
    name_discharges: ConsumedDischarges,
    forced_box: VecDeque<ForcedInclusionItem>,
    force_inclusion_window: u64,
    current_slot: u64,
    epoch: u64,
    last_finalized_root: Option<DirectoryRoot>,
}

impl ObliviousDirectory {
    /// Initialize a genesis coordinator-free oblivious directory of depth `depth` (`4..=32`).
    pub fn new(
        directory_scope: [u8; 32],
        depth: usize,
        force_inclusion_window: u64,
    ) -> Result<Self, NamingError> {
        let gap_tree = SortedGapTree::new(depth)?;
        let record_tree = SlotRecordMerkleTree::new(depth);
        Ok(Self {
            directory_scope,
            gap_tree,
            record_tree,
            entries_by_slot: BTreeMap::new(),
            slot_by_name_key: BTreeMap::new(),
            scoped_public_kem_ct: BTreeMap::new(),
            spent_fee_nullifiers: BTreeSet::new(),
            name_discharges: ConsumedDischarges::default(),
            forced_box: VecDeque::new(),
            force_inclusion_window: force_inclusion_window.max(1),
            current_slot: 0,
            epoch: 0,
            last_finalized_root: None,
        })
    }

    /// Last consensus-finalized [`DirectoryRoot`] produced by [`Self::finalize_epoch`].
    pub fn last_finalized_root(&self) -> Option<DirectoryRoot> {
        self.last_finalized_root
    }

    /// Look up the companion `ML-KEM-1024` reader encapsulation ciphertext for a Mode-2
    /// [`NamingScopeMode::ScopedPublic`] slot.
    pub fn scoped_public_kem_ct(&self, slot_idx: u64) -> Option<&[u8; MLKEM1024_CT_BYTES]> {
        self.scoped_public_kem_ct.get(&slot_idx)
    }

    pub fn directory_scope(&self) -> [u8; 32] {
        self.directory_scope
    }

    pub fn depth(&self) -> usize {
        self.gap_tree.depth()
    }

    pub fn current_slot(&self) -> u64 {
        self.current_slot
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn forced_box_len(&self) -> usize {
        self.forced_box.len()
    }

    pub fn registered_count(&self) -> usize {
        self.entries_by_slot.len()
    }

    pub fn gap_tree(&self) -> &SortedGapTree {
        &self.gap_tree
    }

    pub fn entry_at_slot(&self, slot_idx: u64) -> Option<&SealedDirectoryEntry> {
        self.entries_by_slot.get(&slot_idx)
    }

    pub fn record_merkle_path(&self, slot_idx: u64) -> Vec<Digest50> {
        self.record_tree.merkle_path(slot_idx)
    }

    fn forced_queue_root(&self) -> [u8; 32] {
        let mut acc = [0u8; 32];
        for item in &self.forced_box {
            let td = item.tx.tx_digest();
            acc = tshake32(&[
                FORCED_QUEUE_TAG,
                &acc,
                &td,
                &item.enqueued_slot.to_le_bytes(),
                &item.deadline_slot.to_le_bytes(),
            ]);
        }
        acc
    }

    /// Compute the current authenticated [`DirectoryRoot`].
    pub fn directory_root(&self) -> DirectoryRoot {
        DirectoryRoot::of_parts(
            self.directory_scope,
            self.gap_tree.depth(),
            self.gap_tree.root(),
            self.gap_tree.next_free_idx(),
            self.record_tree.root(),
            self.forced_queue_root(),
            self.epoch,
            self.current_slot,
        )
    }

    /// Permissionlessly apply a 1-step zero-reveal [`ZeroRevealTx`] (register OR unlinkable update).
    /// Zero privileged coordinator signature is checked or required.
    pub fn apply_tx(&mut self, tx: &ZeroRevealTx) -> Result<u64, NamingError> {
        // enforce exact fixed ciphertext width BEFORE proof verification or state mutation.
        if tx.sealed_record.ciphertext.len() != RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::MalformedRecord(
                "sealed_record ciphertext length must equal RECORD_PLAINTEXT_BYTES",
            ));
        }
        let stmt = &tx.statement;
        if !ct_eq_32(&stmt.directory_scope, &self.directory_scope) {
            return Err(NamingError::ScopeMismatch);
        }
        if !ct_eq_32(&tx.sealed_record.ct_digest(), &stmt.record_ct_digest) {
            return Err(NamingError::CiphertextDigestMismatch);
        }
        if self.spent_fee_nullifiers.contains(&stmt.fee_nullifier) {
            return Err(NamingError::FeeNullifierAlreadySpent);
        }
        verify_zero_reveal_action(stmt, &tx.proof)?;

        match stmt.action_kind {
            ACTION_REGISTER => {
                if !ct_eq_32(&stmt.new_owner_auth_root, &stmt.auth_root) {
                    return Err(NamingError::RegisterOwnerMismatch);
                }
                if tx.expected_record_seq != 0 {
                    return Err(NamingError::ExpectedRecordSeqMismatch {
                        expected: 0,
                        got: tx.expected_record_seq,
                    });
                }
                if self.slot_by_name_key.contains_key(&stmt.name_key)
                    || self.gap_tree.contains_nullifier(&stmt.name_key)
                {
                    return Err(NamingError::NameAlreadyRegistered);
                }
                let new_slot = self.gap_tree.next_free_idx();
                let _witness = self.gap_tree.apply_batch(&[stmt.name_key])?;
                let entry = SealedDirectoryEntry {
                    slot_idx: new_slot,
                    name_key: stmt.name_key,
                    controller: [0u8; 32],
                    owner_auth_root: stmt.auth_root,
                    lease_era: stmt.lease_era,
                    record_seq: 0,
                    sealed_record: tx.sealed_record.clone(),
                };
                self.record_tree.set_leaf(new_slot, entry.leaf_hash());
                self.entries_by_slot.insert(new_slot, entry);
                self.slot_by_name_key.insert(stmt.name_key, new_slot);
                self.spent_fee_nullifiers.insert(stmt.fee_nullifier);
                Ok(new_slot)
            }
            ACTION_UPDATE => {
                let &slot_idx = self
                    .slot_by_name_key
                    .get(&stmt.name_key)
                    .ok_or(NamingError::NameNotRegistered)?;
                let old_entry = self
                    .entries_by_slot
                    .get(&slot_idx)
                    .ok_or(NamingError::NameNotRegistered)?;
                if !ct_eq_32(&old_entry.owner_auth_root, &stmt.auth_root) {
                    return Err(NamingError::OwnerAuthMismatch);
                }
                if tx.expected_record_seq != old_entry.record_seq {
                    return Err(NamingError::ExpectedRecordSeqMismatch {
                        expected: old_entry.record_seq,
                        got: tx.expected_record_seq,
                    });
                }
                let next_seq = old_entry
                    .record_seq
                    .checked_add(1)
                    .ok_or(NamingError::RecordSeqOverflow)?;
                let updated = SealedDirectoryEntry {
                    slot_idx,
                    name_key: stmt.name_key,
                    controller: [0u8; 32],
                    owner_auth_root: stmt.new_owner_auth_root,
                    lease_era: stmt.lease_era,
                    record_seq: next_seq,
                    sealed_record: tx.sealed_record.clone(),
                };
                self.record_tree.set_leaf(slot_idx, updated.leaf_hash());
                self.entries_by_slot.insert(slot_idx, updated);
                self.spent_fee_nullifiers.insert(stmt.fee_nullifier);
                Ok(slot_idx)
            }
            other => Err(NamingError::InvalidActionKind(other)),
        }
    }

    /// Replace the record of a registered scoped name on the authority of its controller.
    ///
    /// `keys` are the ML-DSA-44 verifying keys of the principals the presentation names: the
    /// controller's, the issuer of every link and the caller's. Each is enrolled as the
    /// principal its bytes name, and the controller is the one whose [`principal_pin`] the
    /// entry's [`SealedDirectoryEntry::controller`] commits to. The decision is
    /// [`Verifier::authorize`] under this directory's scope, followed by a [`PolicyGate`] that
    /// requires the caller to act for the controller on [`name_target`] for [`NAME_UPDATE`],
    /// or [`NAME_ROTATE`] when `update.controller` differs from the entry's. The caller tags
    /// the presentation [`ScopedUpdate::presentation`] builds; the controller acting itself
    /// presents an empty chain. `era` is the directory's clock for grant and discharge expiry.
    ///
    /// The directory cannot open a scoped record, so it does not see that the new record pins
    /// the new controller; a resolver refuses an entry whose controller its record does not pin.
    /// Global handles are not updated here: their authority is the zero-knowledge proof of the
    /// owner's spending secret ([`Self::apply_tx`]).
    #[allow(clippy::too_many_arguments)]
    pub fn update_scoped(
        &mut self,
        update: &ScopedUpdate,
        keys: &[[u8; MLDSA44_PK_LEN]],
        caller: PrincipalId,
        authority: &CallAuthority<core::convert::Infallible>,
        evidence: &CallEvidence,
        tag: &[u8],
        era: u64,
    ) -> Result<u64, NamingError> {
        if update.sealed_record.ciphertext.len() != RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::MalformedRecord(
                "sealed_record ciphertext length must equal RECORD_PLAINTEXT_BYTES",
            ));
        }
        if self.directory_scope == UNBOUND_HOST_ID {
            return Err(NamingError::ScopeMismatch);
        }
        if update.controller == [0u8; 32] {
            return Err(NamingError::NotAPrincipalName);
        }
        let &slot_idx = self
            .slot_by_name_key
            .get(&update.name_key)
            .ok_or(NamingError::NameNotRegistered)?;
        let entry = self
            .entries_by_slot
            .get(&slot_idx)
            .ok_or(NamingError::NameNotRegistered)?;
        let (controller, record_seq, lease_era) = (entry.controller, entry.record_seq, entry.lease_era);
        if controller == [0u8; 32] {
            return Err(NamingError::NotAPrincipalName);
        }
        if update.expected_record_seq != record_seq {
            return Err(NamingError::ExpectedRecordSeqMismatch {
                expected: record_seq,
                got: update.expected_record_seq,
            });
        }
        let next_seq = record_seq.checked_add(1).ok_or(NamingError::RecordSeqOverflow)?;
        if update.lease_era < lease_era {
            return Err(NamingError::LeaseEraRegression {
                previous: lease_era,
                got: update.lease_era,
            });
        }
        if update.reader_kem_ct.is_some() != self.scoped_public_kem_ct.contains_key(&slot_idx) {
            return Err(NamingError::MalformedRecord(
                "a reader encapsulation accompanies exactly the scoped-public records",
            ));
        }
        let mut ring = Mldsa44Keyring::new();
        let mut owner = None;
        for key in keys {
            let principal = ring.enroll_key(*key).ok_or(NamingError::PrincipalKeyMismatch)?;
            let pin = principal_pin(key);
            if ct_eq_32(&name_controller(&self.directory_scope, &update.name_key, &pin), &controller) {
                owner = Some(principal);
            }
        }
        let owner = owner.ok_or(NamingError::PrincipalKeyMismatch)?;
        let bit = if ct_eq_32(&update.controller, &controller) { NAME_UPDATE } else { NAME_ROTATE };
        let target = name_target(&update.name_key);
        let presentation =
            update.presentation(&self.directory_scope, caller, owner, authority, evidence);
        let ctx = Verifier { auth: &ring, host_id: &self.directory_scope }
            .authorize(&self.name_discharges, &presentation, &presentation.message(), tag, era)
            .map_err(NamingError::Authmesh)?;
        let gate = PolicyGate {
            root: owner,
            scope: GrantScope::on(target),
            required_ops_mask: 1 << bit,
            max_era: era,
        };
        if !self.name_discharges.admit(&gate, &ctx, target) {
            return Err(NamingError::NotAuthorized);
        }
        let updated = SealedDirectoryEntry {
            slot_idx,
            name_key: update.name_key,
            controller: update.controller,
            owner_auth_root: update.owner_auth_root,
            lease_era: update.lease_era,
            record_seq: next_seq,
            sealed_record: update.sealed_record.clone(),
        };
        self.record_tree.set_leaf(slot_idx, updated.leaf_hash());
        self.entries_by_slot.insert(slot_idx, updated);
        if let Some(kem_ct) = update.reader_kem_ct {
            self.scoped_public_kem_ct.insert(slot_idx, kem_ct);
        }
        Ok(slot_idx)
    }

    #[allow(clippy::too_many_arguments)]
    fn insert_authenticated_entry(
        &mut self,
        name_key: Digest50,
        controller: [u8; 32],
        owner_auth_root: [u8; 32],
        lease_era: u64,
        record_seq: u64,
        sealed_record: SealedNamingRecord,
        nullifier: [u8; 32],
    ) -> Result<u64, NamingError> {
        if sealed_record.ciphertext.len() != RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::MalformedRecord(
                "sealed_record ciphertext length must equal RECORD_PLAINTEXT_BYTES",
            ));
        }
        if nullifier == [0u8; 32] || self.spent_fee_nullifiers.contains(&nullifier) {
            return Err(NamingError::FeeNullifierAlreadySpent);
        }
        if self.slot_by_name_key.contains_key(&name_key)
            || self.gap_tree.contains_nullifier(&name_key)
        {
            return Err(NamingError::NameAlreadyRegistered);
        }
        let new_slot = self.gap_tree.next_free_idx();
        let _witness = self.gap_tree.apply_batch(&[name_key])?;
        let entry = SealedDirectoryEntry {
            slot_idx: new_slot,
            name_key,
            controller,
            owner_auth_root,
            lease_era,
            record_seq,
            sealed_record,
        };
        self.record_tree.set_leaf(new_slot, entry.leaf_hash());
        self.entries_by_slot.insert(new_slot, entry);
        self.slot_by_name_key.insert(name_key, new_slot);
        self.spent_fee_nullifiers.insert(nullifier);
        Ok(new_slot)
    }

    /// **Mode 1 (`ScopedSecret`):** Register a secret-salted dead-drop / private rendezvous entry
    /// (*"registered by Alice — you gotta know her 256-bit salt!"* — ), sealing the
    /// record under `K_enc(secret_salt, label)` with 256-bit offline dictionary resistance.
    ///
    /// The record's `owner_cap_commit` is the [`PrincipalPin`] of the name's controller, and the
    /// entry publishes [`name_controller`] of it. Registration is first come: the fee nullifier
    /// is the only check, and `owner_auth_root` is taken as supplied.
    pub fn register_scoped_secret(
        &mut self,
        secret_salt: &[u8; 32],
        label: &str,
        owner_auth_root: [u8; 32],
        record: &NamingRecord,
        fee_nullifier: [u8; 32],
    ) -> Result<u64, NamingError> {
        record.validate()?;
        if record.record_seq != 0 {
            return Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 0,
                got: record.record_seq,
            });
        }
        let name_key = derive_scoped_secret_name_key(secret_salt, label)?;
        let sealed = SealedNamingRecord::seal_for_scoped_secret(
            secret_salt,
            label,
            &self.directory_scope,
            &owner_auth_root,
            record,
        )?;
        let controller = name_controller(&self.directory_scope, &name_key, &record.owner_cap_commit);
        self.insert_authenticated_entry(
            name_key,
            controller,
            owner_auth_root,
            record.lease_era,
            0,
            sealed,
            fee_nullifier,
        )
    }

    /// **Mode 2 (`ScopedPublic`):** Register an SDSI relative-namespace entry keyed by
    /// `(owner_root, label)` whose record is encrypted under the authorized reader's `ML-KEM-1024`
    /// key (`reader_ek_mlkem1024`) rather than the bare public label.
    /// The controller is published as for [`Self::register_scoped_secret`].
    #[allow(clippy::too_many_arguments)]
    pub fn register_scoped_public(
        &mut self,
        owner_root: &[u8; 32],
        label: &str,
        owner_auth_root: [u8; 32],
        reader_ek_mlkem1024: &[u8; MLKEM1024_EK_BYTES],
        record: &NamingRecord,
        fee_nullifier: [u8; 32],
    ) -> Result<(u64, [u8; MLKEM1024_CT_BYTES]), NamingError> {
        record.validate()?;
        if record.record_seq != 0 {
            return Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 0,
                got: record.record_seq,
            });
        }
        let name_key = derive_scoped_public_name_key(owner_root, label)?;
        let (sealed, kem_ct) = SealedNamingRecord::seal_for_reader_kem(
            owner_root,
            label,
            &self.directory_scope,
            &owner_auth_root,
            reader_ek_mlkem1024,
            record,
        )?;
        let controller = name_controller(&self.directory_scope, &name_key, &record.owner_cap_commit);
        let slot = self.insert_authenticated_entry(
            name_key,
            controller,
            owner_auth_root,
            record.lease_era,
            0,
            sealed,
            fee_nullifier,
        )?;
        self.scoped_public_kem_ct.insert(slot, kem_ct);
        Ok((slot, kem_ct))
    }

    /// **Mode 3 (`WebAttested`):** Register a WebPKI domain (e.g. `ember.software`, `*.github.io`,
    /// `gist.githubusercontent.com`, `*.bsky.network`) gated by a proof-carrying
    /// [`VerifiedWebAttestation`] from `panzk-zktls` TLS 1.3 `X25519MLKEM768`.
    pub fn register_web_attested(
        &mut self,
        attestation: &VerifiedWebAttestation,
        record: &NamingRecord,
    ) -> Result<u64, NamingError> {
        record.validate()?;
        if record.record_seq != 0 {
            return Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 0,
                got: record.record_seq,
            });
        }
        let computed_owner = compute_owner_root(&record.pk_prf, &record.owner_cap_commit);
        if !ct_eq_32(&computed_owner, &attestation.owner_auth_root()) {
            return Err(NamingError::OwnerAuthMismatch);
        }
        let name_key = derive_web_attested_name_key(attestation.domain())?;
        let sealed = SealedNamingRecord::seal_for_web_domain(
            attestation.domain(),
            &self.directory_scope,
            &attestation.owner_auth_root(),
            record,
        )?;
        self.insert_authenticated_entry(
            name_key,
            [0u8; 32],
            attestation.owner_auth_root(),
            record.lease_era,
            0,
            sealed,
            attestation.attestation_nullifier(),
        )
    }

    /// Sequence for the next verified graduation of this gate. Replaying a
    /// durable ordered graduation log must assign the same sequence as ingress.
    pub fn next_gate_record_seq(&self, condition: &GateCondition) -> Result<u64, NamingError> {
        self.next_gate_record_seq_at(&GateRecordKeys::of(condition).name_key)
    }

    fn next_gate_record_seq_at(&self, name_key: &Digest50) -> Result<u64, NamingError> {
        let Some(slot) = self.slot_by_name_key.get(name_key) else {
            return Ok(0);
        };
        self.entries_by_slot
            .get(slot)
            .ok_or(NamingError::NameNotRegistered)?
            .record_seq
            .checked_add(1)
            .ok_or(NamingError::RecordSeqOverflow)
    }

    /// A fresh nullifier is a new event, even for the same owner. Require
    /// exactly one sequence step. Keep or extend the previous lease.
    /// Register a cryptographically verified escrow graduation directly inside this
    /// [`ObliviousDirectory`] (`SortedGapTree` + `SlotRecordMerkleTree` + single-use escrow
    /// nullifier guard), replacing standalone unverified graduation maps (`AUDIT_W5_10 #4`).
    pub fn register_gate_graduated(
        &mut self,
        condition: &GateCondition,
        owner_auth_root: [u8; 32],
        record: &NamingRecord,
        escrow_nullifier: [u8; 32],
    ) -> Result<(u64, DirectoryRoot), NamingError> {
        let nonce = *fresh_random_bytes::<NAMING_AEAD_NONCE_BYTES>()?;
        self.replay_gate_graduated(condition, owner_auth_root, record, escrow_nullifier, nonce)
    }

    /// Replay a previously verified graduation from the trusted ordered log.
    /// Preserve the original nonce and exact record, including SURB bytes.
    /// New events must use [`Self::register_gate_graduated`] for fresh entropy.
    pub fn replay_gate_graduated(
        &mut self,
        condition: &GateCondition,
        owner_auth_root: [u8; 32],
        record: &NamingRecord,
        escrow_nullifier: [u8; 32],
        nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    ) -> Result<(u64, DirectoryRoot), NamingError> {
        record.validate()?;
        let computed_owner = compute_owner_root(&record.pk_prf, &record.owner_cap_commit);
        if !ct_eq_32(&computed_owner, &owner_auth_root) {
            return Err(NamingError::OwnerAuthMismatch);
        }
        if escrow_nullifier == [0u8; 32] || self.spent_fee_nullifiers.contains(&escrow_nullifier) {
            return Err(NamingError::FeeNullifierAlreadySpent);
        }
        let GateRecordKeys { name_key, aead_key } = GateRecordKeys::of(condition);
        let expected = self.next_gate_record_seq_at(&name_key)?;
        if record.record_seq != expected {
            return Err(NamingError::ExpectedRecordSeqMismatch { expected, got: record.record_seq });
        }
        let sealed_record = SealedNamingRecord::seal_with_key_and_nonce(
            &name_key,
            &aead_key,
            &self.directory_scope,
            &owner_auth_root,
            record,
            nonce,
        )?;
        let slot_idx = if let Some(&existing_slot) = self.slot_by_name_key.get(&name_key) {
            let old = self
                .entries_by_slot
                .get(&existing_slot)
                .ok_or(NamingError::NameNotRegistered)?;
            if !ct_eq_32(&old.owner_auth_root, &owner_auth_root) {
                return Err(NamingError::OwnerAuthMismatch);
            }
            if record.lease_era < old.lease_era {
                return Err(NamingError::LeaseEraRegression {
                    previous: old.lease_era,
                    got: record.lease_era,
                });
            }
            let updated = SealedDirectoryEntry {
                slot_idx: existing_slot,
                name_key,
                controller: [0u8; 32],
                owner_auth_root,
                lease_era: record.lease_era,
                record_seq: record.record_seq,
                sealed_record,
            };
            self.record_tree.set_leaf(existing_slot, updated.leaf_hash());
            self.entries_by_slot.insert(existing_slot, updated);
            existing_slot
        } else {
            let new_slot = self.gap_tree.next_free_idx();
            let _witness = self.gap_tree.apply_batch(&[name_key])?;
            let entry = SealedDirectoryEntry {
                slot_idx: new_slot,
                name_key,
                controller: [0u8; 32],
                owner_auth_root,
                lease_era: record.lease_era,
                record_seq: record.record_seq,
                sealed_record,
            };
            self.record_tree.set_leaf(new_slot, entry.leaf_hash());
            self.entries_by_slot.insert(new_slot, entry);
            self.slot_by_name_key.insert(name_key, new_slot);
            new_slot
        };
        self.spent_fee_nullifiers.insert(escrow_nullifier);
        Ok((slot_idx, self.directory_root()))
    }

    /// Look up and authenticate the identity graduated from the gate of `condition`.
    pub fn lookup_gate_graduated(
        &self,
        condition: &GateCondition,
    ) -> Option<(u64, [u8; 32], NamingRecord)> {
        let GateRecordKeys { name_key, aead_key } = GateRecordKeys::of(condition);
        let &slot_idx = self.slot_by_name_key.get(&name_key)?;
        let entry = self.entries_by_slot.get(&slot_idx)?;
        let rec = entry
            .sealed_record
            .open_with_key(
                &name_key,
                &aead_key,
                &self.directory_scope,
                &entry.owner_auth_root,
                entry.lease_era,
                entry.record_seq,
            )
            .ok()?;
        Some((slot_idx, entry.owner_auth_root, rec))
    }

    /// Post a self-verifying [`ZeroRevealTx`] directly into the bounded L1 forced-inclusion box
    /// (`MAX_FORCED_BOX_LEN`, & `H5`).
    pub fn enqueue_forced(&mut self, tx: ZeroRevealTx) -> Result<u64, NamingError> {
        if self.forced_box.len() >= MAX_FORCED_BOX_LEN {
            return Err(NamingError::ForcedBoxFull);
        }
        if tx.sealed_record.ciphertext.len() != RECORD_PLAINTEXT_BYTES {
            return Err(NamingError::MalformedRecord(
                "sealed_record ciphertext length must equal RECORD_PLAINTEXT_BYTES",
            ));
        }
        let deadline_slot = self.current_slot.saturating_add(self.force_inclusion_window);
        self.forced_box.push_back(ForcedInclusionItem {
            tx,
            enqueued_slot: self.current_slot,
            deadline_slot,
        });
        Ok(deadline_slot)
    }

    /// Permissionlessly drain and execute the oldest item in the L1 forced-inclusion box (`O(1)` pop).
    pub fn drain_forced_one(&mut self) -> Result<ForcedDrainOutcome, NamingError> {
        let item = self.forced_box.pop_front().ok_or(NamingError::ForcedBoxEmpty)?;
        let name_key = item.tx.statement.name_key;
        let action_kind = item.tx.statement.action_kind;
        match self.apply_tx(&item.tx) {
            Ok(slot_idx) => Ok(ForcedDrainOutcome::Included {
                name_key,
                slot_idx,
                action_kind,
            }),
            Err(reason) => Ok(ForcedDrainOutcome::Rejected { name_key, reason }),
        }
    }

    /// Permissionlessly drain all pending items from the L1 forced-inclusion box.
    pub fn drain_all_forced(&mut self) -> Vec<ForcedDrainOutcome> {
        let mut out = Vec::with_capacity(self.forced_box.len());
        while let Ok(outcome) = self.drain_forced_one() {
            out.push(outcome);
        }
        out
    }

    /// Advance the directory epoch to `new_slot`.
    ///
    /// **Anti-censorship invariant:** unconditionally fails with
    /// [`NamingError::ForcedInclusionOverdue`] if ANY pending item in `forced_box` has
    /// `deadline_slot <= new_slot`.
    pub fn finalize_epoch(&mut self, new_slot: u64) -> Result<DirectoryRoot, NamingError> {
        if new_slot < self.current_slot {
            return Err(NamingError::SlotRegression {
                current_slot: self.current_slot,
                attempted_slot: new_slot,
            });
        }
        if let Some(overdue) = self
            .forced_box
            .iter()
            .find(|item| item.deadline_slot <= new_slot)
        {
            return Err(NamingError::ForcedInclusionOverdue {
                enqueued_slot: overdue.enqueued_slot,
                deadline_slot: overdue.deadline_slot,
                attempted_slot: new_slot,
            });
        }
        self.current_slot = new_slot;
        self.epoch = self.epoch.saturating_add(1);
        let root = self.directory_root();
        self.last_finalized_root = Some(root);
        Ok(root)
    }
}

// ------------------------------------------------------------------------------------------------
// 5. 2-Phase Zero-Leak `BsgsSubringEngine` EpochPIR Mirror & Gap-Verified Client Lookup
// ------------------------------------------------------------------------------------------------

/// Top-`bucket_bits` uniform range-bucket index of a 400-bit little-endian [`Digest50`],
/// matching Lean `Dreggference.ObliviousNaming.bucketOf` bit-for-bit.
#[inline]
pub fn bucket_of_name_key(key: &Digest50, bucket_bits: u8) -> Result<usize, NamingError> {
    if bucket_bits == 0 || bucket_bits > 16 {
        return Err(NamingError::PirConfig("bucket_bits must be in 1..=16"));
    }
    let top16 = ((key[DIGEST_BYTES - 1] as usize) << 8) | (key[DIGEST_BYTES - 2] as usize);
    Ok(top16 >> (16 - bucket_bits as usize))
}

/// Lower inclusive `Digest50` boundary of range bucket `p < 2^bucket_bits`.
pub fn bucket_lo_digest(bucket_bits: u8, bucket_idx: usize) -> Digest50 {
    let mut d = [0u8; DIGEST_BYTES];
    let top16 = (bucket_idx << (16 - bucket_bits as usize)) as u16;
    d[DIGEST_BYTES - 1] = (top16 >> 8) as u8;
    d[DIGEST_BYTES - 2] = (top16 & 0xFF) as u8;
    d
}

/// Upper inclusive `Digest50` boundary of range bucket `p < 2^bucket_bits`.
pub fn bucket_hi_digest(bucket_bits: u8, bucket_idx: usize) -> Digest50 {
    let mut d = [0xFFu8; DIGEST_BYTES];
    let shift = 16 - bucket_bits as usize;
    let lo_mask = (1u16 << shift).wrapping_sub(1);
    let top16 = ((bucket_idx << shift) as u16) | lo_mask;
    d[DIGEST_BYTES - 1] = (top16 >> 8) as u8;
    d[DIGEST_BYTES - 2] = (top16 & 0xFF) as u8;
    d
}

/// Exact overlap predicate matching Lean `Dreggference.ObliviousNaming.leafOverlapsBucket`:
/// `leaf.lo <= bucket_hi(p) && bucket_lo(p) < leaf.hi`.
#[inline]
pub fn leaf_overlaps_bucket(leaf: &GapLeaf, bucket_bits: u8, bucket_idx: usize) -> bool {
    let lo = bucket_lo_digest(bucket_bits, bucket_idx);
    let hi = bucket_hi_digest(bucket_bits, bucket_idx);
    cmp_digest50(&leaf.lo, &hi) != Ordering::Greater
        && cmp_digest50(&lo, &leaf.hi) == Ordering::Less
}

/// The directory stores nonempty half-open gaps. The bucket containing
/// hi is included only if hi lies strictly inside that bucket.
fn overlapping_buckets(leaf: &GapLeaf, bits: u8) -> Result<std::ops::Range<usize>, NamingError> {
    let first = bucket_of_name_key(&leaf.lo, bits)?;
    let last = bucket_of_name_key(&leaf.hi, bits)?;
    let end = last + usize::from(leaf.hi != bucket_lo_digest(bits, last));
    Ok(first..end)
}

fn gap_bucket_rows(tree: &SortedGapTree, bits: u8) -> Result<Vec<Vec<u8>>, NamingError> {
    // Use an offset for the item count. Write paths directly into their
    // destination rows, preserving the order of the directory's live slots.
    let mut rows = vec![vec![0u8; 4]; 1usize << bits];
    for (index, &leaf) in tree.live_leaves().iter().enumerate() {
        let slot_idx = index as u64;
        let item = BucketGapItem {
            slot_idx,
            leaf,
            gap_merkle_path: tree.merkle_path(slot_idx),
        };
        for bucket in overlapping_buckets(&leaf, bits)? {
            item.encode_into(&mut rows[bucket]);
        }
    }
    let width = BucketGapItem::wire_len(tree.depth());
    let padded = rows.iter().map(Vec::len).max().unwrap_or(4).max(4 + width);
    for row in &mut rows {
        let count = u32::try_from((row.len() - 4) / width)
            .map_err(|_| NamingError::PirConfig("too many entries in gap bucket"))?;
        row[..4].copy_from_slice(&count.to_le_bytes());
        row.resize(padded, 0);
    }
    Ok(rows)
}

/// The row of a slot: a byte that says whether it has an entry, the entry, its Merkle path, and a companion ciphertext where the directory has any.
/// All rows are of one width, the dummy slot's too, so a lookup's shape does not tell what it is of.
fn record_row(dir: &ObliviousDirectory, slot: u64) -> Vec<u8> {
    let kem = if dir.scoped_public_kem_ct.is_empty() { 0 } else { MLKEM1024_CT_BYTES };
    let width = 1 + SEALED_ENTRY_WIRE_BYTES + dir.depth() * DIGEST_BYTES + kem;
    let mut row = Vec::with_capacity(width);
    if let Some(entry) = dir.entry_at_slot(slot) {
        row.push(1);
        row.extend(entry.to_bytes());
        dir.record_merkle_path(slot).iter().for_each(|sib| row.extend(sib));
        row.extend(dir.scoped_public_kem_ct(slot).into_iter().flatten());
    }
    row.resize(width, 0);
    row
}

fn record_rows(dir: &ObliviousDirectory) -> Vec<Vec<u8>> {
    (0..dir.gap_tree().next_free_idx().max(2)).map(|slot| record_row(dir, slot)).collect()
}

/// One gap-leaf entry plus its Merkle authentication path stored inside a PIR Phase-1 bucket.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BucketGapItem {
    pub slot_idx: u64,
    pub leaf: GapLeaf,
    pub gap_merkle_path: Vec<Digest50>,
}

impl BucketGapItem {
    fn wire_len(depth: usize) -> usize {
        8 + 2 * DIGEST_BYTES + depth * DIGEST_BYTES
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.slot_idx.to_le_bytes());
        out.extend_from_slice(&self.leaf.lo);
        out.extend_from_slice(&self.leaf.hi);
        for sib in &self.gap_merkle_path {
            out.extend_from_slice(sib);
        }
    }

    fn decode(bytes: &[u8], depth: usize) -> Result<Self, NamingError> {
        if bytes.len() != Self::wire_len(depth) {
            return Err(NamingError::PirDecodeFailed("bad BucketGapItem length"));
        }
        let mut p = 0usize;
        let slot_idx = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let mut lo = [0u8; DIGEST_BYTES];
        lo.copy_from_slice(&bytes[p..p + DIGEST_BYTES]);
        p += DIGEST_BYTES;
        let mut hi = [0u8; DIGEST_BYTES];
        hi.copy_from_slice(&bytes[p..p + DIGEST_BYTES]);
        p += DIGEST_BYTES;
        let mut gap_merkle_path = Vec::with_capacity(depth);
        for _ in 0..depth {
            let mut sib = [0u8; DIGEST_BYTES];
            sib.copy_from_slice(&bytes[p..p + DIGEST_BYTES]);
            p += DIGEST_BYTES;
            gap_merkle_path.push(sib);
        }
        Ok(Self {
            slot_idx,
            leaf: GapLeaf { lo, hi },
            gap_merkle_path,
        })
    }
}

/// Encode fixed-width rows of bytes losslessly into an [`IntWeight`] matrix using balanced 7-bit
/// signed symbols in `[-64, 63]` (never `i8::MIN`, tiny Euclidean norm for huge RLWE headroom).
fn encode_rows_to_int_weight(name: &str, rows: &[Vec<u8>]) -> Result<(IntWeight, usize), NamingError> {
    if rows.is_empty() {
        return Err(NamingError::PirConfig("PIR table must have at least 1 row"));
    }
    let row_bytes = rows[0].len();
    if row_bytes == 0 || rows.iter().any(|r| r.len() != row_bytes) {
        return Err(NamingError::PirConfig("all PIR rows must share uniform non-zero width"));
    }
    let k = rows.len();
    let n = (row_bytes * 8).div_ceil(7);
    let mut w = vec![0i8; k * n];
    for (r, row) in rows.iter().enumerate() {
        for sym in 0..n {
            let bit_off = sym * 7;
            let mut val = 0u8;
            for b in 0..7 {
                let abs_bit = bit_off + b;
                let byte_idx = abs_bit / 8;
                if byte_idx < row_bytes {
                    let bit = (row[byte_idx] >> (abs_bit % 8)) & 1;
                    val |= bit << b;
                }
            }
            w[r * n + sym] = (val as i16 - 64) as i8;
        }
    }
    let mut col_l2sq_max = 0u64;
    let mut col_l1_max = 0u64;
    let mut wmax = 0u32;
    for j in 0..n {
        let mut l2 = 0u64;
        let mut l1 = 0u64;
        for i in 0..k {
            let v = w[i * n + j] as i64;
            let av = v.unsigned_abs();
            l2 += av * av;
            l1 += av;
            wmax = wmax.max(av as u32);
        }
        col_l2sq_max = col_l2sq_max.max(l2);
        col_l1_max = col_l1_max.max(l1);
    }
    let iw = IntWeight {
        name: name.to_string(),
        k,
        n,
        w,
        col_scale: vec![1.0; n],
        lq: 64,
        col_l2sq_max,
        wmax,
        col_l1_max,
        scale_rel_err_rms: 0.0,
    };
    Ok((iw, row_bytes))
}

/// Decode a decrypted [`BsgsSubringEngine`] integer row back into its exact `row_bytes` payload.
fn decode_pir_row_bytes(clear: &[i64], row_bytes: usize) -> Result<Vec<u8>, NamingError> {
    let n = (row_bytes * 8).div_ceil(7);
    if clear.len() != n {
        return Err(NamingError::PirDecodeFailed("decrypted PIR column count mismatch"));
    }
    let mut out = vec![0u8; row_bytes];
    for (sym, &v) in clear.iter().enumerate() {
        let u = v + 64;
        if !(0..128).contains(&u) {
            return Err(NamingError::PirDecodeFailed(
                "decrypted PIR symbol out of 7-bit range [0, 127]",
            ));
        }
        let u8v = u as u8;
        let bit_off = sym * 7;
        for b in 0..7 {
            let abs_bit = bit_off + b;
            let byte_idx = abs_bit / 8;
            if byte_idx < row_bytes && ((u8v >> b) & 1) == 1 {
                out[byte_idx] |= 1u8 << (abs_bit % 8);
            }
        }
    }
    Ok(out)
}

/// Cryptographic proof returned when a name is NOT registered in the directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GapNonExistenceProof {
    pub name_key: Digest50,
    pub slot_idx: u64,
    pub gap_leaf: GapLeaf,
    pub gap_merkle_path: Vec<Digest50>,
}

/// Authenticated and decrypted result returned when a name IS registered in the directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedNameRecord {
    pub canonical_name: String,
    /// The namespace the name was resolved in.
    pub namespace: NameNamespace,
    pub name_key: Digest50,
    pub slot_idx: u64,
    pub owner_auth_root: [u8; 32],
    pub record: NamingRecord,
    pub gap_leaf: GapLeaf,
    pub gap_merkle_path: Vec<Digest50>,
    pub record_merkle_path: Vec<Digest50>,
}

impl ResolvedNameRecord {
    /// The Authmesh principal a scoped name resolves to at the directory root it was resolved
    /// against, from the record alone; `None` for the namespaces whose records name no principal.
    pub fn principal_id(&self) -> Option<PrincipalId> {
        self.namespace.names_a_principal().then(|| self.record.principal_id())
    }

    /// The principal and commitment of `verifying_key`, when the name is scoped and its record
    /// pins exactly this key; `None` otherwise.
    pub fn principal(&self, verifying_key: &[u8]) -> Option<(PrincipalId, IdCommit)> {
        if !self.namespace.names_a_principal() {
            return None;
        }
        self.record.principal(verifying_key)
    }

    /// Enroll `verifying_key` in `ring` as the principal this name resolves to, so a verifier
    /// can check tags of that principal (a delegation link it issued, a call it made) with
    /// [`Verifier::authorize`]. Refused for a key the record does not pin, for a name that pins
    /// no principal, and when `ring` already holds another key at that index.
    pub fn enroll(
        &self,
        ring: &mut Mldsa44Keyring,
        verifying_key: &[u8; MLDSA44_PK_LEN],
    ) -> Result<PrincipalId, NamingError> {
        if !self.namespace.names_a_principal() {
            return Err(NamingError::NotAPrincipalName);
        }
        let (principal, _) = self
            .record
            .principal(verifying_key)
            .ok_or(NamingError::PrincipalKeyMismatch)?;
        match ring.enroll_key(*verifying_key) {
            Some(enrolled) if enrolled == principal => Ok(principal),
            _ => Err(NamingError::PrincipalKeyMismatch),
        }
    }
}

/// Result of a verified 2-phase [`BsgsSubringEngine`] EpochPIR lookup against a trusted [`DirectoryRoot`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObliviousLookupResult {
    Found(ResolvedNameRecord),
    NotFound(GapNonExistenceProof),
}

/// Untrusted mirror serving 2-phase [`BsgsSubringEngine`] Module-EpochPIR over an epoch snapshot of
/// [`ObliviousDirectory`].
///
/// The mirror sees ONLY RLWE-encrypted queries (zero bits leaked about `name_key`, `bucket`,
/// `slot_idx`, or whether the lookup is a hit or a miss) and CANNOT spoof a record or censor an
/// existing name without breaking `TurboSHAKE256` collision resistance or the pre-decrypt 3-probe
/// sketch.
pub struct EpochPirMirror {
    pub config: BsgsSubringConfig,
    pub crs: PouwDigest,
    pub directory_root: DirectoryRoot,
    pub bucket_bits: u8,
    pub gap_row_bytes: usize,
    pub record_row_bytes: usize,
    pub gap_weight: IntWeight,
    pub gap_layer: BsgsSubringServerLayer,
    pub gap_mask: BsgsPublicMask,
    pub gap_sketch: BsgsSubringSketch,
    pub record_weight: IntWeight,
    pub record_layer: BsgsSubringServerLayer,
    pub record_mask: BsgsPublicMask,
    pub record_sketch: BsgsSubringSketch,
}

impl EpochPirMirror {
    /// Layer index for Phase-1 Gap-Bucket PIR table.
    pub const LAYER_GAP_BUCKETS: u64 = 0;
    /// Layer index for Phase-2 Slot-Record PIR table.
    pub const LAYER_SLOT_RECORDS: u64 = 1;

    /// Compile an immutable production epoch snapshot of `dir` into two [`BsgsSubringServerLayer`]
    /// PIR tables` AND rejects
    /// `SeedSource::FixedForBenchmark`.).
    pub fn compile_snapshot(
        dir: &ObliviousDirectory,
        config: BsgsSubringConfig,
        bucket_bits: u8,
        crs: PouwDigest,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        if !config.is_production() {
            return Err(NamingError::PirConfig(
                "production EpochPirMirror requires BsgsSubringConfig::is_production()",
            ));
        }
        if matches!(entropy, SeedSource::FixedForBenchmark(_)) {
            return Err(NamingError::PirConfig(
                "production EpochPirMirror forbids SeedSource::FixedForBenchmark (use SeedSource::OsEntropy)",
            ));
        }
        Self::compile_snapshot_unchecked(dir, config, bucket_bits, crs, entropy)
    }

    /// Deterministic test/benchmark snapshot compiler allowing `SeedSource::FixedForBenchmark` or
    /// non-production rings (explicitly separated from [`Self::compile_snapshot`], ).
    pub fn compile_snapshot_for_testing(
        dir: &ObliviousDirectory,
        config: BsgsSubringConfig,
        bucket_bits: u8,
        crs: PouwDigest,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        Self::compile_snapshot_unchecked(dir, config, bucket_bits, crs, entropy)
    }

    fn compile_snapshot_unchecked(
        dir: &ObliviousDirectory,
        config: BsgsSubringConfig,
        bucket_bits: u8,
        crs: PouwDigest,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        if bucket_bits == 0 || bucket_bits > 16 {
            return Err(NamingError::PirConfig("bucket_bits must be in 1..=16"));
        }
        let directory_root = dir.directory_root();
        let (gap_rows, rec_rows) = (gap_bucket_rows(dir.gap_tree(), bucket_bits)?, record_rows(dir));
        let (gap_row_bytes, record_row_bytes) = (gap_rows[0].len(), rec_rows[0].len());

        let (gap_weight, _) = encode_rows_to_int_weight("oblivious-naming-gap-buckets", &gap_rows)?;
        let (record_weight, _) =
            encode_rows_to_int_weight("oblivious-naming-slot-records", &rec_rows)?;

        let (gap_layer, gap_mask, gap_sketch) = BsgsSubringServerLayer::setup_and_build_sketch(
            &config,
            &crs,
            Self::LAYER_GAP_BUCKETS,
            &gap_weight,
            entropy,
        )?;
        let (record_layer, record_mask, record_sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(
                &config,
                &crs,
                Self::LAYER_SLOT_RECORDS,
                &record_weight,
                entropy,
            )?;

        Ok(Self {
            config,
            crs,
            directory_root,
            bucket_bits,
            gap_row_bytes,
            record_row_bytes,
            gap_weight,
            gap_layer,
            gap_mask,
            gap_sketch,
            record_weight,
            record_layer,
            record_mask,
            record_sketch,
        })
    }

    /// Prestage one client's [`BsgsSubringSession`] Galois key upload across both PIR tables
    /// (amortized across up to `T = 64` or `128` private lookups in this epoch.).
    pub fn prestage_client(
        &self,
        client: &EpochPirClient,
    ) -> Result<(BsgsPrestagedMasks, BsgsPrestagedMasks), NamingError> {
        let g = self.gap_layer.prestage_ksk(client.session.ksk())?;
        let r = self.record_layer.prestage_ksk(client.session.ksk())?;
        Ok((g, r))
    }

    pub fn gap_params(&self) -> &BsgsSubringLayerParams {
        &self.gap_layer.public
    }

    pub fn record_params(&self) -> &BsgsSubringLayerParams {
        &self.record_layer.public
    }
}

/// Client-side [`BsgsSubringEngine`] EpochPIR lookup session with strict pre-decrypt sketch
/// verification and monotonic subring time-slot tracking (preventing secret reuse).
pub struct EpochPirClient {
    pub session: BsgsSubringSession,
    next_gap_slot: usize,
    next_record_slot: usize,
}

impl EpochPirClient {
    /// Start a new private production EpochPIR client session for `(config, crs)`
    ///` AND forbids `SeedSource::FixedForBenchmark`.).
    pub fn new(
        config: BsgsSubringConfig,
        crs: PouwDigest,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        if !config.is_production() {
            return Err(NamingError::PirConfig(
                "production EpochPirClient requires BsgsSubringConfig::is_production()",
            ));
        }
        if matches!(entropy, SeedSource::FixedForBenchmark(_)) {
            return Err(NamingError::PirConfig(
                "production EpochPirClient forbids SeedSource::FixedForBenchmark (use SeedSource::OsEntropy)",
            ));
        }
        Self::new_unchecked(config, crs, entropy)
    }

    /// Deterministic test/benchmark EpochPIR client constructor allowing `FixedForBenchmark`
    ///.
    pub fn new_for_testing(
        config: BsgsSubringConfig,
        crs: PouwDigest,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        Self::new_unchecked(config, crs, entropy)
    }

    fn new_unchecked(
        config: BsgsSubringConfig,
        crs: PouwDigest,
        entropy: &SeedSource<'_>,
    ) -> Result<Self, NamingError> {
        let session = BsgsSubringSession::new(&config, &crs, entropy)?;
        Ok(Self {
            session,
            next_gap_slot: 0,
            next_record_slot: 0,
        })
    }

    /// Number of destination-secret decryptions performed so far (`0` on every rejected mirror response.).
    pub fn sk_reads(&self) -> u64 {
        self.session.sk_reads()
    }

    /// Execute a full 2-phase zero-leak [`BsgsSubringEngine`] EpochPIR lookup of `canonical_name`
    /// against an untrusted `mirror`, verifying both pre-decrypt 3-probe sketches AND Merkle
    /// openings against `trusted_root`.
    ///
    /// Both hits and misses issue identical 2-phase PIR queries (querying dummy slot `0` in Phase 2
    /// on a miss) so the mirror learns `0` bits about the queried name or whether it exists.
    pub fn lookup_name(
        &mut self,
        mirror: &EpochPirMirror,
        prestaged_gap: &BsgsPrestagedMasks,
        prestaged_record: &BsgsPrestagedMasks,
        trusted_root: &DirectoryRoot,
        canonical_name: &str,
    ) -> Result<ObliviousLookupResult, NamingError> {
        self.lookup_name_with_tamper(
            mirror,
            prestaged_gap,
            prestaged_record,
            trusted_root,
            canonical_name,
            None,
        )
    }

    /// Lookup variant supporting an optional response tamper hook for negative verification tests
    /// (confirming that corrupted mirror responses are caught pre-decrypt with `0` extra `sk_reads`).
    pub fn lookup_name_with_tamper(
        &mut self,
        mirror: &EpochPirMirror,
        prestaged_gap: &BsgsPrestagedMasks,
        prestaged_record: &BsgsPrestagedMasks,
        trusted_root: &DirectoryRoot,
        canonical_name: &str,
        tamper_gap_resp: Option<&dyn Fn(&mut BsgsSubringResponse)>,
    ) -> Result<ObliviousLookupResult, NamingError> {
        let name_key = derive_name_key(canonical_name)?;
        let bucket_idx = bucket_of_name_key(&name_key, mirror.bucket_bits)?;

        // Phase 1: Oblivious PIR query for range bucket `bucket_idx`.
        let k_gap = mirror.gap_params().k;
        let mut x_gap = vec![0i8; k_gap];
        x_gap[bucket_idx] = 1;
        let t_gap = self.next_gap_slot;
        self.next_gap_slot += 1;
        let (q_gap, pend_gap) = self
            .session
            .query_slice(mirror.gap_params(), &x_gap, t_gap, 1)?;
        let mut resp_gap =
            mirror
                .gap_layer
                .respond_slice(&mirror.gap_weight, &q_gap, prestaged_gap)?;
        if let Some(f) = tamper_gap_resp {
            f(&mut resp_gap);
        }
        let clear_gap = self
            .session
            .verify_and_decrypt_slice(
                pend_gap,
                mirror.gap_params(),
                &resp_gap,
                &mirror.gap_mask,
                &mirror.gap_sketch,
            )
            .map_err(NamingError::PirSketchRejected)?;
        let gap_bytes = decode_pir_row_bytes(&clear_gap, mirror.gap_row_bytes)?;

        // Parse bucket items & verify existence OR cryptographic non-existence against `trusted_root`.
        let phase1 = verify_gap_bucket_bytes(&gap_bytes, trusted_root, &name_key)?;

        // Phase 2: ALWAYS execute one oblivious PIR query to Table 2 (real `slot_idx` on hit,
        // dummy slot `0` on miss -> constant traffic.).
        let target_slot = match &phase1 {
            Phase1Verdict::Found(it) => it.slot_idx as usize,
            Phase1Verdict::NotFound(_) => 0usize,
        };
        let k_rec = mirror.record_params().k;
        if target_slot >= k_rec {
            return Err(NamingError::LyingMirror(
                "slot_idx exceeds mirror record table rows".into(),
            ));
        }
        let mut x_rec = vec![0i8; k_rec];
        x_rec[target_slot] = 1;
        let t_rec = self.next_record_slot;
        self.next_record_slot += 1;
        let (q_rec, pend_rec) = self
            .session
            .query_slice(mirror.record_params(), &x_rec, t_rec, 1)?;
        let resp_rec =
            mirror
                .record_layer
                .respond_slice(&mirror.record_weight, &q_rec, prestaged_record)?;
        let clear_rec = self
            .session
            .verify_and_decrypt_slice(
                pend_rec,
                mirror.record_params(),
                &resp_rec,
                &mirror.record_mask,
                &mirror.record_sketch,
            )
            .map_err(NamingError::PirSketchRejected)?;
        let rec_bytes = decode_pir_row_bytes(&clear_rec, mirror.record_row_bytes)?;

        match phase1 {
            Phase1Verdict::NotFound(proof) => Ok(ObliviousLookupResult::NotFound(proof)),
            Phase1Verdict::Found(gap_item) => {
                let resolved = verify_and_open_record_row(
                    &rec_bytes,
                    trusted_root,
                    canonical_name,
                    &name_key,
                    gap_item,
                )?;
                Ok(ObliviousLookupResult::Found(resolved))
            }
        }
    }

    /// Execute a full 2-phase constant-traffic [`BsgsSubringEngine`] EpochPIR lookup for ANY of the
    /// 4 explicit [`NamingScopeMode`]s (`ScopedSecret`, `ScopedPublic`, `WebAttested`,
    /// `GlobalHandle` — ).
    ///
    /// For [`NamingScopeMode::ScopedPublic`] the reader supplies only the
    /// decapsulation key. Phase two returns the companion ciphertext.
    #[allow(clippy::too_many_arguments)]
    pub fn lookup_mode(
        &mut self,
        mirror: &EpochPirMirror,
        prestaged_gap: &BsgsPrestagedMasks,
        prestaged_record: &BsgsPrestagedMasks,
        trusted_root: &DirectoryRoot,
        mode: &NamingScopeMode,
        scoped_public_reader: Option<&[u8; MLKEM1024_DK_BYTES]>,
    ) -> Result<ObliviousLookupResult, NamingError> {
        let name_key = mode.derive_name_key()?;
        let bucket_idx = bucket_of_name_key(&name_key, mirror.bucket_bits)?;

        // Phase 1: Oblivious PIR query for range bucket `bucket_idx`.
        let k_gap = mirror.gap_params().k;
        let mut x_gap = vec![0i8; k_gap];
        x_gap[bucket_idx] = 1;
        let t_gap = self.next_gap_slot;
        self.next_gap_slot += 1;
        let (q_gap, pend_gap) = self
            .session
            .query_slice(mirror.gap_params(), &x_gap, t_gap, 1)?;
        let resp_gap =
            mirror
                .gap_layer
                .respond_slice(&mirror.gap_weight, &q_gap, prestaged_gap)?;
        let clear_gap = self
            .session
            .verify_and_decrypt_slice(
                pend_gap,
                mirror.gap_params(),
                &resp_gap,
                &mirror.gap_mask,
                &mirror.gap_sketch,
            )
            .map_err(NamingError::PirSketchRejected)?;
        let gap_bytes = decode_pir_row_bytes(&clear_gap, mirror.gap_row_bytes)?;
        let phase1 = verify_gap_bucket_bytes(&gap_bytes, trusted_root, &name_key)?;

        // Phase 2: ALWAYS query Table 2 (real `slot_idx` on hit, dummy slot `0` on miss).
        let target_slot = match &phase1 {
            Phase1Verdict::Found(it) => it.slot_idx as usize,
            Phase1Verdict::NotFound(_) => 0usize,
        };
        let k_rec = mirror.record_params().k;
        if target_slot >= k_rec {
            return Err(NamingError::LyingMirror(
                "slot_idx exceeds mirror record table rows".into(),
            ));
        }
        let mut x_rec = vec![0i8; k_rec];
        x_rec[target_slot] = 1;
        let t_rec = self.next_record_slot;
        self.next_record_slot += 1;
        let (q_rec, pend_rec) = self
            .session
            .query_slice(mirror.record_params(), &x_rec, t_rec, 1)?;
        let resp_rec =
            mirror
                .record_layer
                .respond_slice(&mirror.record_weight, &q_rec, prestaged_record)?;
        let clear_rec = self
            .session
            .verify_and_decrypt_slice(
                pend_rec,
                mirror.record_params(),
                &resp_rec,
                &mirror.record_mask,
                &mirror.record_sketch,
            )
            .map_err(NamingError::PirSketchRejected)?;
        let rec_bytes = decode_pir_row_bytes(&clear_rec, mirror.record_row_bytes)?;

        match phase1 {
            Phase1Verdict::NotFound(proof) => Ok(ObliviousLookupResult::NotFound(proof)),
            Phase1Verdict::Found(gap_item) => {
                let resolved = verify_and_open_record_row_for_mode(
                    &rec_bytes,
                    trusted_root,
                    mode,
                    &name_key,
                    gap_item,
                    scoped_public_reader,
                )?;
                Ok(ObliviousLookupResult::Found(resolved))
            }
        }
    }
}

/// Verified Phase-1 EpochPIR gap-bucket outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Phase1Verdict {
    Found(BucketGapItem),
    NotFound(GapNonExistenceProof),
}

/// Cryptographically verify a decoded Phase-1 gap bucket payload against `trusted_root.gap_root`.
pub fn verify_gap_bucket_bytes(
    bucket_bytes: &[u8],
    trusted_root: &DirectoryRoot,
    name_key: &Digest50,
) -> Result<Phase1Verdict, NamingError> {
    if bucket_bytes.len() < 4 {
        return Err(NamingError::LyingMirror("truncated bucket header".into()));
    }
    let count = u32::from_le_bytes(bucket_bytes[0..4].try_into().unwrap()) as usize;
    let item_len = BucketGapItem::wire_len(trusted_root.depth);
    if count == 0 || 4 + count * item_len > bucket_bytes.len() {
        return Err(NamingError::LyingMirror(
            "invalid bucket item count in PIR response".into(),
        ));
    }

    for i in 0..count {
        let start = 4 + i * item_len;
        let item = BucketGapItem::decode(&bucket_bytes[start..start + item_len], trusted_root.depth)?;
        if !item.leaf.is_live() || item.slot_idx >= trusted_root.next_free_idx {
            continue;
        }
        let is_hit = item.leaf.lo == *name_key;
        let is_gap = cmp_digest50(&item.leaf.lo, name_key) == Ordering::Less
            && cmp_digest50(name_key, &item.leaf.hi) == Ordering::Less;
        if !is_hit && !is_gap {
            continue;
        }
        let computed_root =
            merkle_root_from_path(item.leaf.hash(), item.slot_idx, &item.gap_merkle_path);
        if computed_root != trusted_root.gap_root {
            return Err(NamingError::LyingMirror(
                "gap Merkle opening does not match trusted DirectoryRoot.gap_root".into(),
            ));
        }
        if is_hit {
            return Ok(Phase1Verdict::Found(item));
        } else {
            return Ok(Phase1Verdict::NotFound(GapNonExistenceProof {
                name_key: *name_key,
                slot_idx: item.slot_idx,
                gap_leaf: item.leaf,
                gap_merkle_path: item.gap_merkle_path,
            }));
        }
    }
    Err(NamingError::LyingMirror(
        "bucket contained neither existence leaf nor enclosing gap leaf for name_key".into(),
    ))
}

/// Independently verify a claimed [`GapNonExistenceProof`] against `trusted_root` (rejects any
/// lying mirror attempting to spoof non-existence for a registered name).
pub fn verify_non_existence_proof(
    proof: &GapNonExistenceProof,
    trusted_root: &DirectoryRoot,
) -> Result<(), NamingError> {
    if proof.gap_merkle_path.len() != trusted_root.depth {
        return Err(NamingError::LyingMirror("bad gap Merkle path depth".into()));
    }
    if proof.slot_idx >= trusted_root.next_free_idx || !proof.gap_leaf.is_live() {
        return Err(NamingError::LyingMirror("inactive or out-of-range gap slot".into()));
    }
    if cmp_digest50(&proof.gap_leaf.lo, &proof.name_key) != Ordering::Less
        || cmp_digest50(&proof.name_key, &proof.gap_leaf.hi) != Ordering::Less
    {
        return Err(NamingError::LyingMirror(
            "name_key is not strictly inside claimed gap (lo < name_key < hi)".into(),
        ));
    }
    let root = merkle_root_from_path(
        proof.gap_leaf.hash(),
        proof.slot_idx,
        &proof.gap_merkle_path,
    );
    if root != trusted_root.gap_root {
        return Err(NamingError::LyingMirror(
            "gap non-existence Merkle root mismatch".into(),
        ));
    }
    Ok(())
}

fn verify_and_open_record_row(
    rec_bytes: &[u8],
    trusted_root: &DirectoryRoot,
    canonical_name: &str,
    name_key: &Digest50,
    gap_item: BucketGapItem,
) -> Result<ResolvedNameRecord, NamingError> {
    verify_and_open_record_row_for_mode(
        rec_bytes,
        trusted_root,
        &NamingScopeMode::GlobalHandle { handle: canonical_name.to_owned() },
        name_key,
        gap_item,
        None,
    )
}

fn verify_and_open_record_row_for_mode(
    rec_bytes: &[u8],
    trusted_root: &DirectoryRoot,
    mode: &NamingScopeMode,
    name_key: &Digest50,
    gap_item: BucketGapItem,
    scoped_public_reader: Option<&[u8; MLKEM1024_DK_BYTES]>,
) -> Result<ResolvedNameRecord, NamingError> {
    let want_len = 1 + SEALED_ENTRY_WIRE_BYTES + trusted_root.depth * DIGEST_BYTES;
    if ![want_len, want_len + MLKEM1024_CT_BYTES].contains(&rec_bytes.len())
        || rec_bytes[0] != 1
    {
        return Err(NamingError::LyingMirror(
            "missing or malformed record row for registered slot".into(),
        ));
    }
    let entry = SealedDirectoryEntry::from_bytes(&rec_bytes[1..1 + SEALED_ENTRY_WIRE_BYTES])?;
    if entry.slot_idx != gap_item.slot_idx || entry.name_key != *name_key {
        return Err(NamingError::LyingMirror(
            "record row slot_idx or name_key mismatch".into(),
        ));
    }
    let mut record_merkle_path = Vec::with_capacity(trusted_root.depth);
    let mut off = 1 + SEALED_ENTRY_WIRE_BYTES;
    for _ in 0..trusted_root.depth {
        let mut sib = [0u8; DIGEST_BYTES];
        sib.copy_from_slice(&rec_bytes[off..off + DIGEST_BYTES]);
        off += DIGEST_BYTES;
        record_merkle_path.push(sib);
    }
    let rec_root = merkle_root_from_path(entry.leaf_hash(), entry.slot_idx, &record_merkle_path);
    if rec_root != trusted_root.record_root {
        return Err(NamingError::LyingMirror(
            "record Merkle opening does not match trusted DirectoryRoot.record_root".into(),
        ));
    }
    let record = match mode {
        NamingScopeMode::ScopedSecret { secret_salt, label } => entry
            .sealed_record
            .open_for_scoped_secret(
                secret_salt,
                label,
                &trusted_root.directory_scope,
                &entry.owner_auth_root,
                entry.lease_era,
                entry.record_seq,
            )?,
        NamingScopeMode::ScopedPublic { owner_root, label } => {
            let dk = scoped_public_reader.ok_or(NamingError::AeadAuthFailed)?;
            // open_with_reader_dk includes the exact ciphertext in its KDF.
            // Substitution cannot authenticate the Merkle-pinned sealed entry.
            let kem_ct = rec_bytes[off..].try_into().map_err(|_| {
                NamingError::LyingMirror("missing reader encapsulation".into())
            })?;
            entry.sealed_record.open_with_reader_dk(
                owner_root,
                label,
                &trusted_root.directory_scope,
                &entry.owner_auth_root,
                entry.lease_era,
                entry.record_seq,
                dk,
                kem_ct,
            )?
        }
        NamingScopeMode::WebAttested { domain } => entry.sealed_record.open_for_web_domain(
            domain,
            &trusted_root.directory_scope,
            &entry.owner_auth_root,
            entry.lease_era,
            entry.record_seq,
        )?,
        NamingScopeMode::GlobalHandle { handle } => entry.sealed_record.open(
            handle,
            &trusted_root.directory_scope,
            &entry.owner_auth_root,
            entry.lease_era,
            entry.record_seq,
        )?,
    };
    let namespace = mode.namespace();
    let published = if namespace.names_a_principal() {
        name_controller(&trusted_root.directory_scope, name_key, &record.owner_cap_commit)
    } else {
        [0u8; 32]
    };
    if !ct_eq_32(&published, &entry.controller) {
        return Err(NamingError::ControllerMismatch);
    }
    Ok(ResolvedNameRecord {
        canonical_name: mode.display_label(),
        namespace,
        name_key: *name_key,
        slot_idx: entry.slot_idx,
        owner_auth_root: entry.owner_auth_root,
        record,
        gap_leaf: gap_item.leaf,
        gap_merkle_path: gap_item.gap_merkle_path,
        record_merkle_path,
    })
}

// ------------------------------------------------------------------------------------------------
// 6. Sprague–Miller Petname Book (`PetnameBook`) with Confusable / Homograph & Pin-Swap Refusal
// ------------------------------------------------------------------------------------------------

/// Compute a strict confusable-homograph skeleton for a human-assigned petname:
/// - Rejects empty strings, ASCII control chars, Unicode bidi overrides, and zero-width invisibles.
/// - Folds ASCII/fullwidth/Cyrillic/Greek/digit lookalikes (`0->o`, `1/l/I->i`, Cyrillic `а->a`,
///   `е->e`, `о->o`, `р->p`, `с->c`, `х->x`, `у->y`, `і->i`, `к->k`, `м->m`, `т->t`, Greek
///   `α->a`, `ο->o`, `ρ->p`, `ε->e`, `ι->i`, `κ->k`, `ν->v`, `τ->t`, `rn->m`, strips spaces/`-`/`_`).
pub fn petname_confusable_skeleton(raw: &str) -> Result<String, PetnameError> {
    let mut folded = String::with_capacity(raw.len());
    for ch in raw.chars() {
        let cp = ch as u32;
        let forbidden = ch.is_control()
            || matches!(
                cp,
                0x00AD
                    | 0x200B..=0x200F
                    | 0x202A..=0x202E
                    | 0x2060..=0x2069
                    | 0xFEFF
            );
        if forbidden {
            return Err(PetnameError::ForbiddenControlOrBidiChar(ch));
        }
        // Normalize fullwidth ASCII `U+FF01..=U+FF5E` to standard ASCII.
        let ch = if (0xFF01..=0xFF5E).contains(&cp) {
            char::from_u32(cp - 0xFEE0).unwrap_or(ch)
        } else {
            ch
        };
        // map vertical bar `'|'` (and fullwidth `'｜'` after normalization) -> `'i'`
        // BEFORE ASCII punctuation stripping so `"a|ice"` collides with `"alice"`.
        let ch = if ch == '|' { 'i' } else { ch };
        if ch.is_whitespace() || ch.is_ascii_punctuation() {
            continue;
        }
        for lc in ch.to_lowercase() {
            let mapped = match lc {
                '0' | 'о' | 'ο' | 'ø' | 'ö' | 'ó' | 'ò' | 'ô' => 'o',
                '1' | 'l' | 'і' | 'ι' | 'í' | 'ì' | 'î' | 'ï' | '|' => 'i',
                'а' | 'α' | 'á' | 'à' | 'â' | 'ä' | 'ã' | 'å' => 'a',
                'е' | 'ε' | 'é' | 'è' | 'ê' | 'ë' => 'e',
                'р' | 'ρ' => 'p',
                'с' | 'ϲ' => 'c',
                'х' | 'χ' => 'x',
                'у' | 'γ' | 'ý' | 'ÿ' => 'y',
                'к' | 'κ' => 'k',
                'м' => 'm',
                'т' | 'τ' => 't',
                'ν' => 'v',
                '5' => 's',
                '3' => 'e',
                '4' => 'a',
                other => other,
            };
            folded.push(mapped);
        }
    }
    // Collapse classic Latin digraph confusable `"rn"` -> `"m"`, `"vv"` -> `"w"`.
    let skel = folded.replace("rn", "m").replace("vv", "w");
    if skel.is_empty() {
        return Err(PetnameError::EmptyPetname);
    }
    Ok(skel)
}

pub mod job;
pub mod ledger;
pub mod mail;
mod persistence;
pub mod remote;
mod wire;
pub use wire::{WholeDirectory, MAX_TX_BYTES};
pub use persistence::{PetnameSnapshotError, PETNAME_SNAPSHOT_MAX_BYTES};

/// One locally pinned petname binding in [`PetnameBook`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PetnameEntry {
    pub display_petname: String,
    pub skeleton: String,
    pub owner_auth_root: [u8; 32],
    pub pinned_name_key: Digest50,
    pub canonical_name_hint: Option<String>,
    pub min_record_seq: u64,
    /// Monotonically advancing authenticated directory epoch.
    pub last_verified_epoch: u64,
}

/// Sprague–Miller bidirectional Petname Book pinning human-memorable local petnames to
/// cryptographic `(owner_auth_root, name_key)` identities with homograph/lookalike refusal and
/// unexpected-owner-swap alarms.
#[derive(Clone, Debug, Default)]
pub struct PetnameBook {
    by_skeleton: BTreeMap<String, PetnameEntry>,
    skeleton_by_owner: BTreeMap<[u8; 32], String>,
    skeleton_by_name_key: BTreeMap<Digest50, String>,
}

impl PetnameBook {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.by_skeleton.len()
    }

    pub fn is_empty(&self) -> bool {
        self.by_skeleton.is_empty()
    }

    /// Pin a local human `display_petname` to `(owner_auth_root, pinned_name_key)`.
    /// Refuses any confusable skeleton collision, duplicate `owner_auth_root`, or duplicate `name_key`.
    pub fn pin_petname(
        &mut self,
        display_petname: &str,
        owner_auth_root: [u8; 32],
        pinned_name_key: Digest50,
        canonical_name_hint: Option<String>,
        min_record_seq: u64,
    ) -> Result<&PetnameEntry, PetnameError> {
        let skeleton = petname_confusable_skeleton(display_petname)?;
        if let Some(existing) = self.by_skeleton.get(&skeleton) {
            return Err(PetnameError::ConfusableSkeletonCollision {
                proposed: display_petname.to_string(),
                existing: existing.display_petname.clone(),
                skeleton,
            });
        }
        if let Some(existing_skel) = self.skeleton_by_owner.get(&owner_auth_root) {
            let existing = &self.by_skeleton[existing_skel];
            return Err(PetnameError::DuplicateOwnerAuthRoot {
                existing_petname: existing.display_petname.clone(),
            });
        }
        if let Some(existing_skel) = self.skeleton_by_name_key.get(&pinned_name_key) {
            let existing = &self.by_skeleton[existing_skel];
            return Err(PetnameError::DuplicatePinnedNameKey {
                existing_petname: existing.display_petname.clone(),
            });
        }
        let entry = PetnameEntry {
            display_petname: display_petname.to_string(),
            skeleton: skeleton.clone(),
            owner_auth_root,
            pinned_name_key,
            canonical_name_hint,
            min_record_seq,
            last_verified_epoch: 0,
        };
        self.skeleton_by_owner
            .insert(owner_auth_root, skeleton.clone());
        self.skeleton_by_name_key
            .insert(pinned_name_key, skeleton.clone());
        self.by_skeleton.insert(skeleton.clone(), entry);
        Ok(&self.by_skeleton[&skeleton])
    }

    /// Pin directly from a verified EpochPIR [`ResolvedNameRecord`].
    pub fn pin_from_resolved(
        &mut self,
        display_petname: &str,
        resolved: &ResolvedNameRecord,
    ) -> Result<&PetnameEntry, PetnameError> {
        self.pin_petname(
            display_petname,
            resolved.owner_auth_root,
            resolved.name_key,
            Some(resolved.canonical_name.clone()),
            resolved.record.record_seq,
        )
    }

    /// Every pin, by its skeleton.
    pub fn entries(&self) -> impl Iterator<Item = &PetnameEntry> {
        self.by_skeleton.values()
    }

    /// Forget a petname. The name may then be pinned anew, under any owner.
    pub fn unpin(&mut self, petname: &str) -> Result<(), PetnameError> {
        if let Some(p) = self.by_skeleton.remove(&petname_confusable_skeleton(petname)?) {
            self.skeleton_by_owner.remove(&p.owner_auth_root);
            self.skeleton_by_name_key.remove(&p.pinned_name_key);
        }
        Ok(())
    }

    /// Look up the pinned local petname for a cryptographic `owner_auth_root`.
    pub fn petname_for_owner(&self, owner_auth_root: &[u8; 32]) -> Option<&PetnameEntry> {
        self.skeleton_by_owner
            .get(owner_auth_root)
            .and_then(|s| self.by_skeleton.get(s))
    }

    /// Look up a pinned entry by human petname (via confusable skeleton).
    pub fn get_by_petname(&self, petname: &str) -> Result<Option<&PetnameEntry>, PetnameError> {
        let skel = petname_confusable_skeleton(petname)?;
        Ok(self.by_skeleton.get(&skel))
    }

    /// Verify a freshly PIR-resolved record against local petname pins:
    /// - Refuses if `resolved.name_key` does not match `derive_name_key(canonical_name)`.
    /// - If `resolved.name_key` is pinned, refuses any unexpected `owner_auth_root` swap or
    ///   `record_seq` rollback.
    pub fn verify_resolved(
        &self,
        canonical_name: &str,
        resolved: &ResolvedNameRecord,
    ) -> Result<Option<&PetnameEntry>, PetnameError> {
        let expected_key =
            derive_name_key(canonical_name).map_err(|_| PetnameError::NameKeyMismatch)?;
        if expected_key != resolved.name_key {
            return Err(PetnameError::NameKeyMismatch);
        }
        let Some(skel) = self.skeleton_by_name_key.get(&resolved.name_key) else {
            return Ok(None);
        };
        let pinned = &self.by_skeleton[skel];
        if !ct_eq_32(&pinned.owner_auth_root, &resolved.owner_auth_root) {
            return Err(PetnameError::PinnedOwnerMismatch {
                petname: pinned.display_petname.clone(),
                expected_owner: pinned.owner_auth_root,
                resolved_owner: resolved.owner_auth_root,
            });
        }
        if resolved.record.record_seq < pinned.min_record_seq {
            return Err(PetnameError::RecordSequenceRollback {
                petname: pinned.display_petname.clone(),
                min_seq: pinned.min_record_seq,
                got_seq: resolved.record.record_seq,
            });
        }
        Ok(Some(pinned))
    }

    /// Verify a freshly PIR-resolved record AND monotonically advance `min_record_seq` and
    /// `last_verified_epoch`.
    pub fn verify_resolved_and_advance(
        &mut self,
        canonical_name: &str,
        resolved: &ResolvedNameRecord,
        verified_epoch: u64,
    ) -> Result<Option<&PetnameEntry>, PetnameError> {
        let expected_key =
            derive_name_key(canonical_name).map_err(|_| PetnameError::NameKeyMismatch)?;
        self.verify_resolved_key_and_advance(&expected_key, resolved, verified_epoch)
    }

    /// Mode-aware variant of [`Self::verify_resolved_and_advance`] supporting all 4 [`NamingScopeMode`]s.
    pub fn verify_resolved_mode_and_advance(
        &mut self,
        mode: &NamingScopeMode,
        resolved: &ResolvedNameRecord,
        verified_epoch: u64,
    ) -> Result<Option<&PetnameEntry>, PetnameError> {
        let expected_key = mode
            .derive_name_key()
            .map_err(|_| PetnameError::NameKeyMismatch)?;
        self.verify_resolved_key_and_advance(&expected_key, resolved, verified_epoch)
    }

    fn verify_resolved_key_and_advance(
        &mut self,
        expected_key: &Digest50,
        resolved: &ResolvedNameRecord,
        verified_epoch: u64,
    ) -> Result<Option<&PetnameEntry>, PetnameError> {
        if *expected_key != resolved.name_key {
            return Err(PetnameError::NameKeyMismatch);
        }
        let Some(skel) = self.skeleton_by_name_key.get(&resolved.name_key).cloned() else {
            return Ok(None);
        };
        let pinned = self.by_skeleton.get_mut(&skel).unwrap();
        if !ct_eq_32(&pinned.owner_auth_root, &resolved.owner_auth_root) {
            return Err(PetnameError::PinnedOwnerMismatch {
                petname: pinned.display_petname.clone(),
                expected_owner: pinned.owner_auth_root,
                resolved_owner: resolved.owner_auth_root,
            });
        }
        if resolved.record.record_seq < pinned.min_record_seq {
            return Err(PetnameError::RecordSequenceRollback {
                petname: pinned.display_petname.clone(),
                min_seq: pinned.min_record_seq,
                got_seq: resolved.record.record_seq,
            });
        }
        if verified_epoch < pinned.last_verified_epoch {
            return Err(PetnameError::EpochRollback {
                petname: pinned.display_petname.clone(),
                min_epoch: pinned.last_verified_epoch,
                got_epoch: verified_epoch,
            });
        }
        pinned.min_record_seq = pinned.min_record_seq.max(resolved.record.record_seq);
        pinned.last_verified_epoch = pinned.last_verified_epoch.max(verified_epoch);
        Ok(Some(&self.by_skeleton[&skel]))
    }

    /// Explicitly accept a verified owner key rotation for an existing petname (e.g. after
    /// out-of-band confirmation), updating the bidirectional owner index atomically.
    pub fn confirm_owner_rotation(
        &mut self,
        petname: &str,
        new_owner_auth_root: [u8; 32],
        new_record_seq: u64,
    ) -> Result<&PetnameEntry, PetnameError> {
        let skel = petname_confusable_skeleton(petname)?;
        if let Some(other_skel) = self.skeleton_by_owner.get(&new_owner_auth_root) {
            if other_skel != &skel {
                return Err(PetnameError::DuplicateOwnerAuthRoot {
                    existing_petname: self.by_skeleton[other_skel].display_petname.clone(),
                });
            }
        }
        let old_owner = self
            .by_skeleton
            .get(&skel)
            .ok_or_else(|| PetnameError::UnknownPetname(petname.to_string()))?
            .owner_auth_root;
        self.skeleton_by_owner.remove(&old_owner);
        self.skeleton_by_owner
            .insert(new_owner_auth_root, skel.clone());
        let entry = self.by_skeleton.get_mut(&skel).unwrap();
        entry.owner_auth_root = new_owner_auth_root;
        entry.min_record_seq = entry.min_record_seq.max(new_record_seq);
        Ok(&self.by_skeleton[&skel])
    }
}

// ------------------------------------------------------------------------------------------------
// 7. Unified Address Resolver (`PetnameBook -> EpochPIR -> DRGDISC2 / gate slot / hiding DRGBLE1`)
// ------------------------------------------------------------------------------------------------

/// Where a payment to a WebPKI / GitHub / Bluesky domain (`NamingScopeMode::WebAttested`) that is not
/// yet registered in [`ObliviousDirectory`] is escrowed: a committee slot assigned to the domain's
/// gate ([`dsig_dark_coord::gate_slot`]). The seats release it to the one-time keys the domain
/// states, so the note does not become public when it is claimed.
pub struct WebMissSlot<'a> {
    /// The slot, which every seat has assigned to the gate the fields below describe.
    pub slot: &'a GateSlot,
    /// The `pqtlsn` notary seats the claimant's receipt must verify under: SHA3-256 of each
    /// seat's ML-DSA-87 key, in seat order.
    pub seat_pins: Vec<[u8; 32]>,
    /// DER roots the domain's certificate chain must validate to.
    pub trust_anchors: Vec<Vec<u8>>,
    /// The origin-form path the domain states the claimant's `eph_root` at, bound into
    /// [`GateCondition::PqtlsnDnsOrigin`].
    pub well_known_path: String,
}

/// Configuration for air-gapped hiding-ZK `DRGBLE1` (`Phi71LnpLiteZk`) fallback when the sender has
/// no live directory / EpochPIR mirror connection.
pub struct BleAirGapContext<'a> {
    pub ctx: &'a CuckooBleContext,
    pub directory_root: &'a BleDirectoryRoot,
    /// 32-byte note key `k_note` sealed via hiding `DRGBLE1` DA escrow.
    pub k_note: [u8; 32],
    /// 32-byte hiding note commitment blinding nonce `rho`.
    pub rho: [u8; 32],
    /// 32-byte encryption seed (OS CSPRNG in production).
    pub enc_seed: [u8; 32],
}

/// Unified end-to-end delivery output returned by [`UnifiedAddressResolver::resolve_and_seal`].
#[derive(Clone, Debug)]
pub enum SealedAddressDelivery {
    /// **Directory Hit (`DRGDISC2`, 0-cohort `2,126 B`):** Verified via 2-phase `EpochPIR` +
    /// `PetnameBook` pin guard and sealed under the recipient's `ML-KEM-1024` key (`dir_id`).
    DirectoryHitDrgDisc2 {
        resolved: ResolvedNameRecord,
        pinned_petname: Option<String>,
        envelope: NoteDiscoveryEnvelope,
        wire_bytes: Vec<u8>,
    },
    /// **Web / GitHub / Bluesky Miss:** verified cryptographic gap non-existence proof + a
    /// ciphertext sealed to the committee slot `tag`, assigned to `gate_condition`
    /// ([`GateCondition::PqtlsnDnsOrigin`]).
    WebMissGateSlot {
        domain: String,
        non_existence_proof: GapNonExistenceProof,
        gate_condition: GateCondition,
        tag: Tag,
        ciphertext: Vec<u8>,
    },
    /// **Air-Gapped Fallback (hiding `Phi71LnpLiteZk` `DRGBLE1`):** Zero sender directory query;
    /// `96 B` [`OnChainBleAnchor`] + hiding 3-path `LNP-Lite` [`DaEscrowReceipt`].
    AirGappedDrgBle1 {
        recipient_id: Vec<u8>,
        anchor: OnChainBleAnchor,
        ciphertext: CuckooBleCiphertext,
        receipt: DaEscrowReceipt,
    },
}

/// Online 2-phase `EpochPIR` resolution inputs for [`UnifiedAddressResolver::resolve_and_seal`].
pub struct OnlinePirResolution<'a> {
    pub client: &'a mut EpochPirClient,
    pub mirror: &'a EpochPirMirror,
    pub prestaged_gap: &'a BsgsPrestagedMasks,
    pub prestaged_record: &'a BsgsPrestagedMasks,
    pub trusted_root: &'a DirectoryRoot,
    /// Optional authorized reader `ML-KEM-1024` decapsulation key when resolving [`NamingScopeMode::ScopedPublic`].
    pub scoped_public_reader: Option<&'a [u8; MLKEM1024_DK_BYTES]>,
}

/// Unified DreggOS address resolver connecting:
/// `PetnameBook` (confusable refusal + monotonic pin advancement)
/// → 2-phase `BsgsSubringEngine` `EpochPIR`
/// → `DRGDISC2` on Hit (`2,126 B`) / a committee slot on Web/GitHub/Bluesky Miss /
///   hiding-`Phi71LnpLiteZk` `DRGBLE1` when air-gapped.
pub struct UnifiedAddressResolver;

impl UnifiedAddressResolver {
    /// Resolve `mode` (online via 2-phase `EpochPIR` when `online` is `Some`, or air-gapped via
    /// hiding `DRGBLE1` when `online` is `None`) and seal `note_plaintext` into the appropriate
    /// post-quantum delivery envelope.
    pub fn resolve_and_seal(
        petname_book: &mut PetnameBook,
        mode: &NamingScopeMode,
        note_plaintext: &[u8],
        online: Option<OnlinePirResolution<'_>>,
        web_miss: Option<WebMissSlot<'_>>,
        ble_airgap_fallback: Option<BleAirGapContext<'_>>,
    ) -> Result<SealedAddressDelivery, NamingError> {
        let Some(pir) = online else {
            // Air-gapped path: seal directly via hiding-ZK `DRGBLE1` with zero sender directory query.
            let ble = ble_airgap_fallback.ok_or(NamingError::DeliveryFallbackUnavailable(
                "air-gapped resolution requires BleAirGapContext",
            ))?;
            let recipient_id = mode.display_label().into_bytes();
            let (anchor, ciphertext, receipt) = DaIntermediatedBleEscrow::prove(
                ble.ctx,
                ble.directory_root,
                &recipient_id,
                &ble.k_note,
                &ble.rho,
                ble.enc_seed,
            )
            .map_err(NamingError::BleEscrowFailed)?;
            return Ok(SealedAddressDelivery::AirGappedDrgBle1 {
                recipient_id,
                anchor,
                ciphertext,
                receipt,
            });
        };

        let lookup = pir.client.lookup_mode(
            pir.mirror,
            pir.prestaged_gap,
            pir.prestaged_record,
            pir.trusted_root,
            mode,
            pir.scoped_public_reader,
        )?;

        match lookup {
            ObliviousLookupResult::Found(resolved) => {
                // Verify pin AND monotonically advance `min_record_seq` + `last_verified_epoch`.
                let pinned_petname = petname_book
                    .verify_resolved_mode_and_advance(mode, &resolved, pir.trusted_root.epoch)?
                    .map(|p| p.display_petname.clone());
                let envelope = seal_note_discovery(
                    &resolved.record.ek_mlkem1024,
                    &resolved.record.dir_id(),
                    note_plaintext,
                )
                .map_err(|e| NamingError::MalformedRecord(match e {
                    _ => "DRGDISC2 seal_note_discovery failed",
                }))?;
                let wire_bytes = envelope
                    .encode()
                    .map_err(|_| NamingError::MalformedRecord("DRGDISC2 encode failed"))?;
                Ok(SealedAddressDelivery::DirectoryHitDrgDisc2 {
                    resolved,
                    pinned_petname,
                    envelope,
                    wire_bytes,
                })
            }
            ObliviousLookupResult::NotFound(non_exist) => {
                verify_non_existence_proof(&non_exist, pir.trusted_root)?;
                if let NamingScopeMode::WebAttested { domain } = mode {
                    if is_web_miss_domain(domain) {
                        if let Some(miss) = web_miss {
                            let gate_condition = GateCondition::PqtlsnDnsOrigin {
                                domain_lc: domain.clone(),
                                well_known_path: miss.well_known_path.clone(),
                                seat_pins: miss.seat_pins.clone(),
                                trust_anchors: miss.trust_anchors.clone(),
                            };
                            if *miss.slot.gate_id() != gate_condition.gate_id() {
                                return Err(NamingError::DeliveryFallbackUnavailable(
                                    "the slot is assigned to another gate",
                                ));
                            }
                            let ciphertext =
                                miss.slot.seal(note_plaintext).map_err(NamingError::GateSealFailed)?;
                            return Ok(SealedAddressDelivery::WebMissGateSlot {
                                domain: domain.clone(),
                                non_existence_proof: non_exist,
                                gate_condition,
                                tag: miss.slot.tag(),
                                ciphertext,
                            });
                        }
                    }
                }
                if let Some(ble) = ble_airgap_fallback {
                    let recipient_id = mode.display_label().into_bytes();
                    let (anchor, ciphertext, receipt) = DaIntermediatedBleEscrow::prove(
                        ble.ctx,
                        ble.directory_root,
                        &recipient_id,
                        &ble.k_note,
                        &ble.rho,
                        ble.enc_seed,
                    )
                    .map_err(NamingError::BleEscrowFailed)?;
                    return Ok(SealedAddressDelivery::AirGappedDrgBle1 {
                        recipient_id,
                        anchor,
                        ciphertext,
                        receipt,
                    });
                }
                Err(NamingError::NameNotRegistered)
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------
// End-to-End Tests (1-Step Zero-Reveal ZK, SortedGapTree, L1 Forced Inclusion, EpochPIR, Petnames)
// ------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use dregg_onion::hornet::{ClientCircuit, RelayNode, HOPS, SURB_E2E_TAG_LEN};
    use panzk_passkey::prf_custody::FaceIdPrfCustody;

    fn test_onion_surb(seed_byte: u8) -> Vec<u8> {
        let base = 100u32 + (seed_byte as u32) * 10;
        let relays: [RelayNode; HOPS] = [
            RelayNode::new(base),
            RelayNode::new(base + 1),
            RelayNode::new(base + 2),
        ];
        let circuit = ClientCircuit::setup(&relays, base + 99, 1, 0, 100).expect("circuit");
        let (surb, _state) =
            circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 7, SURB_E2E_TAG_LEN + 64);
        let surb_bytes = surb.to_bytes();
        assert_eq!(surb_bytes.len(), AFFINE_SURB_LEN_1MAC);
        surb_bytes
    }

    fn test_custody(tag: u8) -> (FaceIdPrfCustody, [u8; 32], [u8; 32]) {
        let mut prf_secret = [0u8; 32];
        prf_secret[0] = tag;
        prf_secret[31] = tag.wrapping_mul(17).wrapping_add(3);
        let custody = FaceIdPrfCustody::from_prf_secret(prf_secret).expect("prf custody");
        let guardian_root = tshake32(&[b"TEST/GUARDIAN-POLICY", &[tag]]);
        let owner_auth_root = derive_owner_auth_root(custody.sk_spend(), &guardian_root);
        (custody, guardian_root, owner_auth_root)
    }

    fn make_record(custody: &FaceIdPrfCustody, seed: u8, lease_era: u64, record_seq: u64) -> NamingRecord {
        NamingRecord {
            ek_mlkem1024: *custody.mlkem1024_encapsulation_key(),
            pk_prf: custody.pk_prf(),
            onion_intro_surb: test_onion_surb(seed),
            onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: tshake32(&[b"TEST/CAP", &[seed]]),
            lease_era,
            record_seq,
            solana2: None,
        }
    }

    #[test]
    fn naming_gate_sequence_lease_and_replay() {
        let scope = [12; 32];
        let gate = GateCondition::AttestedEmail {
            email_lc: "bob@example.org".into(),
            attestor: [17; 32],
        };
        let (custody, guardian, owner) = test_custody(19);
        let mut record = make_record(&custody, 66, 100, 1);
        record.owner_cap_commit = guardian;
        let mut dir = ObliviousDirectory::new(scope, 8, 16).unwrap();
        let mut replay = dir.clone();
        let initial = dir.directory_root();
        assert_eq!(dir.next_gate_record_seq(&gate), Ok(0));
        assert_eq!(
            dir.register_gate_graduated(&gate, owner, &record, [1; 32]),
            Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 0,
                got: 1
            })
        );
        assert_eq!(dir.directory_root(), initial);
        record.record_seq = 0;
        let (slot, root) = dir
            .register_gate_graduated(&gate, owner, &record, [1; 32])
            .unwrap();
        let nonce = dir.entry_at_slot(slot).unwrap().sealed_record.nonce;
        assert_eq!(
            replay
                .replay_gate_graduated(&gate, owner, &record, [1; 32], nonce)
                .unwrap(),
            (slot, root)
        );
        assert_eq!(dir.next_gate_record_seq(&gate), Ok(1));
        assert_eq!(
            dir.register_gate_graduated(&gate, owner, &record, [1; 32]),
            Err(NamingError::FeeNullifierAlreadySpent)
        );
        for got in [0, 2, u64::MAX] {
            record.record_seq = got;
            assert_eq!(
                dir.register_gate_graduated(&gate, owner, &record, [2; 32]),
                Err(NamingError::ExpectedRecordSeqMismatch { expected: 1, got })
            );
        }
        record.record_seq = 1;
        record.lease_era = 99;
        assert_eq!(
            dir.register_gate_graduated(&gate, owner, &record, [2; 32]),
            Err(NamingError::LeaseEraRegression {
                previous: 100,
                got: 99
            })
        );
        assert_eq!(dir.directory_root(), root);
        for seq in 1..=2u64 {
            record.record_seq = seq;
            record.lease_era = 99 + seq;
            let nf = [seq as u8 + 1; 32];
            let (same, updated) = dir
                .register_gate_graduated(&gate, owner, &record, nf)
                .unwrap();
            assert_eq!(slot, same);
            let nonce = dir.entry_at_slot(same).unwrap().sealed_record.nonce;
            assert_eq!(
                replay
                    .replay_gate_graduated(&gate, owner, &record, nf, nonce)
                    .unwrap(),
                (slot, updated)
            );
            assert_eq!(
                replay.lookup_gate_graduated(&gate),
                Some((slot, owner, record.clone()))
            );
        }
        assert_eq!(dir.registered_count(), 1);
        dir.entries_by_slot.get_mut(&slot).unwrap().record_seq = u64::MAX;
        assert_eq!(
            dir.next_gate_record_seq(&gate),
            Err(NamingError::RecordSeqOverflow)
        );
    }

    /// `gate_id` is public: the seats sign it in every slot assignment and every release. From it alone an observer must find
    /// neither the graduated record's directory slot nor its contents.
    #[test]
    fn a_graduated_gate_is_not_read_from_its_public_gate_id() {
        let scope = [12; 32];
        let condition = GateCondition::PqtlsnGithubHandle {
            handle_lc: "alice-dev".into(),
            seat_pins: vec![[3; 32]],
            trust_anchors: vec![vec![0x30, 0x03, 0x02, 0x01, 0x00]],
        };
        let gate_id = condition.gate_id();
        let (custody, guardian, owner) = test_custody(23);
        let mut record = make_record(&custody, 67, 100, 0);
        record.owner_cap_commit = guardian;
        let mut dir = ObliviousDirectory::new(scope, 8, 16).unwrap();
        let (slot, _) = dir
            .register_gate_graduated(&condition, owner, &record, [5; 32])
            .unwrap();
        assert_eq!(
            dir.lookup_gate_graduated(&condition),
            Some((slot, owner, record.clone()))
        );

        let mut observer_name_key = [0u8; DIGEST_BYTES];
        tshake_into(&[b"DRGNAME/WIBE-GATE-KEY/v1", &gate_id], &mut observer_name_key);
        let mut observer_key = [0u8; 32];
        tshake_into(&[b"DRGNAME/WIBE-GATE-AEAD/v1", &gate_id], &mut observer_key);
        let entry = dir.entry_at_slot(slot).unwrap();
        let slot_found = entry.name_key == observer_name_key;
        let opened = entry.sealed_record.open_with_key(
            &entry.name_key,
            &observer_key,
            &scope,
            &entry.owner_auth_root,
            entry.lease_era,
            entry.record_seq,
        );
        assert!(
            !slot_found && opened.is_err(),
            "from gate_id alone: slot found {slot_found}, record opened {}",
            opened.is_ok()
        );
    }

    #[test]
    fn naming_bucket_parity() {
        let mut tree = SortedGapTree::new(8).unwrap();
        let mut names = (0..32u8)
            .map(|i| tshake50(&[b"gap/test", &[i]]))
            .collect::<Vec<_>>();
        names.extend([bucket_lo_digest(4, 3), bucket_hi_digest(4, 7)]);
        names.sort_by(cmp_digest50);
        tree.apply_batch(&names).unwrap();
        for bits in [1, 2, 4, 8, 16] {
            let count = 1usize << bits;
            let mut assigned = 0;
            for &leaf in tree.live_leaves() {
                let got = overlapping_buckets(&leaf, bits).unwrap();
                assigned += got.len();
                assert!(got.eq((0..count).filter(|&i| leaf_overlaps_bucket(&leaf, bits, i))));
            }
            assert!(assigned <= count + names.len());
            if bits == 16 {
                eprintln!(
                    "{} assignments versus {} overlap checks",
                    assigned,
                    count * tree.live_leaves().len()
                );
                continue;
            }
            let rows = gap_bucket_rows(&tree, bits).unwrap();
            for (p, actual) in rows.iter().enumerate() {
                let mut expected = vec![0u8; 4];
                let mut n = 0u32;
                for (i, &leaf) in tree.live_leaves().iter().enumerate() {
                    if leaf_overlaps_bucket(&leaf, bits, p) {
                        n += 1;
                        BucketGapItem {
                            slot_idx: i as u64,
                            leaf,
                            gap_merkle_path: tree.merkle_path(i as u64),
                        }
                        .encode_into(&mut expected);
                    }
                }
                expected[..4].copy_from_slice(&n.to_le_bytes());
                assert!(actual.len() >= expected.len());
                expected.resize(actual.len(), 0);
                assert_eq!(*actual, expected);
            }
        }
    }

    #[test]
    fn naming_scoped_reader_sidecar_authentication() {
        let (wallet, guardian, owner) = test_custody(31);
        let mut record = make_record(&wallet, 48, 100, 0);
        record.owner_cap_commit = guardian;
        let mut dir = ObliviousDirectory::new([9; 32], 8, 32).unwrap();
        let reader = mlkem1024::MlKem1024DecapsKey::keygen_from_seed(&[35; 32], &[36; 32]);
        let mode = NamingScopeMode::ScopedPublic {
            owner_root: [7; 32],
            label: "inbox".into(),
        };
        let (slot, ct) = dir
            .register_scoped_public(
                &[7; 32],
                "inbox",
                owner,
                reader.encapsulation_key(),
                &record,
                [8; 32],
            )
            .unwrap();
        let root = dir.finalize_epoch(11).unwrap();
        let entry = dir.entry_at_slot(slot).unwrap();
        let item = BucketGapItem {
            slot_idx: slot,
            leaf: dir.gap_tree().leaf(slot),
            gap_merkle_path: dir.gap_tree().merkle_path(slot),
        };
        let mut row = vec![1];
        row.extend(entry.to_bytes());
        for h in dir.record_merkle_path(slot) {
            row.extend(h);
        }
        let open = |bytes: &[u8]| {
            verify_and_open_record_row_for_mode(
                bytes,
                &root,
                &mode,
                &entry.name_key,
                item.clone(),
                Some(&reader.to_bytes()),
            )
        };
        assert!(open(&row).is_err());
        row.extend(ct);
        assert_eq!(open(&row).unwrap().record, record);
        *row.last_mut().unwrap() ^= 1;
        assert_eq!(open(&row), Err(NamingError::AeadAuthFailed));
    }

    fn make_signed_tx(
        name: &str,
        custody: &FaceIdPrfCustody,
        guardian_root: &[u8; 32],
        new_owner_auth_root: [u8; 32],
        scope: [u8; 32],
        record: &NamingRecord,
        fee_nonce: u64,
        action_kind: u64,
        backend: ZeroRevealProofBackend,
        rng: &mut XofRng,
    ) -> ZeroRevealTx {
        let expected_record_seq = if action_kind == ACTION_UPDATE {
            record.record_seq.saturating_sub(1)
        } else {
            0
        };
        let nonce = [fee_nonce as u8 ^ 0x3C; NAMING_AEAD_NONCE_BYTES];
        let sealed_record =
            SealedNamingRecord::seal_with_nonce(name, &scope, &new_owner_auth_root, record, nonce)
                .expect("seal record");
        let input = ZeroRevealWitnessInput {
            canonical_name: Zeroizing::new(name.as_bytes().to_vec()),
            sk_spend: Zeroizing::new(*custody.sk_spend()),
            guardian_policy_root: *guardian_root,
            directory_scope: scope,
            new_owner_auth_root,
            record_ct_digest: sealed_record.ct_digest(),
            fee_nonce,
            lease_era: record.lease_era,
            action_kind,
        };
        let (statement, proof) =
            prove_zero_reveal_action_with_rng(&input, backend, rng).expect("prove zero-reveal");
        ZeroRevealTx {
            statement,
            sealed_record,
            proof,
            expected_record_seq,
        }
    }

    #[test]
    fn slbc_pin_and_malformed_names_rejected_in_zk_circuit() {
        let circuit = oblivious_name_circuit().expect("pinned Lean SLBC loads");
        assert_eq!(circuit.num_words(), OBLIVIOUS_NAME_NUM_WORDS);
        assert_eq!(circuit.pub_io_len(), OBLIVIOUS_NAME_PUB_WORDS);

        let (custody, guardian_root, owner_root) = test_custody(11);
        let scope = [0x42u8; 32];
        let ct_dig = [0x77u8; 32];

        // 1. Valid canonical names satisfy all 1,993 Lean-emitted AND rows.
        for valid in [
            "abc",
            "alice",
            "bob-42",
            "a0-b1-c2-dregg-99",
            "a1234567890123456789012345678901234567890123456789012345678901z", // 63 B max
        ] {
            let inp = ZeroRevealWitnessInput {
                canonical_name: Zeroizing::new(valid.as_bytes().to_vec()),
                sk_spend: Zeroizing::new(*custody.sk_spend()),
                guardian_policy_root: guardian_root,
                directory_scope: scope,
                new_owner_auth_root: owner_root,
                record_ct_digest: ct_dig,
                fee_nonce: 1,
                lease_era: 10,
                action_kind: ACTION_REGISTER,
            };
            let (stmt, wit) = build_raw_witness_unchecked(&inp);
            circuit
                .check_witness(&stmt.to_pub_io(), &wit)
                .unwrap_or_else(|e| panic!("valid name '{valid}' failed circuit check: {e:?}"));
        }

        // 2. Malformed / uppercase / homograph / leading-hyphen / trailing-hyphen / too-short
        //    names are ALL rejected directly by the Lean-emitted SLBC circuit constraints.
        let bad_names: &[(&str, &[u8])] = &[
            ("uppercase", b"Alice"),
            ("cyrillic_homograph", "аlice".as_bytes()), // Cyrillic 'а' = 0xD0 0xB0
            ("leading_hyphen", b"-alice"),
            ("trailing_hyphen", b"alice-"),
            ("too_short_2", b"ab"),
            ("control_byte", b"ali\x07ce"),
            ("underscore", b"alice_1"),
            ("dot", b"alice.sol"),
            ("null_byte_interior", b"ali\x00ce"),
        ];
        for &(label, raw) in bad_names {
            assert!(
                validate_canonical_name(raw).is_err(),
                "validate_canonical_name should reject {label}"
            );
            let inp = ZeroRevealWitnessInput {
                canonical_name: Zeroizing::new(raw.to_vec()),
                sk_spend: Zeroizing::new(*custody.sk_spend()),
                guardian_policy_root: guardian_root,
                directory_scope: scope,
                new_owner_auth_root: owner_root,
                record_ct_digest: ct_dig,
                fee_nonce: 2,
                lease_era: 10,
                action_kind: ACTION_REGISTER,
            };
            let (stmt, wit) = build_raw_witness_unchecked(&inp);
            let res = circuit.check_witness(&stmt.to_pub_io(), &wit);
            assert!(
                res.is_err(),
                "SLBC circuit MUST reject malformed name {label}, but accepted!"
            );
        }
    }

    #[test]
    fn one_step_zero_reveal_register_update_both_backends_and_l1_forced_inclusion() {
        use std::time::Instant;
        let scope = tshake32(&[b"TEST/DIR-SCOPE/v1"]);
        let mut dir = ObliviousDirectory::new(scope, 10, 50).expect("genesis dir");
        let mut rng = XofRng::from_seed([0xA1; 32]);

        let (alice_c, alice_g, alice_owner) = test_custody(1);
        let (bob_c, bob_g, bob_owner) = test_custody(2);
        let (alice2_c, alice2_g, alice2_owner) = test_custody(3);

        // 1. 1-Step Zero-Reveal Register `"alice"` with `MicroVoleith(Qrom128)` (zero Reveal step.).
        let alice_rec0 = make_record(&alice_c, 10, 100, 0);
        let t0 = Instant::now();
        let tx_alice = make_signed_tx(
            "alice",
            &alice_c,
            &alice_g,
            alice_owner,
            scope,
            &alice_rec0,
            1001,
            ACTION_REGISTER,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Qrom128),
            &mut rng,
        );
        let mv_prove_ms = t0.elapsed().as_secs_f64() * 1e3;
        // Check zero cleartext `"alice"` bytes appear anywhere in the public tx.
        assert!(
            !tx_alice
                .sealed_record
                .ciphertext
                .windows(5)
                .any(|w| w == b"alice"),
            "cleartext name leaked in ciphertext"
        );
        // Tampered ciphertext substituted by a mempool MEV relayer MUST be rejected.
        let mut tampered_tx = tx_alice.clone();
        tampered_tx.sealed_record.ciphertext[0] ^= 0x01;
        assert_eq!(
            dir.apply_tx(&tampered_tx),
            Err(NamingError::CiphertextDigestMismatch)
        );
        // Tampered lease_era in public statement MUST be rejected by action_digest + ZK verifier.
        let mut tampered_stmt_tx = tx_alice.clone();
        tampered_stmt_tx.statement.lease_era += 1;
        assert!(dir.apply_tx(&tampered_stmt_tx).is_err());

        let t1 = Instant::now();
        let slot_alice = dir.apply_tx(&tx_alice).expect("register alice");
        let mv_verify_ms = t1.elapsed().as_secs_f64() * 1e3;
        assert_eq!(slot_alice, 1);

        // 2. Duplicate registration of `"alice"` (even with fresh fee_nonce & different owner) fails.
        let dup_tx = make_signed_tx(
            "alice",
            &bob_c,
            &bob_g,
            bob_owner,
            scope,
            &make_record(&bob_c, 20, 100, 0),
            1002,
            ACTION_REGISTER,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        assert_eq!(dir.apply_tx(&dup_tx), Err(NamingError::NameAlreadyRegistered));

        // 3. 1-Step Zero-Reveal Register `"bob-42"` with hiding `UniformPlan(Standard128)` (QROM-128).
        let bob_rec0 = make_record(&bob_c, 21, 100, 0);
        let t2 = Instant::now();
        let tx_bob = make_signed_tx(
            "bob-42",
            &bob_c,
            &bob_g,
            bob_owner,
            scope,
            &bob_rec0,
            2001,
            ACTION_REGISTER,
            ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128),
            &mut rng,
        );
        let up_prove_ms = t2.elapsed().as_secs_f64() * 1e3;
        let t3 = Instant::now();
        let slot_bob = dir.apply_tx(&tx_bob).expect("register bob-42 via UniformPlan");
        let up_verify_ms = t3.elapsed().as_secs_f64() * 1e3;
        assert_eq!(slot_bob, 2);
        eprintln!(
            "[1-Step Zero-Reveal ZK] MicroVoleith(Qrom128): {} B prove={mv_prove_ms:.1}ms verify={mv_verify_ms:.1}ms | UniformPlan(Standard128/Qrom128): {} B prove={up_prove_ms:.1}ms verify={up_verify_ms:.1}ms",
            tx_alice.proof.byte_len(),
            tx_bob.proof.byte_len(),
        );

        // 4. Unauthorized update by Bob trying to hijack Alice's name fails.
        let hijack_tx = make_signed_tx(
            "alice",
            &bob_c,
            &bob_g,
            bob_owner,
            scope,
            &make_record(&bob_c, 22, 101, 1),
            2002,
            ACTION_UPDATE,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        assert_eq!(dir.apply_tx(&hijack_tx), Err(NamingError::OwnerAuthMismatch));

        // 5. Authorized unlinkable update + owner rotation by Alice (`alice_owner -> alice2_owner`).
        let alice_rec1 = make_record(&alice2_c, 30, 105, 1);
        let upd_tx = make_signed_tx(
            "alice",
            &alice_c,
            &alice_g,
            alice2_owner,
            scope,
            &alice_rec1,
            1003,
            ACTION_UPDATE,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        assert_eq!(dir.apply_tx(&upd_tx).expect("update alice"), slot_alice);
        assert_eq!(
            dir.entry_at_slot(slot_alice).unwrap().owner_auth_root,
            alice2_owner
        );
        assert_eq!(dir.entry_at_slot(slot_alice).unwrap().record_seq, 1);
        // Replay of the exact same update tx is rejected via spent fee_nullifier.
        assert_eq!(
            dir.apply_tx(&upd_tx),
            Err(NamingError::FeeNullifierAlreadySpent)
        );

        // 6. L1 Forced-Inclusion Anti-Censorship: Charlie posts directly to L1 forced box.
        let (charlie_c, charlie_g, charlie_owner) = test_custody(4);
        let charlie_rec = make_record(&charlie_c, 40, 120, 0);
        let tx_charlie = make_signed_tx(
            "charlie",
            &charlie_c,
            &charlie_g,
            charlie_owner,
            scope,
            &charlie_rec,
            3001,
            ACTION_REGISTER,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        let deadline = dir.enqueue_forced(tx_charlie).expect("enqueue forced");
        assert_eq!(deadline, 50);

        // Malicious coordinator trying to skip Charlie and finalize at slot 50 is REJECTED.
        assert!(matches!(
            dir.finalize_epoch(50),
            Err(NamingError::ForcedInclusionOverdue { .. })
        ));
        // Permissionless L1 drain includes Charlie without any coordinator.
        let outcome = dir.drain_forced_one().expect("drain forced");
        assert!(matches!(
            outcome,
            ForcedDrainOutcome::Included {
                slot_idx: 3,
                action_kind: ACTION_REGISTER,
                ..
            }
        ));
        assert_eq!(dir.forced_box_len(), 0);
        // Now epoch finalization succeeds.
        let root = dir.finalize_epoch(50).expect("finalize after drain");
        assert_eq!(root.epoch, 1);
        assert_eq!(root.current_slot, 50);
        // Ensure new owner (`alice2_c`) can also issue a further update cleanly.
        let alice_rec2 = make_record(&alice2_c, 31, 106, 2);
        let upd2_tx = make_signed_tx(
            "alice",
            &alice2_c,
            &alice2_g,
            alice2_owner,
            scope,
            &alice_rec2,
            1004,
            ACTION_UPDATE,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        assert_eq!(dir.apply_tx(&upd2_tx).expect("update by rotated owner"), slot_alice);
    }

    #[test]
    fn bsgs_subring_epoch_pir_verified_lookup_nonexistence_and_tamper_refusal() {
        let scope = tshake32(&[b"TEST/PIR-SCOPE/v1"]);
        let mut dir = ObliviousDirectory::new(scope, 10, 50).expect("genesis dir");
        let mut rng = XofRng::from_seed([0xB2; 32]);

        let (alice_c, alice_g, alice_owner) = test_custody(10);
        let (bob_c, bob_g, bob_owner) = test_custody(11);
        let alice_rec = make_record(&alice_c, 50, 200, 0);
        let bob_rec = make_record(&bob_c, 51, 200, 0);

        let tx_a = make_signed_tx(
            "alice",
            &alice_c,
            &alice_g,
            alice_owner,
            scope,
            &alice_rec,
            5001,
            ACTION_REGISTER,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        let tx_b = make_signed_tx(
            "bob-node",
            &bob_c,
            &bob_g,
            bob_owner,
            scope,
            &bob_rec,
            5002,
            ACTION_REGISTER,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        dir.apply_tx(&tx_a).expect("reg alice");
        dir.apply_tx(&tx_b).expect("reg bob-node");
        let trusted_root = dir.finalize_epoch(10).expect("finalize");

        // Compile REAL production `Everyday80` `BsgsSubringEngine` 2-Phase EpochPIR mirror.
        use std::time::Instant;
        let pir_cfg = BsgsSubringConfig::everyday80();
        assert!(pir_cfg.is_production());
        let crs = tshake32(&[b"TEST/PIR-CRS/v1"]);
        let entropy = SeedSource::FixedForBenchmark(b"oblivious-naming-pir-e2e-v1");
        let t_compile = Instant::now();
        let mirror = EpochPirMirror::compile_snapshot_for_testing(&dir, pir_cfg, 4, crs, &entropy)
            .expect("compile BsgsSubringEngine EpochPIR mirror");
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1e3;

        let mut client = EpochPirClient::new_for_testing(pir_cfg, crs, &entropy).expect("PIR client");
        let t_stage = Instant::now();
        let (pre_gap, pre_rec) = mirror.prestage_client(&client).expect("prestage ksk");
        let stage_ms = t_stage.elapsed().as_secs_f64() * 1e3;

        // 1. Oblivious lookup of registered `"alice"` -> verified inclusion + AEAD decrypt.
        let t_lk = Instant::now();
        let res_alice = client
            .lookup_name(&mirror, &pre_gap, &pre_rec, &trusted_root, "alice")
            .expect("PIR lookup alice");
        let lookup_ms = t_lk.elapsed().as_secs_f64() * 1e3;
        eprintln!(
            "[BsgsSubringEngine Everyday80 2-Phase EpochPIR] buckets=16 gap_row={}B rec_row={}B compile={compile_ms:.1}ms prestage={stage_ms:.1}ms lookup(2-phase)={lookup_ms:.1}ms",
            mirror.gap_row_bytes,
            mirror.record_row_bytes,
        );
        let resolved_alice = match res_alice {
            ObliviousLookupResult::Found(r) => r,
            ObliviousLookupResult::NotFound(_) => panic!("alice must be found"),
        };
        assert_eq!(resolved_alice.owner_auth_root, alice_owner);
        assert_eq!(resolved_alice.record, alice_rec);
        assert_eq!(resolved_alice.record.dir_id(), alice_rec.dir_id());
        assert_eq!(client.sk_reads(), 2);

        // 2. Oblivious lookup of registered `"bob-node"` -> verified inclusion.
        let res_bob = client
            .lookup_name(&mirror, &pre_gap, &pre_rec, &trusted_root, "bob-node")
            .expect("PIR lookup bob-node");
        let resolved_bob = match res_bob {
            ObliviousLookupResult::Found(r) => r,
            ObliviousLookupResult::NotFound(_) => panic!("bob-node must be found"),
        };
        assert_eq!(resolved_bob.record, bob_rec);
        assert_eq!(client.sk_reads(), 4);

        // 3. Oblivious lookup of UNREGISTERED `"satoshi"` -> cryptographic gap non-existence proof.
        let res_miss = client
            .lookup_name(&mirror, &pre_gap, &pre_rec, &trusted_root, "satoshi")
            .expect("PIR lookup satoshi");
        let non_exist = match res_miss {
            ObliviousLookupResult::NotFound(p) => p,
            ObliviousLookupResult::Found(_) => panic!("satoshi must not exist"),
        };
        verify_non_existence_proof(&non_exist, &trusted_root)
            .expect("independent gap non-existence verification succeeds");
        assert_eq!(client.sk_reads(), 6); // constant 2-phase traffic even on miss!

        // 4. Lying mirror spoofing non-existence for registered `"alice"` is CAUGHT by gap check.
        let spoof_proof = GapNonExistenceProof {
            name_key: derive_name_key("alice").unwrap(),
            slot_idx: non_exist.slot_idx,
            gap_leaf: non_exist.gap_leaf,
            gap_merkle_path: non_exist.gap_merkle_path.clone(),
        };
        assert!(matches!(
            verify_non_existence_proof(&spoof_proof, &trusted_root),
            Err(NamingError::LyingMirror(_))
        ));

        // 5. Wrong-name AEAD key cannot decrypt Alice's ciphertext (zero zone scraping.).
        let alice_entry = dir.entry_at_slot(resolved_alice.slot_idx).unwrap();
        assert_eq!(
            alice_entry.sealed_record.open(
                "bob-node",
                &scope,
                &alice_entry.owner_auth_root,
                alice_entry.lease_era,
                alice_entry.record_seq
            ),
            Err(NamingError::AeadAuthFailed)
        );

        // 6. Tampered PIR response is caught by the pre-decrypt 3-probe sketch with 0 extra sk_reads.
        let sk_before = client.sk_reads();
        let tamper = |resp: &mut BsgsSubringResponse| {
            resp.b_star[0] = (resp.b_star[0] + 1) % dark_pouw::stream_reinspire::Q_STREAM;
        };
        let tamper_res = client.lookup_name_with_tamper(
            &mirror,
            &pre_gap,
            &pre_rec,
            &trusted_root,
            "alice",
            Some(&tamper),
        );
        assert!(matches!(
            tamper_res,
            Err(NamingError::PirSketchRejected(StreamReject::Direct))
        ));
        assert_eq!(
            client.sk_reads(),
            sk_before,
            "pre-decrypt sketch MUST reject without reading secret key!"
        );

        // 7. Sprague–Miller Petname Book: pin Alice, refuse confusable lookalikes, catch owner swap.
        let mut book = PetnameBook::new();
        book.pin_from_resolved("Alice (Work)", &resolved_alice)
            .expect("pin alice");
        assert_eq!(
            book.verify_resolved("alice", &resolved_alice)
                .expect("verified pin")
                .unwrap()
                .display_petname,
            "Alice (Work)"
        );
        // Confusable lookalikes MUST be refused:
        for lookalike in [
            "alice work",
            "ALICE-WORK",
            "a1ice work",         // '1' -> 'i'
            "аlice (work)",       // Cyrillic 'а'
            "alice\u{200B} work", // zero-width space
            "alice\u{202E} work", // bidi override
        ] {
            let res = book.pin_petname(lookalike, bob_owner, resolved_bob.name_key, None, 0);
            assert!(res.is_err(), "PetnameBook MUST refuse lookalike '{lookalike}'");
        }
        // Duplicate owner_auth_root MUST be refused even with distinct petname:
        assert!(matches!(
            book.pin_petname("Totally Different", alice_owner, resolved_bob.name_key, None, 0),
            Err(PetnameError::DuplicateOwnerAuthRoot { .. })
        ));
        // Unexpected owner_auth_root swap on pinned `"alice"` triggers PinnedOwnerMismatch.
        let mut swapped = resolved_alice.clone();
        swapped.owner_auth_root = bob_owner;
        assert!(matches!(
            book.verify_resolved("alice", &swapped),
            Err(PetnameError::PinnedOwnerMismatch { .. })
        ));
        // Explicit user-confirmed rotation updates pin cleanly:
        book.confirm_owner_rotation("Alice (Work)", bob_owner, 1)
            .expect("confirm rotation");
        swapped.record.record_seq = 1;
        assert!(book.verify_resolved("alice", &swapped).is_ok());
    }

    /// Register `alice`, with her addresses on a Solana² ledger, and look her up as somebody who has the root and gets only bytes.
    #[test]
    fn a_name_is_looked_up_over_bytes_alone() {
        use std::time::Instant;
        let scope = tshake32(&[b"TEST/REMOTE/v1"]);
        let (alice_c, alice_g, alice_owner) = test_custody(41);
        let wallet = dsig_realcrypto::mlkem_diversified::Wallet::from_seed(&[3; 32], &alice_c.pk_prf());
        let address = wallet.address(&wallet.index(&7u64.to_le_bytes()));
        let ends = Solana2Endpoints { account: [0xA1; 32], solana: [0xB2; 32], payment_index: address.index() };
        let record = NamingRecord {
            ek_mlkem1024: address.ek().try_into().unwrap(),
            onion_intro_surb: vec![],
            solana2: Some(ends),
            ..make_record(&alice_c, 50, 0, 0)
        };
        assert_eq!(record.payment_address().unwrap().0, address.0);
        let mut dir = ObliviousDirectory::new(scope, 20, 50).unwrap();
        let mut rng = XofRng::from_seed([0xE5; 32]);
        let tx = make_signed_tx("alice", &alice_c, &alice_g, alice_owner, scope, &record, 1, ACTION_REGISTER, ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Qrom128), &mut rng);
        // A transaction is its bytes, and one with other bytes is none.
        let wire = tx.to_bytes();
        let back = ZeroRevealTx::from_bytes(&wire).unwrap();
        assert!(ZeroRevealTx::from_bytes(&wire[..wire.len() - 1]).is_none());
        assert!(ZeroRevealTx::from_bytes(&[&wire[..], &[0]].concat()).is_none());
        dir.apply_tx(&back).unwrap();
        dir.enqueue_forced(tx.clone()).unwrap();
        // So is a directory, with what waits in it.
        let kept = dir.to_bytes().unwrap();
        let again = ObliviousDirectory::from_bytes(&kept).unwrap();
        assert_eq!((again.directory_root(), again.to_bytes().unwrap()), (dir.directory_root(), kept));
        // What waits is in the root, and not in what readers are given.
        let root = dir.finalize_epoch(9).unwrap();
        assert_eq!(DirectoryRoot::from_bytes(&root.to_bytes()), Some(root));

        // All of it at once.
        let published = dir.published();
        let whole = WholeDirectory::read(&published, &root).unwrap();
        let ObliviousLookupResult::Found(found) = whole.lookup("alice").unwrap() else { panic!("alice is there") };
        assert_eq!((found.record.solana2, found.owner_auth_root), (Some(ends), alice_owner));
        assert!(matches!(whole.lookup("nobody").unwrap(), ObliviousLookupResult::NotFound(_)));
        let mut other = published.clone();
        *other.last_mut().unwrap() ^= 1;
        assert!(WholeDirectory::read(&other, &root).is_err(), "a record that is not under the root");

        // And by private queries.
        let t = Instant::now();
        let server = remote::Server::new(whole.directory(), &root).unwrap();
        let compiled = t.elapsed();
        let described = server.describe();
        let tables = remote::Tables::from_bytes(&described, &root).unwrap();
        let t = Instant::now();
        let mut reader = remote::Reader::new(&scope, &[0x77; 32]).unwrap();
        let (made, key) = (t.elapsed(), reader.key());
        assert_eq!(key.len(), remote::KEY_BYTES);
        let t = Instant::now();
        let staged = server.stage(&remote::ReaderKey::from_bytes(&key).unwrap()).unwrap();
        let stage = t.elapsed();
        let mut lengths = vec![];
        for (name, there) in [("alice", true), ("nobody", false)] {
            let t = Instant::now();
            let (q, p) = reader.begin(&tables, name).unwrap();
            let a = server.answer(&staged, 0, &q).unwrap();
            let (q2, h) = reader.record(&tables, p, &a).unwrap();
            let a2 = server.answer(&staged, 1, &q2).unwrap();
            let r = reader.finish(&tables, h, &a2).unwrap();
            assert_eq!(matches!(&r, ObliviousLookupResult::Found(r) if r.record == record), there, "{name}");
            if let ObliviousLookupResult::NotFound(gap) = &r {
                verify_non_existence_proof(gap, &root).unwrap();
            }
            lengths.push([q.len(), a.len(), q2.len(), a2.len()]);
            eprintln!("lookup of {name}: {:?} in {:?}", lengths.last().unwrap(), t.elapsed());
        }
        assert_eq!(lengths[0], lengths[1], "a name that is there and one that is not look the same");
        eprintln!("tx {} B, whole {} B, tables {} B compiled in {compiled:?}, key {} B made in {made:?}, staged in {stage:?}", wire.len(), published.len(), described.len(), key.len());

        // After a reply that does not check there is still a second query, and then no other lookup with these keys.
        let (q, p) = reader.begin(&tables, "alice").unwrap();
        let mut a = server.answer(&staged, 0, &q).unwrap();
        a.iter_mut().take(4096).for_each(|b| *b ^= 0x55);
        *a.last_mut().unwrap() = 0;
        if let Ok((q2, h)) = reader.record(&tables, p, &a) {
            assert_eq!(q2.len(), lengths[0][2]);
            let a2 = server.answer(&staged, 1, &q2).unwrap();
            assert!(reader.finish(&tables, h, &a2).is_err());
        } else {
            panic!("the second query is made whatever came of the first");
        }
        assert!(!reader.is_good() && reader.begin(&tables, "alice").is_err());
    }

    #[test]
    fn bsgs_subring_standard128_epoch_pir_and_fast128_microvoleith_roundtrip() {
        use std::time::Instant;
        let scope = tshake32(&[b"TEST/STD128-SCOPE/v1"]);
        let mut dir = ObliviousDirectory::new(scope, 10, 50).expect("genesis dir");
        let mut rng = XofRng::from_seed([0xC3; 32]);

        let (ember_c, ember_g, ember_owner) = test_custody(25);
        let ember_rec = make_record(&ember_c, 77, 300, 0);
        let t0 = Instant::now();
        let tx = make_signed_tx(
            "ember-node-1",
            &ember_c,
            &ember_g,
            ember_owner,
            scope,
            &ember_rec,
            7001,
            ACTION_REGISTER,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        let fast_prove_ms = t0.elapsed().as_secs_f64() * 1e3;
        let t1 = Instant::now();
        dir.apply_tx(&tx).expect("register ember-node-1");
        let fast_verify_ms = t1.elapsed().as_secs_f64() * 1e3;
        let trusted_root = dir.finalize_epoch(5).expect("finalize");

        // Full 128-bit post-quantum RLWE `Standard128` (`n = 4096, d_feat = 32, T = 128`) EpochPIR.
        let pir_cfg = BsgsSubringConfig::standard128();
        assert!(pir_cfg.is_production());
        let crs = tshake32(&[b"TEST/STD128-PIR-CRS/v1"]);
        let entropy = SeedSource::FixedForBenchmark(b"oblivious-naming-std128-pir-v1");
        let t_c = Instant::now();
        let mirror = EpochPirMirror::compile_snapshot_for_testing(&dir, pir_cfg, 3, crs, &entropy)
            .expect("compile Standard128 EpochPIR mirror");
        let compile_ms = t_c.elapsed().as_secs_f64() * 1e3;

        let mut client = EpochPirClient::new_for_testing(pir_cfg, crs, &entropy).expect("Standard128 client");
        let t_s = Instant::now();
        let (pre_gap, pre_rec) = mirror.prestage_client(&client).expect("prestage Standard128 ksk");
        let stage_ms = t_s.elapsed().as_secs_f64() * 1e3;

        let t_l = Instant::now();
        let found = client
            .lookup_name(&mirror, &pre_gap, &pre_rec, &trusted_root, "ember-node-1")
            .expect("Standard128 PIR lookup");
        let lookup_ms = t_l.elapsed().as_secs_f64() * 1e3;
        match found {
            ObliviousLookupResult::Found(r) => {
                assert_eq!(r.record, ember_rec);
                assert_eq!(r.owner_auth_root, ember_owner);
            }
            ObliviousLookupResult::NotFound(_) => panic!("ember-node-1 must be found"),
        }
        let miss = client
            .lookup_name(&mirror, &pre_gap, &pre_rec, &trusted_root, "unregistered-99")
            .expect("Standard128 PIR miss lookup");
        match miss {
            ObliviousLookupResult::NotFound(p) => {
                verify_non_existence_proof(&p, &trusted_root).expect("Standard128 gap proof");
            }
            ObliviousLookupResult::Found(_) => panic!("unregistered-99 must not exist"),
        }
        eprintln!(
            "[MicroVoleith(Fast128)] {} B prove={fast_prove_ms:.1}ms verify={fast_verify_ms:.1}ms | [BsgsSubringEngine Standard128 (n=4096, T=128)] buckets=8 compile={compile_ms:.1}ms prestage={stage_ms:.1}ms lookup(2-phase)={lookup_ms:.1}ms",
            tx.proof.byte_len(),
        );
    }

    #[test]
    fn closes_w5_09_m1_h5_h6_h10_m2_m3_m4_adversarial_checks() {
        let scope = tshake32(&[b"TEST/HARDEN-W5-09/v1"]);
        let mut dir = ObliviousDirectory::new(scope, 10, 50).expect("dir");
        let mut rng = XofRng::from_seed([0xD4; 32]);
        let (alice_c, alice_g, alice_owner) = test_custody(31);

        // M1: Dual-MAC 276 B SURB fits cleanly inside `RECORD_PLAINTEXT_BYTES = 2_048`.
        let relays: [RelayNode; HOPS] = [RelayNode::new(301), RelayNode::new(302), RelayNode::new(303)];
        let circuit = ClientCircuit::setup(&relays, 399, 1, 0, 100).expect("circuit");
        let (surb2, _) =
            circuit.build_affine_surb_envelope(AffineSurbMode::DualMac, 9, SURB_E2E_TAG_LEN + 64);
        let surb2_bytes = surb2.to_bytes();
        assert_eq!(surb2_bytes.len(), AFFINE_SURB_LEN_2MAC);
        let dual_rec = NamingRecord {
            ek_mlkem1024: *alice_c.mlkem1024_encapsulation_key(),
            pk_prf: alice_c.pk_prf(),
            onion_intro_surb: surb2_bytes,
            onion_surb_mode: AffineSurbMode::DualMac,
            owner_cap_commit: alice_g,
            lease_era: 50,
            record_seq: 0,
            solana2: None,
        };
        let encoded = dual_rec.encode_padded().expect("M1: DualMac 276 B SURB must fit in 2048 B");
        assert_eq!(NamingRecord::decode_padded(&encoded).expect("decode DualMac"), dual_rec);

        // Malformed ciphertext lengths (0, 2047, 2049) rejected BEFORE proof verify / mutation.
        let tx_ok = make_signed_tx(
            "dualmac-user",
            &alice_c,
            &alice_g,
            alice_owner,
            scope,
            &dual_rec,
            9001,
            ACTION_REGISTER,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        for bad_len in [0usize, RECORD_PLAINTEXT_BYTES - 1, RECORD_PLAINTEXT_BYTES + 1] {
            let mut bad_tx = tx_ok.clone();
            bad_tx.sealed_record.ciphertext = vec![0xAA; bad_len];
            assert!(
                matches!(dir.apply_tx(&bad_tx), Err(NamingError::MalformedRecord(_))),
                "H5: apply_tx MUST reject ciphertext length {bad_len}"
            );
            assert!(
                matches!(dir.enqueue_forced(bad_tx), Err(NamingError::MalformedRecord(_))),
                "H5: enqueue_forced MUST reject ciphertext length {bad_len}"
            );
        }
        assert_eq!(dir.registered_count(), 0);

        // M2: Wrong expected_record_seq rejected on BOTH register (`!= 0`) and update (`!= old_seq`).
        let mut bad_reg_seq = tx_ok.clone();
        bad_reg_seq.expected_record_seq = 1;
        assert_eq!(
            dir.apply_tx(&bad_reg_seq),
            Err(NamingError::ExpectedRecordSeqMismatch { expected: 0, got: 1 })
        );
        let slot = dir.apply_tx(&tx_ok).expect("valid DualMac register");

        let mut upd_rec1 = dual_rec.clone();
        upd_rec1.record_seq = 1;
        let mut bad_upd = make_signed_tx(
            "dualmac-user",
            &alice_c,
            &alice_g,
            alice_owner,
            scope,
            &upd_rec1,
            9002,
            ACTION_UPDATE,
            ZeroRevealProofBackend::MicroVoleith(MicroVoleithProfile::Fast128),
            &mut rng,
        );
        bad_upd.expected_record_seq = 5;
        assert_eq!(
            dir.apply_tx(&bad_upd),
            Err(NamingError::ExpectedRecordSeqMismatch { expected: 0, got: 5 })
        );
        bad_upd.expected_record_seq = 0;
        assert_eq!(dir.apply_tx(&bad_upd).expect("valid CAS update"), slot);
        assert_eq!(dir.entry_at_slot(slot).unwrap().record_seq, 1);

        // H6: Production `EpochPirMirror::compile_snapshot` & `EpochPirClient::new` MUST reject
        //     `FixedForBenchmark` AND non-production ring configs.
        let crs = tshake32(&[b"TEST/H6-CRS"]);
        let bench_ent = SeedSource::FixedForBenchmark(b"forbidden-in-prod");
        let prod_cfg = BsgsSubringConfig::everyday80();
        assert!(matches!(
            EpochPirMirror::compile_snapshot(&dir, prod_cfg, 3, crs, &bench_ent),
            Err(NamingError::PirConfig(_))
        ));
        assert!(matches!(
            EpochPirClient::new(prod_cfg, crs, &bench_ent),
            Err(NamingError::PirConfig(_))
        ));
        let mut toy_cfg = prod_cfg;
        toy_cfg.n = 64; // non-production insecure ring
        assert!(!toy_cfg.is_production());
        assert!(matches!(
            EpochPirMirror::compile_snapshot(&dir, toy_cfg, 3, crs, &SeedSource::OsEntropy),
            Err(NamingError::PirConfig(_))
        ));
        assert!(matches!(
            EpochPirClient::new(toy_cfg, crs, &SeedSource::OsEntropy),
            Err(NamingError::PirConfig(_))
        ));

        // M4: `'|'` and fullwidth `'｜'` map to `'i'` BEFORE punctuation stripping.
        assert_eq!(petname_confusable_skeleton("a|ice").unwrap(), "aiice");
        assert_eq!(petname_confusable_skeleton("alice").unwrap(), "aiice");
        assert_eq!(petname_confusable_skeleton("ａ｜ｉｃｅ").unwrap(), "aiice");

        // M3: `PetnameBook::verify_resolved_and_advance` advances `min_record_seq` & `last_verified_epoch`
        //     monotonically and rejects subsequent seq OR epoch rollbacks.
        let mut book = PetnameBook::new();
        let nk = derive_name_key("dualmac-user").unwrap();
        let mk_res = |seq: u64| {
            let mut r = dual_rec.clone();
            r.record_seq = seq;
            ResolvedNameRecord {
                canonical_name: "dualmac-user".into(),
                namespace: NameNamespace::GlobalHandle,
                name_key: nk,
                slot_idx: slot,
                owner_auth_root: alice_owner,
                record: r,
                gap_leaf: GapLeaf { lo: nk, hi: KEY_MAX },
                gap_merkle_path: vec![],
                record_merkle_path: vec![],
            }
        };
        let res0 = mk_res(0);
        book.pin_from_resolved("Alice", &res0).unwrap();
        // Confusable `a|ice` and fullwidth `ａ｜ｉｃｅ` MUST be refused.
        assert!(book.pin_petname("a|ice", [0x11; 32], [0x22; 50], None, 0).is_err());
        assert!(book.pin_petname("ａ｜ｉｃｅ", [0x11; 32], [0x22; 50], None, 0).is_err());
        // Advance to seq=2 at epoch=5
        let res2 = mk_res(2);
        let pinned = book.verify_resolved_and_advance("dualmac-user", &res2, 5).unwrap().unwrap();
        assert_eq!(pinned.min_record_seq, 2);
        assert_eq!(pinned.last_verified_epoch, 5);
        // Exercise both rollback checks after a restart with a separately pinned head.
        let (saved, head) = book.snapshot().unwrap();
        drop(book);
        let mut book = PetnameBook::restore(&saved, head).unwrap();
        // Rollback to seq=1 at epoch=6 MUST be rejected.
        assert!(matches!(
            book.verify_resolved_and_advance("dualmac-user", &mk_res(1), 6),
            Err(PetnameError::RecordSequenceRollback { min_seq: 2, got_seq: 1, .. })
        ));
        // Rollback to epoch=4 at seq=2 MUST be rejected.
        assert!(matches!(
            book.verify_resolved_and_advance("dualmac-user", &res2, 4),
            Err(PetnameError::EpochRollback { min_epoch: 5, got_epoch: 4, .. })
        ));
    }

    #[test]
    fn four_pki_modes_and_unified_address_resolver_hit_webmiss_airgap() {
        use dsig_dark_coord::cuckoo_module_ble::{
            CuckooBleContext, CuckooBleCurator, DaIntermediatedBleEscrow,
            decrypt_local as ble_decrypt_local, keygen_with_seed as ble_keygen,
        };
        use dsig_dark_coord::gate_slot::{GateSeat, Kind, Master, Slot};
        use dsig_dark_coord::pq_adaptor_sig::{PqAdaptorParams, PqSecretKey};
        use dsig_dark_coord::sec_gated_release::SecGatedProfile;

        let scope = tshake32(&[b"TEST/4MODE-UNIFIED/v1"]);
        let mut dir = ObliviousDirectory::new(scope, 8, 50).expect("dir");
        let (alice_c, _alice_g, alice_owner) = test_custody(41);
        let (bob_c, _bob_g, bob_owner) = test_custody(42);

        // Mode 1 (`ScopedSecret`): Alice's 256-bit secret salt + label `"alice"`.
        let salt = tshake32(&[b"ALICE/256B-SECRET-SALT"]);
        let mode_secret = NamingScopeMode::ScopedSecret {
            secret_salt: salt,
            label: "alice".into(),
        };
        assert!(mode_secret.has_offline_dictionary_resistance());
        assert!(!NamingScopeMode::GlobalHandle { handle: "alice".into() }.has_offline_dictionary_resistance());
        let alice_rec = make_record(&alice_c, 61, 100, 0);
        dir.register_scoped_secret(&salt, "alice", alice_owner, &alice_rec, [0x11; 32])
            .expect("register ScopedSecret");
        // All-zero salt MUST be refused.
        assert!(dir
            .register_scoped_secret(&[0u8; 32], "alice", alice_owner, &alice_rec, [0x12; 32])
            .is_err());

        // Mode 2 (`ScopedPublic`): SDSI relative namespace sealed under reader's ML-KEM-1024 key.
        let reader_kp = mlkem1024::MlKem1024DecapsKey::keygen_from_seed(&[0x55; 32], &[0x56; 32]);
        let reader_ek = *reader_kp.encapsulation_key();
        let reader_dk = reader_kp.to_bytes();
        let wrong_kp = mlkem1024::MlKem1024DecapsKey::keygen_from_seed(&[0x66; 32], &[0x67; 32]);
        let wrong_dk = wrong_kp.to_bytes();
        let mode_sdsi = NamingScopeMode::ScopedPublic {
            owner_root: alice_owner,
            label: "inbox".into(),
        };
        let bob_rec = make_record(&bob_c, 62, 100, 0);
        let (sdsi_slot, sdsi_kem_ct) = dir
            .register_scoped_public(
                &alice_owner,
                "inbox",
                bob_owner,
                &reader_ek,
                &bob_rec,
                [0x22; 32],
            )
            .expect("register ScopedPublic");
        assert_eq!(dir.scoped_public_kem_ct(sdsi_slot), Some(&sdsi_kem_ct));

        // Mode 3 (`WebAttested`): `alice.test` serves its owner root at `/.well-known/dregg.json`,
        // notarized by one pqtlsn seat (the `web-owner` fixture). The record's `pk_prf` and
        // `owner_cap_commit` are the ones whose `compute_owner_root` the page states.
        let (web_c, _, _) = test_custody(43);
        let web_rec = NamingRecord {
            ek_mlkem1024: *web_c.mlkem1024_encapsulation_key(),
            pk_prf: [0x43; 32],
            onion_intro_surb: test_onion_surb(63),
            onion_surb_mode: AffineSurbMode::SingleMac,
            owner_cap_commit: [0x44; 32],
            lease_era: 100,
            record_seq: 0,
            solana2: None,
        };
        let web_owner = compute_owner_root(&web_rec.pk_prf, &web_rec.owner_cap_commit);
        let web_receipt = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/web-owner.pqtlsn"
        ));
        let web_pins: Vec<[u8; 32]> = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/web-owner.pins.hex"
        ))
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| hex_decode_32(l.trim().as_bytes()).expect("pin is 64 hex"))
        .collect();
        let web_root = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/web-owner.root.der"
        ))
        .to_vec();
        let verify_web_under = |domain: &str, owner: [u8; 32], pins: &[[u8; 32]], roots: &[Vec<u8>], path: &str| {
            VerifiedWebAttestation::verify_receipt(domain, owner, web_receipt, pins, roots, path, "owner_auth_root", 0)
        };
        let verify_web = |domain: &str, owner: [u8; 32], pins: &[[u8; 32]], path: &str| {
            verify_web_under(domain, owner, pins, std::slice::from_ref(&web_root), path)
        };
        let verified_web = verify_web("alice.test", web_owner, &web_pins, "/.well-known/dregg.json")
            .expect("the fixture attests alice.test's owner root");
        // Another domain, another owner root, other seats or another path are each refused.
        assert!(verify_web("bob.test", web_owner, &web_pins, "/.well-known/dregg.json").is_err());
        assert!(verify_web("alice.test", [0x99; 32], &web_pins, "/.well-known/dregg.json").is_err());
        assert!(verify_web("alice.test", web_owner, &[[0x55; 32]], "/.well-known/dregg.json").is_err());
        assert!(verify_web("alice.test", web_owner, &web_pins, "/.well-known/other.json").is_err());
        // No root, or a root the chain does not lead to.
        assert!(verify_web_under("alice.test", web_owner, &web_pins, &[], "/.well-known/dregg.json").is_err());
        let stranger = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../panzk/crates/panzk-zktls/tests/fixtures/pqtlsn/otc-quote.root.der"
        ));
        assert!(verify_web_under("alice.test", web_owner, &web_pins, &[stranger.to_vec()], "/.well-known/dregg.json").is_err());
        dir.register_web_attested(&verified_web, &web_rec)
            .expect("register WebAttested alice.test");

        let trusted_root = dir.finalize_epoch(20).expect("finalize");
        assert_eq!(dir.last_finalized_root(), Some(trusted_root));

        // Compile production `Everyday80` 2-Phase EpochPIR mirror using real `SeedSource::OsEntropy`.
        let pir_cfg = BsgsSubringConfig::everyday80();
        let crs = tshake32(&[b"TEST/4MODE-PIR-CRS"]);
        let mirror = EpochPirMirror::compile_snapshot(
            &dir,
            pir_cfg,
            3,
            crs,
            &SeedSource::OsEntropy,
        )
        .expect("production OsEntropy EpochPirMirror");
        let mut client =
            EpochPirClient::new(pir_cfg, crs, &SeedSource::OsEntropy).expect("production OsEntropy client");
        let (pre_gap, pre_rec) = mirror.prestage_client(&client).expect("prestage");

        // Verify Mode 1 (`ScopedSecret`) wrong salt yields NotFound (zero offline match.), right salt yields Hit.
        let wrong_secret = NamingScopeMode::ScopedSecret {
            secret_salt: [0xEE; 32],
            label: "alice".into(),
        };
        assert!(matches!(
            client.lookup_mode(&mirror, &pre_gap, &pre_rec, &trusted_root, &wrong_secret, None).unwrap(),
            ObliviousLookupResult::NotFound(_)
        ));
        // Verify Mode 2 (`ScopedPublic`) wrong reader ML-KEM dk MUST fail AEAD decryption.
        assert!(matches!(
            client.lookup_mode(
                &mirror,
                &pre_gap,
                &pre_rec,
                &trusted_root,
                &mode_sdsi,
                Some(&wrong_dk),
            ),
            Err(NamingError::AeadAuthFailed)
        ));
        let sdsi_res = client
            .lookup_mode(
                &mirror,
                &pre_gap,
                &pre_rec,
                &trusted_root,
                &mode_sdsi,
                Some(&reader_dk),
            )
            .expect("ScopedPublic lookup with authorized reader dk");
        assert!(matches!(sdsi_res, ObliviousLookupResult::Found(r) if r.record == bob_rec));

        // === UNIFIED ADDRESS RESOLVER PATH 1: Directory HIT -> `DRGDISC2` (2,126 B) ===
        let mut book = PetnameBook::new();
        let secret_note = b"transfer-100-dregg-to-alice-secret-drop";
        let delivery_hit = UnifiedAddressResolver::resolve_and_seal(
            &mut book,
            &mode_secret,
            secret_note,
            Some(OnlinePirResolution {
                client: &mut client,
                mirror: &mirror,
                prestaged_gap: &pre_gap,
                prestaged_record: &pre_rec,
                trusted_root: &trusted_root,
                scoped_public_reader: None,
            }),
            None,
            None,
        )
        .expect("UnifiedAddressResolver Hit -> DRGDISC2");
        match delivery_hit {
            SealedAddressDelivery::DirectoryHitDrgDisc2 {
                resolved,
                envelope,
                wire_bytes,
                ..
            } => {
                assert_eq!(resolved.record, alice_rec);
                assert_eq!(wire_bytes.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
                let opened = alice_c
                    .open_note_discovery(&envelope)
                    .expect("Alice opens DRGDISC2 discovery envelope");
                assert_eq!(opened.as_slice(), secret_note);
            }
            other => panic!("expected DirectoryHitDrgDisc2, got {other:?}"),
        }

        // === UNIFIED ADDRESS RESOLVER PATH 2: Web/GitHub/Bluesky MISS -> a committee slot ===
        let tag = |lane| {
            Tag::new(Kind::Notarized, Slot { chain_id: 1, epoch: 0, round: lane, outcome: 0 })
        };
        let mut seat_rng = XofRng::from_seed([0x72; 32]);
        let tier = SecGatedProfile::CompactEveryday.security_tier();
        let seats: Vec<GateSeat> = (0..3)
            .map(|i| {
                let keys =
                    PqSecretKey::keygen_with_rng(PqAdaptorParams::new(tier), &mut seat_rng).unwrap();
                GateSeat::new(i, 3, Master::generate().unwrap(), &[tag(0), tag(1)], keys).unwrap()
            })
            .collect();
        let gate_of = |domain: &str| GateCondition::PqtlsnDnsOrigin {
            domain_lc: domain.into(),
            well_known_path: "/.well-known/dregg-gate.json".into(),
            seat_pins: web_pins.clone(),
            trust_anchors: vec![web_root.clone()],
        };
        let mut slot_for = |lane, domain: &str| {
            let gate = gate_of(domain);
            let assigned = seats
                .iter()
                .map(|s| {
                    let assignment = s.assign(tag(lane), &gate, &mut seat_rng).unwrap();
                    (s.record(), s.publish(tag(lane)).unwrap(), assignment)
                })
                .collect();
            GateSlot::new(&gate, tag(lane), 2, assigned).unwrap()
        };
        let newcomers = slot_for(0, "newcomer.github.io");
        let someone_elses = slot_for(1, "mallory.github.io");
        let unregistered_gh = NamingScopeMode::WebAttested {
            domain: "newcomer.github.io".into(),
        };
        let mut send_to = |slot: &GateSlot| {
            UnifiedAddressResolver::resolve_and_seal(
                &mut book,
                &unregistered_gh,
                b"pre-onboarding-github-drop",
                Some(OnlinePirResolution {
                    client: &mut client,
                    mirror: &mirror,
                    prestaged_gap: &pre_gap,
                    prestaged_record: &pre_rec,
                    trusted_root: &trusted_root,
                    scoped_public_reader: None,
                }),
                Some(WebMissSlot {
                    slot,
                    seat_pins: web_pins.clone(),
                    trust_anchors: vec![web_root.clone()],
                    well_known_path: "/.well-known/dregg-gate.json".into(),
                }),
                None,
            )
        };
        // A slot whose releases go to another domain's claimant is not sealed to.
        assert!(matches!(
            send_to(&someone_elses),
            Err(NamingError::DeliveryFallbackUnavailable(_))
        ));
        match send_to(&newcomers).expect("UnifiedAddressResolver Web Miss -> slot") {
            SealedAddressDelivery::WebMissGateSlot {
                domain,
                non_existence_proof,
                gate_condition,
                tag: sealed_to,
                ciphertext,
            } => {
                assert_eq!(domain, "newcomer.github.io");
                verify_non_existence_proof(&non_existence_proof, &trusted_root)
                    .expect("valid gap non-existence proof");
                assert_eq!(gate_condition, gate_of("newcomer.github.io"));
                assert_eq!(sealed_to, tag(0));
                assert!(!ciphertext
                    .windows(26)
                    .any(|w| w == b"pre-onboarding-github-drop"));
                assert_eq!(
                    newcomers.open(&ciphertext, &[]),
                    Err(GateReleaseError::InsufficientOrInvalidQuorum)
                );
            }
            other => panic!("expected WebMissGateSlot, got {other:?}"),
        }

        // === UNIFIED ADDRESS RESOLVER PATH 3: Air-Gapped -> hiding `Phi71LnpLiteZk` `DRGBLE1` ===
        let ble_ctx = CuckooBleContext::everyday80(2, [0x81; 32]).expect("BLE context");
        let mut ble_cur = CuckooBleCurator::new(ble_ctx.clone());
        let (ble_sk, ble_pk) = ble_keygen(&ble_ctx, [0x82; 32]);
        let ble_mode = NamingScopeMode::GlobalHandle {
            handle: "airgap-bob".into(),
        };
        let reg = ble_cur
            .register(ble_mode.display_label().as_bytes(), &ble_pk)
            .expect("register BLE");
        let k_note = [0x9Au8; 32];
        let delivery_ble = UnifiedAddressResolver::resolve_and_seal(
            &mut book,
            &ble_mode,
            b"unused-for-ble-kem",
            None, // air-gapped!
            None,
            Some(BleAirGapContext {
                ctx: &ble_ctx,
                directory_root: &reg.root,
                k_note,
                rho: [0x83; 32],
                enc_seed: [0x84; 32],
            }),
        )
        .expect("UnifiedAddressResolver Air-Gapped -> hiding DRGBLE1");
        match delivery_ble {
            SealedAddressDelivery::AirGappedDrgBle1 {
                recipient_id,
                anchor,
                ciphertext,
                receipt,
            } => {
                let ct_bytes = ciphertext.to_bytes();
                DaIntermediatedBleEscrow::verify(
                    &ble_ctx,
                    &reg.root,
                    &recipient_id,
                    &anchor,
                    &ct_bytes,
                    &receipt,
                )
                .expect("hiding LNP-Lite DRGBLE1 escrow receipt verifies!");
                let wit = ble_cur.witness_for(&recipient_id).unwrap();
                assert_eq!(
                    ble_decrypt_local(&ble_ctx, &ble_sk, &wit, &ciphertext).unwrap(),
                    k_note
                );
            }
            other => panic!("expected AirGappedDrgBle1, got {other:?}"),
        }
    }

    mod principals {
        use super::*;
        use dregg_authmesh::{
            link_message, AuthGrant, DelegationLink, MLDSA44_AUTH_CONTEXT,
        };
        use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

        struct Key {
            pk: [u8; MLDSA44_PK_LEN],
            sk: MlDsaSigningKey,
        }

        impl Key {
            fn new(seed: u8) -> Self {
                let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
                Self { pk: pk.try_into().unwrap(), sk }
            }
            fn id(&self) -> PrincipalId {
                pinned_principal(&principal_pin(&self.pk))
            }
            /// This key's tag on `message` for the deployment `host`.
            fn tag(&self, host: &[u8; 32], message: &Digest50) -> Vec<u8> {
                ml_dsa_sign_deterministic(&self.sk, &host_bound_message(host, message), MLDSA44_AUTH_CONTEXT)
                    .unwrap()
            }
            fn link(&self, host: &[u8; 32], parent: &AuthGrant, child: AuthGrant) -> DelegationLink {
                let tag = self.tag(host, &link_message(parent, &child));
                DelegationLink { grant: child, tag }
            }
        }

        fn scoped(salt: u8, label: &str) -> NamingScopeMode {
            NamingScopeMode::ScopedSecret { secret_salt: [salt; 32], label: label.into() }
        }

        fn register(dir: &mut ObliviousDirectory, mode: &NamingScopeMode, owner: [u8; 32], record: &NamingRecord, nf: u8) {
            let NamingScopeMode::ScopedSecret { secret_salt, label } = mode else { unreachable!() };
            dir.register_scoped_secret(secret_salt, label, owner, record, [nf; 32]).unwrap();
        }

        /// Resolve `modes` through a mirror of the directory's current state.
        fn resolve(dir: &ObliviousDirectory, modes: &[&NamingScopeMode]) -> Vec<Result<ResolvedNameRecord, NamingError>> {
            let cfg = BsgsSubringConfig::everyday80();
            let crs = tshake32(&[b"TEST/NAMED-PRINCIPALS-CRS"]);
            let entropy = SeedSource::FixedForBenchmark(b"named-principals");
            let mirror = EpochPirMirror::compile_snapshot_for_testing(dir, cfg, 3, crs, &entropy).unwrap();
            let mut client = EpochPirClient::new_for_testing(cfg, crs, &entropy).unwrap();
            let (gap, rec) = mirror.prestage_client(&client).unwrap();
            let root = mirror.directory_root;
            modes
                .iter()
                .map(|mode| match client.lookup_mode(&mirror, &gap, &rec, &root, mode, None)? {
                    ObliviousLookupResult::Found(r) => Ok(r),
                    ObliviousLookupResult::NotFound(_) => Err(NamingError::NameNotRegistered),
                })
                .collect()
        }

        const HOST: [u8; 32] = [7; 32];
        const VAULT: BushelId = 70;
        const READ: u32 = 0;

        #[test]
        fn names_resolve_to_principals_that_issue_and_hold_grants() {
            let scope = tshake32(&[b"TEST/NAMED-PRINCIPALS"]);
            let mut dir = ObliviousDirectory::new(scope, 8, 50).unwrap();
            let (alice_c, _, alice_owner) = test_custody(51);
            let (bob_c, _, bob_owner) = test_custody(52);
            let (alice, bob, bob_next) = (Key::new(1), Key::new(2), Key::new(3));
            let (alice_name, bob_name) = (scoped(81, "alice"), scoped(82, "bob"));
            let mut alice_rec = make_record(&alice_c, 71, 100, 0);
            alice_rec.owner_cap_commit = principal_pin(&alice.pk);
            let mut bob_rec = make_record(&bob_c, 72, 100, 0);
            bob_rec.owner_cap_commit = principal_pin(&bob.pk);
            register(&mut dir, &alice_name, alice_owner, &alice_rec, 1);
            register(&mut dir, &bob_name, bob_owner, &bob_rec, 2);
            let first = dir.finalize_epoch(20).unwrap();
            let resolved = resolve(&dir, &[&alice_name, &bob_name]);
            let (alice_res, bob_res) = (resolved[0].clone().unwrap(), resolved[1].clone().unwrap());

            // A verifier knows the two names, the directory root and the keys presented to it.
            let mut ring = Mldsa44Keyring::new();
            let alice_id = alice_res.enroll(&mut ring, &alice.pk).unwrap();
            let bob_id = bob_res.enroll(&mut ring, &bob.pk).unwrap();
            assert_eq!((Some(alice_id), Some(bob_id)), (alice_res.principal_id(), bob_res.principal_id()));
            assert_eq!(alice_id, PrincipalGenesis::of_key(&alice.pk).id());
            assert_eq!(alice_res.principal(&alice.pk).unwrap().1, PrincipalGenesis::of_key(&alice.pk).commit());
            assert_eq!(alice_res.principal(&bob.pk), None);
            assert_eq!(alice_res.enroll(&mut Mldsa44Keyring::new(), &bob.pk), Err(NamingError::PrincipalKeyMismatch));

            // The principal `alice` resolves to issues a grant to the one `bob` resolves to.
            let grant = AuthGrant {
                root: alice_id,
                holder: bob_id,
                scope: GrantScope::Object(VAULT, dregg_authmesh::ObjectName::index(8)),
                ops_mask: 1 << READ,
                offset: 0,
                cap: 10,
                expiry_era: 40,
                caveats: vec![],
            };
            let chain = CallAuthority::Chain(vec![alice.link(&HOST, &AuthGrant::own(alice_id), grant.clone())]);
            let evidence = CallEvidence::default();
            let present = |ring: &Mldsa44Keyring, caller: PrincipalId, key: &Key| {
                let p = Presentation { caller, root: alice_id, target: dregg_authmesh::Target::index(VAULT, 8), action: [5; 50], authority: &chain, evidence: &evidence };
                let m = p.message();
                Verifier { auth: ring, host_id: &HOST }.authorize(&ConsumedDischarges::default(), &p, &m, &key.tag(&HOST, &m), 30)
            };
            let ctx = present(&ring, bob_id, &bob).unwrap();
            assert_eq!(ctx.acts_for(READ), alice_id);
            assert_eq!(ctx.grant(), &grant);

            // Bob rotates his name to a new key, on his own authority (an empty chain).
            let mut rotated = bob_rec.clone();
            rotated.owner_cap_commit = principal_pin(&bob_next.pk);
            rotated.record_seq = 1;
            let NamingScopeMode::ScopedSecret { secret_salt, label } = &bob_name else { unreachable!() };
            let update = ScopedUpdate::scoped_secret(secret_salt, label, &scope, bob_owner, &rotated).unwrap();
            let own = CallAuthority::Chain(vec![]);
            let p = update.presentation(&scope, bob_id, bob_id, &own, &evidence);
            let tag = bob.tag(&scope, &p.message());
            dir.update_scoped(&update, &[bob.pk], bob_id, &own, &evidence, &tag, 20).unwrap();
            let second = dir.finalize_epoch(21).unwrap();
            let fresh = resolve(&dir, &[&bob_name]).remove(0).unwrap();
            assert_eq!(fresh.record, rotated);

            // At the current root the name no longer pins the old key, and a grant issued to the
            // old key is not the new principal's.
            let mut current = Mldsa44Keyring::new();
            assert_eq!(alice_res.enroll(&mut current, &alice.pk), Ok(alice_id));
            assert_eq!(fresh.enroll(&mut current, &bob.pk), Err(NamingError::PrincipalKeyMismatch));
            let bob_next_id = fresh.enroll(&mut current, &bob_next.pk).unwrap();
            assert_eq!(present(&current, bob_id, &bob).err(), Some(AuthFailure::BadCallTag));
            assert_eq!(present(&current, bob_next_id, &bob_next).err(), Some(AuthFailure::BadLinkTag));

            // A verifier that has seen the rotation refuses the name resolved at the earlier root.
            let mut book = PetnameBook::new();
            book.pin_from_resolved("Bob", &bob_res).unwrap();
            book.verify_resolved_mode_and_advance(&bob_name, &fresh, second.epoch).unwrap();
            assert!(matches!(
                book.verify_resolved_mode_and_advance(&bob_name, &bob_res, first.epoch),
                Err(PetnameError::RecordSequenceRollback { min_seq: 1, got_seq: 0, .. })
            ));
        }

        #[test]
        fn a_scoped_name_is_updated_on_the_authority_of_its_controller() {
            let scope = tshake32(&[b"TEST/NAME-UPDATES"]);
            let mut dir = ObliviousDirectory::new(scope, 8, 50).unwrap();
            let (alice_c, _, alice_owner) = test_custody(53);
            let (alice, bob, alice_next) = (Key::new(4), Key::new(5), Key::new(6));
            let name = scoped(83, "alice");
            let NamingScopeMode::ScopedSecret { secret_salt, label } = &name else { unreachable!() };
            let name_key = name.derive_name_key().unwrap();
            let mut record = make_record(&alice_c, 73, 100, 0);
            record.owner_cap_commit = principal_pin(&alice.pk);
            register(&mut dir, &name, alice_owner, &record, 3);
            let slot = dir.slot_by_name_key[&name_key];
            let (alice_id, bob_id) = (alice.id(), bob.id());
            let target = name_target(&name_key);
            assert_eq!(target.bushel, NAMING_BUSHEL);

            // Alice lets Bob refresh her record (who also holds the salt), not rotate it.
            let delegation = |ops_mask: u64, scope_of: GrantScope| {
                let grant = AuthGrant {
                    root: alice_id,
                    holder: bob_id,
                    scope: scope_of,
                    ops_mask,
                    offset: 0,
                    cap: 0,
                    expiry_era: 50,
                    caveats: vec![],
                };
                CallAuthority::Chain(vec![alice.link(&scope, &AuthGrant::own(alice_id), grant)])
            };
            let on_name = GrantScope::on(target);
            let chain = delegation(1 << NAME_UPDATE, on_name);
            let evidence = CallEvidence::default();
            let next = |pin_of: &Key, seq: u64, lease: u64| {
                let mut r = record.clone();
                r.owner_cap_commit = principal_pin(&pin_of.pk);
                r.record_seq = seq;
                r.lease_era = lease;
                (ScopedUpdate::scoped_secret(secret_salt, label, &scope, alice_owner, &r).unwrap(), r)
            };
            let tagged = |u: &ScopedUpdate, caller: &Key, root: PrincipalId, authority: &CallAuthority<core::convert::Infallible>| {
                caller.tag(&scope, &u.presentation(&scope, caller.id(), root, authority, &evidence).message())
            };
            let (refresh, refreshed) = next(&alice, 1, 120);
            let tag = tagged(&refresh, &bob, alice_id, &chain);
            let both = [alice.pk, bob.pk];
            let unchanged = dir.directory_root();

            assert_eq!(
                dir.update_scoped(&refresh, &[bob.pk], bob_id, &chain, &evidence, &tag, 20),
                Err(NamingError::PrincipalKeyMismatch)
            );
            assert_eq!(
                dir.update_scoped(&refresh, &both, bob_id, &chain, &evidence, &tag, 51),
                Err(NamingError::Authmesh(AuthFailure::GrantExpired))
            );
            let by_alice = tagged(&refresh, &alice, alice_id, &chain);
            assert_eq!(
                dir.update_scoped(&refresh, &both, bob_id, &chain, &evidence, &by_alice, 20),
                Err(NamingError::Authmesh(AuthFailure::BadCallTag))
            );
            let (take, _) = next(&bob, 1, 120);
            assert_eq!(
                dir.update_scoped(&take, &both, bob_id, &chain, &evidence, &tagged(&take, &bob, alice_id, &chain), 20),
                Err(NamingError::NotAuthorized)
            );
            // A name that agrees with this one on all but its last byte is another object.
            let mut beside = target.instance;
            beside.0[49] ^= 1;
            let elsewhere = delegation(1 << NAME_UPDATE, GrantScope::Object(NAMING_BUSHEL, beside));
            assert_eq!(
                dir.update_scoped(&refresh, &both, bob_id, &elsewhere, &evidence, &tagged(&refresh, &bob, alice_id, &elsewhere), 20),
                Err(NamingError::NotAuthorized)
            );
            assert_eq!(dir.directory_root(), unchanged);

            assert_eq!(dir.update_scoped(&refresh, &both, bob_id, &chain, &evidence, &tag, 20), Ok(slot));
            assert_eq!(
                dir.update_scoped(&refresh, &both, bob_id, &chain, &evidence, &tag, 20),
                Err(NamingError::ExpectedRecordSeqMismatch { expected: 1, got: 0 })
            );
            dir.finalize_epoch(20).unwrap();
            let resolved = resolve(&dir, &[&name]).remove(0).unwrap();
            assert_eq!((resolved.record.clone(), resolved.principal_id()), (refreshed, Some(alice_id)));

            // The directory cannot open the record: a writer who keeps the controller but pins
            // another key in the record leaves an entry every resolver refuses.
            let (mut mismatched, _) = next(&bob, 2, 120);
            mismatched.controller = refresh.controller;
            let tag = tagged(&mismatched, &bob, alice_id, &chain);
            assert_eq!(dir.update_scoped(&mismatched, &both, bob_id, &chain, &evidence, &tag, 20), Ok(slot));
            dir.finalize_epoch(21).unwrap();
            assert_eq!(resolve(&dir, &[&name]).remove(0).err(), Some(NamingError::ControllerMismatch));

            // Alice rotates the name to a new key; the grant rooted at her old key no longer
            // reaches the name.
            let (rotation, rotated) = next(&alice_next, 3, 130);
            let own = CallAuthority::Chain(vec![]);
            let tag = tagged(&rotation, &alice, alice_id, &own);
            assert_eq!(dir.update_scoped(&rotation, &[alice.pk], alice_id, &own, &evidence, &tag, 21), Ok(slot));
            let (later, _) = next(&alice_next, 4, 130);
            let tag = tagged(&later, &bob, alice_id, &chain);
            assert_eq!(
                dir.update_scoped(&later, &both, bob_id, &chain, &evidence, &tag, 21),
                Err(NamingError::PrincipalKeyMismatch)
            );
            let tag = tagged(&later, &bob, alice_next.id(), &chain);
            assert_eq!(
                dir.update_scoped(&later, &[alice_next.pk, bob.pk], bob_id, &chain, &evidence, &tag, 21),
                Err(NamingError::Authmesh(AuthFailure::BadLinkTag))
            );
            dir.finalize_epoch(22).unwrap();
            let resolved = resolve(&dir, &[&name]).remove(0).unwrap();
            assert_eq!((resolved.record.clone(), resolved.principal_id()), (rotated, Some(alice_next.id())));
        }
    }
}
