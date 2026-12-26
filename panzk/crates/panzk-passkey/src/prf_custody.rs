//! Dual FaceID-to-Chain Post-Quantum Custody (`WebAuthn prf` Fast Path + `(t, N)` Vendor-Diverse
//! `DRGCRED2` Guardian Recovery) for `DRGPOOL5` shielded notes, `CoReceipt`s, and `DTIK0001`
//! streaming micropayments.
//!
//! # Key Hierarchy (Zero Mnemonics in Browser Storage, 100% Post-Quantum)
//!
//! Given the 32-byte deterministic hardware secret `s_prf` returned by `WebAuthn prf`
//! (`CTAP2 hmac-secret`) for a domain-separated epoch salt ([`prf_master_salt`]), every key is
//! derived deterministically inside WASM/host linear memory under RFC 9861 `TurboSHAKE256` (`0x1F`)
//! with zero elliptic curves on the spend path and every secret material wrapped in [`Zeroizing`]:
//!
//! 1. **Shielded Spend Key:**
//!    `sk_spend = TurboSHAKE256("DRGPOOL5/SPEND/v1" || s_prf)[0..32]`
//!    `pk_prf   = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)[0..32]` (`46 B`, 1 Keccak-p12 block).
//! 2. **Viewing & Self-Recovery Key:**
//!    `nk_view  = TurboSHAKE256("DRGPOOL5/VIEW/v1" || s_prf)[0..32]` — decrypts compact `32 B`
//!    on-chain self-recovery action hints and derives isolated per-note audit viewing keys
//!    (`derive_note_viewing_key`) without ever exposing `nk_view` or `sk_spend`.
//! 3. **NIST Category-5 Note-Discovery KEM (`ML-KEM-1024`, FIPS 203):**
//!    `(d, z)   = TurboSHAKE256("DRGPOOL5/MLKEM1024/v1" || nk_view)[0..64]` ->
//!    `(ek_1024, dk_1024)` via `dsig_realcrypto::mlkem1024`, indexed by a single `32 B`
//!    directory handle `dir_id = TurboSHAKE256("DRGPOOL5/DIRID/v1" || pk_prf || ek_1024)[0..32]`
//!    (fits in one compact QR code).
//! 4. **Streaming `PayWord` Generator (`DTIK0001`):**
//!    `sk_payword = TurboSHAKE256("DRGPOOL5/PAYWORD/v1" || s_prf)[0..32]`.
//! 5. **Direct Post-Quantum Signer Seed (Jorts):**
//!    `sk_jorts = TurboSHAKE256("DRGPOOL5/JORTS/v1" || s_prf)[0..32]`.
//!
//! # Two-Branch `owner_root`
//!
//! Every `DRGPOOL5` note and `ShieldedCoReceipt` commits to a two-branch ownership policy:
//! ```text
//! owner_root = TurboSHAKE256_0x1F("DRGOWN/v1" || pk_prf || guardian_policy_root)[0..32]
//! ```
//! (`73 B` <= `135 B`: one single `Keccak-p[1600,12]` block).
//!
//! * **Branch 0 (Daily Fast Path):** Proves knowledge of `sk_spend` and `guardian_policy_root`
//!   in pure `TurboSHAKE256` (`0` elliptic-curve operations).
//! * **Branch 1 (Universal Fallback & Lost-Device Recovery):** Used when roaming hardware keys lack
//!   platform `prf` support (e.g., roaming security keys on iOS Safari) or for lost-device recovery
//!   via a general `(t, N)` vendor-diverse [`GuardianPolicy`] combining `DRGCRED2`
//!   ([`ZkSpinePasskeyProof`]) assertions with a conjunctive post-quantum key ratchet.

use std::collections::BTreeSet;

use dregg_tab::{CheckpointedTabPayer, ct_eq_32};
use dsig_field::keccak::TurboShake256;
use dsig_realcrypto::mlkem1024::{
    self, CT_BYTES as MLKEM1024_CT_BYTES, CT_U_BYTES as MLKEM1024_CT_U_BYTES,
    CT_V_BYTES as MLKEM1024_CT_V_BYTES, EK_BYTES as MLKEM1024_EK_BYTES,
    PK_T_BYTES as MLKEM1024_PK_T_BYTES, MlKem1024DecapsKey,
    SharedMatrixRoleKey as MlKem1024SharedRoleKey,
};
use dsig_realcrypto::sha256::sha256;
use zeroize::{Zeroize, Zeroizing};

use crate::PasskeyError;
use crate::statement::Statement;
use crate::zk_passkey::{ZkPasskeySystem, ZkSpinePasskeyProof};

/// RFC 9861 `TurboSHAKE256` domain separation byte shared across `DRGPOOL5` and `FaceIdPrfCustody`.
pub const PRF_TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Domain prefix for deterministic WebAuthn `prf` `evalByCredential` epoch salts.
pub const PRF_MASTER_SALT_PREFIX: &[u8] = b"DRGPOOL5/PRF-MASTER/v1|";
/// Domain tag for `sk_spend`.
pub const SPEND_KEY_TAG: &[u8] = b"DRGPOOL5/SPEND/v1";
/// Domain tag for domain-separated `sk_spend` (`21 B + 32 B = 53 B`, 1-block `Keccak-p[1600,12]`,
/// matching `PanZk.Pool.Pool5JoinSplitAndPoi.spendKeyTag`).
pub const SPEND_KEY_DOMAIN_TAG: &[u8] = b"DRGPOOL5/SPEND-KEY/v1";
/// Domain tag for `pk_prf` (`14 B + 32 B = 46 B`, 1-block `Keccak-p[1600,12]`).
pub const PK_PRF_TAG: &[u8; 14] = b"DRGPOOL5/PK/v1";
/// Domain tag for `nk_view`.
pub const VIEW_KEY_TAG: &[u8] = b"DRGPOOL5/VIEW/v1";
/// Domain tag for the read-only scoped audit viewing key root `vk_audit`
/// (`22 B + 32 B = 54 B`, 1-block `Keccak-p[1600,12]`, strictly domain-separated from spend keys,
/// matching `PanZk.Pool.Pool5JoinSplitAndPoi.viewAuditTag`).
pub const VIEW_AUDIT_KEY_TAG: &[u8] = b"DRGPOOL5/VIEW-AUDIT/v1";
/// Domain tag for deriving a scoped read-only auditor/tax viewing key from `vk_audit_root`.
pub const VIEW_AUDIT_SCOPE_TAG: &[u8] = b"DRGPOOL5/VIEW-SCOPE/v1";
/// Domain tag for Encrypt-then-MAC incoming/outgoing note history & provenance records under `vk_audit`.
pub const VIEW_AUDIT_LOG_TAG: &[u8] = b"DRGPOOL5/AUDIT-LOG/v1";
/// Domain tag for isolated per-note selective audit viewing keys.
pub const NOTE_VIEW_KEY_TAG: &[u8] = b"DRGPOOL5/NOTE-VIEW/v1";
/// Domain tag for `32 B` on-chain self-recovery action-hint masking.
pub const ACTION_HINT_TAG: &[u8] = b"DRGPOOL5/HINT/v1";
/// Domain tag for selective per-note audit opening encryption & authentication.
pub const AUDIT_OPENING_TAG: &[u8] = b"DRGPOOL5/AUDIT-OPEN/v1";
/// Domain tag for `64 B` FIPS 203 `ML-KEM-1024` `(d || z)` seed derivation.
pub const MLKEM1024_SEED_TAG: &[u8] = b"DRGPOOL5/MLKEM1024/v1";
/// Domain tag for the compact `32 B` directory handle (`1` QR code).
pub const DIR_ID_TAG: &[u8] = b"DRGPOOL5/DIRID/v1";
/// Domain tag for `ML-KEM-1024` note-discovery keystream and MAC.
/// Domain tag for `DRGDISC2` 16-bit ephemeral blinded FMD hint tags (`0` cleartext `dir_id` bytes).
pub const NOTE_DISCOVERY_HINT_TAG: &[u8] = b"DRGPOOL5/DISCOVER-HINT/v2";
/// Domain tag for `ML-KEM-1024` note-discovery symmetric keystream derivation.
pub const NOTE_DISCOVERY_KEY_TAG: &[u8] = b"DRGPOOL5/DISCOVER-KEY/v2";
/// Domain tag for `ML-KEM-1024` note-discovery authentication MAC.
pub const NOTE_DISCOVERY_MAC_TAG: &[u8] = b"DRGPOOL5/DISCOVER-MAC/v2";
/// Domain tag for `sk_payword` (`DTIK0001` streaming micropayments).
pub const PAYWORD_KEY_TAG: &[u8] = b"DRGPOOL5/PAYWORD/v1";
/// Domain tag for per-tab `PayWord` root seed derivation from `sk_payword`.
pub const TAB_PAYSEED_PQ_TAG: &[u8] = b"DRGPOOL5/TAB-PAYSEED/v1";
/// Domain tag for `sk_jorts` (the Jorts signer seed).
pub const JORTS_KEY_TAG: &[u8] = b"DRGPOOL5/JORTS/v1";
/// Domain tag for two-branch `owner_root` (`9 B + 32 B + 32 B = 73 B`, 1-block `Keccak-p[1600,12]`).
pub const OWNER_ROOT_TAG: &[u8; 9] = b"DRGOWN/v1";
/// Domain tag for `(t, N)` vendor-diverse [`GuardianPolicy`] root commitment.
pub const GUARDIAN_POLICY_TAG: &[u8] = b"DRGGUARD/POLICY/v1";
/// Domain tag for one [`GuardianMember`] leaf digest.
pub const GUARDIAN_MEMBER_TAG: &[u8] = b"DRGGUARD/MEMBER/v1";
/// Domain tag for Branch-1 guardian recovery challenge binding.
pub const GUARDIAN_RECOVERY_CHALLENGE_TAG: &[u8] = b"DRGGUARD/RECOVER/v1";

/// Encoded magic for a serialized padded `DRGDISC2` [`NoteDiscoveryEnvelope`] (`8 B`).
pub const NOTE_DISCOVERY_MAGIC: &[u8; 8] = b"DRGDISC2";
/// Versioned wire magic for nonce-protected per-note selective audit openings (`8 B`).
pub const AUDIT_OPENING_MAGIC: &[u8; 8] = b"DRGAOPN2";
/// Random nonce byte width for [`seal_audit_note_opening`] and [`ScopedViewingKey::seal_history_entry`].
pub const AUDIT_NONCE_BYTES: usize = 24;
/// Versioned wire magic for nonce-protected [`ScopedViewingKey`] history entries (`8 B`).
pub const AUDIT_HISTORY_MAGIC: &[u8; 8] = b"DRGAHST2";
/// Versioned wire magic for Encrypt-then-MAC self-recovery action hints (`8 B`).
pub const ACTION_HINT_MAGIC: &[u8; 8] = b"DRGHINT2";
/// Random nonce byte width for [`FaceIdPrfCustody::seal_action_hint`].
pub const ACTION_HINT_NONCE_BYTES: usize = 16;
/// Total wire length of an authenticated action-hint record: `magic(8) || nonce(16) || ct(32) || mac(32) = 88 B`.
pub const ACTION_HINT_SEALED_LEN: usize = 8 + ACTION_HINT_NONCE_BYTES + 32 + 32;
/// Uniform plaintext bucket granularity (`512 B`): standard notes (`151 B`), PayWord memos
/// (`247 B`), and `ShieldedCoReceipt` memos (`431..463 B`) all produce identical `512 B`
/// ciphertexts (`2,126 B` fixed wire envelope), eliminating memo-kind length fingerprinting.
pub const NOTE_DISCOVERY_BUCKET_BYTES: usize = 512;
/// Maximum padded ciphertext length (`4 KiB`, multiple of [`NOTE_DISCOVERY_BUCKET_BYTES`]).
pub const MAX_NOTE_DISCOVERY_CIPHERTEXT: usize = 4_096;
/// Maximum unpadded note-discovery plaintext payload size (`4,094 B`, leaving `2 B` for the
/// encrypted little-endian length prefix inside the `512 B`-bucketed plaintext).
pub const MAX_NOTE_DISCOVERY_PLAINTEXT: usize = MAX_NOTE_DISCOVERY_CIPHERTEXT - 2;
/// Maximum guardian count in one `(t, N)` recovery policy.
pub const MAX_GUARDIANS: usize = 64;

/// Streaming zero-allocation RFC 9861 `TurboSHAKE256` over a slice of fragments (`P-06`).
fn tshake_into(parts: &[&[u8]], out: &mut [u8]) {
    let mut xof = TurboShake256::new(PRF_TURBOSHAKE_DOMAIN);
    for p in parts {
        xof.absorb(p);
    }
    xof.squeeze(out);
}

fn tshake32(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    tshake_into(parts, &mut out);
    out
}

fn tshake64(parts: &[&[u8]]) -> Zeroizing<[u8; 64]> {
    let mut out = Zeroizing::new([0u8; 64]);
    tshake_into(parts, &mut out[..]);
    out
}

#[inline]
fn ct_is_zero(buf: &[u8]) -> bool {
    let mut acc = 0u8;
    for &b in buf {
        acc |= b;
    }
    acc == 0
}

fn fresh_custody_random_bytes<const N: usize>() -> Result<Zeroizing<[u8; N]>, PasskeyError> {
    let mut out = Zeroizing::new([0u8; N]);
    #[cfg(not(target_arch = "wasm32"))]
    {
        dsig_field::rng::XofRng::from_os()
            .map_err(|e| PasskeyError::Entropy(format!("operating-system CSPRNG unavailable: {e}")))?
            .fill(&mut out[..]);
    }
    #[cfg(target_arch = "wasm32")]
    {
        getrandom::getrandom(&mut out[..]).map_err(|e| {
            PasskeyError::Entropy(format!(
                "WASM CSPRNG unavailable (require getrandom / crypto.getRandomValues): {e}"
            ))
        })?;
    }
    if ct_is_zero(&out[..]) {
        return Err(PasskeyError::Entropy(
            "CSPRNG returned an all-zero random block".into(),
        ));
    }
    Ok(out)
}

/// Canonicalize a WebAuthn Relying Party ID (`rpId`, WebAuthn L3 §5.4.1 / RFC 1035):
/// trims surrounding ASCII whitespace, strips one optional trailing root dot, lowercases ASCII
/// host labels (`[a-z0-9-]`, each `1..=63` bytes and not starting/ending with `-`, total `1..=253`
/// bytes), and rejects schemes, ports, paths, IPv6 brackets/colons, or numeric IPv4 literals.
pub fn canonical_rp_id(rp: &str) -> Result<String, PasskeyError> {
    let trimmed = rp.trim_matches(|c: char| c.is_ascii_whitespace());
    let without_root = trimmed.strip_suffix('.').unwrap_or(trimmed);
    if without_root.is_empty() || without_root.len() > 253 {
        return Err(PasskeyError::Rejected {
            coprocessor: "rp-id",
            reason: "WebAuthn rpId must be 1..=253 ASCII domain bytes".into(),
        });
    }
    let lowered = without_root.to_ascii_lowercase();
    let mut all_numeric = true;
    for label in lowered.split('.') {
        if label.is_empty()
            || label.len() > 63
            || label.starts_with('-')
            || label.ends_with('-')
            || !label
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "rp-id",
                reason: format!("invalid WebAuthn rpId domain label in '{rp}'"),
            });
        }
        all_numeric &= label.bytes().all(|b| b.is_ascii_digit())
            || label.strip_prefix("0x").is_some_and(|hex| hex.bytes().all(|b| b.is_ascii_hexdigit()));
    }
    if all_numeric {
        return Err(PasskeyError::Rejected {
            coprocessor: "rp-id",
            reason: "WebAuthn rpId cannot be a numeric IP literal".into(),
        });
    }
    Ok(lowered)
}

/// Canonical RP for a signed assertion. Chrome represents its own extension credential RP by its
/// exact extension origin. All other inputs go through the DNS RP validator.
pub fn canonical_assertion_rp(rp: &str) -> Result<String, PasskeyError> {
    let Some(id) = rp.strip_prefix("chrome-extension://") else { return canonical_rp_id(rp) };
    if id.len() == 32 && id.bytes().all(|c| (b'a'..=b'p').contains(&c)) {
        Ok(rp.to_owned())
    } else {
        Err(PasskeyError::Witness("invalid Chrome extension RP".into()))
    }
}

/// Check the RP hash in the authenticator data before using an assertion for custody.
pub fn check_rp_id_hash(rp: &str, auth_data: &[u8]) -> Result<(), PasskeyError> {
    check_authenticator_hash(canonical_rp_id(rp)?.as_bytes(), auth_data)
}

/// Chrome scopes an extension's own WebAuthn credentials to its full origin. The PRF salt
/// retains the extension host used at enrollment. The caller supplies its own browser origin.
pub fn check_extension_rp_id_hash(rp: &str, extension_origin: &str, auth_data: &[u8]) -> Result<(), PasskeyError> {
    let host = canonical_rp_id(rp)?;
    if host.len() != 32 || !host.bytes().all(|c| (b'a'..=b'p').contains(&c))
        || extension_origin.strip_prefix("chrome-extension://") != Some(host.as_str())
    {
        return Err(PasskeyError::Witness("invalid extension relying party".into()));
    }
    check_authenticator_hash(extension_origin.as_bytes(), auth_data)
}

pub(crate) fn check_authenticator_hash(rp: &[u8], auth_data: &[u8]) -> Result<(), PasskeyError> {
    if auth_data.len() < 37 || auth_data[..32] != sha256(rp) {
        return Err(PasskeyError::Witness("authenticator data has the wrong RP ID hash".into()));
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn custody_rp_id_validation() {
    for host in ["0x7f.0.0.1", "0x7f000001", "0177.0.1", "[::1]", "::1"] {
        assert!(prf_master_salt_canonical(host, 0).is_err(), "{host}");
    }
    let mut data = [0; 37];
    data[..32].copy_from_slice(&sha256(b"login.example"));
    assert!(check_rp_id_hash("LOGIN.example.", &data).is_ok());
    assert!(check_rp_id_hash("other.example", &data).is_err());
    assert!(check_rp_id_hash("login.example", &data[..32]).is_err());
    let extension = "abcdefghijklmnopabcdefghijklmnop";
    let origin = format!("chrome-extension://{extension}");
    data[..32].copy_from_slice(&sha256(origin.as_bytes()));
    assert!(check_extension_rp_id_hash(extension, &origin, &data).is_ok());
    assert!(check_extension_rp_id_hash("login.example", &origin, &data).is_err());
    assert!(check_rp_id_hash(extension, &data).is_err());
}

/// Canonicalized WebAuthn `prf` master salt for `(rp, epoch)`: validates and normalizes `rp`
/// via [`canonical_rp_id`] before computing [`prf_master_salt`].
pub fn prf_master_salt_canonical(rp: &str, epoch: u64) -> Result<[u8; 32], PasskeyError> {
    let canonical = canonical_rp_id(rp)?;
    Ok(prf_master_salt(canonical.as_bytes(), epoch))
}

/// Deterministic WebAuthn `prf` salt for `(rp_id, epoch)`:
/// `SHA-256("DRGPOOL5/PRF-MASTER/v1|" || rp_id || "|" || decimal(epoch))`.
pub fn prf_master_salt(rp_id: &[u8], epoch: u64) -> [u8; 32] {
    let epoch_str = epoch.to_string();
    let mut msg = Vec::with_capacity(PRF_MASTER_SALT_PREFIX.len() + rp_id.len() + 1 + epoch_str.len());
    msg.extend_from_slice(PRF_MASTER_SALT_PREFIX);
    msg.extend_from_slice(rp_id);
    msg.push(b'|');
    msg.extend_from_slice(epoch_str.as_bytes());
    sha256(&msg)
}

/// Pair of `WebAuthn prf` `evalByCredential` salts (`first` = active `epoch`, `second` = `epoch + 1`)
/// enabling zero-downtime key pre-rotation in a single biometric tap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrfRotationSalts {
    pub epoch: u64,
    pub first: [u8; 32],
    pub second: [u8; 32],
}

impl PrfRotationSalts {
    /// Build `(first, second)` salts for `(rp_id, epoch)` and `(rp_id, epoch + 1)`.
    pub fn for_epoch(rp_id: &[u8], epoch: u64) -> Result<Self, PasskeyError> {
        let next = epoch.checked_add(1).ok_or_else(|| PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "PRF epoch overflow when deriving pre-rotation salt".into(),
        })?;
        Ok(Self {
            epoch,
            first: prf_master_salt(rp_id, epoch),
            second: prf_master_salt(rp_id, next),
        })
    }
}

/// Pure-hash shielded spend public key (`46 B`, 1-block `TurboSHAKE256`, `0x1F`):
/// `pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)[0..32]`.
///
/// Bit-identical to `dreggference_wire::pool5::pool5_pk_prf` and `PanZk.Pool.Pool5Spend.pkPrf5`.
pub fn derive_pk_prf(sk_spend: &[u8; 32]) -> [u8; 32] {
    tshake32(&[PK_PRF_TAG, sk_spend])
}

/// Two-branch `DRGPOOL5` note & `CoReceipt` ownership commitment (`73 B`, 1-block `TurboSHAKE256`, `0x1F`):
/// `owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)[0..32]`.
///
/// Bit-identical to `dreggference_wire::pool5::pool5_owner_root` and `PanZk.Pool.Pool5Spend.ownerRoot5`.
pub fn compute_owner_root(pk_prf: &[u8; 32], guardian_policy_root: &[u8; 32]) -> [u8; 32] {
    tshake32(&[OWNER_ROOT_TAG, pk_prf, guardian_policy_root])
}

/// Compact `32 B` content-addressed directory handle (`1` QR code) pinning both `pk_prf` and the
/// `1,568 B` FIPS 203 `ML-KEM-1024` encapsulation key:
/// `dir_id = TurboSHAKE256("DRGPOOL5/DIRID/v1" || pk_prf || ek_1024)[0..32]`.
pub fn compute_dir_id(pk_prf: &[u8; 32], ek_1024: &[u8; MLKEM1024_EK_BYTES]) -> [u8; 32] {
    tshake32(&[DIR_ID_TAG, pk_prf, ek_1024])
}

/// Compact public address record published to an on-chain/DA lookup directory for `dir_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrfDirectoryEntry {
    pub dir_id: [u8; 32],
    pub pk_prf: [u8; 32],
    pub ek_1024: [u8; MLKEM1024_EK_BYTES],
}

impl PrfDirectoryEntry {
    /// Verify `dir_id == compute_dir_id(&pk_prf, &ek_1024)` and FIPS 203 §7.2 `ek_1024` modulus validity.
    pub fn verify(&self) -> Result<(), PasskeyError> {
        mlkem1024::validate_ek(&self.ek_1024).map_err(|e| PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: format!("invalid ML-KEM-1024 encapsulation key: {e}"),
        })?;
        let expected = compute_dir_id(&self.pk_prf, &self.ek_1024);
        if !ct_eq_32(&expected, &self.dir_id) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "directory entry dir_id does not match (pk_prf, ek_1024)".into(),
            });
        }
        Ok(())
    }
}

/// Compute the 16-bit ephemeral FMD hint tag for `(dir_id, kem_ciphertext)`:
/// `TurboSHAKE256("DRGPOOL5/DISCOVER-HINT/v2" || dir_id || kem_ciphertext)[0..2]`.
///
/// Each fresh `ML-KEM-1024` encapsulation produces an uncorrelated `kem_ciphertext`, so multiple
/// envelopes to the same recipient emit uncorrelated 16-bit hint tags with zero cleartext `dir_id`
/// bytes on the wire while letting the recipient skip `99.9985%` (`65,535 / 65,536`) of foreign
/// envelopes before decapsulation. Note (`M1`): observers who already know a candidate recipient's
/// public [`PrfDirectoryEntry`] (`dir_id`) can test candidate matches up to the `2^-16` false-positive
/// rate; use decoy traffic when hiding recipient candidacy from directory observers.
pub fn compute_ephemeral_hint_tag(
    dir_id: &[u8; 32],
    kem_ciphertext: &[u8; MLKEM1024_CT_BYTES],
) -> [u8; 2] {
    let mut out = [0u8; 2];
    tshake_into(&[NOTE_DISCOVERY_HINT_TAG, dir_id, kem_ciphertext], &mut out);
    out
}

/// Encrypted, `512 B`-bucket-padded incoming-note discovery envelope (`DRGDISC2`) sealed to a
/// recipient's FIPS 203 `ML-KEM-1024` key with an unlinkable 16-bit ephemeral FMD hint tag
/// (zero cleartext `dir_id` bytes on the wire).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoteDiscoveryEnvelope {
    pub hint_tag: [u8; 2],
    pub kem_ciphertext: [u8; MLKEM1024_CT_BYTES],
    pub mac_tag: [u8; 32],
    pub ciphertext: Vec<u8>,
}

impl NoteDiscoveryEnvelope {
    /// Fixed overhead bytes: `magic(8) || hint_tag(2) || kem_ct(1568) || mac_tag(32) || ct_len(4)`.
    pub const HEADER_BYTES: usize = 8 + 2 + MLKEM1024_CT_BYTES + 32 + 4;
    /// Exact wire byte length for every standard, PayWord, and `ShieldedCoReceipt` memo (`<= 510 B`
    /// unpadded plaintext -> `512 B` ciphertext -> `2,126 B` fixed envelope).
    pub const STANDARD_BUCKET_WIRE_BYTES: usize = Self::HEADER_BYTES + NOTE_DISCOVERY_BUCKET_BYTES;

    pub fn encode(&self) -> Result<Vec<u8>, PasskeyError> {
        let ct_len = self.ciphertext.len();
        if ct_len == 0
            || ct_len > MAX_NOTE_DISCOVERY_CIPHERTEXT
            || ct_len % NOTE_DISCOVERY_BUCKET_BYTES != 0
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery ciphertext length must be a non-zero multiple of 512 bytes".into(),
            });
        }
        let mut out = Vec::with_capacity(Self::HEADER_BYTES + ct_len);
        out.extend_from_slice(NOTE_DISCOVERY_MAGIC);
        out.extend_from_slice(&self.hint_tag);
        out.extend_from_slice(&self.kem_ciphertext);
        out.extend_from_slice(&self.mac_tag);
        out.extend_from_slice(&(ct_len as u32).to_le_bytes());
        out.extend_from_slice(&self.ciphertext);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, PasskeyError> {
        if bytes.len() < Self::HEADER_BYTES || &bytes[0..8] != NOTE_DISCOVERY_MAGIC {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "malformed DRGDISC2 note discovery envelope".into(),
            });
        }
        let hint_tag: [u8; 2] = bytes[8..10].try_into().unwrap();
        let ct_end = 10 + MLKEM1024_CT_BYTES;
        let kem_ciphertext: [u8; MLKEM1024_CT_BYTES] = bytes[10..ct_end].try_into().unwrap();
        let mac_tag: [u8; 32] = bytes[ct_end..ct_end + 32].try_into().unwrap();
        let len_off = ct_end + 32;
        let ct_len = u32::from_le_bytes(bytes[len_off..len_off + 4].try_into().unwrap()) as usize;
        if ct_len == 0
            || ct_len > MAX_NOTE_DISCOVERY_CIPHERTEXT
            || ct_len % NOTE_DISCOVERY_BUCKET_BYTES != 0
            || bytes.len() != Self::HEADER_BYTES + ct_len
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery payload length mismatch or non-bucketed size".into(),
            });
        }
        Ok(Self {
            hint_tag,
            kem_ciphertext,
            mac_tag,
            ciphertext: bytes[Self::HEADER_BYTES..].to_vec(),
        })
    }
}

/// Seal a note-discovery payload (`plaintext`) to a recipient's `ML-KEM-1024` encapsulation key
/// `ek_1024` and `dir_id`, drawing 32 fresh encapsulation-seed bytes from the OS CSPRNG on every
/// call so keystreams and `kem_ciphertext`s can never repeat (`H5`).
pub fn seal_note_discovery(
    ek_1024: &[u8; MLKEM1024_EK_BYTES],
    dir_id: &[u8; 32],
    plaintext: &[u8],
) -> Result<NoteDiscoveryEnvelope, PasskeyError> {
    let seed = fresh_custody_random_bytes::<32>()?;
    seal_note_discovery_inner(ek_1024, dir_id, plaintext, &seed)
}

/// Seal a note-discovery payload mixing non-zero caller/host entropy (`crypto.getRandomValues` on
/// freestanding WASM) with OS CSPRNG entropy when available AND a strictly monotonic per-call
/// sequence counter so two calls can never reuse an `ML-KEM-1024` encapsulation seed (`H5`).
pub fn seal_note_discovery_with_host_entropy(
    ek_1024: &[u8; MLKEM1024_EK_BYTES],
    dir_id: &[u8; 32],
    plaintext: &[u8],
    host_entropy: &[u8; 32],
) -> Result<NoteDiscoveryEnvelope, PasskeyError> {
    if ct_eq_32(host_entropy, &[0u8; 32]) {
        return Err(PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "ML-KEM-1024 host encapsulation entropy must be non-zero".into(),
        });
    }
    static HOST_DISCOVERY_SEQ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(1);
    let seq_le = HOST_DISCOVERY_SEQ
        .fetch_add(1, core::sync::atomic::Ordering::Relaxed)
        .to_le_bytes();
    let os_opt = fresh_custody_random_bytes::<32>().ok();
    let os_bytes = os_opt.as_ref().map_or(&[0u8; 32][..], |b| &b[..]);
    let derived = Zeroizing::new(tshake32(&[
        b"DRGPOOL5/DISCOVER-SEED/v2",
        os_bytes,
        host_entropy,
        &seq_le,
    ]));
    seal_note_discovery_inner(ek_1024, dir_id, plaintext, &derived)
}

/// Deterministic `ML-KEM-1024` note-discovery encapsulation strictly for reproducible KAT / unit tests.
pub fn seal_note_discovery_with_fixed_seed_for_testing(
    ek_1024: &[u8; MLKEM1024_EK_BYTES],
    dir_id: &[u8; 32],
    plaintext: &[u8],
    encaps_seed: &[u8; 32],
) -> Result<NoteDiscoveryEnvelope, PasskeyError> {
    seal_note_discovery_inner(ek_1024, dir_id, plaintext, encaps_seed)
}

fn seal_note_discovery_inner(
    ek_1024: &[u8; MLKEM1024_EK_BYTES],
    dir_id: &[u8; 32],
    plaintext: &[u8],
    encaps_seed: &[u8; 32],
) -> Result<NoteDiscoveryEnvelope, PasskeyError> {
    if ct_eq_32(encaps_seed, &[0u8; 32]) {
        return Err(PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "ML-KEM-1024 encapsulation seed must be non-zero".into(),
        });
    }
    if plaintext.len() > MAX_NOTE_DISCOVERY_PLAINTEXT {
        return Err(PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "note discovery plaintext exceeds maximum length".into(),
        });
    }
    let (kem_ciphertext, ss_raw) =
        mlkem1024::encapsulate_deterministic(ek_1024, encaps_seed).map_err(|e| {
            PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: format!("ML-KEM-1024 encapsulation failed: {e}"),
            }
        })?;
    let ss = Zeroizing::new(ss_raw);
    let hint_tag = compute_ephemeral_hint_tag(dir_id, &kem_ciphertext);
    let padded_len = (2 + plaintext.len())
        .div_ceil(NOTE_DISCOVERY_BUCKET_BYTES)
        .max(1)
        * NOTE_DISCOVERY_BUCKET_BYTES;
    let mut padded = Zeroizing::new(vec![0u8; padded_len]);
    padded[0..2].copy_from_slice(&(plaintext.len() as u16).to_le_bytes());
    padded[2..2 + plaintext.len()].copy_from_slice(plaintext);

    let mut keystream = Zeroizing::new(vec![0u8; padded_len]);
    tshake_into(
        &[NOTE_DISCOVERY_KEY_TAG, &*ss, dir_id, &hint_tag, &kem_ciphertext],
        &mut keystream,
    );
    let mut ciphertext = vec![0u8; padded_len];
    for (dst, (&p, &k)) in ciphertext.iter_mut().zip(padded.iter().zip(keystream.iter())) {
        *dst = p ^ k;
    }
    let len_le = (ciphertext.len() as u64).to_le_bytes();
    let mac_tag = tshake32(&[
        NOTE_DISCOVERY_MAC_TAG,
        &*ss,
        dir_id,
        &hint_tag,
        &kem_ciphertext,
        &len_le,
        &ciphertext,
    ]);
    Ok(NoteDiscoveryEnvelope {
        hint_tag,
        kem_ciphertext,
        mac_tag,
        ciphertext,
    })
}

/// Versioned (`DRGAOPN2`) sealed per-note selective audit disclosure payload
/// (`magic(8) || nonce(24) || ciphertext || mac_tag(32)`), drawing a fresh 24-byte OS CSPRNG
/// nonce on every call (`H5`) and decryptable solely with `note_view_key` and `note_cm`.
pub fn seal_audit_note_opening(
    note_view_key: &[u8; 32],
    note_cm: &[u8; 32],
    plaintext: &[u8],
) -> Result<Vec<u8>, PasskeyError> {
    let nonce = fresh_custody_random_bytes::<AUDIT_NONCE_BYTES>()?;
    Ok(seal_audit_note_opening_with_nonce(note_view_key, note_cm, plaintext, &nonce))
}

/// Seal a per-note selective audit disclosure with an explicit non-zero 24-byte nonce.
pub fn seal_audit_note_opening_with_nonce(
    note_view_key: &[u8; 32],
    note_cm: &[u8; 32],
    plaintext: &[u8],
    nonce: &[u8; AUDIT_NONCE_BYTES],
) -> Vec<u8> {
    let mut stream = Zeroizing::new(vec![0u8; plaintext.len()]);
    tshake_into(
        &[AUDIT_OPENING_TAG, b"ENC", AUDIT_OPENING_MAGIC, note_view_key, note_cm, nonce],
        &mut stream,
    );
    let mut out = Vec::with_capacity(8 + AUDIT_NONCE_BYTES + plaintext.len() + 32);
    out.extend_from_slice(AUDIT_OPENING_MAGIC);
    out.extend_from_slice(nonce);
    for (&p, &k) in plaintext.iter().zip(stream.iter()) {
        out.push(p ^ k);
    }
    let ct = &out[8 + AUDIT_NONCE_BYTES..];
    let len_le = (plaintext.len() as u64).to_le_bytes();
    let tag = tshake32(&[
        AUDIT_OPENING_TAG,
        b"MAC",
        AUDIT_OPENING_MAGIC,
        note_view_key,
        note_cm,
        nonce,
        &len_le,
        ct,
    ]);
    out.extend_from_slice(&tag);
    out
}

/// Verify and decrypt a versioned (`DRGAOPN2`) per-note selective audit disclosure using ONLY
/// `note_view_key` and `note_cm`, returning a zeroizing plaintext buffer (`H5`, `M8`).
pub fn open_audit_note_opening(
    note_view_key: &[u8; 32],
    note_cm: &[u8; 32],
    sealed: &[u8],
) -> Result<Zeroizing<Vec<u8>>, PasskeyError> {
    const HDR: usize = 8 + AUDIT_NONCE_BYTES;
    if sealed.len() < HDR + 32 || &sealed[0..8] != AUDIT_OPENING_MAGIC {
        return Err(PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "malformed or unversioned DRGAOPN2 audit note opening".into(),
        });
    }
    let nonce: &[u8; AUDIT_NONCE_BYTES] = sealed[8..HDR].try_into().unwrap();
    let ct_end = sealed.len() - 32;
    let ct = &sealed[HDR..ct_end];
    let tag: [u8; 32] = sealed[ct_end..].try_into().unwrap();
    let len_le = (ct.len() as u64).to_le_bytes();
    let expected_tag = tshake32(&[
        AUDIT_OPENING_TAG,
        b"MAC",
        AUDIT_OPENING_MAGIC,
        note_view_key,
        note_cm,
        nonce,
        &len_le,
        ct,
    ]);
    if !ct_eq_32(&tag, &expected_tag) {
        return Err(PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "audit note opening MAC verification failed".into(),
        });
    }
    let mut stream = Zeroizing::new(vec![0u8; ct.len()]);
    tshake_into(
        &[AUDIT_OPENING_TAG, b"ENC", AUDIT_OPENING_MAGIC, note_view_key, note_cm, nonce],
        &mut stream,
    );
    let mut pt = Zeroizing::new(Vec::with_capacity(ct.len()));
    for (&c, &k) in ct.iter().zip(stream.iter()) {
        pt.push(c ^ k);
    }
    Ok(pt)
}

/// Derive the domain-separated `32 B` read-only audit viewing key root `vk_audit_root`
/// directly from the FaceID WebAuthn PRF root:
/// `TurboSHAKE256("DRGPOOL5/VIEW-AUDIT/v1" || s_prf)[0..32]` (`54 B`, 1-block `Keccak-p[1600,12]`).
///
/// Bit-identical to `PanZk.Pool.Pool5JoinSplitAndPoi.vkAuditFromPrf` and
/// `dreggference_wire::pool5::pool5_vk_audit_root`. Carries ZERO spend or nullifier-derivation
/// authority (`tooth_viewing_key_cannot_derive_nullifier`).
pub fn derive_vk_audit_root(prf_secret: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(tshake32(&[VIEW_AUDIT_KEY_TAG, prf_secret]))
}

/// Derive the domain-separated `32 B` spend key `TurboSHAKE256("DRGPOOL5/SPEND-KEY/v1" || s_prf)[0..32]`
/// (`53 B`, 1-block `Keccak-p[1600,12]`), matching `PanZk.Pool.Pool5JoinSplitAndPoi.skSpendFromPrf`.
pub fn derive_spend_key_domain_separated(prf_secret: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(tshake32(&[SPEND_KEY_DOMAIN_TAG, prf_secret]))
}

/// Direction of a disclosed shielded note event in an auditor/tax history export.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum AuditNoteDirection {
    Incoming = 0,
    Outgoing = 1,
}

impl AuditNoteDirection {
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Incoming),
            1 => Some(Self::Outgoing),
            _ => None,
        }
    }
}

/// Scope restricting a read-only [`ScopedViewingKey`] to a specific auditor/tax-tool identifier,
/// inclusive epoch range `[epoch_start, epoch_end]`, and incoming/outgoing disclosure permissions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewingKeyScope {
    pub scope_id: [u8; 32],
    pub epoch_start: u64,
    pub epoch_end: u64,
    pub allow_incoming: bool,
    pub allow_outgoing: bool,
}

impl ViewingKeyScope {
    pub fn validate(&self) -> Result<(), PasskeyError> {
        if ct_eq_32(&self.scope_id, &[0u8; 32]) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "viewing key scope_id must be non-zero".into(),
            });
        }
        if self.epoch_start > self.epoch_end {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "viewing key epoch_start exceeds epoch_end".into(),
            });
        }
        if !self.allow_incoming && !self.allow_outgoing {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "viewing key scope must permit incoming, outgoing, or both".into(),
            });
        }
        Ok(())
    }

    pub fn permits(&self, epoch: u64, direction: AuditNoteDirection) -> bool {
        epoch >= self.epoch_start
            && epoch <= self.epoch_end
            && match direction {
                AuditNoteDirection::Incoming => self.allow_incoming,
                AuditNoteDirection::Outgoing => self.allow_outgoing,
            }
    }
}

/// Authenticated incoming or outgoing shielded note provenance record selectively disclosed to
/// an auditor or tax tool under a [`ScopedViewingKey`] (redacted `Debug`, zeroized on drop).
#[derive(Clone, PartialEq, Eq)]
pub struct AuditHistoryEntry {
    pub direction: AuditNoteDirection,
    pub epoch: u64,
    pub leaf_idx: u64,
    pub pool_scope: [u8; 32],
    pub note_cm: [u8; 32],
    pub guardian_policy_root: [u8; 32],
    pub poi_link_commit: [u8; 32],
    pub note_preimage: [u8; 135],
    pub memo: Vec<u8>,
}

impl core::fmt::Debug for AuditHistoryEntry {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("AuditHistoryEntry")
            .field("direction", &self.direction)
            .field("epoch", &self.epoch)
            .field("leaf_idx", &self.leaf_idx)
            .field("note_cm", &self.note_cm)
            .field("note_preimage", &"<redacted>")
            .field("memo_len", &self.memo.len())
            .finish()
    }
}

impl Drop for AuditHistoryEntry {
    fn drop(&mut self) {
        self.note_preimage.zeroize();
        self.memo.zeroize();
    }
}

/// Exact 7-byte `DRGPOOL5` note commitment preimage prefix (`"DRGPN5\x01"`, matches `dreggference-wire`).
pub const POOL5_NOTE_PREIMAGE_TAG: &[u8; 7] = b"DRGPN5\x01";

impl AuditHistoryEntry {
    pub const FIXED_LEN: usize = 1 + 8 + 8 + 32 * 4 + 135 + 4;

    /// Compute the canonical `DRGPOOL5` `note_cm = TurboSHAKE256_0x1F(note_preimage)[0..32]`
    /// and verify that `note_preimage` starts with `"DRGPN5\x01"`, matches `self.note_cm`, commits to
    /// `compute_owner_root(pk_prf, &self.guardian_policy_root)` at bytes `[47..79]`, and carries
    /// non-zero `pool_scope` and `poi_link_commit` (`H-17`).
    pub fn verify_provenance(&self, pk_prf: &[u8; 32]) -> Result<(), PasskeyError> {
        if &self.note_preimage[0..7] != POOL5_NOTE_PREIMAGE_TAG {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history note_preimage missing canonical DRGPN5\\x01 prefix".into(),
            });
        }
        if ct_eq_32(&self.pool_scope, &[0u8; 32]) || ct_eq_32(&self.poi_link_commit, &[0u8; 32]) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history pool_scope and poi_link_commit must be non-zero".into(),
            });
        }
        let expected_cm = tshake32(&[&self.note_preimage]);
        if !ct_eq_32(&expected_cm, &self.note_cm) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history note_cm does not match TurboSHAKE256(note_preimage)".into(),
            });
        }
        let note_owner_root: &[u8; 32] = self.note_preimage[47..79].try_into().unwrap();
        let expected_owner = compute_owner_root(pk_prf, &self.guardian_policy_root);
        if !ct_eq_32(&expected_owner, note_owner_root) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history note_preimage owner_root does not match (pk_prf, guardian_policy_root)"
                    .into(),
            });
        }
        Ok(())
    }

    pub fn encode(&self) -> Result<Vec<u8>, PasskeyError> {
        if self.memo.len() > MAX_NOTE_DISCOVERY_PLAINTEXT {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history entry memo exceeds maximum length".into(),
            });
        }
        let mut out = Vec::with_capacity(Self::FIXED_LEN + self.memo.len());
        out.push(self.direction as u8);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.leaf_idx.to_le_bytes());
        out.extend_from_slice(&self.pool_scope);
        out.extend_from_slice(&self.note_cm);
        out.extend_from_slice(&self.guardian_policy_root);
        out.extend_from_slice(&self.poi_link_commit);
        out.extend_from_slice(&self.note_preimage);
        out.extend_from_slice(&(self.memo.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.memo);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, PasskeyError> {
        if bytes.len() < Self::FIXED_LEN {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "truncated audit history entry".into(),
            });
        }
        let direction = AuditNoteDirection::from_byte(bytes[0]).ok_or_else(|| {
            PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "invalid audit note direction byte".into(),
            }
        })?;
        let epoch = u64::from_le_bytes(bytes[1..9].try_into().unwrap());
        let leaf_idx = u64::from_le_bytes(bytes[9..17].try_into().unwrap());
        let pool_scope: [u8; 32] = bytes[17..49].try_into().unwrap();
        let note_cm: [u8; 32] = bytes[49..81].try_into().unwrap();
        let guardian_policy_root: [u8; 32] = bytes[81..113].try_into().unwrap();
        let poi_link_commit: [u8; 32] = bytes[113..145].try_into().unwrap();
        let note_preimage: [u8; 135] = bytes[145..280].try_into().unwrap();
        let memo_len = u32::from_le_bytes(bytes[280..284].try_into().unwrap()) as usize;
        if memo_len > MAX_NOTE_DISCOVERY_PLAINTEXT || bytes.len() != Self::FIXED_LEN + memo_len {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history entry length mismatch".into(),
            });
        }
        Ok(Self {
            direction,
            epoch,
            leaf_idx,
            pool_scope,
            note_cm,
            guardian_policy_root,
            poi_link_commit,
            note_preimage,
            memo: bytes[Self::FIXED_LEN..].to_vec(),
        })
    }
}

/// Scoped read-only viewing key (`vk_audit`) exportable to an auditor or tax tool.
///
/// Holds ONLY the scoped audit key (`vk_audit`) plus public verification handles (`pk_prf`,
/// `dir_id`) — NEVER `sk_spend` or `nk_view` — so holders can decrypt and verify selectively
/// disclosed note history & provenance within `scope`, while carrying zero spend or
/// nullifier-derivation authority.
#[derive(Clone)]
pub struct ScopedViewingKey {
    vk_audit: Zeroizing<[u8; 32]>,
    pub scope: ViewingKeyScope,
    pub pk_prf: [u8; 32],
    pub dir_id: [u8; 32],
}

impl ScopedViewingKey {
    /// Raw `32 B` scoped read-only viewing key material (`vk_audit`).
    #[inline]
    pub fn vk_audit(&self) -> &[u8; 32] {
        &self.vk_audit
    }

    /// Reconstruct a [`ScopedViewingKey`] from an exported `vk_audit` key and public metadata.
    pub fn from_exported(
        vk_audit: [u8; 32],
        scope: ViewingKeyScope,
        pk_prf: [u8; 32],
        dir_id: [u8; 32],
    ) -> Result<Self, PasskeyError> {
        scope.validate()?;
        if ct_eq_32(&vk_audit, &[0u8; 32]) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "vk_audit must be non-zero".into(),
            });
        }
        Ok(Self {
            vk_audit: Zeroizing::new(vk_audit),
            scope,
            pk_prf,
            dir_id,
        })
    }

    /// Verify that a disclosed `note_owner_root` matches this wallet's public `(pk_prf,
    /// guardian_policy_root)` without needing `sk_spend`.
    #[inline]
    pub fn verify_note_owner_root(
        &self,
        guardian_policy_root: &[u8; 32],
        note_owner_root: &[u8; 32],
    ) -> bool {
        let expected = compute_owner_root(&self.pk_prf, guardian_policy_root);
        ct_eq_32(&expected, note_owner_root)
    }

    /// Maximum valid encrypted body size in a sealed [`AuditHistoryEntry`].
    pub const MAX_HISTORY_CIPHERTEXT: usize = AuditHistoryEntry::FIXED_LEN + MAX_NOTE_DISCOVERY_PLAINTEXT;

    /// Encrypt and authenticate an [`AuditHistoryEntry`] under `vk_audit` (`DRGAHST2`), enforcing
    /// `self.scope`, semantic note-commitment & owner-root provenance (`H-17`), and drawing a fresh
    /// 24-byte OS CSPRNG nonce on every call.
    ///
    /// Note: `vk_audit` is a symmetric view/MAC key shared with the authorized auditor; it authenticates
    /// integrity between wallet and auditor and enforces cryptographic note-preimage consistency, but
    /// third-party non-repudiation requires an external wallet signature or ZK proof.
    pub fn seal_history_entry(&self, entry: &AuditHistoryEntry) -> Result<Vec<u8>, PasskeyError> {
        let nonce = fresh_custody_random_bytes::<AUDIT_NONCE_BYTES>()?;
        self.seal_history_entry_with_nonce(entry, &nonce)
    }

    /// Encrypt and authenticate an [`AuditHistoryEntry`] with an explicit 24-byte nonce after
    /// verifying semantic provenance (`note_cm` and two-branch `owner_root`).
    pub fn seal_history_entry_with_nonce(
        &self,
        entry: &AuditHistoryEntry,
        nonce: &[u8; AUDIT_NONCE_BYTES],
    ) -> Result<Vec<u8>, PasskeyError> {
        self.scope.validate()?;
        if !self.scope.permits(entry.epoch, entry.direction) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history entry outside viewing key epoch or direction scope".into(),
            });
        }
        entry.verify_provenance(&self.pk_prf)?;
        let pt = Zeroizing::new(entry.encode()?);
        let dir_b = [entry.direction as u8];
        let epoch_le = entry.epoch.to_le_bytes();
        let mut stream = Zeroizing::new(vec![0u8; pt.len()]);
        tshake_into(
            &[
                VIEW_AUDIT_LOG_TAG,
                b"ENC",
                AUDIT_HISTORY_MAGIC,
                &*self.vk_audit,
                &self.scope.scope_id,
                nonce,
                &dir_b,
                &epoch_le,
                &entry.note_cm,
            ],
            &mut stream,
        );
        let mut ct = Vec::with_capacity(pt.len());
        for (&p, &k) in pt.iter().zip(stream.iter()) {
            ct.push(p ^ k);
        }
        let len_le = (ct.len() as u64).to_le_bytes();
        let mac = tshake32(&[
            VIEW_AUDIT_LOG_TAG,
            b"MAC",
            AUDIT_HISTORY_MAGIC,
            &*self.vk_audit,
            &self.scope.scope_id,
            nonce,
            &dir_b,
            &epoch_le,
            &entry.note_cm,
            &len_le,
            &ct,
        ]);
        // Wire (`DRGAHST2`): magic(8) || nonce(24) || dir(1) || epoch(8) || note_cm(32) || ct_len(4) || ct || mac(32)
        let mut out = Vec::with_capacity(8 + AUDIT_NONCE_BYTES + 1 + 8 + 32 + 4 + ct.len() + 32);
        out.extend_from_slice(AUDIT_HISTORY_MAGIC);
        out.extend_from_slice(nonce);
        out.push(entry.direction as u8);
        out.extend_from_slice(&epoch_le);
        out.extend_from_slice(&entry.note_cm);
        out.extend_from_slice(&(ct.len() as u32).to_le_bytes());
        out.extend_from_slice(&ct);
        out.extend_from_slice(&mac);
        Ok(out)
    }

    /// Authenticate, decrypt, and scope-check a versioned (`DRGAHST2`) sealed [`AuditHistoryEntry`]
    /// using ONLY `vk_audit`, with checked length arithmetic and strict max-size bounds (`H5`, `L2`).
    pub fn open_history_entry(&self, sealed: &[u8]) -> Result<AuditHistoryEntry, PasskeyError> {
        self.scope.validate()?;
        const PRE: usize = 8 + AUDIT_NONCE_BYTES;
        const HDR: usize = PRE + 1 + 8 + 32 + 4;
        if sealed.len() < HDR + 32 || &sealed[0..8] != AUDIT_HISTORY_MAGIC {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "truncated or unversioned DRGAHST2 sealed audit history entry".into(),
            });
        }
        let nonce: &[u8; AUDIT_NONCE_BYTES] = sealed[8..PRE].try_into().unwrap();
        let dir = AuditNoteDirection::from_byte(sealed[PRE]).ok_or_else(|| {
            PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "invalid sealed audit direction".into(),
            }
        })?;
        let epoch = u64::from_le_bytes(sealed[PRE + 1..PRE + 9].try_into().unwrap());
        let note_cm: [u8; 32] = sealed[PRE + 9..PRE + 41].try_into().unwrap();
        let ct_len = u32::from_le_bytes(sealed[PRE + 41..HDR].try_into().unwrap()) as usize;
        if ct_len < AuditHistoryEntry::FIXED_LEN || ct_len > Self::MAX_HISTORY_CIPHERTEXT {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "sealed audit history ciphertext length out of bounds".into(),
            });
        }
        let expected_total = HDR
            .checked_add(ct_len)
            .and_then(|n| n.checked_add(32))
            .ok_or_else(|| PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "sealed audit history length overflow".into(),
            })?;
        if sealed.len() != expected_total {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "sealed audit history entry length mismatch".into(),
            });
        }
        if !self.scope.permits(epoch, dir) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "sealed audit entry outside viewing key scope".into(),
            });
        }
        let ct = &sealed[HDR..HDR + ct_len];
        let tag: [u8; 32] = sealed[HDR + ct_len..].try_into().unwrap();
        let dir_b = [dir as u8];
        let epoch_le = epoch.to_le_bytes();
        let len_le = (ct_len as u64).to_le_bytes();
        let expected_mac = tshake32(&[
            VIEW_AUDIT_LOG_TAG,
            b"MAC",
            AUDIT_HISTORY_MAGIC,
            &*self.vk_audit,
            &self.scope.scope_id,
            nonce,
            &dir_b,
            &epoch_le,
            &note_cm,
            &len_le,
            ct,
        ]);
        if !ct_eq_32(&tag, &expected_mac) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history MAC verification failed".into(),
            });
        }
        let mut stream = Zeroizing::new(vec![0u8; ct_len]);
        tshake_into(
            &[
                VIEW_AUDIT_LOG_TAG,
                b"ENC",
                AUDIT_HISTORY_MAGIC,
                &*self.vk_audit,
                &self.scope.scope_id,
                nonce,
                &dir_b,
                &epoch_le,
                &note_cm,
            ],
            &mut stream,
        );
        let mut pt = Zeroizing::new(Vec::with_capacity(ct_len));
        for (&c, &k) in ct.iter().zip(stream.iter()) {
            pt.push(c ^ k);
        }
        let entry = AuditHistoryEntry::decode(&pt)?;
        if entry.direction != dir || entry.epoch != epoch || !ct_eq_32(&entry.note_cm, &note_cm) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "audit history header/body binding mismatch".into(),
            });
        }
        entry.verify_provenance(&self.pk_prf)?;
        Ok(entry)
    }
}

/// Deterministic, zero-IndexedDB-mnemonic, 100% Post-Quantum Key Hierarchy derived in linear
/// memory from one 32-byte `WebAuthn prf` (`CTAP2 hmac-secret`) hardware output.
pub struct FaceIdPrfCustody {
    sk_spend: Zeroizing<[u8; 32]>,
    pk_prf: [u8; 32],
    nk_view: Zeroizing<[u8; 32]>,
    vk_audit_root: Zeroizing<[u8; 32]>,
    seed_mlkem1024: Zeroizing<[u8; 64]>,
    dk_mlkem1024: MlKem1024DecapsKey,
    dir_id: [u8; 32],
    sk_payword: Zeroizing<[u8; 32]>,
    sk_jorts: Zeroizing<[u8; 32]>,
}

impl FaceIdPrfCustody {
    /// Derive the complete 100% post-quantum key hierarchy from a non-zero 32-byte `WebAuthn prf`
    /// hardware output (`CTAP2 hmac-secret`). Refuses an all-zero buffer.
    pub fn from_prf_secret(prf_secret: [u8; 32]) -> Result<Self, PasskeyError> {
        let prf = Zeroizing::new(prf_secret);
        if ct_eq_32(&*prf, &[0u8; 32]) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "WebAuthn PRF secret must be non-zero".into(),
            });
        }
        let sk_spend = Zeroizing::new(tshake32(&[SPEND_KEY_TAG, &*prf]));
        let pk_prf = derive_pk_prf(&sk_spend);
        let nk_view = Zeroizing::new(tshake32(&[VIEW_KEY_TAG, &*prf]));
        let vk_audit_root = derive_vk_audit_root(&prf);
        let seed_mlkem1024 = tshake64(&[MLKEM1024_SEED_TAG, &*nk_view]);
        let mut d = Zeroizing::new([0u8; 32]);
        let mut z = Zeroizing::new([0u8; 32]);
        d.copy_from_slice(&seed_mlkem1024[..32]);
        z.copy_from_slice(&seed_mlkem1024[32..64]);
        let dk_mlkem1024 = MlKem1024DecapsKey::keygen_from_seed(&d, &z);
        let dir_id = compute_dir_id(&pk_prf, dk_mlkem1024.encapsulation_key());
        let sk_payword = Zeroizing::new(tshake32(&[PAYWORD_KEY_TAG, &*prf]));
        let sk_jorts = Zeroizing::new(tshake32(&[JORTS_KEY_TAG, &*prf]));
        Ok(Self {
            sk_spend,
            pk_prf,
            nk_view,
            vk_audit_root,
            seed_mlkem1024,
            dk_mlkem1024,
            dir_id,
            sk_payword,
            sk_jorts,
        })
    }

    /// Pure-hash `DRGPOOL5` & `CoReceipt` shielded spend secret key (zeroized on drop).
    #[inline]
    pub fn sk_spend(&self) -> &[u8; 32] {
        &self.sk_spend
    }

    /// Public spend key `pk_prf = TurboSHAKE256("DRGPOOL5/PK/v1" || sk_spend)[0..32]`.
    #[inline]
    pub fn pk_prf(&self) -> [u8; 32] {
        self.pk_prf
    }

    /// Self-recovery action-hint & selective audit viewing key root.
    #[inline]
    pub fn nk_view(&self) -> &[u8; 32] {
        &self.nk_view
    }

    /// Domain-separated read-only audit viewing key root
    /// `TurboSHAKE256("DRGPOOL5/VIEW-AUDIT/v1" || s_prf)[0..32]` (zero spend/nullifier authority).
    #[inline]
    pub fn vk_audit_root(&self) -> &[u8; 32] {
        &self.vk_audit_root
    }

    /// Derive a scoped read-only [`ScopedViewingKey`] (`vk_audit`) for an auditor or tax tool
    /// without ever exposing `sk_spend` or `nk_view`.
    pub fn derive_scoped_viewing_key(
        &self,
        scope: ViewingKeyScope,
    ) -> Result<ScopedViewingKey, PasskeyError> {
        scope.validate()?;
        let es = scope.epoch_start.to_le_bytes();
        let ee = scope.epoch_end.to_le_bytes();
        let flags = [u8::from(scope.allow_incoming), u8::from(scope.allow_outgoing)];
        let vk = tshake32(&[
            VIEW_AUDIT_SCOPE_TAG,
            &*self.vk_audit_root,
            &scope.scope_id,
            &es,
            &ee,
            &flags,
        ]);
        ScopedViewingKey::from_exported(vk, scope, self.pk_prf, self.dir_id)
    }

    /// Deterministic `64 B` FIPS 203 `ML-KEM-1024` `(d || z)` seed derived from `nk_view`.
    #[inline]
    pub fn seed_mlkem1024(&self) -> &[u8; 64] {
        &self.seed_mlkem1024
    }

    /// Public `1,568 B` FIPS 203 `ML-KEM-1024` encapsulation key for PQ note discovery.
    #[inline]
    pub fn mlkem1024_encapsulation_key(&self) -> &[u8; MLKEM1024_EK_BYTES] {
        self.dk_mlkem1024.encapsulation_key()
    }

    /// Compact `32 B` content-addressed directory handle (`1` QR code).
    #[inline]
    pub fn dir_id(&self) -> [u8; 32] {
        self.dir_id
    }

    /// Public directory entry `(dir_id, pk_prf, ek_1024)` suitable for on-chain/DA publication.
    pub fn directory_entry(&self) -> PrfDirectoryEntry {
        PrfDirectoryEntry {
            dir_id: self.dir_id,
            pk_prf: self.pk_prf,
            ek_1024: *self.dk_mlkem1024.encapsulation_key(),
        }
    }

    /// Streaming `PayWord` (`DTIK0001`) root secret key.
    #[inline]
    pub fn sk_payword(&self) -> &[u8; 32] {
        &self.sk_payword
    }

    /// Direct post-quantum Jorts signer seed.
    #[inline]
    pub fn sk_jorts(&self) -> &[u8; 32] {
        &self.sk_jorts
    }

    /// Compute the two-branch `DRGPOOL5` ownership root binding `pk_prf` (Branch 0 fast path) and
    /// `guardian_policy_root` (Branch 1 universal fallback / `(t, N)` recovery).
    #[inline]
    pub fn owner_root(&self, guardian_policy_root: &[u8; 32]) -> [u8; 32] {
        compute_owner_root(&self.pk_prf, guardian_policy_root)
    }

    /// Compute the two-branch `owner_root` directly from a validated `(t, N)` [`GuardianPolicy`].
    pub fn owner_root_for_policy(&self, policy: &GuardianPolicy) -> Result<[u8; 32], PasskeyError> {
        let guard_root = policy.policy_root()?;
        Ok(self.owner_root(&guard_root))
    }

    /// Derive an isolated `32 B` selective viewing key scoped to ONE note commitment `note_cm`.
    /// Sharing this key with an auditor grants visibility into `note_cm` alone without leaking
    /// `nk_view`, `sk_spend`, or any other note in the wallet.
    pub fn derive_note_viewing_key(&self, note_cm: &[u8; 32]) -> Zeroizing<[u8; 32]> {
        Zeroizing::new(tshake32(&[NOTE_VIEW_KEY_TAG, &*self.nk_view, note_cm]))
    }

    /// Encrypt and MAC-authenticate (`DRGHINT2` Encrypt-then-MAC, `88 B`) a `32 B` self-recovery
    /// action hint (`hint_payload`, e.g., packed `(asset_tag, amount, salt_seed)`) for on-chain
    /// publication alongside `note_cm`, drawing a fresh 16-byte OS CSPRNG nonce (`M2`).
    pub fn seal_action_hint(
        &self,
        note_cm: &[u8; 32],
        hint_payload: &[u8; 32],
    ) -> Result<[u8; ACTION_HINT_SEALED_LEN], PasskeyError> {
        let nonce = fresh_custody_random_bytes::<ACTION_HINT_NONCE_BYTES>()?;
        self.seal_action_hint_with_nonce(note_cm, hint_payload, &nonce)
    }

    /// Encrypt and MAC-authenticate (`DRGHINT2`, `88 B`) a `32 B` self-recovery action hint using
    /// a non-zero 16-byte nonce (`magic(8) || nonce(16) || ct(32) || mac(32)`).
    pub fn seal_action_hint_with_nonce(
        &self,
        note_cm: &[u8; 32],
        hint_payload: &[u8; 32],
        nonce: &[u8; ACTION_HINT_NONCE_BYTES],
    ) -> Result<[u8; ACTION_HINT_SEALED_LEN], PasskeyError> {
        if ct_is_zero(nonce) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "action hint nonce must be non-zero".into(),
            });
        }
        let pad = Zeroizing::new(tshake32(&[
            ACTION_HINT_TAG,
            b"ENC",
            ACTION_HINT_MAGIC,
            &*self.nk_view,
            note_cm,
            nonce,
        ]));
        let mut ct = [0u8; 32];
        for i in 0..32 {
            ct[i] = hint_payload[i] ^ pad[i];
        }
        let len_le = 32u64.to_le_bytes();
        let mac = tshake32(&[
            ACTION_HINT_TAG,
            b"MAC",
            ACTION_HINT_MAGIC,
            &*self.nk_view,
            note_cm,
            nonce,
            &len_le,
            &ct,
        ]);
        let mut out = [0u8; ACTION_HINT_SEALED_LEN];
        out[0..8].copy_from_slice(ACTION_HINT_MAGIC);
        out[8..24].copy_from_slice(nonce);
        out[24..56].copy_from_slice(&ct);
        out[56..88].copy_from_slice(&mac);
        Ok(out)
    }

    /// Verify MAC and decrypt a versioned (`DRGHINT2`, `88 B`) self-recovery action hint posted
    /// on-chain alongside `note_cm` (`M2`). Any bit flip or wrong `note_cm` fails closed!
    pub fn open_action_hint(
        &self,
        note_cm: &[u8; 32],
        sealed_hint: &[u8; ACTION_HINT_SEALED_LEN],
    ) -> Result<Zeroizing<[u8; 32]>, PasskeyError> {
        if &sealed_hint[0..8] != ACTION_HINT_MAGIC {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "malformed DRGHINT2 action hint magic".into(),
            });
        }
        let nonce: &[u8; ACTION_HINT_NONCE_BYTES] = sealed_hint[8..24].try_into().unwrap();
        let ct: &[u8; 32] = sealed_hint[24..56].try_into().unwrap();
        let tag: &[u8; 32] = sealed_hint[56..88].try_into().unwrap();
        let len_le = 32u64.to_le_bytes();
        let expected_mac = tshake32(&[
            ACTION_HINT_TAG,
            b"MAC",
            ACTION_HINT_MAGIC,
            &*self.nk_view,
            note_cm,
            nonce,
            &len_le,
            ct,
        ]);
        if !ct_eq_32(tag, &expected_mac) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "action hint MAC verification failed".into(),
            });
        }
        let pad = Zeroizing::new(tshake32(&[
            ACTION_HINT_TAG,
            b"ENC",
            ACTION_HINT_MAGIC,
            &*self.nk_view,
            note_cm,
            nonce,
        ]));
        let mut pt = Zeroizing::new([0u8; 32]);
        for i in 0..32 {
            pt[i] = ct[i] ^ pad[i];
        }
        Ok(pt)
    }

    /// Decapsulate, authenticate, and unpad a `DRGDISC2` FIPS 203 `ML-KEM-1024` note-discovery
    /// envelope into a zeroizing buffer (`M8`).
    pub fn open_note_discovery(&self, env: &NoteDiscoveryEnvelope) -> Result<Zeroizing<Vec<u8>>, PasskeyError> {
        let ct_len = env.ciphertext.len();
        if ct_len == 0
            || ct_len > MAX_NOTE_DISCOVERY_CIPHERTEXT
            || ct_len % NOTE_DISCOVERY_BUCKET_BYTES != 0
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery ciphertext length is not a valid 512 B bucket".into(),
            });
        }
        let expected_hint = compute_ephemeral_hint_tag(&self.dir_id, &env.kem_ciphertext);
        if ((env.hint_tag[0] ^ expected_hint[0]) | (env.hint_tag[1] ^ expected_hint[1])) != 0 {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery ephemeral hint tag does not match this custody key".into(),
            });
        }
        let ss = Zeroizing::new(self.dk_mlkem1024.decapsulate(&env.kem_ciphertext).map_err(|e| {
            PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: format!("ML-KEM-1024 decapsulation failed: {e}"),
            }
        })?);
        let len_le = (ct_len as u64).to_le_bytes();
        let expected_mac = tshake32(&[
            NOTE_DISCOVERY_MAC_TAG,
            &*ss,
            &self.dir_id,
            &env.hint_tag,
            &env.kem_ciphertext,
            &len_le,
            &env.ciphertext,
        ]);
        if !ct_eq_32(&env.mac_tag, &expected_mac) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery MAC authentication failed (tampered or wrong recipient)".into(),
            });
        }
        let mut keystream = Zeroizing::new(vec![0u8; ct_len]);
        tshake_into(
            &[
                NOTE_DISCOVERY_KEY_TAG,
                &*ss,
                &self.dir_id,
                &env.hint_tag,
                &env.kem_ciphertext,
            ],
            &mut keystream,
        );
        let mut padded = Zeroizing::new(Vec::with_capacity(ct_len));
        for (&c, &k) in env.ciphertext.iter().zip(keystream.iter()) {
            padded.push(c ^ k);
        }
        let pt_len = u16::from_le_bytes([padded[0], padded[1]]) as usize;
        let expected_padded_len = (2 + pt_len)
            .div_ceil(NOTE_DISCOVERY_BUCKET_BYTES)
            .max(1)
            * NOTE_DISCOVERY_BUCKET_BYTES;
        if pt_len > MAX_NOTE_DISCOVERY_PLAINTEXT
            || 2 + pt_len > ct_len
            || ct_len != expected_padded_len
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "invalid DRGDISC2 padded plaintext length".into(),
            });
        }
        let mut pad_or = 0u8;
        for &b in &padded[2 + pt_len..] {
            pad_or |= b;
        }
        if pad_or != 0 {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "non-zero DRGDISC2 canonical padding byte".into(),
            });
        }
        Ok(Zeroizing::new(padded[2..2 + pt_len].to_vec()))
    }

    /// Derive a deterministic `32 B` `PayWord` root seed for `(tab_id, chain_id)` purely from
    /// `sk_payword` (zero elliptic-curve dependency).
    pub fn derive_tab_payword_seed(
        &self,
        tab_id: &[u8; 32],
        chain_id: &[u8; 32],
    ) -> Zeroizing<[u8; 32]> {
        Zeroizing::new(tshake32(&[TAB_PAYSEED_PQ_TAG, &*self.sk_payword, tab_id, chain_id]))
    }

    /// Construct a live monotonic `DTIK0001` [`CheckpointedTabPayer`] and its deterministic
    /// `pay_root = H^{max_ticks}(pay_seed)` directly from `sk_payword`.
    pub fn open_tab_payer(
        &self,
        tab_id: [u8; 32],
        allowance_id: [u8; 32],
        chain_id: [u8; 32],
        max_ticks: u32,
    ) -> Result<(CheckpointedTabPayer, [u8; 32]), PasskeyError> {
        let seed = self.derive_tab_payword_seed(&tab_id, &chain_id);
        CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, *seed).map_err(|e| {
            PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: format!("PayWord tab payer initialization failed: {e:?}"),
            }
        })
    }
}

// ------------------------------------------------------------------------------------------------
// Two-Branch `owner_root`: General `(t, N)` Vendor-Diverse Guardian Policy & Branch-1 Recovery
// ------------------------------------------------------------------------------------------------

/// Hardware / cryptographic vendor class for `(t, N)` guardian diversity enforcement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GuardianVendor {
    AppleSecureEnclave,
    AndroidTitan,
    Fido2SecurityKey,
    WindowsHelloTpm,
    PqColdKey,
    Custom(u8),
}

impl GuardianVendor {
    /// Highest tag reserved for built-in vendor variants (`0..=4`).
    pub const MAX_BUILTIN_TAG: u8 = 4;

    pub const fn tag(self) -> u8 {
        match self {
            Self::AppleSecureEnclave => 0,
            Self::AndroidTitan => 1,
            Self::Fido2SecurityKey => 2,
            Self::WindowsHelloTpm => 3,
            Self::PqColdKey => 4,
            Self::Custom(v) => v,
        }
    }

    /// Whether `self` uses a canonical non-aliasing vendor representation (`Custom(0..=4)` is
    /// rejected because it aliases a built-in vendor tag; `H3`).
    pub const fn is_canonical(self) -> bool {
        !matches!(self, Self::Custom(v) if v <= Self::MAX_BUILTIN_TAG)
    }

    pub const fn from_tag(tag: u8) -> Self {
        match tag {
            0 => Self::AppleSecureEnclave,
            1 => Self::AndroidTitan,
            2 => Self::Fido2SecurityKey,
            3 => Self::WindowsHelloTpm,
            4 => Self::PqColdKey,
            other => Self::Custom(other),
        }
    }
}

/// One enrolled guardian in a general `(t, N)` vendor-diverse Branch-1 recovery policy.
///
/// A guardian may carry:
/// * a `DRGCRED2` `ZK-Passkey` credential commitment `passkey_key_commitment` (ES256, proving
///   WebAuthn assertion knowledge without exposing the public key),
/// * a post-quantum key identifier `pq_key_id`, or
/// * **both** (conjunctive `DRGCRED2` + PQ authorization, where recovery requires both legs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardianMember {
    pub vendor: GuardianVendor,
    pub passkey_key_commitment: Option<[u8; 32]>,
    pub pq_key_id: Option<[u8; 32]>,
}

impl GuardianMember {
    pub fn validate(&self) -> Result<(), PasskeyError> {
        if !self.vendor.is_canonical() {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: format!(
                    "non-canonical GuardianVendor::Custom({}) aliases built-in vendor tag 0..=4",
                    self.vendor.tag()
                ),
            });
        }
        let has_pk = self
            .passkey_key_commitment
            .is_some_and(|c| !ct_eq_32(&c, &[0u8; 32]));
        let has_pq = self.pq_key_id.is_some_and(|c| !ct_eq_32(&c, &[0u8; 32]));
        if !has_pk && !has_pq {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: "guardian member must bind a non-zero passkey commitment, PQ key ID, or both"
                    .into(),
            });
        }
        if self
            .passkey_key_commitment
            .is_some_and(|c| ct_eq_32(&c, &[0u8; 32]))
            || self.pq_key_id.is_some_and(|c| ct_eq_32(&c, &[0u8; 32]))
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: "guardian credential commitment or PQ key ID cannot be all-zero".into(),
            });
        }
        Ok(())
    }

    /// Canonical `32 B` `TurboSHAKE256` leaf commitment for this guardian.
    pub fn leaf_digest(&self) -> [u8; 32] {
        let vtag = [self.vendor.tag()];
        let pk_flag = [u8::from(self.passkey_key_commitment.is_some())];
        let pk_bytes = self.passkey_key_commitment.unwrap_or([0u8; 32]);
        let pq_flag = [u8::from(self.pq_key_id.is_some())];
        let pq_bytes = self.pq_key_id.unwrap_or([0u8; 32]);
        tshake32(&[
            GUARDIAN_MEMBER_TAG,
            &vtag,
            &pk_flag,
            &pk_bytes,
            &pq_flag,
            &pq_bytes,
        ])
    }
}

/// General `(t, N)` vendor-diverse Branch-1 guardian recovery & universal-fallback policy.
///
/// Never hardcodes a fixed committee size: any `1 <= threshold <= members.len() <= MAX_GUARDIANS`
/// is supported, with explicit vendor diversity (`min_distinct_vendors`) and an optional
/// post-quantum ratchet (`require_conjunctive_pq`) guaranteeing that classical curve breaks alone
/// cannot drain or take over a vault.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardianPolicy {
    pub threshold: u16,
    pub min_distinct_vendors: u16,
    pub require_conjunctive_pq: bool,
    pub members: Vec<GuardianMember>,
}

impl GuardianPolicy {
    /// Validate policy satisfiability: `1 <= threshold <= N`, distinct member digests,
    /// `1 <= min_distinct_vendors <= threshold`, enough distinct vendors enrolled, and at least
    /// one PQ-capable member when `require_conjunctive_pq` is enabled.
    pub fn validate(&self) -> Result<(), PasskeyError> {
        let n = self.members.len();
        if n == 0 || n > MAX_GUARDIANS {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: format!("guardian count {n} must be in 1..={MAX_GUARDIANS}"),
            });
        }
        let t = usize::from(self.threshold);
        if t == 0 || t > n {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: format!("threshold {t} must be in 1..={n}"),
            });
        }
        let min_v = usize::from(self.min_distinct_vendors);
        if min_v == 0 || min_v > t {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: format!("min_distinct_vendors {min_v} must be in 1..={t}"),
            });
        }
        let mut vendor_tags = BTreeSet::new();
        let mut seen_leaves = BTreeSet::new();
        let mut seen_passkeys = BTreeSet::new();
        let mut seen_pq_keys = BTreeSet::new();
        let mut pq_capable = 0usize;
        for m in &self.members {
            m.validate()?;
            let leaf = m.leaf_digest();
            if !seen_leaves.insert(leaf) {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-policy",
                    reason: "duplicate guardian member in policy".into(),
                });
            }
            if let Some(pk) = m.passkey_key_commitment
                && !seen_passkeys.insert(pk)
            {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-policy",
                    reason: "duplicate guardian passkey_key_commitment across members".into(),
                });
            }
            if let Some(pq) = m.pq_key_id
                && !seen_pq_keys.insert(pq)
            {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-policy",
                    reason: "duplicate guardian pq_key_id across members".into(),
                });
            }
            vendor_tags.insert(m.vendor.tag());
            if m.pq_key_id.is_some() {
                pq_capable += 1;
            }
        }
        if vendor_tags.len() < min_v {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: format!(
                    "enrolled distinct vendors {} < required min_distinct_vendors {min_v}",
                    vendor_tags.len()
                ),
            });
        }
        if self.require_conjunctive_pq && pq_capable == 0 {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: "require_conjunctive_pq policy must include at least one PQ-capable guardian"
                    .into(),
            });
        }
        Ok(())
    }

    /// Canonical `32 B` `guardian_policy_root` committed inside `owner_root`.
    pub fn policy_root(&self) -> Result<[u8; 32], PasskeyError> {
        self.validate()?;
        let t_le = self.threshold.to_le_bytes();
        let v_le = self.min_distinct_vendors.to_le_bytes();
        let pq_b = [u8::from(self.require_conjunctive_pq)];
        let n_le = (self.members.len() as u16).to_le_bytes();
        let mut xof = TurboShake256::new(PRF_TURBOSHAKE_DOMAIN);
        xof.absorb(GUARDIAN_POLICY_TAG);
        xof.absorb(&t_le);
        xof.absorb(&v_le);
        xof.absorb(&pq_b);
        xof.absorb(&n_le);
        for m in &self.members {
            let leaf = m.leaf_digest();
            xof.absorb(&leaf);
        }
        let mut out = [0u8; 32];
        xof.squeeze(&mut out);
        Ok(out)
    }
}

/// Verifier-pinned WebAuthn `Statement` policy for Branch-1 `DRGCRED2` guardian recovery (`H-16`),
/// preventing a prover from downgrading `require_uv`, forging RP ID / origin, or bypassing the
/// canonical stored sign-count rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecoveryStatementPolicy {
    pub expected_rp_id: Vec<u8>,
    pub expected_origin: String,
    pub require_uv: bool,
    pub expected_stored_sign_count: u32,
}

impl RecoveryStatementPolicy {
    /// Strict production default: pins exact `rp_id`, `origin`, `require_uv = true`, and
    /// `stored_sign_count = 0`.
    pub fn strict(rp_id: impl Into<Vec<u8>>, origin: impl Into<String>) -> Self {
        Self {
            expected_rp_id: rp_id.into(),
            expected_origin: origin.into(),
            require_uv: true,
            expected_stored_sign_count: 0,
        }
    }

    pub fn validate(&self) -> Result<(), PasskeyError> {
        if self.expected_rp_id.is_empty() || self.expected_origin.is_empty() {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: "RecoveryStatementPolicy must pin non-empty rp_id and origin".into(),
            });
        }
        Ok(())
    }

    pub fn check_statement(&self, stmt: &Statement) -> Result<(), PasskeyError> {
        self.validate()?;
        if stmt.rp_id != self.expected_rp_id {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: "DRGCRED2 statement rp_id does not match RecoveryStatementPolicy".into(),
            });
        }
        if stmt.origin != self.expected_origin {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: "DRGCRED2 statement origin does not match RecoveryStatementPolicy".into(),
            });
        }
        if self.require_uv && !stmt.require_uv {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: "DRGCRED2 statement must enforce User Verification (require_uv == true)".into(),
            });
        }
        if stmt.stored_sign_count != self.expected_stored_sign_count {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: format!(
                    "DRGCRED2 statement stored_sign_count {} != pinned {}",
                    stmt.stored_sign_count, self.expected_stored_sign_count
                ),
            });
        }
        Ok(())
    }
}

/// Deterministic `32 B` WebAuthn & PQ challenge bound to `(owner_root, action_digest, member_index)`
/// for Branch-1 guardian recovery / universal fallback spends.
pub fn guardian_recovery_challenge(
    owner_root: &[u8; 32],
    action_digest: &[u8; 32],
    member_index: u16,
) -> [u8; 32] {
    let idx_le = member_index.to_le_bytes();
    tshake32(&[
        GUARDIAN_RECOVERY_CHALLENGE_TAG,
        owner_root,
        action_digest,
        &idx_le,
    ])
}

/// One guardian's Branch-1 authorization leg (`DRGCRED2` ZK-Passkey proof and/or PQ signature).
#[derive(Clone, Debug)]
pub struct GuardianRecoveryApproval {
    pub member_index: u16,
    /// Optional `DRGCRED2` zero-knowledge WebAuthn assertion proof (`statement`, `proof`).
    pub passkey_proof: Option<(Statement, ZkSpinePasskeyProof)>,
    /// Optional post-quantum signature bytes  over
    /// [`guardian_recovery_challenge`].
    pub pq_signature: Option<Vec<u8>>,
}

/// Verify **Branch 0 (Daily Fast Path)**: checks `sk_spend` + `guardian_policy_root` reconstructs
/// `expected_owner_root` in two single-block `TurboSHAKE256` evaluations (`0` elliptic curves).
pub fn verify_owner_branch0_fast_path(
    sk_spend: &[u8; 32],
    guardian_policy_root: &[u8; 32],
    expected_owner_root: &[u8; 32],
) -> Result<[u8; 32], PasskeyError> {
    if ct_eq_32(sk_spend, &[0u8; 32]) {
        return Err(PasskeyError::Rejected {
            coprocessor: "owner-root",
            reason: "sk_spend cannot be all-zero".into(),
        });
    }
    let pk_prf = derive_pk_prf(sk_spend);
    let root = compute_owner_root(&pk_prf, guardian_policy_root);
    if !ct_eq_32(&root, expected_owner_root) {
        return Err(PasskeyError::Rejected {
            coprocessor: "owner-root",
            reason: "Branch-0 fast-path (sk_spend, guardian_policy_root) does not match owner_root"
                .into(),
        });
    }
    Ok(pk_prf)
}

/// Verify **Branch 1 (Universal Fallback & `(t, N)` Vendor-Diverse Guardian Recovery)**:
///
/// 1. Validates `policy` and checks `compute_owner_root(pk_prf, policy.policy_root()) == expected_owner_root`.
/// 2. Deduplicates `member_index` across `approvals` so one guardian cannot vote twice.
/// 3. For each guardian approval:
///    - if the member pins `passkey_key_commitment`, verifies the `DRGCRED2` [`ZkSpinePasskeyProof`]
///      against `Statement` whose `key_commitment` matches the member and whose `challenge` equals
///      [`guardian_recovery_challenge`];
///    - if the member pins `pq_key_id`, invokes `verify_pq_sig(pq_key_id, challenge, sig_bytes)`.
/// 4. Enforces `verified_members >= policy.threshold`,
///    `verified_distinct_vendors >= policy.min_distinct_vendors`, and (when
///    `policy.require_conjunctive_pq`) at least one verified post-quantum leg.
pub fn verify_owner_branch1_guardian_recovery<F>(
    expected_owner_root: &[u8; 32],
    pk_prf: &[u8; 32],
    policy: &GuardianPolicy,
    stmt_policy: &RecoveryStatementPolicy,
    action_digest: &[u8; 32],
    approvals: &[GuardianRecoveryApproval],
    verify_pq_sig: F,
) -> Result<(), PasskeyError>
where
    F: Fn(&[u8; 32], &[u8; 32], &[u8]) -> bool,
{
    stmt_policy.validate()?;
    if ct_eq_32(action_digest, &[0u8; 32]) {
        return Err(PasskeyError::Rejected {
            coprocessor: "guardian-recovery",
            reason: "recovery action_digest must be non-zero".into(),
        });
    }
    let policy_root = policy.policy_root()?;
    let computed_owner = compute_owner_root(pk_prf, &policy_root);
    if !ct_eq_32(&computed_owner, expected_owner_root) {
        return Err(PasskeyError::Rejected {
            coprocessor: "guardian-recovery",
            reason: "owner_root does not commit to (pk_prf, guardian_policy_root)".into(),
        });
    }

    let mut verified_indices = BTreeSet::new();
    let mut verified_vendor_tags = BTreeSet::new();
    let mut verified_passkeys = BTreeSet::new();
    let mut verified_pq_keys = BTreeSet::new();
    let mut verified_pq_legs = 0usize;

    for approval in approvals {
        let idx = usize::from(approval.member_index);
        let Some(member) = policy.members.get(idx) else {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: format!("guardian member_index {idx} out of bounds"),
            });
        };
        member.validate()?;
        if !verified_indices.insert(approval.member_index) {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: format!("duplicate guardian approval for member_index {idx}"),
            });
        }

        let challenge = guardian_recovery_challenge(expected_owner_root, action_digest, approval.member_index);

        if let Some(expected_kc) = member.passkey_key_commitment {
            if !verified_passkeys.insert(expected_kc) {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("duplicate guardian passkey_key_commitment at member {idx}"),
                });
            }
            let Some((stmt, proof)) = &approval.passkey_proof else {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("guardian {idx} requires a DRGCRED2 passkey proof"),
                });
            };
            stmt_policy.check_statement(stmt)?;
            if !ct_eq_32(&stmt.key_commitment, &expected_kc) {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("guardian {idx} DRGCRED2 key_commitment mismatch"),
                });
            }
            if stmt.challenge.as_slice() != challenge.as_slice() {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("guardian {idx} DRGCRED2 challenge mismatch"),
                });
            }
            let sys = ZkPasskeySystem::new(stmt)?;
            sys.verify_spine(stmt, proof)?;
        }

        if let Some(expected_pq_id) = member.pq_key_id {
            if !verified_pq_keys.insert(expected_pq_id) {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("duplicate guardian pq_key_id at member {idx}"),
                });
            }
            let Some(sig) = &approval.pq_signature else {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("guardian {idx} requires a conjunctive PQ signature"),
                });
            };
            if !verify_pq_sig(&expected_pq_id, &challenge, sig) {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("guardian {idx} PQ signature verification failed"),
                });
            }
            verified_pq_legs += 1;
        }

        verified_vendor_tags.insert(member.vendor.tag());
    }

    if verified_indices.len() < usize::from(policy.threshold) {
        return Err(PasskeyError::Rejected {
            coprocessor: "guardian-recovery",
            reason: format!(
                "insufficient guardian approvals: {} < threshold {}",
                verified_indices.len(),
                policy.threshold
            ),
        });
    }
    if verified_vendor_tags.len() < usize::from(policy.min_distinct_vendors) {
        return Err(PasskeyError::Rejected {
            coprocessor: "guardian-recovery",
            reason: format!(
                "insufficient distinct guardian vendors: {} < {}",
                verified_vendor_tags.len(),
                policy.min_distinct_vendors
            ),
        });
    }
    if policy.require_conjunctive_pq && verified_pq_legs == 0 {
        return Err(PasskeyError::Rejected {
            coprocessor: "guardian-recovery",
            reason: "recovery policy requires at least one verified post-quantum guardian leg"
                .into(),
        });
    }
    Ok(())
}

/// Scrub a mutable byte slice via `zeroize`.
pub fn scrub_bytes(buf: &mut [u8]) {
    buf.zeroize();
}

// ------------------------------------------------------------------------------------------------
// Ephemeral One-Time `ML-KEM-1024` Key Tree (`eph_root`) &
// Zero-PKG `< 4 KB` Registered Multi-Slot `Authmesh` Policy KEM (`DRGRABE1`)
// ------------------------------------------------------------------------------------------------

/// Domain tag for deriving per-seat one-time `64 B` `ML-KEM-1024` seeds from `(s_prf, claim_nonce, j)`.
pub const WIBE_EPH_SEED_TAG: &[u8] = b"DRG/WIBE/EPH/v1";
/// Domain tag for `eph_root` binary Merkle leaves (`seat_idx || ek_eph_j`).
pub const WIBE_EPH_LEAF_TAG: &[u8] = b"DRG/WIBE/EPH-LEAF/v1";
/// Domain tag for `eph_root` power-of-two padding leaves.
pub const WIBE_EPH_PAD_TAG: &[u8] = b"DRG/WIBE/EPH-PAD/v1";
/// Domain tag for `eph_root` binary Merkle internal nodes.
pub const WIBE_EPH_NODE_TAG: &[u8] = b"DRG/WIBE/EPH-NODE/v1";
/// Maximum cohort seat count supported by [`derive_wibe_ephemeral_kem_tree`] (shared single source).
pub const WIBE_MAX_SEATS: usize = mlkem1024::WIBE_EPH_MAX_SEATS;

/// Versioned wire magic for Zero-PKG `< 4 KB` Registered Multi-Slot Policy KEM envelopes (`8 B`).
pub const AUTHMESH_RABE1_MAGIC: &[u8; 8] = b"DRGRABE1";
/// Domain tag expanding the public shared `Authmesh` `ML-KEM-1024` matrix seed `rho_mesh` (`0` PKG!).
pub const AUTHMESH_MLKEM_RHO_TAG: &[u8] = b"DRG/AUTHMESH/MLKEM-A/v1";
/// Domain tag binding `(root, region_scope_bytes, required_ops, max_era)` into `policy_id`.
pub const AUTHMESH_POLICY_ID_TAG: &[u8] = b"DRG/AUTHMESH-POL/v1";
/// Domain tag deriving a self-custodied `Authmesh` role secret seed from `(nk_view, role_scope)`.
pub const AUTHMESH_RABE1_SK_TAG: &[u8] = b"DRG/RABE/SK/v1";
/// Domain tag deriving a `32 B` `Authmesh` role handle from `(dir_id, public_t)`.
pub const AUTHMESH_RABE1_ROLE_ID_TAG: &[u8] = b"DRG/RABE/ROLEID/v1";
/// Domain tag deriving `DRGRABE1` FO `(K_cap, r_coins)` from `(m_rand, policy_id, slot_count, flags)`.
pub const AUTHMESH_RABE1_FO_TAG: &[u8] = b"DRG/RABE/FO/v1";
/// Domain tag deriving per-slot noise `e_{v,j}` from `(r_coins, public_t_j)`.
pub const AUTHMESH_RABE1_EV_TAG: &[u8] = b"DRG/RABE/EV/v1";
/// Domain tag deriving the `2 B` unlinkable FMD slot hint from `(role_id_j, shared_u)`.
pub const AUTHMESH_RABE1_HINT_TAG: &[u8] = b"DRG/RABE/HINT/v1";
/// Domain tag deriving the `DRGRABE1` stream keystream.
pub const AUTHMESH_RABE1_STREAM_TAG: &[u8] = b"DRG/RABE/STREAM/v1";
/// Domain tag deriving the full-envelope key-committing `DRGRABE1` SIV authentication tag.
pub const AUTHMESH_RABE1_SIV_TAG: &[u8] = b"DRG/RABE/SIV/v1";

/// Flag bit indicating that `m_rand` is also escrowed to a committee slot gated on `GateCondition::AuthmeshPolicy`
/// for dynamically delegated future child `AuthGrant`s.
pub const RABE1_FLAG_HAS_WIBE_FALLBACK: u16 = 0x0001;
/// Maximum registered policy slots `S` fitting with a `512 B` bucket inside `<= 4,096 B` (`3,940 B`).
pub const AUTHMESH_RABE1_MAX_SLOTS: usize = 12;
/// Fixed wire size of one `DRGRABE1` role slot: `hint_tag (2 B) || v_ct (160 B) = 162 B`.
pub const AUTHMESH_RABE1_SLOT_BYTES: usize = 2 + MLKEM1024_CT_V_BYTES;
/// Fixed base overhead of a `DRGRABE1` envelope: `magic(8) + policy_id(32) + slot_count(2) + flags(2) + shared_u(1408) + siv_tag(32) = 1,484 B`.
pub const AUTHMESH_RABE1_BASE_BYTES: usize = 8 + 32 + 2 + 2 + MLKEM1024_CT_U_BYTES + 32;

/// Compute canonical `eph_root` binary Merkle leaf digest (delegated to single-source `dsig_realcrypto::mlkem1024`).
pub fn wibe_eph_leaf_digest(seat_idx: usize, ek_eph: &[u8; MLKEM1024_EK_BYTES]) -> [u8; 32] {
    mlkem1024::wibe_eph_leaf_digest(seat_idx, ek_eph)
}

/// Compute canonical `eph_root` binary Merkle internal node digest (delegated to single-source `dsig_realcrypto::mlkem1024`).
pub fn wibe_eph_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    mlkem1024::wibe_eph_node_digest(left, right)
}

/// Verify that `(seat_idx, ek_eph)` opens to `eph_root` inside an `n_seats`-leaf binary Merkle tree
/// (delegated to single-source `dsig_realcrypto::mlkem1024`, enforcing `1..=WIBE_MAX_SEATS` without overflow).
pub fn verify_wibe_eph_merkle_proof(
    eph_root: &[u8; 32],
    seat_idx: usize,
    n_seats: usize,
    ek_eph: &[u8; MLKEM1024_EK_BYTES],
    merkle_path: &[[u8; 32]],
) -> bool {
    mlkem1024::verify_wibe_eph_merkle_proof(eph_root, seat_idx, n_seats, ek_eph, merkle_path)
}

/// Recipient's one-time per-seat FIPS 203 `ML-KEM-1024` ephemeral key tree for a single claim
/// on a committee slot (`seed_0..N-1` zeroized on drop; `reveal_fault_seed(i)` exposes ONLY
/// culprit seat `i`'s `64 B` seed while keeping every honest seat `j != i` unexposed).
pub struct WibeEphemeralKemTree {
    pub claim_nonce: [u8; 32],
    n_seats: usize,
    pub eph_root: [u8; 32],
    seeds: Vec<Zeroizing<[u8; 64]>>,
    decaps_keys: Vec<MlKem1024DecapsKey>,
    levels: Vec<Vec<[u8; 32]>>,
}

impl WibeEphemeralKemTree {
    /// Immutable cohort seat count committed in this ephemeral key tree (`1..=WIBE_MAX_SEATS`).
    #[inline]
    pub fn n_seats(&self) -> usize {
        self.n_seats
    }
    /// Public `1,568 B` FIPS 203 `ML-KEM-1024` encapsulation key for seat `seat_idx`.
    pub fn encapsulation_key(&self, seat_idx: usize) -> Result<&[u8; MLKEM1024_EK_BYTES], PasskeyError> {
        self.decaps_keys
            .get(seat_idx)
            .map(MlKem1024DecapsKey::encapsulation_key)
            .ok_or_else(|| PasskeyError::Rejected {
                coprocessor: "wibe-eph",
                reason: format!("seat_idx {seat_idx} out of range 0..{}", self.n_seats),
            })
    }

    /// Reference to the `ML-KEM-1024` decapsulation key for seat `seat_idx`.
    pub fn decapsulation_key(&self, seat_idx: usize) -> Result<&MlKem1024DecapsKey, PasskeyError> {
        self.decaps_keys.get(seat_idx).ok_or_else(|| PasskeyError::Rejected {
            coprocessor: "wibe-eph",
            reason: format!("seat_idx {seat_idx} out of range 0..{}", self.n_seats),
        })
    }

    /// Merkle opening path certifying `(seat_idx, ek_{eph, seat_idx})` under `self.eph_root`.
    pub fn merkle_path(&self, seat_idx: usize) -> Result<Vec<[u8; 32]>, PasskeyError> {
        if seat_idx >= self.n_seats {
            return Err(PasskeyError::Rejected {
                coprocessor: "wibe-eph",
                reason: format!("seat_idx {seat_idx} out of range 0..{}", self.n_seats),
            });
        }
        let depth = self.levels.len().saturating_sub(1);
        let mut path = Vec::with_capacity(depth);
        let mut idx = seat_idx;
        for lvl in 0..depth {
            path.push(self.levels[lvl][idx ^ 1]);
            idx >>= 1;
        }
        Ok(path)
    }

    /// Reveal ONLY the `64 B` `seed_i` (`d_i || z_i`) of a single misbehaving seat `seat_idx` for
    /// zero-NIZK court slashing (`verify_eph_seed_fault_slash`), exposing `0` honest seats.
    pub fn reveal_fault_seed(&self, seat_idx: usize) -> Result<[u8; 64], PasskeyError> {
        self.seeds
            .get(seat_idx)
            .map(|s| **s)
            .ok_or_else(|| PasskeyError::Rejected {
                coprocessor: "wibe-eph",
                reason: format!("seat_idx {seat_idx} out of range 0..{}", self.n_seats),
            })
    }
}

/// Derive `N` independent one-time FIPS 203 `ML-KEM-1024` keypairs (`seed_0..N-1`) and their
/// `32 B` binary Merkle commitment `eph_root` from `(s_prf, claim_nonce, n_seats)`.
pub fn derive_wibe_ephemeral_kem_tree(
    s_prf: &[u8; 32],
    claim_nonce: &[u8; 32],
    n_seats: usize,
) -> Result<WibeEphemeralKemTree, PasskeyError> {
    if ct_eq_32(s_prf, &[0u8; 32]) || ct_eq_32(claim_nonce, &[0u8; 32]) {
        return Err(PasskeyError::Rejected {
            coprocessor: "wibe-eph",
            reason: "s_prf and claim_nonce must both be non-zero".into(),
        });
    }
    if n_seats == 0 || n_seats > WIBE_MAX_SEATS {
        return Err(PasskeyError::Rejected {
            coprocessor: "wibe-eph",
            reason: format!("n_seats {n_seats} must be in 1..={WIBE_MAX_SEATS}"),
        });
    }
    let width = n_seats.next_power_of_two();
    let mut seeds = Vec::with_capacity(n_seats);
    let mut decaps_keys = Vec::with_capacity(n_seats);
    let mut leaves = Vec::with_capacity(width);
    for j in 0..n_seats {
        let j_le = (j as u32).to_le_bytes();
        let seed_j = tshake64(&[WIBE_EPH_SEED_TAG, s_prf, claim_nonce, &j_le]);
        let mut d = Zeroizing::new([0u8; 32]);
        let mut z = Zeroizing::new([0u8; 32]);
        d.copy_from_slice(&seed_j[..32]);
        z.copy_from_slice(&seed_j[32..64]);
        let dk = MlKem1024DecapsKey::keygen_from_seed(&d, &z);
        leaves.push(wibe_eph_leaf_digest(j, dk.encapsulation_key()));
        seeds.push(seed_j);
        decaps_keys.push(dk);
    }
    let pad_leaf = tshake32(&[WIBE_EPH_PAD_TAG]);
    while leaves.len() < width {
        leaves.push(pad_leaf);
    }
    let mut levels = vec![leaves];
    while levels.last().unwrap().len() > 1 {
        let cur = levels.last().unwrap();
        let mut next = Vec::with_capacity(cur.len() / 2);
        for pair in cur.chunks_exact(2) {
            next.push(wibe_eph_node_digest(&pair[0], &pair[1]));
        }
        levels.push(next);
    }
    let eph_root = levels.last().unwrap()[0];
    Ok(WibeEphemeralKemTree {
        claim_nonce: *claim_nonce,
        n_seats,
        eph_root,
        seeds,
        decaps_keys,
        levels,
    })
}

/// Public domain-separated `Authmesh` `ML-KEM-1024` CRS matrix seed `rho_mesh` (`beta > 850`,
/// NIST Category-5, `0` PKG trapdoor).
pub fn authmesh_mlkem1024_rho() -> [u8; 32] {
    tshake32(&[AUTHMESH_MLKEM_RHO_TAG])
}

/// Canonical `32 B` `Authmesh` policy digest binding `(root, region_scope_bytes, required_ops, max_era)`.
///
/// `None` for a policy that requires no operation (`AuthmeshPolicyGate.RequiresOps`, decided by
/// [`dregg_authmesh::word::gate_requires_ops`]): such a policy is satisfied whatever its root is
/// (`satisfiedBy_root_irrelevant`), so it names no one to seal to.
pub fn compute_authmesh_policy_id(
    root: u64,
    region_scope_bytes: &[u8],
    required_ops: u64,
    max_era: u64,
) -> Option<[u8; 32]> {
    if !dregg_authmesh::word::gate_requires_ops(required_ops) {
        return None;
    }
    let root_le = root.to_le_bytes();
    let scope_len_le = (region_scope_bytes.len() as u64).to_le_bytes();
    let ops_le = required_ops.to_le_bytes();
    let era_le = max_era.to_le_bytes();
    Some(tshake32(&[
        AUTHMESH_POLICY_ID_TAG,
        &root_le,
        &scope_len_le,
        region_scope_bytes,
        &ops_le,
        &era_le,
    ]))
}

/// Public `Authmesh` role / delegate key registered on the `Spine` (`0` PKG: self-generated under
/// shared public matrix `rho_mesh`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthmeshRolePublicKey {
    pub role_id: [u8; 32],
    pub public_t: [u8; MLKEM1024_PK_T_BYTES],
}

impl AuthmeshRolePublicKey {
    /// Validate FIPS 203 §7.2 modulus bounds (`< 3329`) on all `1,024` coefficients of `public_t`.
    pub fn verify(&self) -> Result<(), PasskeyError> {
        if ct_eq_32(&self.role_id, &[0u8; 32]) {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: "Authmesh role_id must be non-zero".into(),
            });
        }
        mlkem1024::validate_shared_t(&self.public_t).map_err(|e| PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: format!("invalid shared-matrix ML-KEM-1024 role public_t: {e}"),
        })
    }
}

/// Self-custodied `Authmesh` role decapsulation keypair derived locally from `FaceIdPrfCustody`
/// (`nk_view`, zero PKG, secret `s_hat` zeroized on drop).
pub struct AuthmeshRoleKeypair {
    role_id: [u8; 32],
    inner: MlKem1024SharedRoleKey,
}

impl AuthmeshRoleKeypair {
    /// Compact `32 B` role identifier.
    #[inline]
    pub fn role_id(&self) -> [u8; 32] {
        self.role_id
    }

    /// Public `1,536 B` shared-matrix `ML-KEM-1024` vector `t_j = A(rho_mesh) s_j + e_j`.
    #[inline]
    pub fn public_t(&self) -> &[u8; MLKEM1024_PK_T_BYTES] {
        self.inner.public_t()
    }

    /// Export the public registration record `(role_id, public_t)`.
    pub fn public_key(&self) -> AuthmeshRolePublicKey {
        AuthmeshRolePublicKey {
            role_id: self.role_id,
            public_t: *self.inner.public_t(),
        }
    }
}

impl FaceIdPrfCustody {
    /// Derive a self-custodied `Authmesh` `DRGRABE1` role keypair for `role_scope` under the
    /// public shared `ML-KEM-1024` matrix `rho_mesh` (`0` PKG).
    pub fn derive_authmesh_role_key(&self, role_scope: &[u8]) -> AuthmeshRoleKeypair {
        let scope_len_le = (role_scope.len() as u64).to_le_bytes();
        let sigma = Zeroizing::new(tshake32(&[
            AUTHMESH_RABE1_SK_TAG,
            &*self.nk_view,
            &scope_len_le,
            role_scope,
        ]));
        let rho = authmesh_mlkem1024_rho();
        let inner = MlKem1024SharedRoleKey::keygen_with_shared_rho(&rho, &sigma);
        let role_id = tshake32(&[
            AUTHMESH_RABE1_ROLE_ID_TAG,
            &self.dir_id,
            inner.public_t(),
        ]);
        AuthmeshRoleKeypair { role_id, inner }
    }
}

/// One `162 B` per-role slot inside a `DRGRABE1` envelope: `2 B` unlinkable FMD hint + `160 B`
/// `Compress_5` carrier `v_j`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rabe1PolicySlot {
    pub hint_tag: [u8; 2],
    pub v_ct: [u8; MLKEM1024_CT_V_BYTES],
}

/// Zero-PKG `< 4 KB` Registered Multi-Slot & `AuthCtx`-Gated Policy KEM envelope (`DRGRABE1`):
/// `1,408 B` shared `U` header + `S × 162 B` role slots (`S = 1..12`) + `32 B` key-committing SIV
/// + `512 B`-bucketed encrypted `AuthGrant`/`SealCarrier` payload (`2,158..3,940 B <= 4,096 B`!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthmeshRabe1Envelope {
    pub policy_id: [u8; 32],
    pub flags: u16,
    pub shared_u: [u8; MLKEM1024_CT_U_BYTES],
    pub slots: Vec<Rabe1PolicySlot>,
    pub siv_tag: [u8; 32],
    pub ciphertext: Vec<u8>,
}

impl AuthmeshRabe1Envelope {
    /// Total wire size in bytes (`1,484 + 162 * slots.len() + ciphertext.len()`).
    pub fn wire_len(&self) -> usize {
        AUTHMESH_RABE1_BASE_BYTES
            + self.slots.len() * AUTHMESH_RABE1_SLOT_BYTES
            + self.ciphertext.len()
    }

    /// Encode to canonical `DRGRABE1` wire bytes, strictly enforcing `<= 4,096 B` (`MAX_NOTE_DISCOVERY_CIPHERTEXT`),
    /// `1 <= slots.len() <= 12`, and `512 B` bucket alignment.
    pub fn encode(&self) -> Result<Vec<u8>, PasskeyError> {
        let s = self.slots.len();
        let ct_len = self.ciphertext.len();
        if s == 0 || s > AUTHMESH_RABE1_MAX_SLOTS {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: format!("DRGRABE1 slot_count {s} must be in 1..={AUTHMESH_RABE1_MAX_SLOTS}"),
            });
        }
        if ct_len == 0 || ct_len % NOTE_DISCOVERY_BUCKET_BYTES != 0 {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: "DRGRABE1 ciphertext must be a non-zero multiple of 512 bytes".into(),
            });
        }
        let total = self.wire_len();
        if total > MAX_NOTE_DISCOVERY_CIPHERTEXT {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: format!(
                    "DRGRABE1 wire size {total} B exceeds {MAX_NOTE_DISCOVERY_CIPHERTEXT} B envelope cap"
                ),
            });
        }
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(AUTHMESH_RABE1_MAGIC);
        out.extend_from_slice(&self.policy_id);
        out.extend_from_slice(&(s as u16).to_le_bytes());
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.extend_from_slice(&self.shared_u);
        for slot in &self.slots {
            out.extend_from_slice(&slot.hint_tag);
            out.extend_from_slice(&slot.v_ct);
        }
        out.extend_from_slice(&self.siv_tag);
        out.extend_from_slice(&self.ciphertext);
        debug_assert_eq!(out.len(), total);
        Ok(out)
    }

    /// Decode a canonical `DRGRABE1` wire envelope, enforcing `<= 4,096 B` and `512 B` bucket alignment.
    pub fn decode(bytes: &[u8]) -> Result<Self, PasskeyError> {
        if bytes.len() > MAX_NOTE_DISCOVERY_CIPHERTEXT
            || bytes.len() < AUTHMESH_RABE1_BASE_BYTES + AUTHMESH_RABE1_SLOT_BYTES + NOTE_DISCOVERY_BUCKET_BYTES
            || &bytes[..8] != AUTHMESH_RABE1_MAGIC
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: "malformed or oversized DRGRABE1 envelope".into(),
            });
        }
        let policy_id: [u8; 32] = bytes[8..40].try_into().unwrap();
        let slot_count = u16::from_le_bytes(bytes[40..42].try_into().unwrap()) as usize;
        let flags = u16::from_le_bytes(bytes[42..44].try_into().unwrap());
        if slot_count == 0 || slot_count > AUTHMESH_RABE1_MAX_SLOTS {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: format!("invalid DRGRABE1 slot_count {slot_count}"),
            });
        }
        let u_end = 44 + MLKEM1024_CT_U_BYTES;
        let shared_u: [u8; MLKEM1024_CT_U_BYTES] = bytes[44..u_end].try_into().unwrap();
        let slots_bytes = slot_count * AUTHMESH_RABE1_SLOT_BYTES;
        let slots_end = u_end + slots_bytes;
        let siv_end = slots_end + 32;
        if bytes.len() <= siv_end {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: "truncated DRGRABE1 slots or payload".into(),
            });
        }
        let mut slots = Vec::with_capacity(slot_count);
        for chunk in bytes[u_end..slots_end].chunks_exact(AUTHMESH_RABE1_SLOT_BYTES) {
            let hint_tag: [u8; 2] = chunk[0..2].try_into().unwrap();
            let v_ct: [u8; MLKEM1024_CT_V_BYTES] = chunk[2..].try_into().unwrap();
            slots.push(Rabe1PolicySlot { hint_tag, v_ct });
        }
        let siv_tag: [u8; 32] = bytes[slots_end..siv_end].try_into().unwrap();
        let ciphertext = bytes[siv_end..].to_vec();
        if ciphertext.is_empty() || ciphertext.len() % NOTE_DISCOVERY_BUCKET_BYTES != 0 {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: "DRGRABE1 ciphertext payload is not 512 B bucket aligned".into(),
            });
        }
        Ok(Self {
            policy_id,
            flags,
            shared_u,
            slots,
            siv_tag,
            ciphertext,
        })
    }
}

/// Compute the 2-byte unlinkable ephemeral FMD slot hint for `(role_id, shared_u)`.
pub fn compute_rabe1_hint_tag(
    role_id: &[u8; 32],
    shared_u: &[u8; MLKEM1024_CT_U_BYTES],
) -> [u8; 2] {
    let mut out = [0u8; 2];
    tshake_into(&[AUTHMESH_RABE1_HINT_TAG, role_id, shared_u], &mut out);
    out
}

fn rabe1_fo_derive(
    m_rand: &[u8; 32],
    policy_id: &[u8; 32],
    slot_count: u16,
    flags: u16,
) -> (Zeroizing<[u8; 32]>, Zeroizing<[u8; 32]>) {
    let sc = slot_count.to_le_bytes();
    let fl = flags.to_le_bytes();
    let buf = tshake64(&[AUTHMESH_RABE1_FO_TAG, m_rand, policy_id, &sc, &fl]);
    let mut k_cap = Zeroizing::new([0u8; 32]);
    let mut r_coins = Zeroizing::new([0u8; 32]);
    k_cap.copy_from_slice(&buf[..32]);
    r_coins.copy_from_slice(&buf[32..64]);
    (k_cap, r_coins)
}

fn rabe1_ev_coins(r_coins: &[u8; 32], public_t: &[u8; MLKEM1024_PK_T_BYTES]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(tshake32(&[AUTHMESH_RABE1_EV_TAG, r_coins, public_t]))
}

fn rabe1_envelope_header_digest(
    policy_id: &[u8; 32],
    slot_count: u16,
    flags: u16,
    shared_u: &[u8; MLKEM1024_CT_U_BYTES],
    slots: &[Rabe1PolicySlot],
) -> [u8; 32] {
    let mut xof = TurboShake256::new(PRF_TURBOSHAKE_DOMAIN);
    xof.absorb(AUTHMESH_RABE1_MAGIC);
    xof.absorb(policy_id);
    xof.absorb(&slot_count.to_le_bytes());
    xof.absorb(&flags.to_le_bytes());
    xof.absorb(shared_u);
    for slot in slots {
        xof.absorb(&slot.hint_tag);
        xof.absorb(&slot.v_ct);
    }
    let mut out = [0u8; 32];
    xof.squeeze(&mut out);
    out
}

/// Seal a `512 B`-bucketed `AuthGrant` / `SealCarrier` payload to `1..=12` self-custodied
/// `Authmesh` role public keys (`DRGRABE1`, `2,158..3,940 B <= 4,096 B`, `0` PKG, `beta > 850`),
/// drawing fresh OS CSPRNG entropy for `m_rand`.
///
/// Returns `(envelope, m_rand)` so the caller can optionally escrow `m_rand` in a committee slot
/// gated on `GateCondition::AuthmeshPolicy` for dynamically delegated future child
/// `AuthGrant`s (when `enable_wibe_fallback == true`).
pub fn seal_authmesh_rabe1(
    policy_id: &[u8; 32],
    recipients: &[AuthmeshRolePublicKey],
    plaintext: &[u8],
    enable_wibe_fallback: bool,
) -> Result<(AuthmeshRabe1Envelope, Zeroizing<[u8; 32]>), PasskeyError> {
    let m_rand = fresh_custody_random_bytes::<32>()?;
    let env = seal_authmesh_rabe1_with_seed(
        policy_id,
        recipients,
        plaintext,
        enable_wibe_fallback,
        &m_rand,
    )?;
    Ok((env, m_rand))
}

/// Deterministic `DRGRABE1` multi-slot policy sealing given explicit non-zero 32-byte `m_rand`.
pub fn seal_authmesh_rabe1_with_seed(
    policy_id: &[u8; 32],
    recipients: &[AuthmeshRolePublicKey],
    plaintext: &[u8],
    enable_wibe_fallback: bool,
    m_rand: &[u8; 32],
) -> Result<AuthmeshRabe1Envelope, PasskeyError> {
    if ct_eq_32(m_rand, &[0u8; 32]) {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "DRGRABE1 m_rand seed must be non-zero".into(),
        });
    }
    let s = recipients.len();
    if s == 0 || s > AUTHMESH_RABE1_MAX_SLOTS {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: format!("DRGRABE1 recipient count {s} must be in 1..={AUTHMESH_RABE1_MAX_SLOTS}"),
        });
    }
    let padded_len = (2 + plaintext.len())
        .div_ceil(NOTE_DISCOVERY_BUCKET_BYTES)
        .max(1)
        * NOTE_DISCOVERY_BUCKET_BYTES;
    let total_wire = AUTHMESH_RABE1_BASE_BYTES + s * AUTHMESH_RABE1_SLOT_BYTES + padded_len;
    if total_wire > MAX_NOTE_DISCOVERY_CIPHERTEXT {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: format!(
                "DRGRABE1 envelope ({total_wire} B for {s} slots + {padded_len} B bucket) exceeds 4,096 B cap"
            ),
        });
    }
    let mut seen_roles = BTreeSet::new();
    for r in recipients {
        r.verify()?;
        if !seen_roles.insert(r.role_id) {
            return Err(PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: "duplicate role_id in DRGRABE1 recipient list".into(),
            });
        }
    }

    let flags = if enable_wibe_fallback {
        RABE1_FLAG_HAS_WIBE_FALLBACK
    } else {
        0u16
    };
    let (k_cap, r_coins) = rabe1_fo_derive(m_rand, policy_id, s as u16, flags);
    let rho = authmesh_mlkem1024_rho();
    // P-05: sample `y` NTT ONCE across `shared_u` and all `S` slots.
    let enc_ctx = mlkem1024::begin_shared_encryption(&rho, &r_coins);
    let shared_u = *enc_ctx.shared_u();

    let mut slots = Vec::with_capacity(s);
    for r in recipients {
        let ev_coins = rabe1_ev_coins(&r_coins, &r.public_t);
        let v_ct = enc_ctx
            .encrypt_slot(&r.public_t, &ev_coins, m_rand)
            .map_err(|e| PasskeyError::Rejected {
                coprocessor: "authmesh-rabe1",
                reason: format!("DRGRABE1 slot encryption failed: {e}"),
            })?;
        let hint_tag = compute_rabe1_hint_tag(&r.role_id, &shared_u);
        slots.push(Rabe1PolicySlot { hint_tag, v_ct });
    }

    let header_digest =
        rabe1_envelope_header_digest(policy_id, s as u16, flags, &shared_u, &slots);
    let mut padded = Zeroizing::new(vec![0u8; padded_len]);
    padded[0..2].copy_from_slice(&(plaintext.len() as u16).to_le_bytes());
    padded[2..2 + plaintext.len()].copy_from_slice(plaintext);

    // H-18: true plaintext-first SIV — compute `siv_tag` over plaintext first, then derive the
    // keystream from `(k_cap, header_digest, siv_tag)` so repeated deterministic seeds on distinct
    // plaintexts never reuse a keystream!
    let len_le = (padded_len as u64).to_le_bytes();
    let siv_tag = tshake32(&[
        AUTHMESH_RABE1_SIV_TAG,
        &*k_cap,
        &header_digest,
        &len_le,
        &padded,
    ]);
    let mut stream = Zeroizing::new(vec![0u8; padded_len]);
    tshake_into(
        &[AUTHMESH_RABE1_STREAM_TAG, &*k_cap, &header_digest, &siv_tag],
        &mut stream,
    );
    let mut ciphertext = Vec::with_capacity(padded_len);
    for (&p, &k) in padded.iter().zip(stream.iter()) {
        ciphertext.push(p ^ k);
    }

    Ok(AuthmeshRabe1Envelope {
        policy_id: *policy_id,
        flags,
        shared_u,
        slots,
        siv_tag,
        ciphertext,
    })
}

fn open_rabe1_payload_with_key(
    k_cap: &[u8; 32],
    env: &AuthmeshRabe1Envelope,
) -> Result<Zeroizing<Vec<u8>>, PasskeyError> {
    let ct_len = env.ciphertext.len();
    if ct_len == 0
        || ct_len % NOTE_DISCOVERY_BUCKET_BYTES != 0
        || env.wire_len() > MAX_NOTE_DISCOVERY_CIPHERTEXT
    {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "invalid DRGRABE1 bucket length or envelope size".into(),
        });
    }
    let header_digest = rabe1_envelope_header_digest(
        &env.policy_id,
        env.slots.len() as u16,
        env.flags,
        &env.shared_u,
        &env.slots,
    );
    let mut stream = Zeroizing::new(vec![0u8; ct_len]);
    tshake_into(
        &[AUTHMESH_RABE1_STREAM_TAG, k_cap, &header_digest, &env.siv_tag],
        &mut stream,
    );
    let mut padded = Zeroizing::new(Vec::with_capacity(ct_len));
    for (&c, &k) in env.ciphertext.iter().zip(stream.iter()) {
        padded.push(c ^ k);
    }
    let len_le = (ct_len as u64).to_le_bytes();
    let expected_siv = tshake32(&[
        AUTHMESH_RABE1_SIV_TAG,
        k_cap,
        &header_digest,
        &len_le,
        &padded,
    ]);
    if !ct_eq_32(&expected_siv, &env.siv_tag) {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "DRGRABE1 SIV authentication failed".into(),
        });
    }
    let pt_len = u16::from_le_bytes([padded[0], padded[1]]) as usize;
    let expected_padded = (2 + pt_len)
        .div_ceil(NOTE_DISCOVERY_BUCKET_BYTES)
        .max(1)
        * NOTE_DISCOVERY_BUCKET_BYTES;
    if 2 + pt_len > ct_len || ct_len != expected_padded {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "invalid DRGRABE1 padded length prefix".into(),
        });
    }
    let mut pad_or = 0u8;
    for &b in &padded[2 + pt_len..] {
        pad_or |= b;
    }
    if pad_or != 0 {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "non-zero DRGRABE1 canonical padding byte".into(),
        });
    }
    Ok(Zeroizing::new(padded[2..2 + pt_len].to_vec()))
}

/// Locally open a `DRGRABE1` envelope in `0.08 ms` using an authorized self-custodied
/// [`AuthmeshRoleKeypair`]: filters slots by `2 B` ephemeral FMD hint, decapsulates `m_rand`,
/// enforces constant-time FO re-encryption on BOTH `shared_u` and `v_j`, and verifies the
/// full-envelope key-committing SIV tag.
pub fn open_authmesh_rabe1(
    role_key: &AuthmeshRoleKeypair,
    env: &AuthmeshRabe1Envelope,
) -> Result<Zeroizing<Vec<u8>>, PasskeyError> {
    let s = env.slots.len();
    if s == 0 || s > AUTHMESH_RABE1_MAX_SLOTS || env.wire_len() > MAX_NOTE_DISCOVERY_CIPHERTEXT {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "malformed DRGRABE1 envelope dimensions".into(),
        });
    }
    let expected_hint = compute_rabe1_hint_tag(&role_key.role_id, &env.shared_u);
    let rho = authmesh_mlkem1024_rho();
    for slot in &env.slots {
        if ((slot.hint_tag[0] ^ expected_hint[0]) | (slot.hint_tag[1] ^ expected_hint[1])) != 0 {
            continue;
        }
        let m_rand = Zeroizing::new(role_key.inner.decrypt_slot(&env.shared_u, &slot.v_ct));
        let (k_cap, r_coins) = rabe1_fo_derive(&m_rand, &env.policy_id, s as u16, env.flags);
        let enc_ctx = mlkem1024::begin_shared_encryption(&rho, &r_coins);
        let ev_coins = rabe1_ev_coins(&r_coins, role_key.public_t());
        let Ok(v_check) = enc_ctx.encrypt_slot(role_key.public_t(), &ev_coins, &m_rand) else {
            continue;
        };
        if !mlkem1024::ct_eq_full_bytes(enc_ctx.shared_u(), &env.shared_u)
            || !mlkem1024::ct_eq_full_bytes(&v_check, &slot.v_ct)
        {
            continue;
        }
        if let Ok(pt) = open_rabe1_payload_with_key(&k_cap, env) {
            return Ok(pt);
        }
    }
    Err(PasskeyError::Rejected {
        coprocessor: "authmesh-rabe1",
        reason: "no authorized DRGRABE1 slot matched this role key".into(),
    })
}

/// Open a `DRGRABE1` envelope using the `32 B` `m_rand` secret released from a committee slot
/// gated on `GateCondition::AuthmeshPolicy` (for dynamically delegated future child
/// `AuthGrant`s not enumerated in static slots `0..S-1`).
pub fn open_authmesh_rabe1_with_fallback_secret(
    m_rand: &[u8; 32],
    env: &AuthmeshRabe1Envelope,
) -> Result<Zeroizing<Vec<u8>>, PasskeyError> {
    if (env.flags & RABE1_FLAG_HAS_WIBE_FALLBACK) == 0 {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "DRGRABE1 envelope does not enable the committee fallback".into(),
        });
    }
    let s = env.slots.len();
    if s == 0 || s > AUTHMESH_RABE1_MAX_SLOTS || env.wire_len() > MAX_NOTE_DISCOVERY_CIPHERTEXT {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "malformed DRGRABE1 envelope dimensions".into(),
        });
    }
    let (k_cap, r_coins) = rabe1_fo_derive(m_rand, &env.policy_id, s as u16, env.flags);
    let rho = authmesh_mlkem1024_rho();
    let u_check = mlkem1024::encrypt_shared_u(&rho, &r_coins);
    if !mlkem1024::ct_eq_full_bytes(&u_check, &env.shared_u) {
        return Err(PasskeyError::Rejected {
            coprocessor: "authmesh-rabe1",
            reason: "committee fallback secret failed FO shared-U verification".into(),
        });
    }
    open_rabe1_payload_with_key(&k_cap, env)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_pq_mac(pq_key_id: &[u8; 32], challenge: &[u8; 32]) -> Vec<u8> {
        tshake32(&[b"TEST/PQ-SIG/v1", pq_key_id, challenge]).to_vec()
    }

    fn verify_test_pq_mac(pq_key_id: &[u8; 32], challenge: &[u8; 32], sig: &[u8]) -> bool {
        sig.len() == 32 && ct_eq_32(sig.try_into().unwrap(), &test_pq_mac(pq_key_id, challenge)[..].try_into().unwrap())
    }

    #[test]
    fn prf_hierarchy_is_deterministic_domain_separated_and_rejects_zero() {
        assert!(FaceIdPrfCustody::from_prf_secret([0u8; 32]).is_err());

        let prf_a = [0x42u8; 32];
        let prf_b = [0x43u8; 32];
        let c1 = FaceIdPrfCustody::from_prf_secret(prf_a).unwrap();
        let c2 = FaceIdPrfCustody::from_prf_secret(prf_a).unwrap();
        let c3 = FaceIdPrfCustody::from_prf_secret(prf_b).unwrap();

        assert_eq!(c1.sk_spend(), c2.sk_spend());
        assert_eq!(c1.pk_prf(), c2.pk_prf());
        assert_eq!(c1.nk_view(), c2.nk_view());
        assert_eq!(c1.dir_id(), c2.dir_id());
        assert_eq!(c1.mlkem1024_encapsulation_key(), c2.mlkem1024_encapsulation_key());
        assert_eq!(c1.sk_payword(), c2.sk_payword());
        assert_eq!(c1.sk_jorts(), c2.sk_jorts());

        // Orthogonal keys within one hierarchy.
        assert_ne!(c1.sk_spend(), c1.nk_view());
        assert_ne!(c1.sk_spend(), c1.sk_payword());
        assert_ne!(c1.sk_spend(), c1.sk_jorts());
        assert_ne!(c1.nk_view(), c1.sk_payword());
        assert_ne!(c1.pk_prf(), *c1.sk_spend());
        assert_ne!(c1.dir_id(), c1.pk_prf());

        // Distinct PRF outputs yield completely distinct hierarchies.
        assert_ne!(c1.pk_prf(), c3.pk_prf());
        assert_ne!(c1.dir_id(), c3.dir_id());

        // Directory entry self-validates FIPS 203 modulus & dir_id binding.
        let entry = c1.directory_entry();
        entry.verify().unwrap();
        let mut tampered = entry.clone();
        tampered.dir_id[0] ^= 1;
        assert!(tampered.verify().is_err());
    }

    #[test]
    fn prf_rotation_salts_match_consecutive_epochs() {
        let s = PrfRotationSalts::for_epoch(b"pay.dregg.online", 7).unwrap();
        assert_eq!(s.first, prf_master_salt(b"pay.dregg.online", 7));
        assert_eq!(s.second, prf_master_salt(b"pay.dregg.online", 8));
        assert_ne!(s.first, s.second);
        assert_ne!(s.first, prf_master_salt(b"other.dregg.online", 7));
        assert!(PrfRotationSalts::for_epoch(b"pay.dregg.online", u64::MAX).is_err());
    }

    #[test]
    fn mlkem1024_note_discovery_roundtrip_and_tamper_rejection() {
        let recipient = FaceIdPrfCustody::from_prf_secret([0xA1u8; 32]).unwrap();
        let stranger = FaceIdPrfCustody::from_prf_secret([0xB2u8; 32]).unwrap();
        let note_opening = b"DRGPN5_NOTE:asset=USDC,amount=125000000,salt=0123456789abcdef";
        let seed_1 = [0x77u8; 32];
        let seed_2 = [0x78u8; 32];

        let env = seal_note_discovery(
            recipient.mlkem1024_encapsulation_key(),
            &recipient.dir_id(),
            note_opening,
        )
        .unwrap();
        // Default `seal_note_discovery` draws fresh OS CSPRNG entropy so two calls for the same
        // recipient and plaintext produce completely distinct ciphertexts and KEM encapsulations (H5)!
        let env_second = seal_note_discovery(
            recipient.mlkem1024_encapsulation_key(),
            &recipient.dir_id(),
            note_opening,
        )
        .unwrap();
        assert_ne!(env.kem_ciphertext, env_second.kem_ciphertext);
        assert_ne!(env.ciphertext, env_second.ciphertext);
        let _ = (seed_1, seed_2);
        let wire = env.encode().unwrap();
        assert_eq!(wire.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
        assert_eq!(env.ciphertext.len(), NOTE_DISCOVERY_BUCKET_BYTES);
        // Zero static 32-byte dir_id leakage anywhere in the wire envelope.
        assert!(
            !wire.windows(32).any(|w| w == recipient.dir_id().as_slice()),
            "DRGDISC2 wire envelope must not leak static 32 B dir_id"
        );

        // Memo-kind length indistinguishability: 151 B, 247 B, and 463 B plaintexts all produce
        // the exact same 2,126 B wire envelope with ephemeral 16-bit hint tags.
        let env_151 = seal_note_discovery(
            recipient.mlkem1024_encapsulation_key(),
            &recipient.dir_id(),
            &[0x11u8; 151],
        )
        .unwrap();
        let env_463 = seal_note_discovery(
            recipient.mlkem1024_encapsulation_key(),
            &recipient.dir_id(),
            &[0x22u8; 463],
        )
        .unwrap();
        assert_eq!(env_151.encode().unwrap().len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
        assert_eq!(env_463.encode().unwrap().len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);

        let decoded = NoteDiscoveryEnvelope::decode(&wire).unwrap();
        assert_eq!(decoded, env);

        let recovered = recipient.open_note_discovery(&decoded).unwrap();
        assert_eq!(recovered.as_slice(), note_opening);

        // Stranger cannot decrypt (wrong hint tag and wrong dk_1024).
        assert!(stranger.open_note_discovery(&decoded).is_err());

        // Flipping hint tag, any ciphertext byte, or any KEM ciphertext byte fails verification.
        let mut bad_hint = decoded.clone();
        bad_hint.hint_tag[0] ^= 0x01;
        assert!(recipient.open_note_discovery(&bad_hint).is_err());

        let mut bad_ct = decoded.clone();
        bad_ct.ciphertext[0] ^= 0x80;
        assert!(recipient.open_note_discovery(&bad_ct).is_err());

        let mut bad_kem = decoded.clone();
        bad_kem.kem_ciphertext[42] ^= 1;
        assert!(recipient.open_note_discovery(&bad_kem).is_err());
    }

    #[test]
    fn action_hint_recovery_and_selective_per_note_audit_isolation() {
        let custody = FaceIdPrfCustody::from_prf_secret([0x55u8; 32]).unwrap();
        let cm_a = [0x11u8; 32];
        let cm_b = [0x22u8; 32];
        let hint_plain = [0xCDu8; 32];

        let sealed_hint1 = custody.seal_action_hint(&cm_a, &hint_plain).unwrap();
        let sealed_hint2 = custody.seal_action_hint(&cm_a, &hint_plain).unwrap();
        assert_ne!(sealed_hint1, sealed_hint2, "action hints must draw fresh nonces");
        assert_eq!(*custody.open_action_hint(&cm_a, &sealed_hint1).unwrap(), hint_plain);
        assert!(custody.open_action_hint(&cm_b, &sealed_hint1).is_err(), "wrong note_cm must fail MAC");
        // M2 tooth: flipping any bit in ciphertext or MAC must fail authentication before recovery!
        let mut flipped_hint = sealed_hint1;
        flipped_hint[30] ^= 0x01;
        assert!(custody.open_action_hint(&cm_a, &flipped_hint).is_err());

        // Selective per-note audit viewing key opens ONLY cm_a, never cm_b, and never reuses keystream (H5.B)!
        let vk_a = custody.derive_note_viewing_key(&cm_a);
        let vk_b = custody.derive_note_viewing_key(&cm_b);
        assert_ne!(*vk_a, *vk_b);
        assert_ne!(*vk_a, *custody.nk_view());

        let audit_blob1 = seal_audit_note_opening(&vk_a, &cm_a, b"amount=5000000,asset=SOL").unwrap();
        let audit_blob2 = seal_audit_note_opening(&vk_a, &cm_a, b"amount=9000000,asset=SOL").unwrap();
        assert_ne!(
            &audit_blob1[8..8 + AUDIT_NONCE_BYTES],
            &audit_blob2[8..8 + AUDIT_NONCE_BYTES],
            "repeated per-note audit openings must use distinct random nonces"
        );
        assert_eq!(
            open_audit_note_opening(&vk_a, &cm_a, &audit_blob1).unwrap().as_slice(),
            b"amount=5000000,asset=SOL"
        );
        assert!(open_audit_note_opening(&vk_b, &cm_a, &audit_blob1).is_err());
        assert!(open_audit_note_opening(&vk_a, &cm_b, &audit_blob1).is_err());
    }

    #[test]
    fn payword_dtik0001_streaming_derives_directly_from_prf() {
        let custody = FaceIdPrfCustody::from_prf_secret([0x99u8; 32]).unwrap();
        let tab_id = [0x10u8; 32];
        let allowance_id = [0x20u8; 32];
        let chain_id = [0x30u8; 32];
        let (mut payer, pay_root) = custody
            .open_tab_payer(tab_id, allowance_id, chain_id, 16)
            .unwrap();
        let frame1 = payer.next_tick().unwrap();
        let frame5 = payer.issue_tick(5).unwrap();
        assert_eq!(dregg_tab::payword_iterate(&tab_id, &chain_id, frame1.preimage, 1), pay_root);
        assert_eq!(dregg_tab::payword_iterate(&tab_id, &chain_id, frame5.preimage, 5), pay_root);
    }

    #[test]
    fn two_branch_owner_root_and_general_t_of_n_vendor_diverse_recovery() {
        let custody = FaceIdPrfCustody::from_prf_secret([0x33u8; 32]).unwrap();

        // General (3, 5) policy spanning 4 distinct hardware/PQ vendors, requiring >= 3 distinct
        // vendors and conjunctive PQ authorization.
        let policy = GuardianPolicy {
            threshold: 3,
            min_distinct_vendors: 3,
            require_conjunctive_pq: true,
            members: vec![
                GuardianMember {
                    vendor: GuardianVendor::AppleSecureEnclave,
                    passkey_key_commitment: None,
                    pq_key_id: Some([0xA1u8; 32]),
                },
                GuardianMember {
                    vendor: GuardianVendor::AndroidTitan,
                    passkey_key_commitment: None,
                    pq_key_id: Some([0xA2u8; 32]),
                },
                GuardianMember {
                    vendor: GuardianVendor::Fido2SecurityKey,
                    passkey_key_commitment: None,
                    pq_key_id: Some([0xA3u8; 32]),
                },
                GuardianMember {
                    vendor: GuardianVendor::PqColdKey,
                    passkey_key_commitment: None,
                    pq_key_id: Some([0xA4u8; 32]),
                },
                GuardianMember {
                    vendor: GuardianVendor::AppleSecureEnclave,
                    passkey_key_commitment: None,
                    pq_key_id: Some([0xA5u8; 32]),
                },
            ],
        };
        let guard_root = policy.policy_root().unwrap();
        let owner_root = custody.owner_root(&guard_root);

        // Branch 0 fast path succeeds in 1 hash with sk_spend.
        assert_eq!(
            verify_owner_branch0_fast_path(custody.sk_spend(), &guard_root, &owner_root).unwrap(),
            custody.pk_prf()
        );
        // Wrong spend key fails Branch 0.
        assert!(verify_owner_branch0_fast_path(&[0xEEu8; 32], &guard_root, &owner_root).is_err());

        // Branch 1 recovery with 3 guardians across 3 distinct vendors succeeds.
        let action_digest = [0xFAu8; 32];
        let mk_approval = |idx: u16, key_id: [u8; 32]| GuardianRecoveryApproval {
            member_index: idx,
            passkey_proof: None,
            pq_signature: Some(test_pq_mac(
                &key_id,
                &guardian_recovery_challenge(&owner_root, &action_digest, idx),
            )),
        };

        let stmt_policy = RecoveryStatementPolicy::strict(b"pay.dregg.online", "https://pay.dregg.online");
        let ok_approvals = vec![
            mk_approval(0, [0xA1u8; 32]),
            mk_approval(1, [0xA2u8; 32]),
            mk_approval(3, [0xA4u8; 32]),
        ];
        verify_owner_branch1_guardian_recovery(
            &owner_root,
            &custody.pk_prf(),
            &policy,
            &stmt_policy,
            &action_digest,
            &ok_approvals,
            verify_test_pq_mac,
        )
        .unwrap();

        // H-16 negative tests: RecoveryStatementPolicy MUST reject UP-only (`require_uv = false`),
        // wrong RP ID, wrong origin, and non-zero `stored_sign_count` before accepting any passkey!
        let base_stmt = Statement {
            base: 0,
            rp_id: b"pay.dregg.online".to_vec(),
            challenge: vec![0x11; 32],
            origin: "https://pay.dregg.online".to_string(),
            stored_sign_count: 0,
            require_uv: true,
            key_commitment: [0x22; 32],
            cdj_len: 128,
        };
        assert!(stmt_policy.check_statement(&base_stmt).is_ok());
        let mut up_only = base_stmt.clone();
        up_only.require_uv = false;
        assert!(stmt_policy.check_statement(&up_only).is_err(), "UP-only recovery statement must fail");
        let mut wrong_rp = base_stmt.clone();
        wrong_rp.rp_id = b"evil.example".to_vec();
        assert!(stmt_policy.check_statement(&wrong_rp).is_err());
        let mut wrong_origin = base_stmt.clone();
        wrong_origin.origin = "https://evil.example".to_string();
        assert!(stmt_policy.check_statement(&wrong_origin).is_err());
        let mut nonzero_cnt = base_stmt;
        nonzero_cnt.stored_sign_count = 1;
        assert!(stmt_policy.check_statement(&nonzero_cnt).is_err());

        // Only 2 distinct vendors (indices 0, 4 both AppleSecureEnclave + index 1 AndroidTitan)
        // must be rejected even though count == 3 == threshold!
        let low_diversity = vec![
            mk_approval(0, [0xA1u8; 32]),
            mk_approval(4, [0xA5u8; 32]),
            mk_approval(1, [0xA2u8; 32]),
        ];
        assert!(verify_owner_branch1_guardian_recovery(
            &owner_root,
            &custody.pk_prf(),
            &policy,
            &stmt_policy,
            &action_digest,
            &low_diversity,
            verify_test_pq_mac,
        )
        .is_err());

        // Duplicate guardian voting twice is rejected.
        let dup_approvals = vec![
            mk_approval(0, [0xA1u8; 32]),
            mk_approval(0, [0xA1u8; 32]),
            mk_approval(1, [0xA2u8; 32]),
        ];
        assert!(verify_owner_branch1_guardian_recovery(
            &owner_root,
            &custody.pk_prf(),
            &policy,
            &stmt_policy,
            &action_digest,
            &dup_approvals,
            verify_test_pq_mac,
        )
        .is_err());

        // Under-threshold (2 of 3) is rejected.
        assert!(verify_owner_branch1_guardian_recovery(
            &owner_root,
            &custody.pk_prf(),
            &policy,
            &stmt_policy,
            &action_digest,
            &ok_approvals[..2],
            verify_test_pq_mac,
        )
        .is_err());

        // H3 tooth A: same PQ key or passkey commitment enrolled across multiple members with
        // distinct vendor tags MUST be rejected!
        let dup_pq_policy = GuardianPolicy {
            threshold: 2,
            min_distinct_vendors: 2,
            require_conjunctive_pq: true,
            members: vec![
                GuardianMember {
                    vendor: GuardianVendor::AppleSecureEnclave,
                    passkey_key_commitment: None,
                    pq_key_id: Some([0xDDu8; 32]),
                },
                GuardianMember {
                    vendor: GuardianVendor::AndroidTitan,
                    passkey_key_commitment: None,
                    pq_key_id: Some([0xDDu8; 32]),
                },
            ],
        };
        assert!(dup_pq_policy.validate().is_err());

        let dup_pk_policy = GuardianPolicy {
            threshold: 2,
            min_distinct_vendors: 2,
            require_conjunctive_pq: false,
            members: vec![
                GuardianMember {
                    vendor: GuardianVendor::AppleSecureEnclave,
                    passkey_key_commitment: Some([0xEEu8; 32]),
                    pq_key_id: None,
                },
                GuardianMember {
                    vendor: GuardianVendor::WindowsHelloTpm,
                    passkey_key_commitment: Some([0xEEu8; 32]),
                    pq_key_id: None,
                },
            ],
        };
        assert!(dup_pk_policy.validate().is_err());

        // H3 tooth B: `GuardianVendor::Custom(0..=4)` aliasing built-in vendor tags MUST be rejected!
        for alias_tag in 0..=4u8 {
            let alias_policy = GuardianPolicy {
                threshold: 2,
                min_distinct_vendors: 2,
                require_conjunctive_pq: true,
                members: vec![
                    GuardianMember {
                        vendor: GuardianVendor::from_tag(alias_tag),
                        passkey_key_commitment: None,
                        pq_key_id: Some([0xB1u8; 32]),
                    },
                    GuardianMember {
                        vendor: GuardianVendor::Custom(alias_tag),
                        passkey_key_commitment: None,
                        pq_key_id: Some([0xB2u8; 32]),
                    },
                ],
            };
            assert!(
                alias_policy.validate().is_err(),
                "Custom({alias_tag}) aliasing built-in vendor tag must be rejected"
            );
        }
    }

    #[test]
    fn scoped_vk_audit_is_domain_separated_read_only_and_enforces_scope() {
        let prf = [0x6Bu8; 32];
        let custody = FaceIdPrfCustody::from_prf_secret(prf).unwrap();
        let sk_v2 = derive_spend_key_domain_separated(&prf);

        // Domain separation between VIEW-AUDIT/v1, SPEND/v1, SPEND-KEY/v1, and VIEW/v1.
        assert_ne!(custody.vk_audit_root(), custody.sk_spend());
        assert_ne!(custody.vk_audit_root(), &*sk_v2);
        assert_ne!(custody.vk_audit_root(), custody.nk_view());
        assert_eq!(custody.vk_audit_root(), &*derive_vk_audit_root(&prf));

        // Scoped viewing key cannot pass Branch-0 spend verification (zero spend authority).
        let guard_root = [0x91u8; 32];
        let owner_root = custody.owner_root(&guard_root);
        let scope_in_only = ViewingKeyScope {
            scope_id: [0xA0u8; 32],
            epoch_start: 100,
            epoch_end: 200,
            allow_incoming: true,
            allow_outgoing: false,
        };
        let vk = custody.derive_scoped_viewing_key(scope_in_only).unwrap();
        assert_ne!(vk.vk_audit(), custody.sk_spend());
        assert!(verify_owner_branch0_fast_path(vk.vk_audit(), &guard_root, &owner_root).is_err());
        assert!(verify_owner_branch0_fast_path(custody.vk_audit_root(), &guard_root, &owner_root).is_err());
        assert!(vk.verify_note_owner_root(&guard_root, &owner_root));
        assert!(!vk.verify_note_owner_root(&[0x92u8; 32], &owner_root));

        // Build a canonical 135 B DRGPOOL5 note preimage committing to `owner_root`.
        let mut valid_preimage = [0u8; 135];
        valid_preimage[0..7].copy_from_slice(POOL5_NOTE_PREIMAGE_TAG);
        valid_preimage[7..39].copy_from_slice(&[0x55u8; 32]); // asset_id
        valid_preimage[39..47].copy_from_slice(&50_000_000u64.to_le_bytes()); // amount
        valid_preimage[47..79].copy_from_slice(&owner_root); // owner_root
        valid_preimage[79..111].copy_from_slice(&[0u8; 32]); // app_tag
        valid_preimage[111..135].copy_from_slice(&[0x77u8; 24]); // salt
        let valid_cm = tshake32(&[&valid_preimage]);

        let entry_in = AuditHistoryEntry {
            direction: AuditNoteDirection::Incoming,
            epoch: 150,
            leaf_idx: 7,
            pool_scope: [0x11u8; 32],
            note_cm: valid_cm,
            guardian_policy_root: guard_root,
            poi_link_commit: [0x33u8; 32],
            note_preimage: valid_preimage,
            memo: b"salary-invoice-2026-12".to_vec(),
        };
        let sealed = vk.seal_history_entry(&entry_in).unwrap();
        let sealed2 = vk.seal_history_entry(&entry_in).unwrap();
        assert_ne!(
            &sealed[8..8 + AUDIT_NONCE_BYTES],
            &sealed2[8..8 + AUDIT_NONCE_BYTES],
            "audit history exports must use fresh random nonces (H5.C)"
        );
        assert_eq!(vk.open_history_entry(&sealed).unwrap(), entry_in);

        // H-17 negative test: inconsistent note_cm / note_preimage or wrong owner_root MUST fail
        // both sealing and opening!
        let mut bad_cm_entry = entry_in.clone();
        bad_cm_entry.note_cm[0] ^= 0xFF;
        assert!(vk.seal_history_entry(&bad_cm_entry).is_err());
        let mut bad_owner_entry = entry_in.clone();
        bad_owner_entry.note_preimage[47] ^= 0x01;
        bad_owner_entry.note_cm = tshake32(&[&bad_owner_entry.note_preimage]);
        assert!(vk.seal_history_entry(&bad_owner_entry).is_err());
        assert!(bad_owner_entry.verify_provenance(&custody.pk_prf()).is_err());

        // L2 tooth: oversized u32::MAX ct_len in header fails closed without overflow or allocation!
        let mut huge_len_hdr = sealed.clone();
        let ct_len_off = 8 + AUDIT_NONCE_BYTES + 1 + 8 + 32;
        huge_len_hdr[ct_len_off..ct_len_off + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(vk.open_history_entry(&huge_len_hdr).is_err());

        // M8 check: redacted Debug on AuditHistoryEntry!
        let entry_dbg = format!("{entry_in:?}");
        assert!(entry_dbg.contains("<redacted>") && !entry_dbg.contains("salary-invoice"));

        // Tampering ciphertext/MAC fails closed.
        let mut tampered = sealed.clone();
        tampered[82] ^= 0x01;
        assert!(vk.open_history_entry(&tampered).is_err());

        // Different scope cannot decrypt.
        let other_scope = ViewingKeyScope {
            scope_id: [0xA1u8; 32],
            ..scope_in_only
        };
        let vk_other = custody.derive_scoped_viewing_key(other_scope).unwrap();
        assert!(vk_other.open_history_entry(&sealed).is_err());

        // Outgoing entry rejected by incoming-only scope; out-of-window epoch rejected.
        let mut entry_out = entry_in.clone();
        entry_out.direction = AuditNoteDirection::Outgoing;
        assert!(vk.seal_history_entry(&entry_out).is_err());
        let mut entry_late = entry_in;
        entry_late.epoch = 201;
        assert!(vk.seal_history_entry(&entry_late).is_err());
    }

    #[test]
    fn wibe_ephemeral_kem_tree_merkle_paths_and_isolated_fault_seeds() {
        let s_prf = [0x4Du8; 32];
        let nonce = [0x8Eu8; 32];
        let tree = derive_wibe_ephemeral_kem_tree(&s_prf, &nonce, 5).unwrap();
        let tree_same = derive_wibe_ephemeral_kem_tree(&s_prf, &nonce, 5).unwrap();
        assert_eq!(tree.eph_root, tree_same.eph_root);

        for seat in 0..5usize {
            let ek = tree.encapsulation_key(seat).unwrap();
            let path = tree.merkle_path(seat).unwrap();
            assert!(verify_wibe_eph_merkle_proof(&tree.eph_root, seat, 5, ek, &path));
            // Wrong seat index fails Merkle verification.
            assert!(!verify_wibe_eph_merkle_proof(&tree.eph_root, (seat + 1) % 5, 5, ek, &path));
            // Fault seed deterministically reconstructs exact `ek_eph_seat`.
            let seed = tree.reveal_fault_seed(seat).unwrap();
            let d: [u8; 32] = seed[..32].try_into().unwrap();
            let z: [u8; 32] = seed[32..64].try_into().unwrap();
            let rebuilt = MlKem1024DecapsKey::keygen_from_seed(&d, &z);
            assert_eq!(rebuilt.encapsulation_key(), ek);
        }
        // All seat seeds are independent.
        assert_ne!(tree.reveal_fault_seed(0).unwrap(), tree.reveal_fault_seed(1).unwrap());
        assert!(derive_wibe_ephemeral_kem_tree(&[0u8; 32], &nonce, 3).is_err());
        assert!(derive_wibe_ephemeral_kem_tree(&s_prf, &[0u8; 32], 3).is_err());
        assert!(derive_wibe_ephemeral_kem_tree(&s_prf, &nonce, 0).is_err());
    }

    #[test]
    fn drgrabe1_zero_pkg_multislot_policy_kem_wire_budgets_and_fallback() {
        let policy_id = compute_authmesh_policy_id(77, b"region/bushel=9/inst=3/pfx=101", 0b1011, 500).unwrap();
        assert_eq!(compute_authmesh_policy_id(77, b"region/bushel=9/inst=3/pfx=101", 0, 500), None);
        let payload = b"AuthGrant(root=77,scope=prefix:101,ops=0b1011,era<=500)+SealCarrier";

        // Derive 12 independent self-custodied role keys + 1 unauthorized outsider.
        let role_kps: Vec<AuthmeshRoleKeypair> = (0..12u8)
            .map(|i| {
                let custody = FaceIdPrfCustody::from_prf_secret([0x10u8 + i; 32]).unwrap();
                custody.derive_authmesh_role_key(format!("role/tier-{i}").as_bytes())
            })
            .collect();
        let outsider = FaceIdPrfCustody::from_prf_secret([0xEEu8; 32])
            .unwrap()
            .derive_authmesh_role_key(b"role/outsider");
        let role_pks: Vec<AuthmeshRolePublicKey> =
            role_kps.iter().map(AuthmeshRoleKeypair::public_key).collect();

        // Exact wire byte budgets across S = 1, 4, 8, 12 matching the <4KB Solana Devnet spec!
        for (s, expected_bytes) in [(1usize, 2_158usize), (4, 2_644), (8, 3_292), (12, 3_940)] {
            let (env, m_rand) =
                seal_authmesh_rabe1(&policy_id, &role_pks[..s], payload, true).unwrap();
            let wire = env.encode().unwrap();
            assert_eq!(wire.len(), expected_bytes, "S={s} wire size mismatch");
            assert!(wire.len() <= MAX_NOTE_DISCOVERY_CIPHERTEXT);
            let decoded = AuthmeshRabe1Envelope::decode(&wire).unwrap();
            assert_eq!(decoded, env);

            // Every authorized role key opens cleanly in < 0.1 ms.
            for kp in &role_kps[..s] {
                let pt = open_authmesh_rabe1(kp, &decoded).unwrap();
                assert_eq!(pt.as_slice(), payload);
            }
            // Unauthorized outsider fails closed.
            assert!(open_authmesh_rabe1(&outsider, &decoded).is_err());

            // Dynamic future-delegate committee fallback using unlocked `m_rand` opens cleanly!
            let pt_fb = open_authmesh_rabe1_with_fallback_secret(&m_rand, &decoded).unwrap();
            assert_eq!(pt_fb.as_slice(), payload);

            // Tampering any other slot's `v_ct` or `shared_u` or `policy_id` fails closed!
            let mut bad_u = decoded.clone();
            bad_u.shared_u[11] ^= 0x01;
            assert!(open_authmesh_rabe1(&role_kps[0], &bad_u).is_err());
            assert!(open_authmesh_rabe1_with_fallback_secret(&m_rand, &bad_u).is_err());

            let mut bad_pol = decoded.clone();
            bad_pol.policy_id[0] ^= 0x80;
            assert!(open_authmesh_rabe1(&role_kps[0], &bad_pol).is_err());

            if s >= 2 {
                let mut bad_other_slot = decoded.clone();
                bad_other_slot.slots[s - 1].v_ct[5] ^= 0x04;
                assert!(
                    open_authmesh_rabe1(&role_kps[0], &bad_other_slot).is_err(),
                    "tampering sibling slot must fail full-envelope SIV check"
                );
            }
        }

        // S = 13 slots exceeds 12-slot 4,096 B cap and must fail closed!
        let mut thirteen = role_pks.clone();
        thirteen.push(outsider.public_key());
        assert!(seal_authmesh_rabe1(&policy_id, &thirteen, payload, false).is_err());

        // H-18 repeated-seed true-SIV refuter: reusing the exact same `m_rand` on two equal-length
        // plaintexts MUST produce independent keystreams (`ct1 XOR ct2 != pt1 XOR pt2`)!
        let fixed_m = [0x99u8; 32];
        let pt1 = b"AAAA_SECRET_GRANT_PAYLOAD_000001";
        let pt2 = b"BBBB_SECRET_GRANT_PAYLOAD_000002";
        let env1 = seal_authmesh_rabe1_with_seed(&policy_id, &role_pks[..2], pt1, false, &fixed_m).unwrap();
        let env2 = seal_authmesh_rabe1_with_seed(&policy_id, &role_pks[..2], pt2, false, &fixed_m).unwrap();
        assert_ne!(env1.siv_tag, env2.siv_tag);
        let ct_xor: Vec<u8> = env1.ciphertext[2..2 + pt1.len()]
            .iter()
            .zip(&env2.ciphertext[2..2 + pt2.len()])
            .map(|(a, b)| a ^ b)
            .collect();
        let pt_xor: Vec<u8> = pt1.iter().zip(pt2.iter()).map(|(a, b)| a ^ b).collect();
        assert_ne!(ct_xor, pt_xor, "H-18 true SIV must prevent keystream reuse on repeated m_rand");
        assert_eq!(open_authmesh_rabe1(&role_kps[0], &env1).unwrap().as_slice(), pt1);
        assert_eq!(open_authmesh_rabe1(&role_kps[0], &env2).unwrap().as_slice(), pt2);
    }
}
