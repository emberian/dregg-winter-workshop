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
//! 5. **Direct Post-Quantum Signer Seed (`qsag` `JortsKeccak256`):**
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
use dsig_field::keccak::turboshake256;
use dsig_realcrypto::mlkem1024::{
    self, CT_BYTES as MLKEM1024_CT_BYTES, EK_BYTES as MLKEM1024_EK_BYTES, MlKem1024DecapsKey,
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
/// Domain tag for `pk_prf` (`14 B + 32 B = 46 B`, 1-block `Keccak-p[1600,12]`).
pub const PK_PRF_TAG: &[u8; 14] = b"DRGPOOL5/PK/v1";
/// Domain tag for `nk_view`.
pub const VIEW_KEY_TAG: &[u8] = b"DRGPOOL5/VIEW/v1";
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
pub const NOTE_DISCOVERY_KEY_TAG: &[u8] = b"DRGPOOL5/DISCOVER-KEY/v1";
/// Domain tag for `ML-KEM-1024` note-discovery authentication MAC.
pub const NOTE_DISCOVERY_MAC_TAG: &[u8] = b"DRGPOOL5/DISCOVER-MAC/v1";
/// Domain tag for `sk_payword` (`DTIK0001` streaming micropayments).
pub const PAYWORD_KEY_TAG: &[u8] = b"DRGPOOL5/PAYWORD/v1";
/// Domain tag for per-tab `PayWord` root seed derivation from `sk_payword`.
pub const TAB_PAYSEED_PQ_TAG: &[u8] = b"DRGPOOL5/TAB-PAYSEED/v1";
/// Domain tag for `sk_jorts` (`qsag` `JortsKeccak256` PQ signer seed).
pub const JORTS_KEY_TAG: &[u8] = b"DRGPOOL5/JORTS/v1";
/// Domain tag for two-branch `owner_root` (`9 B + 32 B + 32 B = 73 B`, 1-block `Keccak-p[1600,12]`).
pub const OWNER_ROOT_TAG: &[u8; 9] = b"DRGOWN/v1";
/// Domain tag for `(t, N)` vendor-diverse [`GuardianPolicy`] root commitment.
pub const GUARDIAN_POLICY_TAG: &[u8] = b"DRGGUARD/POLICY/v1";
/// Domain tag for one [`GuardianMember`] leaf digest.
pub const GUARDIAN_MEMBER_TAG: &[u8] = b"DRGGUARD/MEMBER/v1";
/// Domain tag for Branch-1 guardian recovery challenge binding.
pub const GUARDIAN_RECOVERY_CHALLENGE_TAG: &[u8] = b"DRGGUARD/RECOVER/v1";

/// Encoded magic for a serialized [`NoteDiscoveryEnvelope`] (`8 B`).
pub const NOTE_DISCOVERY_MAGIC: &[u8; 8] = b"DRGDISC1";
/// Maximum note-discovery plaintext payload size (`4 KiB`).
pub const MAX_NOTE_DISCOVERY_PLAINTEXT: usize = 4_096;
/// Maximum guardian count in one `(t, N)` recovery policy.
pub const MAX_GUARDIANS: usize = 64;

fn tshake_into(parts: &[&[u8]], out: &mut [u8]) {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Zeroizing::new(Vec::with_capacity(total));
    for p in parts {
        buf.extend_from_slice(p);
    }
    turboshake256(&buf, PRF_TURBOSHAKE_DOMAIN, out);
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
/// Bit-identical to `dreggference_wire::pool5::pool5_pk_prf` and `PanZk.Authmesh.Pool5Spend.pkPrf5`.
pub fn derive_pk_prf(sk_spend: &[u8; 32]) -> [u8; 32] {
    tshake32(&[PK_PRF_TAG, sk_spend])
}

/// Two-branch `DRGPOOL5` note & `CoReceipt` ownership commitment (`73 B`, 1-block `TurboSHAKE256`, `0x1F`):
/// `owner_root = TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_policy_root)[0..32]`.
///
/// Bit-identical to `dreggference_wire::pool5::pool5_owner_root` and `PanZk.Authmesh.Pool5Spend.ownerRoot5`.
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

/// Encrypted incoming-note discovery envelope sealed to a recipient's FIPS 203 `ML-KEM-1024` key
/// and bound to their compact `32 B` `dir_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoteDiscoveryEnvelope {
    pub dir_id: [u8; 32],
    pub kem_ciphertext: [u8; MLKEM1024_CT_BYTES],
    pub mac_tag: [u8; 32],
    pub ciphertext: Vec<u8>,
}

impl NoteDiscoveryEnvelope {
    /// Fixed overhead bytes: `magic(8) || dir_id(32) || kem_ct(1568) || mac_tag(32) || ct_len(4)`.
    pub const HEADER_BYTES: usize = 8 + 32 + MLKEM1024_CT_BYTES + 32 + 4;

    pub fn encode(&self) -> Result<Vec<u8>, PasskeyError> {
        if self.ciphertext.len() > MAX_NOTE_DISCOVERY_PLAINTEXT {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery ciphertext exceeds maximum length".into(),
            });
        }
        let mut out = Vec::with_capacity(Self::HEADER_BYTES + self.ciphertext.len());
        out.extend_from_slice(NOTE_DISCOVERY_MAGIC);
        out.extend_from_slice(&self.dir_id);
        out.extend_from_slice(&self.kem_ciphertext);
        out.extend_from_slice(&self.mac_tag);
        out.extend_from_slice(&(self.ciphertext.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.ciphertext);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, PasskeyError> {
        if bytes.len() < Self::HEADER_BYTES || &bytes[0..8] != NOTE_DISCOVERY_MAGIC {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "malformed DRGDISC1 note discovery envelope".into(),
            });
        }
        let dir_id: [u8; 32] = bytes[8..40].try_into().unwrap();
        let ct_end = 40 + MLKEM1024_CT_BYTES;
        let kem_ciphertext: [u8; MLKEM1024_CT_BYTES] = bytes[40..ct_end].try_into().unwrap();
        let mac_tag: [u8; 32] = bytes[ct_end..ct_end + 32].try_into().unwrap();
        let len_off = ct_end + 32;
        let ct_len = u32::from_le_bytes(bytes[len_off..len_off + 4].try_into().unwrap()) as usize;
        if ct_len > MAX_NOTE_DISCOVERY_PLAINTEXT || bytes.len() != Self::HEADER_BYTES + ct_len {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery payload length mismatch".into(),
            });
        }
        Ok(Self {
            dir_id,
            kem_ciphertext,
            mac_tag,
            ciphertext: bytes[Self::HEADER_BYTES..].to_vec(),
        })
    }
}

/// Seal a note-discovery payload (`plaintext`) to a recipient's `ML-KEM-1024` encapsulation key
/// `ek_1024` and `dir_id` using 32 bytes of caller-supplied encapsulation entropy `encaps_seed`.
///
/// Uses FIPS 203 `ML-KEM-1024` + `TurboSHAKE256` (`0x1F`) Encrypt-then-MAC (`32 B` keyed tag)
/// with zero elliptic curves.
pub fn seal_note_discovery(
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
    let mut keystream = Zeroizing::new(vec![0u8; plaintext.len()]);
    tshake_into(
        &[NOTE_DISCOVERY_KEY_TAG, &*ss, dir_id, &kem_ciphertext],
        &mut keystream,
    );
    let mut ciphertext = vec![0u8; plaintext.len()];
    for (dst, (&p, &k)) in ciphertext.iter_mut().zip(plaintext.iter().zip(keystream.iter())) {
        *dst = p ^ k;
    }
    let len_le = (ciphertext.len() as u64).to_le_bytes();
    let mac_tag = tshake32(&[
        NOTE_DISCOVERY_MAC_TAG,
        &*ss,
        dir_id,
        &kem_ciphertext,
        &len_le,
        &ciphertext,
    ]);
    Ok(NoteDiscoveryEnvelope {
        dir_id: *dir_id,
        kem_ciphertext,
        mac_tag,
        ciphertext,
    })
}

/// Sealed per-note selective audit disclosure payload (`ciphertext || mac_tag(32)`), decryptable
/// solely with the isolated `32 B` `note_view_key` derived for `note_cm`.
pub fn seal_audit_note_opening(
    note_view_key: &[u8; 32],
    note_cm: &[u8; 32],
    plaintext: &[u8],
) -> Vec<u8> {
    let mut stream = Zeroizing::new(vec![0u8; plaintext.len()]);
    tshake_into(&[AUDIT_OPENING_TAG, b"ENC", note_view_key, note_cm], &mut stream);
    let mut out = Vec::with_capacity(plaintext.len() + 32);
    for (&p, &k) in plaintext.iter().zip(stream.iter()) {
        out.push(p ^ k);
    }
    let len_le = (plaintext.len() as u64).to_le_bytes();
    let tag = tshake32(&[AUDIT_OPENING_TAG, b"MAC", note_view_key, note_cm, &len_le, &out]);
    out.extend_from_slice(&tag);
    out
}

/// Verify and decrypt a per-note selective audit disclosure using ONLY `note_view_key` and `note_cm`.
pub fn open_audit_note_opening(
    note_view_key: &[u8; 32],
    note_cm: &[u8; 32],
    sealed: &[u8],
) -> Result<Vec<u8>, PasskeyError> {
    if sealed.len() < 32 {
        return Err(PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "truncated audit note opening".into(),
        });
    }
    let ct_len = sealed.len() - 32;
    let (ct, tag_slice) = sealed.split_at(ct_len);
    let tag: [u8; 32] = tag_slice.try_into().unwrap();
    let len_le = (ct_len as u64).to_le_bytes();
    let expected_tag = tshake32(&[AUDIT_OPENING_TAG, b"MAC", note_view_key, note_cm, &len_le, ct]);
    if !ct_eq_32(&tag, &expected_tag) {
        return Err(PasskeyError::Rejected {
            coprocessor: "faceid-prf",
            reason: "audit note opening MAC verification failed".into(),
        });
    }
    let mut stream = Zeroizing::new(vec![0u8; ct_len]);
    tshake_into(&[AUDIT_OPENING_TAG, b"ENC", note_view_key, note_cm], &mut stream);
    let mut pt = Vec::with_capacity(ct_len);
    for (&c, &k) in ct.iter().zip(stream.iter()) {
        pt.push(c ^ k);
    }
    Ok(pt)
}

/// Deterministic, zero-IndexedDB-mnemonic, 100% Post-Quantum Key Hierarchy derived in linear
/// memory from one 32-byte `WebAuthn prf` (`CTAP2 hmac-secret`) hardware output.
pub struct FaceIdPrfCustody {
    sk_spend: Zeroizing<[u8; 32]>,
    pk_prf: [u8; 32],
    nk_view: Zeroizing<[u8; 32]>,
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

    /// Direct post-quantum `qsag` `JortsKeccak256` signer seed.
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

    /// Mask a `32 B` self-recovery action hint (`hint_payload`, e.g., packed `(asset_tag, amount,
    /// salt_seed)`) for on-chain publication alongside `note_cm`. Reconstructible on any synced
    /// device from a single FaceID tap with zero backup server.
    pub fn seal_action_hint(&self, note_cm: &[u8; 32], hint_payload: &[u8; 32]) -> [u8; 32] {
        let pad = Zeroizing::new(tshake32(&[ACTION_HINT_TAG, &*self.nk_view, note_cm]));
        let mut out = [0u8; 32];
        for i in 0..32 {
            out[i] = hint_payload[i] ^ pad[i];
        }
        out
    }

    /// Recover a `32 B` self-recovery action hint posted on-chain alongside `note_cm`.
    pub fn open_action_hint(&self, note_cm: &[u8; 32], masked_hint: &[u8; 32]) -> Zeroizing<[u8; 32]> {
        Zeroizing::new(self.seal_action_hint(note_cm, masked_hint))
    }

    /// Decapsulate and authenticate a `DRGDISC1` FIPS 203 `ML-KEM-1024` note-discovery envelope.
    pub fn open_note_discovery(&self, env: &NoteDiscoveryEnvelope) -> Result<Vec<u8>, PasskeyError> {
        if !ct_eq_32(&env.dir_id, &self.dir_id) {
            return Err(PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: "note discovery envelope dir_id does not match this custody key".into(),
            });
        }
        let ss = Zeroizing::new(self.dk_mlkem1024.decapsulate(&env.kem_ciphertext).map_err(|e| {
            PasskeyError::Rejected {
                coprocessor: "faceid-prf",
                reason: format!("ML-KEM-1024 decapsulation failed: {e}"),
            }
        })?);
        let len_le = (env.ciphertext.len() as u64).to_le_bytes();
        let expected_mac = tshake32(&[
            NOTE_DISCOVERY_MAC_TAG,
            &*ss,
            &env.dir_id,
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
        let mut keystream = Zeroizing::new(vec![0u8; env.ciphertext.len()]);
        tshake_into(
            &[NOTE_DISCOVERY_KEY_TAG, &*ss, &env.dir_id, &env.kem_ciphertext],
            &mut keystream,
        );
        let mut pt = Vec::with_capacity(env.ciphertext.len());
        for (&c, &k) in env.ciphertext.iter().zip(keystream.iter()) {
            pt.push(c ^ k);
        }
        Ok(pt)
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
/// * a post-quantum `qsag` `JortsKeccak256` / `Baggy` key identifier `pq_key_id`, or
/// * **both** (conjunctive `DRGCRED2` + PQ authorization, where recovery requires both legs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardianMember {
    pub vendor: GuardianVendor,
    pub passkey_key_commitment: Option<[u8; 32]>,
    pub pq_key_id: Option<[u8; 32]>,
}

impl GuardianMember {
    pub fn validate(&self) -> Result<(), PasskeyError> {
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
        let mut vendors = BTreeSet::new();
        let mut seen_leaves = BTreeSet::new();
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
            vendors.insert(m.vendor);
            if m.pq_key_id.is_some() {
                pq_capable += 1;
            }
        }
        if vendors.len() < min_v {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-policy",
                reason: format!(
                    "enrolled distinct vendors {} < required min_distinct_vendors {min_v}",
                    vendors.len()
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
        let mut pre = Vec::with_capacity(
            GUARDIAN_POLICY_TAG.len() + 7 + self.members.len() * 32,
        );
        pre.extend_from_slice(GUARDIAN_POLICY_TAG);
        pre.extend_from_slice(&t_le);
        pre.extend_from_slice(&v_le);
        pre.extend_from_slice(&pq_b);
        pre.extend_from_slice(&n_le);
        for m in &self.members {
            pre.extend_from_slice(&m.leaf_digest());
        }
        let mut out = [0u8; 32];
        turboshake256(&pre, PRF_TURBOSHAKE_DOMAIN, &mut out);
        Ok(out)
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
    /// Optional post-quantum signature bytes (`qsag` `JortsKeccak256` / `Baggy`) over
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
    action_digest: &[u8; 32],
    approvals: &[GuardianRecoveryApproval],
    verify_pq_sig: F,
) -> Result<(), PasskeyError>
where
    F: Fn(&[u8; 32], &[u8; 32], &[u8]) -> bool,
{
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
    let mut verified_vendors = BTreeSet::new();
    let mut verified_pq_legs = 0usize;

    for approval in approvals {
        let idx = usize::from(approval.member_index);
        let Some(member) = policy.members.get(idx) else {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: format!("guardian member_index {idx} out of bounds"),
            });
        };
        if !verified_indices.insert(approval.member_index) {
            return Err(PasskeyError::Rejected {
                coprocessor: "guardian-recovery",
                reason: format!("duplicate guardian approval for member_index {idx}"),
            });
        }

        let challenge = guardian_recovery_challenge(expected_owner_root, action_digest, approval.member_index);

        if let Some(expected_kc) = member.passkey_key_commitment {
            let Some((stmt, proof)) = &approval.passkey_proof else {
                return Err(PasskeyError::Rejected {
                    coprocessor: "guardian-recovery",
                    reason: format!("guardian {idx} requires a DRGCRED2 passkey proof"),
                });
            };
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

        verified_vendors.insert(member.vendor);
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
    if verified_vendors.len() < usize::from(policy.min_distinct_vendors) {
        return Err(PasskeyError::Rejected {
            coprocessor: "guardian-recovery",
            reason: format!(
                "insufficient distinct guardian vendors: {} < {}",
                verified_vendors.len(),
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
        let seed = [0x77u8; 32];

        let env = seal_note_discovery(
            recipient.mlkem1024_encapsulation_key(),
            &recipient.dir_id(),
            note_opening,
            &seed,
        )
        .unwrap();
        let wire = env.encode().unwrap();
        let decoded = NoteDiscoveryEnvelope::decode(&wire).unwrap();
        assert_eq!(decoded, env);

        let recovered = recipient.open_note_discovery(&decoded).unwrap();
        assert_eq!(recovered.as_slice(), note_opening);

        // Stranger cannot decrypt (wrong dir_id and wrong dk_1024).
        assert!(stranger.open_note_discovery(&decoded).is_err());

        // Flipping any ciphertext or KEM ciphertext byte fails MAC verification.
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

        let masked = custody.seal_action_hint(&cm_a, &hint_plain);
        assert_ne!(masked, hint_plain);
        assert_eq!(*custody.open_action_hint(&cm_a, &masked), hint_plain);
        assert_ne!(*custody.open_action_hint(&cm_b, &masked), hint_plain);

        // Selective per-note audit viewing key opens ONLY cm_a, never cm_b.
        let vk_a = custody.derive_note_viewing_key(&cm_a);
        let vk_b = custody.derive_note_viewing_key(&cm_b);
        assert_ne!(*vk_a, *vk_b);
        assert_ne!(*vk_a, *custody.nk_view());

        let audit_blob = seal_audit_note_opening(&vk_a, &cm_a, b"amount=5000000,asset=SOL");
        assert_eq!(
            open_audit_note_opening(&vk_a, &cm_a, &audit_blob).unwrap(),
            b"amount=5000000,asset=SOL"
        );
        assert!(open_audit_note_opening(&vk_b, &cm_a, &audit_blob).is_err());
        assert!(open_audit_note_opening(&vk_a, &cm_b, &audit_blob).is_err());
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

        let ok_approvals = vec![
            mk_approval(0, [0xA1u8; 32]),
            mk_approval(1, [0xA2u8; 32]),
            mk_approval(3, [0xA4u8; 32]),
        ];
        verify_owner_branch1_guardian_recovery(
            &owner_root,
            &custody.pk_prf(),
            &policy,
            &action_digest,
            &ok_approvals,
            verify_test_pq_mac,
        )
        .unwrap();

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
            &action_digest,
            &ok_approvals[..2],
            verify_test_pq_mac,
        )
        .is_err());
    }
}
