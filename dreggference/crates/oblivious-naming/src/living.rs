// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pillar V.1 — `NameLocator`, `LivingPrincipalRecord`, `RoutedCapSlot`, and `ZookoNameResolver`.
//!
//! Each directory entry opens (solely to holders of `K_enc`) to a versioned capability router
//! [`LivingPrincipalRecord`] carrying typed [`RoutedCapSlot`] endpoints (`/pay`, `/custody`,
//! `/chain/...`, `/agent`, `/guard`, `/sub/<seg>`). [`SealedLivingRecord::open`] returns a record
//! only when the principal it declares is the owner root of the entry it was opened under.
//!
//! [`ZookoNameResolver`] resolves in the order `LocalPetname > EdgeName > DirectoryName > Direct`
//! and keeps every record with the source it was read under: a petname, an edge label, a
//! directory handle, or a mount of a parent. A source takes a record only for the owner root of
//! the entry it was read under, and only with a sequence number not below the last one that
//! source took. A record read under one name is never served for another.
//!
//! That the owner root handed to the resolver is the one the directory holds for the entry rests
//! on the lookup that produced the entry, which this module does not perform.

use std::collections::{BTreeMap, BTreeSet};

use dsig_field::keccak::DIGEST_BYTES;
use dsig_sheetpan::sorted_gap_nft::Digest50;
use zeroize::Zeroizing;

use crate::toprf::{ToprfClient, ToprfError, ToprfPublicParams, ToprfSeat, RateToken, RateTokenAdmission};
use crate::{
    clamp_digest50_open_domain, ct_eq_32, fresh_random_bytes, petname_confusable_skeleton,
    tshake32, tshake50, tshake_into, validate_canonical_name, validate_web_domain, NamingError,
    PetnameBook, PetnameError, PrincipalPin, NAMING_AEAD_NONCE_BYTES, NAMING_AEAD_TAG_BYTES,
};

const SECRET_SEED: &[u8] = b"DRGNAME/SSEC/AUTH/v3";
const SECRET_REGISTER: &[u8] = b"DRGNAME/SSEC/REGISTER/v3";
const SECRET_KEY: &[u8] = b"DRGNAME/SSEC/KEY/v3";
const SSEC_AEAD_V2_TAG: &[u8] = b"DRGNAME/SSEC/AEAD/v2";
const PUBLIC_PATH: &[u8] = b"DRGNAME/SPUB/PATH/v3";
const PUBLIC_KEY: &[u8] = b"DRGNAME/SPUB/KEY/v3";
const SPUB_AEAD_V2_TAG: &[u8] = b"DRGNAME/SPUB/AEAD/v2";

const LIVING_WIRE_MAGIC: &[u8; 8] = b"DRGLPR03";
const LIVING_AEAD_AD_TAG: &[u8] = b"DRGLPR/AEAD-AD/v2";
const LIVING_AEAD_KS_TAG: &[u8] = b"DRGLPR/AEAD-KS/v2";
const LIVING_AEAD_MAC_TAG: &[u8] = b"DRGLPR/AEAD-MAC/v2";

/// Maximum serialized byte size of a [`LivingPrincipalRecord`] (`16 KiB`).
pub const MAX_LIVING_RECORD_BYTES: usize = 16 * 1024;
/// Maximum number of routed capability slots per [`LivingPrincipalRecord`].
pub const MAX_ROUTED_SLOTS: usize = 64;
/// Maximum byte length of a self-asserted `edge_label`.
pub const MAX_EDGE_LABEL_BYTES: usize = 63;

// ------------------------------------------------------------------------------------------------
// 1. Four-Mode `NameLocator` Algebra
// ------------------------------------------------------------------------------------------------

/// Four-mode locator splitting zero-committee secret/SDSI paths from `(t, N)` TOPRF handles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NameLocator {
    /// `secret:<salt256>/<path>` — `0` committee seats, 256-bit information-theoretic offline resistance.
    ScopedSecret {
        salt256: [u8; 32],
        path: String,
    },
    /// `@<owner_root>/<seg_1>/...` — `0` committee seats, SDSI relative namespace with zero squatting wars.
    ScopedPublic {
        owner_root: [u8; 32],
        path: String,
    },
    /// `@<handle>` — `(t, N)` short-coefficient lattice TOPRF metered per query.
    GlobalHandle {
        handle: String,
    },
    /// `web:<origin>/<handle>` — `(t, N)` short-coefficient lattice TOPRF + `pqtlsn` origin binding on register.
    WebAttested {
        origin: String,
        handle: String,
    },
}

/// Validate a `/`-delimited canonical capability path (`seg_1/seg_2/...`), where each segment is
/// `1..=63` lowercase ASCII `[a-z0-9-]` bytes with no leading or trailing `'-'`.
pub fn validate_canonical_path(path: &str) -> Result<(), NamingError> {
    if path.is_empty() || path.len() > 255 {
        return Err(NamingError::InvalidCanonicalName(
            "locator path length must be 1..=255 bytes",
        ));
    }
    if path.starts_with('/') || path.ends_with('/') {
        return Err(NamingError::InvalidCanonicalName(
            "locator path cannot start or end with '/'",
        ));
    }
    for seg in path.split('/') {
        let b = seg.as_bytes();
        if b.is_empty() || b.len() > 63 {
            return Err(NamingError::InvalidCanonicalName(
                "locator path segment length must be 1..=63 bytes",
            ));
        }
        if b[0] == b'-' || b[b.len() - 1] == b'-' {
            return Err(NamingError::InvalidCanonicalName(
                "locator path segment cannot start or end with '-'",
            ));
        }
        if !b.iter().all(|&c| matches!(c, b'a'..=b'z' | b'0'..=b'9' | b'-')) {
            return Err(NamingError::InvalidCanonicalName(
                "locator path segment must be lowercase ASCII [a-z0-9-]",
            ));
        }
    }
    Ok(())
}

/// Validate a canonical web handle (e.g. `alice`, `bob.bsky.social`, `ember_arlynx` folded to
/// canonical lowercase `[a-z0-9._-]`, `1..=127` bytes, no control or slash bytes).
pub fn validate_web_handle(handle: &str) -> Result<(), NamingError> {
    let b = handle.as_bytes();
    if b.is_empty() || b.len() > 127 {
        return Err(NamingError::InvalidScopeMode(
            "web handle length must be 1..=127 bytes",
        ));
    }
    if matches!(b[0], b'-' | b'.' | b'_') || matches!(b[b.len() - 1], b'-' | b'.' | b'_') {
        return Err(NamingError::InvalidScopeMode(
            "web handle cannot start or end with punctuation",
        ));
    }
    if !b
        .iter()
        .all(|&c| matches!(c, b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_'))
    {
        return Err(NamingError::InvalidScopeMode(
            "web handle must be canonical lowercase [a-z0-9._-]",
        ));
    }
    Ok(())
}

/// Local opening of a scoped name. The public path is committed under
/// its owner. For a secret path only a holder can authorize the first
/// record, even after the sealed row has appeared in the upload queue.
pub enum ScopeOpening {
    Public { owner: PrincipalPin, path: Digest50 },
    Secret(Box<ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa44>>),
}

impl ScopeOpening {
    pub fn key(&self) -> Digest50 {
        clamp_digest50_open_domain(match self {
            Self::Public { owner, path } => tshake50(&[PUBLIC_KEY, owner, path]),
            Self::Secret(sk) => tshake50(&[SECRET_KEY, &sk.verifying_key().encode()]),
        })
    }

    /// Suffix to the principal's ML-DSA-44 signature on the same message.
    pub fn prove(&self, message: &Digest50) -> Vec<u8> {
        match self {
            Self::Public { path, .. } => path.to_vec(),
            Self::Secret(sk) => {
                let mut proof = sk.verifying_key().encode().to_vec();
                proof.extend_from_slice(&sk.sign_deterministic(message, SECRET_REGISTER)
                    .expect("fixed short context").encode());
                proof
            }
        }
    }

    pub fn verify(mode: u8, owner: &PrincipalPin, key: &Digest50, message: &Digest50, proof: &[u8]) -> bool {
        use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
        match mode {
            1 => proof.len() == 50 && clamp_digest50_open_domain(tshake50(&[PUBLIC_KEY, owner, proof])) == *key,
            0 if proof.len() == MLDSA44_PK_LEN + MLDSA44_SIG_LEN => {
                let (pk, sig) = proof.split_at(MLDSA44_PK_LEN);
                clamp_digest50_open_domain(tshake50(&[SECRET_KEY, pk])) == *key
                    && mldsa44_verify(pk, message, SECRET_REGISTER, sig)
            }
            _ => false,
        }
    }
}

impl NameLocator {
    pub fn scope_opening(&self) -> Result<ScopeOpening, NamingError> {
        self.validate()?;
        match self {
            Self::ScopedPublic { owner_root, path } => Ok(ScopeOpening::Public {
                owner: *owner_root,
                path: tshake50(&[PUBLIC_PATH, owner_root, &(path.len() as u64).to_le_bytes(), path.as_bytes()]),
            }),
            Self::ScopedSecret { salt256, path } => {
                let seed = Zeroizing::new(tshake32(&[SECRET_SEED, salt256, &(path.len() as u64).to_le_bytes(), path.as_bytes()]));
                Ok(ScopeOpening::Secret(Box::new(ml_dsa::ExpandedSigningKey::from_seed(&ml_dsa::Seed::from(*seed)))))
            }
            _ => Err(NamingError::InvalidScopeMode("expected a scoped locator")),
        }
    }


    /// Mode tag byte (`0..=3`) matching Lean `NameMode.toByte`.
    pub const fn mode_tag(&self) -> u8 {
        match self {
            Self::ScopedSecret { .. } => 0,
            Self::ScopedPublic { .. } => 1,
            Self::GlobalHandle { .. } => 2,
            Self::WebAttested { .. } => 3,
        }
    }

    /// Whether deriving `(name_key, K_enc)` requires `(t, N)` TOPRF evaluation.
    pub const fn requires_toprf(&self) -> bool {
        matches!(self, Self::GlobalHandle { .. } | Self::WebAttested { .. })
    }

    /// Validate canonical syntax and non-zero capability roots/salts.
    pub fn validate(&self) -> Result<(), NamingError> {
        match self {
            Self::ScopedSecret { salt256, path } => {
                if ct_eq_32(salt256, &[0u8; 32]) {
                    return Err(NamingError::InvalidScopeMode(
                        "ScopedSecret requires non-zero 256-bit salt",
                    ));
                }
                validate_canonical_path(path)
            }
            Self::ScopedPublic { owner_root, path } => {
                if ct_eq_32(owner_root, &[0u8; 32]) {
                    return Err(NamingError::InvalidScopeMode(
                        "ScopedPublic requires non-zero owner_root",
                    ));
                }
                validate_canonical_path(path)
            }
            Self::GlobalHandle { handle } => validate_canonical_name(handle.as_bytes()),
            Self::WebAttested { origin, handle } => {
                validate_web_domain(origin)?;
                validate_web_handle(handle)
            }
        }
    }

    /// Derive `(name_key, K_enc)` locally (`0` committee seats) for `ScopedSecret` and `ScopedPublic`.
    pub fn derive_zero_committee_keys(
        &self,
    ) -> Result<(Digest50, Zeroizing<[u8; 32]>), NamingError> {
        self.validate()?;
        match self {
            Self::ScopedSecret { salt256, path } => {
                let len_le = (path.len() as u64).to_le_bytes();
                let nk = self.scope_opening()?.key();
                let mut k_enc = Zeroizing::new([0u8; 32]);
                tshake_into(
                    &[SSEC_AEAD_V2_TAG, salt256, &len_le, path.as_bytes()],
                    &mut k_enc[..],
                );
                Ok((nk, k_enc))
            }
            Self::ScopedPublic { owner_root, path } => {
                let len_le = (path.len() as u64).to_le_bytes();
                let nk = self.scope_opening()?.key();
                let mut k_enc = Zeroizing::new([0u8; 32]);
                tshake_into(
                    &[SPUB_AEAD_V2_TAG, owner_root, &len_le, path.as_bytes()],
                    &mut k_enc[..],
                );
                Ok((nk, k_enc))
            }
            Self::GlobalHandle { .. } | Self::WebAttested { .. } => {
                Err(NamingError::InvalidScopeMode(
                    "GlobalHandle and WebAttested require short-coefficient TOPRF derivation",
                ))
            }
        }
    }

    /// Canonical domain-separated TOPRF input `(scope_bytes, handle_bytes)` for `GlobalHandle`
    /// and `WebAttested`.
    pub fn toprf_scope_and_input(&self) -> Result<(Vec<u8>, Vec<u8>), NamingError> {
        self.validate()?;
        match self {
            Self::GlobalHandle { handle } => Ok((b"GLOBAL".to_vec(), handle.as_bytes().to_vec())),
            Self::WebAttested { origin, handle } => {
                let mut scope = Vec::with_capacity(4 + origin.len());
                scope.extend_from_slice(b"WEB:");
                scope.extend_from_slice(origin.as_bytes());
                Ok((scope, handle.as_bytes().to_vec()))
            }
            Self::ScopedSecret { .. } | Self::ScopedPublic { .. } => {
                Err(NamingError::InvalidScopeMode(
                    "ScopedSecret and ScopedPublic are zero-committee locators",
                ))
            }
        }
    }

    /// Unified key resolver: runs 0-committee local `TurboSHAKE256` derivation for `ScopedSecret` /
    /// `ScopedPublic`, or executes a 2-move `(t, N)` TOPRF round over `quorum_seats` for
    /// `GlobalHandle` / `WebAttested`.
    pub fn derive_keys_with_toprf(
        &self,
        params: &ToprfPublicParams,
        quorum_seats: &[&ToprfSeat],
        admission: &mut RateTokenAdmission,
        rate_token: RateToken,
        blind_seed: &[u8; 32],
    ) -> Result<(Digest50, Zeroizing<[u8; 32]>), ToprfError> {
        if !self.requires_toprf() {
            return self
                .derive_zero_committee_keys()
                .map_err(ToprfError::Locator);
        }
        let (scope, input) = self.toprf_scope_and_input().map_err(ToprfError::Locator)?;
        let (req, blind_state) =
            ToprfClient::blind_deterministic(params, &scope, &input, rate_token, blind_seed)?;
        let quorum_ids: Vec<u16> = quorum_seats.iter().map(|s| s.seat_id()).collect();
        let mut evals = Vec::with_capacity(quorum_seats.len());
        for seat in quorum_seats {
            evals.push(seat.evaluate_blind(params, &req, &quorum_ids, admission)?);
        }
        let out = ToprfClient::unblind(params, &blind_state, &quorum_ids, &evals)?;
        Ok((out.name_key, out.k_enc))
    }
}

// ------------------------------------------------------------------------------------------------
// 2. `LivingPrincipalRecord` & `RoutedCapSlot` Codec + Post-Quantum `AEAD_{K_enc}`
// ------------------------------------------------------------------------------------------------

/// Typed routed capability slots inside a [`LivingPrincipalRecord`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RoutedCapSlot {
    /// `/pay`: the address that a payer makes a private note to, whole, so that nobody is asked for it by the name's holder: a digest would send the payer to a server
    /// with it. `fmd_detect_tag` is of the detection key that the holder gave the mirrors that sort notes for them, zeros where there is none; `pool_home` is the account of the notes.
    ShieldedPay {
        address: Box<crate::PaymentAddress>,
        fmd_detect_tag: [u8; 32],
        pool_home: [u8; 32],
    },
    /// `/custody`: `wallet-authority` `VkAccount` Charter address & digest.
    WalletAuthority {
        charter_home: [u8; 32],
        charter_digest: [u8; 32],
    },
    /// `/chain/<chain_id>/<scheme_tag>`: external-chain threshold voucher endpoint.
    ExternalChainVoucher {
        chain_id: u64,
        scheme_tag: u8,
        external_addr: [u8; 32],
        vk_digest: [u8; 32],
    },
    /// `/agent`: `SovereignAgent` `Soonvar` interfaced port + required `Authmesh` `ops_mask`.
    AgentSoonPort {
        agent_home: [u8; 32],
        constraint_book_vk: Digest50,
        ops_mask: u64,
    },
    /// `/guard`: 56-byte `pqtr_sched::Commitment` allowing peers to enroll this principal as an anonymous guardian.
    AnonymousGuardianSchedule {
        commitment_bytes: [u8; 56],
    },
    /// `/sub/<segment>`: SDSI mount delegating child namespace `@owner/<segment>/*` to an attenuated child root.
    SubDirectoryMount {
        segment: String,
        child_owner_root: [u8; 32],
        attenuated_ops_mask: u64,
    },
}

impl RoutedCapSlot {
    const TAG_SHIELDED_PAY: u8 = 0;
    const TAG_WALLET_AUTHORITY: u8 = 1;
    const TAG_EXTERNAL_VOUCHER: u8 = 2;
    const TAG_AGENT_SOON_PORT: u8 = 3;
    const TAG_ANON_GUARDIAN: u8 = 4;
    const TAG_SUB_DIR_MOUNT: u8 = 5;

    /// Canonical route path key within a [`LivingPrincipalRecord`] (must be unique per record).
    pub fn route_key(&self) -> String {
        match self {
            Self::ShieldedPay { .. } => "pay".to_string(),
            Self::WalletAuthority { .. } => "custody".to_string(),
            Self::ExternalChainVoucher {
                chain_id,
                scheme_tag,
                ..
            } => format!("chain:{chain_id}:{scheme_tag}"),
            Self::AgentSoonPort { .. } => "agent".to_string(),
            Self::AnonymousGuardianSchedule { .. } => "guard".to_string(),
            Self::SubDirectoryMount { segment, .. } => format!("sub:{segment}"),
        }
    }

    pub fn validate(&self) -> Result<(), NamingError> {
        if let Self::SubDirectoryMount {
            segment,
            child_owner_root,
            ..
        } = self
        {
            if ct_eq_32(child_owner_root, &[0u8; 32]) {
                return Err(NamingError::MalformedRecord(
                    "SubDirectoryMount child_owner_root cannot be zero",
                ));
            }
            validate_canonical_path(segment)?;
            if segment.contains('/') {
                return Err(NamingError::MalformedRecord(
                    "SubDirectoryMount segment must be a single path component",
                ));
            }
        }
        Ok(())
    }

    fn encode_into(&self, out: &mut Vec<u8>) -> Result<(), NamingError> {
        self.validate()?;
        match self {
            Self::ShieldedPay {
                address,
                fmd_detect_tag,
                pool_home,
            } => {
                out.push(Self::TAG_SHIELDED_PAY);
                out.extend_from_slice(&address.0);
                out.extend_from_slice(fmd_detect_tag);
                out.extend_from_slice(pool_home);
            }
            Self::WalletAuthority {
                charter_home,
                charter_digest,
            } => {
                out.push(Self::TAG_WALLET_AUTHORITY);
                out.extend_from_slice(charter_home);
                out.extend_from_slice(charter_digest);
            }
            Self::ExternalChainVoucher {
                chain_id,
                scheme_tag,
                external_addr,
                vk_digest,
            } => {
                out.push(Self::TAG_EXTERNAL_VOUCHER);
                out.extend_from_slice(&chain_id.to_le_bytes());
                out.push(*scheme_tag);
                out.extend_from_slice(external_addr);
                out.extend_from_slice(vk_digest);
            }
            Self::AgentSoonPort {
                agent_home,
                constraint_book_vk,
                ops_mask,
            } => {
                out.push(Self::TAG_AGENT_SOON_PORT);
                out.extend_from_slice(agent_home);
                out.extend_from_slice(constraint_book_vk);
                out.extend_from_slice(&ops_mask.to_le_bytes());
            }
            Self::AnonymousGuardianSchedule { commitment_bytes } => {
                out.push(Self::TAG_ANON_GUARDIAN);
                out.extend_from_slice(commitment_bytes);
            }
            Self::SubDirectoryMount {
                segment,
                child_owner_root,
                attenuated_ops_mask,
            } => {
                out.push(Self::TAG_SUB_DIR_MOUNT);
                let seg_bytes = segment.as_bytes();
                let seg_len =
                    u8::try_from(seg_bytes.len()).map_err(|_| NamingError::RecordTooLarge)?;
                out.push(seg_len);
                out.extend_from_slice(seg_bytes);
                out.extend_from_slice(child_owner_root);
                out.extend_from_slice(&attenuated_ops_mask.to_le_bytes());
            }
        }
        Ok(())
    }

    fn decode_from(bytes: &[u8], pos: &mut usize) -> Result<Self, NamingError> {
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], NamingError> {
            let end = pos
                .checked_add(n)
                .ok_or(NamingError::MalformedRecord("RoutedCapSlot length overflow"))?;
            if end > bytes.len() {
                return Err(NamingError::MalformedRecord("truncated RoutedCapSlot"));
            }
            let s = &bytes[*pos..end];
            *pos = end;
            Ok(s)
        };
        let tag = take(pos, 1)?[0];
        let slot = match tag {
            Self::TAG_SHIELDED_PAY => {
                let address = Box::new(crate::PaymentAddress(take(pos, dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES)?.try_into().unwrap()));
                let fmd_detect_tag = take(pos, 32)?.try_into().unwrap();
                let pool_home = take(pos, 32)?.try_into().unwrap();
                Self::ShieldedPay {
                    address,
                    fmd_detect_tag,
                    pool_home,
                }
            }
            Self::TAG_WALLET_AUTHORITY => {
                let charter_home = take(pos, 32)?.try_into().unwrap();
                let charter_digest = take(pos, 32)?.try_into().unwrap();
                Self::WalletAuthority {
                    charter_home,
                    charter_digest,
                }
            }
            Self::TAG_EXTERNAL_VOUCHER => {
                let chain_id = u64::from_le_bytes(take(pos, 8)?.try_into().unwrap());
                let scheme_tag = take(pos, 1)?[0];
                let external_addr = take(pos, 32)?.try_into().unwrap();
                let vk_digest = take(pos, 32)?.try_into().unwrap();
                Self::ExternalChainVoucher {
                    chain_id,
                    scheme_tag,
                    external_addr,
                    vk_digest,
                }
            }
            Self::TAG_AGENT_SOON_PORT => {
                let agent_home = take(pos, 32)?.try_into().unwrap();
                let constraint_book_vk = take(pos, DIGEST_BYTES)?.try_into().unwrap();
                let ops_mask = u64::from_le_bytes(take(pos, 8)?.try_into().unwrap());
                Self::AgentSoonPort {
                    agent_home,
                    constraint_book_vk,
                    ops_mask,
                }
            }
            Self::TAG_ANON_GUARDIAN => {
                let commitment_bytes = take(pos, 56)?.try_into().unwrap();
                Self::AnonymousGuardianSchedule { commitment_bytes }
            }
            Self::TAG_SUB_DIR_MOUNT => {
                let seg_len = take(pos, 1)?[0] as usize;
                let seg_raw = take(pos, seg_len)?;
                let segment = core::str::from_utf8(seg_raw)
                    .map_err(|_| NamingError::MalformedRecord("non-UTF8 SubDirectoryMount segment"))?
                    .to_string();
                let child_owner_root = take(pos, 32)?.try_into().unwrap();
                let attenuated_ops_mask = u64::from_le_bytes(take(pos, 8)?.try_into().unwrap());
                Self::SubDirectoryMount {
                    segment,
                    child_owner_root,
                    attenuated_ops_mask,
                }
            }
            _ => return Err(NamingError::MalformedRecord("unknown RoutedCapSlot tag")),
        };
        slot.validate()?;
        Ok(slot)
    }
}

/// Versioned capability directory record encrypted under `K_enc` inside `ObliviousDirectoryAccount`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LivingPrincipalRecord {
    pub record_seq: u64,
    /// Post-quantum `Authmesh` root (`ML-DSA-44` `PrincipalPin` or `wallet-authority` Charter key).
    pub principal_pin: PrincipalPin,
    /// Optional human-readable self-asserted Zooko `EdgeName` (never overrides `LocalPetname`).
    pub edge_label: Option<String>,
    /// Typed routed capability slots.
    pub slots: Vec<RoutedCapSlot>,
}

impl LivingPrincipalRecord {
    pub fn validate(&self) -> Result<(), NamingError> {
        if self.record_seq == 0 {
            return Err(NamingError::MalformedRecord(
                "LivingPrincipalRecord record_seq must be >= 1",
            ));
        }
        if ct_eq_32(&self.principal_pin, &[0u8; 32]) {
            return Err(NamingError::MalformedRecord(
                "LivingPrincipalRecord principal_pin cannot be zero",
            ));
        }
        if let Some(edge) = &self.edge_label {
            if edge.is_empty() || edge.len() > MAX_EDGE_LABEL_BYTES {
                return Err(NamingError::MalformedRecord(
                    "LivingPrincipalRecord edge_label length out of 1..=63",
                ));
            }
            // Enforce confusable skeleton validity (rejects bidi/zero-width/control characters).
            petname_confusable_skeleton(edge)?;
        }
        if self.slots.len() > MAX_ROUTED_SLOTS {
            return Err(NamingError::RecordTooLarge);
        }
        let mut seen = BTreeSet::new();
        for slot in &self.slots {
            slot.validate()?;
            if !seen.insert(slot.route_key()) {
                return Err(NamingError::MalformedRecord(
                    "duplicate RoutedCapSlot route key in LivingPrincipalRecord",
                ));
            }
        }
        Ok(())
    }

    /// Look up a slot by its terminal route key (`"pay"`, `"custody"`, `"agent"`, `"guard"`,
    /// `"chain:<id>:<tag>"`, or `"sub:<segment>"`).
    pub fn find_slot(&self, route_key: &str) -> Option<&RoutedCapSlot> {
        self.slots.iter().find(|s| s.route_key() == route_key)
    }

    /// Look up a `SubDirectoryMount` matching `segment`.
    pub fn find_sub_mount(&self, segment: &str) -> Option<([u8; 32], u64)> {
        self.slots.iter().find_map(|s| match s {
            RoutedCapSlot::SubDirectoryMount {
                segment: seg,
                child_owner_root,
                attenuated_ops_mask,
            } if seg == segment => Some((*child_owner_root, *attenuated_ops_mask)),
            _ => None,
        })
    }

    /// Canonical deterministic binary serialization (`DRGLPR03`).
    pub fn to_canonical_bytes(&self) -> Result<Vec<u8>, NamingError> {
        self.validate()?;
        let mut out = Vec::with_capacity(64 + self.slots.len() * 96);
        out.extend_from_slice(LIVING_WIRE_MAGIC);
        out.extend_from_slice(&self.record_seq.to_le_bytes());
        out.extend_from_slice(&self.principal_pin);
        match &self.edge_label {
            None => out.push(0),
            Some(edge) => {
                let eb = edge.as_bytes();
                let elen = u8::try_from(eb.len()).map_err(|_| NamingError::RecordTooLarge)?;
                out.push(elen);
                out.extend_from_slice(eb);
            }
        }
        let slot_count =
            u16::try_from(self.slots.len()).map_err(|_| NamingError::RecordTooLarge)?;
        out.extend_from_slice(&slot_count.to_le_bytes());
        for slot in &self.slots {
            slot.encode_into(&mut out)?;
        }
        if out.len() > MAX_LIVING_RECORD_BYTES {
            return Err(NamingError::RecordTooLarge);
        }
        Ok(out)
    }

    /// Decode from canonical `DRGLPR03` binary bytes, rejecting any trailing bytes or duplicates.
    pub fn from_canonical_bytes(bytes: &[u8]) -> Result<Self, NamingError> {
        if bytes.len() < 8 + 8 + 32 + 1 + 2 || bytes.len() > MAX_LIVING_RECORD_BYTES {
            return Err(NamingError::MalformedRecord(
                "bad LivingPrincipalRecord byte length",
            ));
        }
        if &bytes[0..8] != LIVING_WIRE_MAGIC {
            return Err(NamingError::MalformedRecord(
                "bad LivingPrincipalRecord wire magic",
            ));
        }
        let mut p = 8usize;
        let record_seq = u64::from_le_bytes(bytes[p..p + 8].try_into().unwrap());
        p += 8;
        let mut principal_pin = [0u8; 32];
        principal_pin.copy_from_slice(&bytes[p..p + 32]);
        p += 32;
        let edge_len = bytes[p] as usize;
        p += 1;
        let edge_label = if edge_len == 0 {
            None
        } else {
            if p + edge_len + 2 > bytes.len() {
                return Err(NamingError::MalformedRecord("truncated edge_label"));
            }
            let s = core::str::from_utf8(&bytes[p..p + edge_len])
                .map_err(|_| NamingError::MalformedRecord("non-UTF8 edge_label"))?
                .to_string();
            p += edge_len;
            Some(s)
        };
        if p + 2 > bytes.len() {
            return Err(NamingError::MalformedRecord("truncated slot_count"));
        }
        let slot_count = u16::from_le_bytes(bytes[p..p + 2].try_into().unwrap()) as usize;
        p += 2;
        if slot_count > MAX_ROUTED_SLOTS {
            return Err(NamingError::MalformedRecord("slot_count exceeds MAX_ROUTED_SLOTS"));
        }
        let mut slots = Vec::with_capacity(slot_count);
        for _ in 0..slot_count {
            slots.push(RoutedCapSlot::decode_from(bytes, &mut p)?);
        }
        if p != bytes.len() {
            return Err(NamingError::MalformedRecord(
                "non-canonical trailing bytes in LivingPrincipalRecord",
            ));
        }
        let rec = Self {
            record_seq,
            principal_pin,
            edge_label,
            slots,
        };
        rec.validate()?;
        Ok(rec)
    }
}

/// Post-quantum `TurboSHAKE256` `AEAD_{K_enc}` envelope sealing a [`LivingPrincipalRecord`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedLivingRecord {
    pub nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    pub tag: [u8; NAMING_AEAD_TAG_BYTES],
    pub ciphertext: Vec<u8>,
}

fn living_aead_ad(
    directory_scope: &[u8; 32],
    name_key: &Digest50,
    owner_principal_commit: &[u8; 32],
    record_seq: u64,
    lease_expiry: u64,
) -> [u8; 32] {
    tshake32(&[
        LIVING_AEAD_AD_TAG,
        directory_scope,
        name_key,
        owner_principal_commit,
        &record_seq.to_le_bytes(),
        &lease_expiry.to_le_bytes(),
    ])
}

impl SealedLivingRecord {
    /// Seal `record` under `k_enc` using fresh OS nonce entropy.
    pub fn seal(
        k_enc: &[u8; 32],
        directory_scope: &[u8; 32],
        name_key: &Digest50,
        owner_principal_commit: &[u8; 32],
        lease_expiry: u64,
        record: &LivingPrincipalRecord,
    ) -> Result<Self, NamingError> {
        let nonce = *fresh_random_bytes::<NAMING_AEAD_NONCE_BYTES>()?;
        Self::seal_with_nonce(
            k_enc,
            directory_scope,
            name_key,
            owner_principal_commit,
            lease_expiry,
            record,
            nonce,
        )
    }

    /// Deterministic sealing under explicit 24-byte `nonce`, padding plaintext to a
    /// 64-byte block multiple (`u32_le(plain_len) || canonical_bytes || zero_pad`).
    ///
    /// `owner_principal_commit` is the owner root of the entry the record is sealed for. A record
    /// that declares another `principal_pin` is refused with [`NamingError::OwnerAuthMismatch`],
    /// as [`Self::open`] would refuse it.
    pub fn seal_with_nonce(
        k_enc: &[u8; 32],
        directory_scope: &[u8; 32],
        name_key: &Digest50,
        owner_principal_commit: &[u8; 32],
        lease_expiry: u64,
        record: &LivingPrincipalRecord,
        nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    ) -> Result<Self, NamingError> {
        if !ct_eq_32(&record.principal_pin, owner_principal_commit) {
            return Err(NamingError::OwnerAuthMismatch);
        }
        Self::seal_frame(
            k_enc,
            directory_scope,
            name_key,
            owner_principal_commit,
            lease_expiry,
            record,
            nonce,
        )
    }

    fn seal_frame(
        k_enc: &[u8; 32],
        directory_scope: &[u8; 32],
        name_key: &Digest50,
        owner_principal_commit: &[u8; 32],
        lease_expiry: u64,
        record: &LivingPrincipalRecord,
        nonce: [u8; NAMING_AEAD_NONCE_BYTES],
    ) -> Result<Self, NamingError> {
        let raw = record.to_canonical_bytes()?;
        let framed_len = (4 + raw.len()).div_ceil(64) * 64;
        let mut pt = Zeroizing::new(vec![0u8; framed_len]);
        pt[0..4].copy_from_slice(&(raw.len() as u32).to_le_bytes());
        pt[4..4 + raw.len()].copy_from_slice(&raw);

        let ad = living_aead_ad(
            directory_scope,
            name_key,
            owner_principal_commit,
            record.record_seq,
            lease_expiry,
        );
        let mut ks = Zeroizing::new(vec![0u8; framed_len]);
        tshake_into(&[LIVING_AEAD_KS_TAG, k_enc, &nonce, &ad], &mut ks);
        let mut ciphertext = vec![0u8; framed_len];
        for i in 0..framed_len {
            ciphertext[i] = pt[i] ^ ks[i];
        }
        let tag = tshake32(&[LIVING_AEAD_MAC_TAG, k_enc, &nonce, &ad, &ciphertext]);
        Ok(Self {
            nonce,
            tag,
            ciphertext,
        })
    }

    /// Constant-time MAC-before-decrypt opening under `k_enc`.
    ///
    /// `owner_principal_commit` is the owner root of the entry the ciphertext was read under and
    /// `expected_record_seq` the sequence number of that entry; both are associated data. The
    /// record is returned only if it carries that sequence number and declares that owner root
    /// as its `principal_pin`: a record that names another principal fails with
    /// [`NamingError::OwnerAuthMismatch`], a wrong key or altered ciphertext with
    /// [`NamingError::AeadAuthFailed`].
    ///
    /// This says the entry and its record agree. Whether the sequence number is new is for the
    /// reader that remembers the last one, [`ZookoNameResolver`].
    pub fn open(
        &self,
        k_enc: &[u8; 32],
        directory_scope: &[u8; 32],
        name_key: &Digest50,
        owner_principal_commit: &[u8; 32],
        expected_record_seq: u64,
        lease_expiry: u64,
    ) -> Result<LivingPrincipalRecord, NamingError> {
        if self.ciphertext.len() < 64
            || self.ciphertext.len() % 64 != 0
            || self.ciphertext.len() > MAX_LIVING_RECORD_BYTES + 64
        {
            return Err(NamingError::AeadAuthFailed);
        }
        let ad = living_aead_ad(
            directory_scope,
            name_key,
            owner_principal_commit,
            expected_record_seq,
            lease_expiry,
        );
        let expected_tag = tshake32(&[LIVING_AEAD_MAC_TAG, k_enc, &self.nonce, &ad, &self.ciphertext]);
        if !ct_eq_32(&expected_tag, &self.tag) {
            return Err(NamingError::AeadAuthFailed);
        }
        let mut ks = Zeroizing::new(vec![0u8; self.ciphertext.len()]);
        tshake_into(&[LIVING_AEAD_KS_TAG, k_enc, &self.nonce, &ad], &mut ks);
        let mut pt = Zeroizing::new(vec![0u8; self.ciphertext.len()]);
        for i in 0..self.ciphertext.len() {
            pt[i] = self.ciphertext[i] ^ ks[i];
        }
        let raw_len = u32::from_le_bytes(pt[0..4].try_into().unwrap()) as usize;
        if 4 + raw_len > pt.len() || pt[4 + raw_len..].iter().any(|&b| b != 0) {
            return Err(NamingError::MalformedRecord(
                "corrupt SealedLivingRecord frame padding",
            ));
        }
        let rec = LivingPrincipalRecord::from_canonical_bytes(&pt[4..4 + raw_len])?;
        if rec.record_seq != expected_record_seq {
            return Err(NamingError::AeadAuthFailed);
        }
        if !ct_eq_32(&rec.principal_pin, owner_principal_commit) {
            return Err(NamingError::OwnerAuthMismatch);
        }
        Ok(rec)
    }
}

// ------------------------------------------------------------------------------------------------
// 3. `ZookoNameResolver` (`LocalPetname > EdgeName > DirectoryName > Direct`) & `@owner/sub/slot`
// ------------------------------------------------------------------------------------------------

/// Priority tier from which [`ZookoNameResolver`] resolved a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZookoTier {
    LocalPetname,
    EdgeName,
    DirectoryName,
    Direct,
}

/// A peer-asserted edge label, the principal it names, and the record last observed under it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeNameEntry {
    pub display_label: String,
    pub skeleton: String,
    pub principal_pin: PrincipalPin,
    pub last_record_seq: u64,
    pub record: LivingPrincipalRecord,
}

/// Output of resolving a root principal through [`ZookoNameResolver`].
///
/// `record` is the one kept with the source that answered (the petname, the edge label or the
/// directory handle). A direct key has no source and carries none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZookoPrincipalResolution {
    pub tier: ZookoTier,
    pub display_name: String,
    pub principal_pin: PrincipalPin,
    pub record: Option<LivingPrincipalRecord>,
}

/// Output of resolving a hierarchical `@owner/sub_1/.../slot` capability path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedCapEndpoint {
    pub root_tier: ZookoTier,
    pub root_principal: PrincipalPin,
    pub leaf_principal: PrincipalPin,
    pub effective_ops_mask: u64,
    pub slot: RoutedCapSlot,
}

/// Isolated Cipherclerk Zooko resolver enforcing `LocalPetname > EdgeName > DirectoryName > Direct`
/// and attenuated hierarchical `@owner/sub/slot` capability delegation.
///
/// Every record is kept with the source it was read under and is served for that source only.
/// Each function that takes a record also takes `entry_owner`, the owner root of the directory
/// entry the record was opened under ([`SealedLivingRecord::open`]'s `owner_principal_commit`),
/// and refuses a record whose `principal_pin` is not that owner. Within one source a record
/// replaces the stored one only with a higher `record_seq`; the stored record itself is accepted
/// again.
///
/// The resolver does not look entries up. That `entry_owner` is the owner the directory holds
/// for the entry is as good as the lookup that produced it.
#[derive(Clone, Debug, Default)]
pub struct ZookoNameResolver {
    petnames: PetnameBook,
    petname_records: BTreeMap<String, LivingPrincipalRecord>,
    edge_by_skeleton: BTreeMap<String, EdgeNameEntry>,
    directory_by_handle: BTreeMap<String, LivingPrincipalRecord>,
    sub_mounts: BTreeMap<(PrincipalPin, String), LivingPrincipalRecord>,
}

/// A record enters the resolver only as the record of the owner of the entry it was read under.
fn check_entry_owner(
    entry_owner: &PrincipalPin,
    record: &LivingPrincipalRecord,
) -> Result<(), NamingError> {
    record.validate()?;
    if !ct_eq_32(&record.principal_pin, entry_owner) {
        return Err(NamingError::OwnerAuthMismatch);
    }
    Ok(())
}

/// Whether `next` may follow `prev` under one source: a higher sequence number, or `prev` again.
/// `Err` carries the lowest sequence number the source would take.
fn seq_continues(prev: &LivingPrincipalRecord, next: &LivingPrincipalRecord) -> Result<(), u64> {
    if next.record_seq > prev.record_seq || next == prev {
        Ok(())
    } else if next.record_seq == prev.record_seq {
        Err(prev.record_seq.saturating_add(1))
    } else {
        Err(prev.record_seq)
    }
}

impl ZookoNameResolver {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn petnames(&self) -> &PetnameBook {
        &self.petnames
    }

    fn stored_records(&self) -> impl Iterator<Item = &LivingPrincipalRecord> + '_ {
        self.petname_records
            .values()
            .chain(self.edge_by_skeleton.values().map(|e| &e.record))
            .chain(self.directory_by_handle.values())
            .chain(self.sub_mounts.values())
    }

    /// Pin a local human petname (`LocalPetname`, highest Zooko priority) to `principal_pin` and
    /// the directory entry at `pinned_name_key`.
    ///
    /// `record`, when given, is the record read under that entry. It must declare
    /// `principal_pin`, and it becomes the record the petname serves. Nothing is pinned when it
    /// is refused.
    pub fn pin_local_petname(
        &mut self,
        display_petname: &str,
        principal_pin: PrincipalPin,
        pinned_name_key: Digest50,
        record: Option<LivingPrincipalRecord>,
    ) -> Result<(), NamingError> {
        if let Some(rec) = &record {
            check_entry_owner(&principal_pin, rec)?;
        }
        let min_seq = record.as_ref().map_or(1, |r| r.record_seq);
        let skeleton = self
            .petnames
            .pin_petname(
                display_petname,
                principal_pin,
                pinned_name_key,
                None,
                min_seq,
            )?
            .skeleton
            .clone();
        if let Some(rec) = record {
            self.petname_records.insert(skeleton, rec);
        }
        Ok(())
    }

    /// Replace the record a pinned petname serves by a newer one read under the pinned entry.
    ///
    /// `entry_name_key` and `entry_owner` are the name key and the owner root of the entry the
    /// record was read under. The record is taken only if the name key is the petname's pinned
    /// one, the owner is the pinned principal, the record declares that principal, and its
    /// `record_seq` is not below the stored record's (or, with none stored, the sequence number
    /// the petname was pinned at).
    pub fn refresh_petname_record(
        &mut self,
        display_petname: &str,
        entry_name_key: &Digest50,
        entry_owner: PrincipalPin,
        record: LivingPrincipalRecord,
    ) -> Result<(), NamingError> {
        let pet = self
            .petnames
            .get_by_petname(display_petname)?
            .ok_or_else(|| PetnameError::UnknownPetname(display_petname.to_string()))?;
        if *entry_name_key != pet.pinned_name_key {
            return Err(PetnameError::NameKeyMismatch.into());
        }
        if !ct_eq_32(&entry_owner, &pet.owner_auth_root) {
            return Err(PetnameError::PinnedOwnerMismatch {
                petname: pet.display_petname.clone(),
                expected_owner: pet.owner_auth_root,
                resolved_owner: entry_owner,
            }
            .into());
        }
        check_entry_owner(&entry_owner, &record)?;
        let floor = match self.petname_records.get(&pet.skeleton) {
            Some(prev) => seq_continues(prev, &record),
            None if record.record_seq < pet.min_record_seq => Err(pet.min_record_seq),
            None => Ok(()),
        };
        if let Err(min_seq) = floor {
            return Err(PetnameError::RecordSequenceRollback {
                petname: pet.display_petname.clone(),
                min_seq,
                got_seq: record.record_seq,
            }
            .into());
        }
        let skeleton = pet.skeleton.clone();
        self.petname_records.insert(skeleton, record);
        Ok(())
    }

    /// Keep a peer-asserted `EdgeName` (tier 2: strictly below `LocalPetname`, above
    /// `DirectoryName`) with the record read under the entry owned by `entry_owner`.
    ///
    /// The record must declare `entry_owner`. A label whose skeleton is already kept for another
    /// principal is refused, and so is a record older than the one kept under that skeleton.
    pub fn observe_edge_name(
        &mut self,
        edge_label: &str,
        entry_owner: PrincipalPin,
        record: LivingPrincipalRecord,
    ) -> Result<(), NamingError> {
        check_entry_owner(&entry_owner, &record)?;
        let skeleton = petname_confusable_skeleton(edge_label)?;
        if let Some(existing) = self.edge_by_skeleton.get(&skeleton) {
            if !ct_eq_32(&existing.principal_pin, &entry_owner) {
                return Err(NamingError::Petname(
                    PetnameError::ConfusableSkeletonCollision {
                        proposed: edge_label.to_string(),
                        existing: existing.display_label.clone(),
                        skeleton,
                    },
                ));
            }
            if let Err(min_seq) = seq_continues(&existing.record, &record) {
                return Err(NamingError::Petname(
                    PetnameError::RecordSequenceRollback {
                        petname: existing.display_label.clone(),
                        min_seq,
                        got_seq: record.record_seq,
                    },
                ));
            }
        }
        self.edge_by_skeleton.insert(
            skeleton.clone(),
            EdgeNameEntry {
                display_label: edge_label.to_string(),
                skeleton,
                principal_pin: entry_owner,
                last_record_seq: record.record_seq,
                record,
            },
        );
        Ok(())
    }

    /// Keep the record of a global or web directory entry (`DirectoryName`, tier 3) under its
    /// handle. `entry_owner` is the owner root of that entry, and the record must declare it.
    ///
    /// Under a handle already kept, a record older than the kept one is refused with
    /// [`NamingError::ExpectedRecordSeqMismatch`], and an entry with another owner is refused
    /// with [`PetnameError::PinnedOwnerMismatch`] naming both owners: a handle that changed
    /// hands is kept again only after [`Self::forget_directory_record`].
    pub fn register_directory_record(
        &mut self,
        handle: &str,
        entry_owner: PrincipalPin,
        record: LivingPrincipalRecord,
    ) -> Result<(), NamingError> {
        check_entry_owner(&entry_owner, &record)?;
        let key = handle.strip_prefix('@').unwrap_or(handle).to_string();
        if let Some(prev) = self.directory_by_handle.get(&key) {
            if !ct_eq_32(&prev.principal_pin, &entry_owner) {
                return Err(PetnameError::PinnedOwnerMismatch {
                    petname: format!("@{key}"),
                    expected_owner: prev.principal_pin,
                    resolved_owner: entry_owner,
                }
                .into());
            }
            if let Err(expected) = seq_continues(prev, &record) {
                return Err(NamingError::ExpectedRecordSeqMismatch {
                    expected,
                    got: record.record_seq,
                });
            }
        }
        self.directory_by_handle.insert(key, record);
        Ok(())
    }

    /// Drop what is kept under a directory handle, so that its entry can be kept anew (a handle
    /// whose owner changed, or one that lapsed and was registered again). Returns whether
    /// anything was kept.
    pub fn forget_directory_record(&mut self, handle: &str) -> bool {
        let key = handle.strip_prefix('@').unwrap_or(handle);
        self.directory_by_handle.remove(key).is_some()
    }

    /// Keep the record of the child that `parent_pin` mounts at `segment`. `entry_owner` is the
    /// owner root of the entry the child record was read under, and the record must declare it.
    ///
    /// A record kept for `parent_pin` must have a `SubDirectoryMount` for `segment`
    /// ([`NamingError::NameNotRegistered`] otherwise) whose `child_owner_root` is `entry_owner`
    /// ([`NamingError::PrincipalKeyMismatch`] otherwise). A record older than the one kept for
    /// the same child at this mount is refused with [`NamingError::ExpectedRecordSeqMismatch`].
    pub fn register_sub_directory_record(
        &mut self,
        parent_pin: PrincipalPin,
        segment: &str,
        entry_owner: PrincipalPin,
        child_record: LivingPrincipalRecord,
    ) -> Result<(), NamingError> {
        check_entry_owner(&entry_owner, &child_record)?;
        validate_canonical_path(segment)?;
        let mut mounted = false;
        let mut names_child = false;
        for parent in self
            .stored_records()
            .filter(|r| ct_eq_32(&r.principal_pin, &parent_pin))
        {
            if let Some((child_root, _)) = parent.find_sub_mount(segment) {
                mounted = true;
                names_child |= ct_eq_32(&child_root, &entry_owner);
            }
        }
        if !mounted {
            return Err(NamingError::NameNotRegistered);
        }
        if !names_child {
            return Err(NamingError::PrincipalKeyMismatch);
        }
        let key = (parent_pin, segment.to_string());
        if let Some(prev) = self.sub_mounts.get(&key) {
            if ct_eq_32(&prev.principal_pin, &entry_owner) {
                if let Err(expected) = seq_continues(prev, &child_record) {
                    return Err(NamingError::ExpectedRecordSeqMismatch {
                        expected,
                        got: child_record.record_seq,
                    });
                }
            }
        }
        self.sub_mounts.insert(key, child_record);
        Ok(())
    }

    /// Resolve a root label or direct `0x<64-hex>` principal pin strictly following Zooko priority:
    /// `LocalPetname > EdgeName > DirectoryName > Direct`.
    ///
    /// The record returned is the one kept with the tier that answered: for a petname, the
    /// record it was pinned or refreshed with and no other.
    pub fn resolve_principal(&self, query: &str) -> Result<ZookoPrincipalResolution, NamingError> {
        let trimmed = query.trim();
        let bare = trimmed.strip_prefix('@').unwrap_or(trimmed);

        // Tier 1: LocalPetname (highest priority — checked by confusable homograph skeleton!).
        if let Ok(Some(pet)) = self.petnames.get_by_petname(bare) {
            let rec = self.petname_records.get(&pet.skeleton).cloned();
            if let Some(r) = &rec {
                if !ct_eq_32(&r.principal_pin, &pet.owner_auth_root) {
                    return Err(NamingError::Petname(PetnameError::PinnedOwnerMismatch {
                        petname: pet.display_petname.clone(),
                        expected_owner: pet.owner_auth_root,
                        resolved_owner: r.principal_pin,
                    }));
                }
            }
            return Ok(ZookoPrincipalResolution {
                tier: ZookoTier::LocalPetname,
                display_name: pet.display_petname.clone(),
                principal_pin: pet.owner_auth_root,
                record: rec,
            });
        }

        // Tier 2: EdgeName (peer label, only if unshadowed by LocalPetname).
        if let Ok(skel) = petname_confusable_skeleton(bare) {
            if let Some(edge) = self.edge_by_skeleton.get(&skel) {
                return Ok(ZookoPrincipalResolution {
                    tier: ZookoTier::EdgeName,
                    display_name: edge.display_label.clone(),
                    principal_pin: edge.principal_pin,
                    record: Some(edge.record.clone()),
                });
            }
        }

        // Tier 3: DirectoryName (`@handle` or `web:origin/handle`).
        if let Some(rec) = self.directory_by_handle.get(bare) {
            return Ok(ZookoPrincipalResolution {
                tier: ZookoTier::DirectoryName,
                display_name: format!("@{bare}"),
                principal_pin: rec.principal_pin,
                record: Some(rec.clone()),
            });
        }

        // Tier 4: Direct (`0x` + 64 lowercase/uppercase hex chars).
        if let Some(hex_str) = bare.strip_prefix("0x") {
            if let Some(pin) = decode_hex_32(hex_str) {
                if !ct_eq_32(&pin, &[0u8; 32]) {
                    return Ok(ZookoPrincipalResolution {
                        tier: ZookoTier::Direct,
                        display_name: format!("0x{}", hex_str.to_ascii_lowercase()),
                        principal_pin: pin,
                        record: None,
                    });
                }
            }
        }

        Err(NamingError::NameNotRegistered)
    }

    /// Resolve a hierarchical capability path `<root>/<sub_1>/.../<slot_key>` (such as
    /// `@alice/ops/agent`, `Alice/treasury/pay`, or `@org/eng/bot/agent`).
    ///
    /// The root record is the one [`Self::resolve_principal`] returns. Each further segment is
    /// followed only through the child record kept for that mount of the current principal
    /// ([`Self::register_sub_directory_record`]), which must declare the `child_owner_root` the
    /// current record mounts there. `effective_ops_mask` is the AND of every mount's mask on the
    /// path and of an `AgentSoonPort` slot's own.
    pub fn resolve_hierarchical_slot(
        &self,
        hierarchical_query: &str,
        required_ops_mask: u64,
    ) -> Result<ResolvedCapEndpoint, NamingError> {
        let parts: Vec<&str> = hierarchical_query
            .trim()
            .split('/')
            .filter(|s| !s.is_empty())
            .collect();
        if parts.len() < 2 {
            return Err(NamingError::InvalidCanonicalName(
                "hierarchical capability query requires <owner>/.../<slot>",
            ));
        }

        let root_res = self.resolve_principal(parts[0])?;
        let mut cur_rec = root_res
            .record
            .ok_or(NamingError::NameNotRegistered)?;
        let mut cur_pin = root_res.principal_pin;
        let mut effective_ops_mask = u64::MAX;

        for &seg in &parts[1..parts.len() - 1] {
            let (expected_child_pin, child_mask) = cur_rec
                .find_sub_mount(seg)
                .ok_or(NamingError::NameNotRegistered)?;
            effective_ops_mask &= child_mask;

            let child_rec = self
                .sub_mounts
                .get(&(cur_pin, seg.to_string()))
                .ok_or(NamingError::NameNotRegistered)?
                .clone();

            if !ct_eq_32(&child_rec.principal_pin, &expected_child_pin) {
                return Err(NamingError::PrincipalKeyMismatch);
            }
            cur_pin = expected_child_pin;
            cur_rec = child_rec;
        }

        let terminal_key = parts[parts.len() - 1];
        let slot = cur_rec
            .find_slot(terminal_key)
            .ok_or(NamingError::NameNotRegistered)?
            .clone();

        if let RoutedCapSlot::AgentSoonPort { ops_mask, .. } = &slot {
            effective_ops_mask &= *ops_mask;
        }
        if (effective_ops_mask & required_ops_mask) != required_ops_mask {
            return Err(NamingError::NotAuthorized);
        }

        Ok(ResolvedCapEndpoint {
            root_tier: root_res.tier,
            root_principal: root_res.principal_pin,
            leaf_principal: cur_pin,
            effective_ops_mask,
            slot,
        })
    }
}

fn decode_hex_32(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 {
        return None;
    }
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = hex_nibble(bytes[2 * i])?;
        let lo = hex_nibble(bytes[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Some(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_full_record(pin_byte: u8, seq: u64, edge: Option<&str>) -> LivingPrincipalRecord {
        LivingPrincipalRecord {
            record_seq: seq,
            principal_pin: [pin_byte; 32],
            edge_label: edge.map(str::to_string),
            slots: vec![
                RoutedCapSlot::ShieldedPay {
                    address: Box::new(crate::PaymentAddress([0x11; dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES])),
                    fmd_detect_tag: [0x22; 32],
                    pool_home: [0x33; 32],
                },
                RoutedCapSlot::WalletAuthority {
                    charter_home: [0x44; 32],
                    charter_digest: [0x55; 32],
                },
                RoutedCapSlot::ExternalChainVoucher {
                    chain_id: 1,
                    scheme_tag: 2,
                    external_addr: [0x66; 32],
                    vk_digest: [0x77; 32],
                },
                RoutedCapSlot::AgentSoonPort {
                    agent_home: [0x88; 32],
                    constraint_book_vk: [0x99; 50],
                    ops_mask: 0b0111,
                },
                RoutedCapSlot::AnonymousGuardianSchedule {
                    commitment_bytes: [0xAA; 56],
                },
                RoutedCapSlot::SubDirectoryMount {
                    segment: "ops".to_string(),
                    child_owner_root: [0xBB; 32],
                    attenuated_ops_mask: 0b0011,
                },
            ],
        }
    }

    #[test]
    fn name_locator_all_four_modes_validate_and_separate_entropy_boundary() {
        let ssec = NameLocator::ScopedSecret {
            salt256: [0x42; 32],
            path: "vault/drop-1".to_string(),
        };
        let spub = NameLocator::ScopedPublic {
            owner_root: [0x77; 32],
            path: "ops/agent".to_string(),
        };
        let ghand = NameLocator::GlobalHandle {
            handle: "ember".to_string(),
        };
        let web = NameLocator::WebAttested {
            origin: "ember.software".to_string(),
            handle: "ember".to_string(),
        };

        assert!(!ssec.requires_toprf());
        assert!(!spub.requires_toprf());
        assert!(ghand.requires_toprf());
        assert!(web.requires_toprf());

        let (k1, a1) = ssec.derive_zero_committee_keys().unwrap();
        let (k2, a2) = spub.derive_zero_committee_keys().unwrap();
        assert_ne!(k1, k2);
        assert_ne!(*a1, *a2);

        assert!(ghand.derive_zero_committee_keys().is_err());
        assert!(web.derive_zero_committee_keys().is_err());
        assert_eq!(
            web.toprf_scope_and_input().unwrap(),
            (b"WEB:ember.software".to_vec(), b"ember".to_vec())
        );

        // Zero salts / invalid syntax rejected.
        let bad_zero = NameLocator::ScopedSecret {
            salt256: [0u8; 32],
            path: "drop".to_string(),
        };
        assert!(bad_zero.validate().is_err());
        let bad_path = NameLocator::ScopedPublic {
            owner_root: [1u8; 32],
            path: "Ops/-bad".to_string(),
        };
        assert!(bad_path.validate().is_err());
    }

    #[test]
    fn living_principal_record_canonical_codec_and_aead_roundtrip_and_tamper_refusal() {
        let rec = sample_full_record(0x3A, 7, Some("EmberOps"));
        let bytes = rec.to_canonical_bytes().unwrap();
        let decoded = LivingPrincipalRecord::from_canonical_bytes(&bytes).unwrap();
        assert_eq!(decoded, rec);

        // Trailing garbage byte must be rejected.
        let mut with_trailing = bytes.clone();
        with_trailing.push(0);
        assert!(LivingPrincipalRecord::from_canonical_bytes(&with_trailing).is_err());

        // Duplicate slot route keys must be rejected.
        let mut dup = rec.clone();
        dup.slots.push(RoutedCapSlot::WalletAuthority {
            charter_home: [0xEE; 32],
            charter_digest: [0xFF; 32],
        });
        assert!(dup.to_canonical_bytes().is_err());

        // Post-quantum AEAD_{K_enc} sealing & constant-time MAC verification.
        let loc = NameLocator::ScopedSecret {
            salt256: [0x5C; 32],
            path: "team/primary".to_string(),
        };
        let (name_key, k_enc) = loc.derive_zero_committee_keys().unwrap();
        let scope = [0x91; 32];
        let sealed = SealedLivingRecord::seal_with_nonce(
            &k_enc,
            &scope,
            &name_key,
            &rec.principal_pin,
            500,
            &rec,
            [0x12; NAMING_AEAD_NONCE_BYTES],
        )
        .unwrap();
        let opened = sealed
            .open(&k_enc, &scope, &name_key, &rec.principal_pin, 7, 500)
            .unwrap();
        assert_eq!(opened, rec);

        // Bit-flip in ciphertext, wrong sequence AD, or wrong key must fail with AeadAuthFailed.
        let mut tampered = sealed.clone();
        tampered.ciphertext[10] ^= 0x01;
        assert_eq!(
            tampered.open(&k_enc, &scope, &name_key, &rec.principal_pin, 7, 500),
            Err(NamingError::AeadAuthFailed)
        );
        assert_eq!(
            sealed.open(&k_enc, &scope, &name_key, &rec.principal_pin, 6, 500),
            Err(NamingError::AeadAuthFailed)
        );
        assert_eq!(
            sealed.open(&[0xFF; 32], &scope, &name_key, &rec.principal_pin, 7, 500),
            Err(NamingError::AeadAuthFailed)
        );
    }

    fn pay_to(byte: u8) -> RoutedCapSlot {
        RoutedCapSlot::ShieldedPay {
            address: Box::new(crate::PaymentAddress([byte; dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES])),
            fmd_detect_tag: [byte; 32],
            pool_home: [byte; 32],
        }
    }

    fn record_of(pin: PrincipalPin, seq: u64, slots: Vec<RoutedCapSlot>) -> LivingPrincipalRecord {
        LivingPrincipalRecord {
            record_seq: seq,
            principal_pin: pin,
            edge_label: None,
            slots,
        }
    }

    #[test]
    fn a_sealed_record_opens_only_under_the_owner_root_it_declares() {
        let alice_pin = [0x11; 32];
        let mallory_pin = [0xEE; 32];
        let loc = NameLocator::ScopedSecret {
            salt256: [0x6D; 32],
            path: "mallory".to_string(),
        };
        let (name_key, k_enc) = loc.derive_zero_committee_keys().unwrap();
        let scope = [0x91; 32];
        let nonce = [0x21; NAMING_AEAD_NONCE_BYTES];
        let poses_as_alice = record_of(alice_pin, 4, vec![pay_to(0xEE)]);

        assert_eq!(
            SealedLivingRecord::seal_with_nonce(
                &k_enc,
                &scope,
                &name_key,
                &mallory_pin,
                9,
                &poses_as_alice,
                nonce,
            ),
            Err(NamingError::OwnerAuthMismatch)
        );

        // A writer that seals such a record all the same: key, tag and frame are good.
        let sealed = SealedLivingRecord::seal_frame(
            &k_enc,
            &scope,
            &name_key,
            &mallory_pin,
            9,
            &poses_as_alice,
            nonce,
        )
        .unwrap();
        assert_eq!(
            sealed.open(&k_enc, &scope, &name_key, &mallory_pin, 4, 9),
            Err(NamingError::OwnerAuthMismatch)
        );
        // Read as an entry of Alice's, it is some other entry's ciphertext.
        assert_eq!(
            sealed.open(&k_enc, &scope, &name_key, &alice_pin, 4, 9),
            Err(NamingError::AeadAuthFailed)
        );

        let own = record_of(mallory_pin, 4, vec![pay_to(0xEE)]);
        let sealed_own = SealedLivingRecord::seal_with_nonce(
            &k_enc,
            &scope,
            &name_key,
            &mallory_pin,
            9,
            &own,
            nonce,
        )
        .unwrap();
        assert_eq!(
            sealed_own.open(&k_enc, &scope, &name_key, &mallory_pin, 4, 9),
            Ok(own)
        );
    }

    #[test]
    fn zooko_resolver_enforces_priority_and_blocks_homograph_and_directory_phishing() {
        let mut resolver = ZookoNameResolver::new();
        let honest_alice_pin = [0x11; 32];
        let peer_bob_pin = [0x22; 32];
        let dir_charlie_pin = [0x33; 32];
        let attacker_pin = [0xEE; 32];

        let alice_rec = sample_full_record(0x11, 3, Some("Alice"));
        let bob_rec = sample_full_record(0x22, 1, Some("BobPeer"));
        let charlie_rec = sample_full_record(0x33, 2, None);
        let attacker_rec = sample_full_record(0xEE, 99, Some("Alice"));
        assert_eq!(attacker_rec.principal_pin, attacker_pin);

        // 1. Pin local petname "Alice" -> honest_alice_pin.
        resolver
            .pin_local_petname("Alice", honest_alice_pin, [0xA1; 50], Some(alice_rec.clone()))
            .unwrap();

        // 2. Peer asserts EdgeName "BobPeer", and Directory holds "@charlie".
        resolver
            .observe_edge_name("BobPeer", peer_bob_pin, bob_rec.clone())
            .unwrap();
        resolver
            .register_directory_record("charlie", dir_charlie_pin, charlie_rec)
            .unwrap();

        // 3. Attacker hijacks "@alice" in global DirectoryName AND broadcasts EdgeName "аlice"
        //    (Cyrillic 'а' U+0430 homograph) AND "@bobpeer" in DirectoryName!
        resolver
            .register_directory_record("alice", attacker_pin, attacker_rec.clone())
            .unwrap();
        resolver
            .observe_edge_name("\u{0430}lice", attacker_pin, attacker_rec.clone())
            .unwrap();
        resolver
            .register_directory_record("bobpeer", attacker_pin, attacker_rec)
            .unwrap();

        // LocalPetname unconditionally defeats both global directory "@alice" AND Cyrillic homograph "аlice"!
        let r_ascii = resolver.resolve_principal("alice").unwrap();
        assert_eq!(r_ascii.tier, ZookoTier::LocalPetname);
        assert_eq!(r_ascii.principal_pin, honest_alice_pin);
        assert_eq!(r_ascii.record, Some(alice_rec.clone()));

        let r_homograph = resolver.resolve_principal("\u{0430}l1ce").unwrap();
        assert_eq!(r_homograph.tier, ZookoTier::LocalPetname);
        assert_eq!(r_homograph.principal_pin, honest_alice_pin);
        assert_eq!(r_homograph.record, Some(alice_rec));

        // EdgeName beats DirectoryName for "bobpeer".
        let r_bob = resolver.resolve_principal("@bobpeer").unwrap();
        assert_eq!(r_bob.tier, ZookoTier::EdgeName);
        assert_eq!(r_bob.principal_pin, peer_bob_pin);
        assert_eq!(r_bob.record, Some(bob_rec));

        // DirectoryName resolves "@charlie".
        let r_charlie = resolver.resolve_principal("@charlie").unwrap();
        assert_eq!(r_charlie.tier, ZookoTier::DirectoryName);
        assert_eq!(r_charlie.principal_pin, dir_charlie_pin);

        // Direct hex resolves raw 32-byte key when unshadowed.
        let direct_hex = format!("0x{}", "7f".repeat(32));
        let r_direct = resolver.resolve_principal(&direct_hex).unwrap();
        assert_eq!(r_direct.tier, ZookoTier::Direct);
        assert_eq!(r_direct.principal_pin, [0x7F; 32]);
        assert_eq!(r_direct.record, None);
    }

    #[test]
    fn hierarchical_sub_directory_mount_delegates_and_strictly_attenuates_ops_mask() {
        let mut resolver = ZookoNameResolver::new();
        let owner_pin = [0x10; 32];
        let ops_pin = [0x20; 32];
        let bot_pin = [0x30; 32];
        let other_pin = [0x99; 32];

        // Root `@aurora` mounts `/sub/ops` with attenuated mask `0b0110` (bits 1 and 2 only).
        let root_rec = LivingPrincipalRecord {
            record_seq: 1,
            principal_pin: owner_pin,
            edge_label: Some("AuroraRoot".to_string()),
            slots: vec![RoutedCapSlot::SubDirectoryMount {
                segment: "ops".to_string(),
                child_owner_root: ops_pin,
                attenuated_ops_mask: 0b0110,
            }],
        };
        // `@aurora/ops` mounts `/sub/bot` further attenuating to `0b0010` (bit 1 ONLY).
        let ops_rec = LivingPrincipalRecord {
            record_seq: 1,
            principal_pin: ops_pin,
            edge_label: None,
            slots: vec![
                RoutedCapSlot::ShieldedPay {
                    address: Box::new(crate::PaymentAddress([0xAA; dsig_realcrypto::mlkem_diversified::ADDRESS_BYTES])),
                    fmd_detect_tag: [0xBB; 32],
                    pool_home: [0xCC; 32],
                },
                RoutedCapSlot::SubDirectoryMount {
                    segment: "bot".to_string(),
                    child_owner_root: bot_pin,
                    attenuated_ops_mask: 0b0010,
                },
            ],
        };
        // Child bot attempts to claim `ops_mask: u64::MAX` in its `AgentSoonPort` — parent mounts
        // MUST clamp effective authority down to `0b0010`!
        let bot_rec = LivingPrincipalRecord {
            record_seq: 1,
            principal_pin: bot_pin,
            edge_label: None,
            slots: vec![RoutedCapSlot::AgentSoonPort {
                agent_home: [0xDD; 32],
                constraint_book_vk: [0xEE; 50],
                ops_mask: u64::MAX,
            }],
        };

        // A child is kept only once a record kept for its parent mounts it.
        assert_eq!(
            resolver.register_sub_directory_record(owner_pin, "ops", ops_pin, ops_rec.clone()),
            Err(NamingError::NameNotRegistered)
        );
        resolver
            .register_directory_record("aurora", owner_pin, root_rec)
            .unwrap();
        resolver
            .register_sub_directory_record(owner_pin, "ops", ops_pin, ops_rec.clone())
            .unwrap();
        resolver
            .register_sub_directory_record(ops_pin, "bot", bot_pin, bot_rec)
            .unwrap();

        // 1-hop `@aurora/ops/pay` requiring bit 2 (`0b0100`) succeeds!
        let pay_ep = resolver
            .resolve_hierarchical_slot("@aurora/ops/pay", 0b0100)
            .unwrap();
        assert_eq!(pay_ep.leaf_principal, ops_pin);
        assert_eq!(pay_ep.effective_ops_mask, 0b0110);

        // 2-hop `@aurora/ops/bot/agent` requiring bit 1 (`0b0010`) succeeds with clamped mask `0b0010`!
        let bot_ep = resolver
            .resolve_hierarchical_slot("@aurora/ops/bot/agent", 0b0010)
            .unwrap();
        assert_eq!(bot_ep.root_principal, owner_pin);
        assert_eq!(bot_ep.leaf_principal, bot_pin);
        assert_eq!(bot_ep.effective_ops_mask, 0b0010);

        // Requesting bit 2 (`0b0100`) or bit 0 (`0b0001`) on `@aurora/ops/bot/agent` is REFUSED!
        assert_eq!(
            resolver.resolve_hierarchical_slot("@aurora/ops/bot/agent", 0b0100),
            Err(NamingError::NotAuthorized)
        );
        assert_eq!(
            resolver.resolve_hierarchical_slot("@aurora/ops/bot/agent", 0b0001),
            Err(NamingError::NotAuthorized)
        );

        // A record of a principal the mount does not name is REFUSED at the mount, whether it
        // declares its own pin or the mounted child's.
        let forged_bot = LivingPrincipalRecord {
            record_seq: 2,
            principal_pin: other_pin,
            edge_label: None,
            slots: vec![RoutedCapSlot::AgentSoonPort {
                agent_home: [0xDD; 32],
                constraint_book_vk: [0xEE; 50],
                ops_mask: u64::MAX,
            }],
        };
        assert_eq!(
            resolver.register_sub_directory_record(ops_pin, "bot", other_pin, forged_bot.clone()),
            Err(NamingError::PrincipalKeyMismatch)
        );
        let mut posing_as_bot = forged_bot.clone();
        posing_as_bot.principal_pin = bot_pin;
        assert_eq!(
            resolver.register_sub_directory_record(ops_pin, "bot", other_pin, posing_as_bot),
            Err(NamingError::OwnerAuthMismatch)
        );
        assert_eq!(
            resolver
                .resolve_hierarchical_slot("@aurora/ops/bot/agent", 0b0010)
                .unwrap()
                .leaf_principal,
            bot_pin
        );

        // When `@aurora/ops` mounts another child at `bot`, the record kept for the former child
        // whose `principal_pin != child_owner_root` is REFUSED on the path!
        let mut ops_rec_v2 = ops_rec;
        ops_rec_v2.record_seq = 2;
        ops_rec_v2.slots[1] = RoutedCapSlot::SubDirectoryMount {
            segment: "bot".to_string(),
            child_owner_root: other_pin,
            attenuated_ops_mask: 0b0010,
        };
        resolver
            .register_sub_directory_record(owner_pin, "ops", ops_pin, ops_rec_v2)
            .unwrap();
        assert_eq!(
            resolver.resolve_hierarchical_slot("@aurora/ops/bot/agent", 0b0010),
            Err(NamingError::PrincipalKeyMismatch)
        );
        resolver
            .register_sub_directory_record(ops_pin, "bot", other_pin, forged_bot)
            .unwrap();
        let moved_ep = resolver
            .resolve_hierarchical_slot("@aurora/ops/bot/agent", 0b0010)
            .unwrap();
        assert_eq!(moved_ep.leaf_principal, other_pin);
        assert_eq!(moved_ep.effective_ops_mask, 0b0010);
    }

    #[test]
    fn a_record_read_under_another_name_is_never_served_for_a_pinned_principal() {
        let alice_pin = [0x11; 32];
        let mallory_pin = [0xEE; 32];
        let alice_rec = record_of(alice_pin, 3, vec![pay_to(0xA1)]);
        // Read under `@mallory`, declaring Alice's pin, newer than Alice's own, paying Mallory.
        let poses_as_alice = record_of(alice_pin, 4, vec![pay_to(0xEE)]);
        let mallory_rec = record_of(
            mallory_pin,
            1,
            vec![
                pay_to(0xE1),
                RoutedCapSlot::SubDirectoryMount {
                    segment: "friend".to_string(),
                    child_owner_root: alice_pin,
                    attenuated_ops_mask: u64::MAX,
                },
            ],
        );

        let mut resolver = ZookoNameResolver::new();
        resolver
            .pin_local_petname("Alice", alice_pin, [0xA1; 50], Some(alice_rec.clone()))
            .unwrap();
        resolver
            .register_directory_record("mallory", mallory_pin, mallory_rec)
            .unwrap();

        let alice_is_unchanged = |resolver: &ZookoNameResolver| {
            let res = resolver.resolve_principal("Alice").unwrap();
            assert_eq!(res.tier, ZookoTier::LocalPetname);
            assert_eq!(res.principal_pin, alice_pin);
            assert_eq!(res.record, Some(alice_rec.clone()));
            let pay = resolver.resolve_hierarchical_slot("Alice/pay", 0).unwrap();
            assert_eq!(pay.root_tier, ZookoTier::LocalPetname);
            assert_eq!(pay.leaf_principal, alice_pin);
            assert_eq!(pay.slot, pay_to(0xA1));
        };

        // Under the owner of the entry it was read under, every source refuses it.
        assert_eq!(
            resolver.register_directory_record("mallory", mallory_pin, poses_as_alice.clone()),
            Err(NamingError::OwnerAuthMismatch)
        );
        assert_eq!(
            resolver.observe_edge_name("Mallory", mallory_pin, poses_as_alice.clone()),
            Err(NamingError::OwnerAuthMismatch)
        );
        assert_eq!(
            resolver.register_sub_directory_record(
                mallory_pin,
                "friend",
                mallory_pin,
                poses_as_alice.clone()
            ),
            Err(NamingError::OwnerAuthMismatch)
        );
        assert_eq!(
            resolver.refresh_petname_record(
                "Alice",
                &[0xA1; 50],
                mallory_pin,
                poses_as_alice.clone()
            ),
            Err(NamingError::Petname(PetnameError::PinnedOwnerMismatch {
                petname: "Alice".to_string(),
                expected_owner: alice_pin,
                resolved_owner: mallory_pin,
            }))
        );
        alice_is_unchanged(&resolver);

        // Kept under other names with Alice's pin given as the entry owner, it stays with those
        // names: the petname serves the record it was pinned with.
        resolver
            .register_directory_record("mallory-alt", alice_pin, poses_as_alice.clone())
            .unwrap();
        resolver
            .observe_edge_name("Trudy", alice_pin, poses_as_alice.clone())
            .unwrap();
        resolver
            .register_sub_directory_record(mallory_pin, "friend", alice_pin, poses_as_alice)
            .unwrap();
        alice_is_unchanged(&resolver);
    }

    #[test]
    fn each_source_refuses_a_rollback_and_a_second_record_at_one_sequence_number() {
        let alice_pin = [0x11; 32];
        let bob_pin = [0x22; 32];
        let carol_pin = [0x33; 32];
        let dave_pin = [0x44; 32];
        let erin_pin = [0x55; 32];
        let other_pin = [0x66; 32];
        let key_a = [0xA1; 50];
        let key_b = [0xB2; 50];
        let mut resolver = ZookoNameResolver::new();

        // A petname.
        let alice_v3 = record_of(alice_pin, 3, vec![pay_to(0xA3)]);
        resolver
            .pin_local_petname("Alice", alice_pin, key_a, Some(alice_v3.clone()))
            .unwrap();
        let petname_rollback = |petname: &str, min_seq: u64, got_seq: u64| {
            NamingError::Petname(PetnameError::RecordSequenceRollback {
                petname: petname.to_string(),
                min_seq,
                got_seq,
            })
        };
        assert_eq!(
            resolver.refresh_petname_record(
                "Alice",
                &key_a,
                alice_pin,
                record_of(alice_pin, 2, vec![pay_to(0xA2)])
            ),
            Err(petname_rollback("Alice", 3, 2))
        );
        assert_eq!(
            resolver.refresh_petname_record(
                "Alice",
                &key_a,
                alice_pin,
                record_of(alice_pin, 3, vec![pay_to(0xFF)])
            ),
            Err(petname_rollback("Alice", 4, 3))
        );
        resolver
            .refresh_petname_record("Alice", &key_a, alice_pin, alice_v3.clone())
            .unwrap();
        assert_eq!(
            resolver.resolve_principal("Alice").unwrap().record,
            Some(alice_v3)
        );
        let alice_v5 = record_of(alice_pin, 5, vec![pay_to(0xA5)]);
        assert_eq!(
            resolver.refresh_petname_record("Alice", &[0xCC; 50], alice_pin, alice_v5.clone()),
            Err(NamingError::Petname(PetnameError::NameKeyMismatch))
        );
        assert_eq!(
            resolver.refresh_petname_record(
                "Alice",
                &key_a,
                alice_pin,
                record_of(other_pin, 9, vec![])
            ),
            Err(NamingError::OwnerAuthMismatch)
        );
        assert_eq!(
            resolver.refresh_petname_record("Nobody", &key_a, alice_pin, alice_v5.clone()),
            Err(NamingError::Petname(PetnameError::UnknownPetname(
                "Nobody".to_string()
            )))
        );
        resolver
            .refresh_petname_record("Alice", &key_a, alice_pin, alice_v5.clone())
            .unwrap();
        assert_eq!(
            resolver.resolve_principal("Alice").unwrap().record,
            Some(alice_v5)
        );

        // A petname pinned without a record takes its first one from the pinned entry.
        resolver
            .pin_local_petname("Bob", bob_pin, key_b, None)
            .unwrap();
        assert_eq!(resolver.resolve_principal("Bob").unwrap().record, None);
        let bob_v1 = record_of(bob_pin, 1, vec![pay_to(0xB1)]);
        resolver
            .refresh_petname_record("Bob", &key_b, bob_pin, bob_v1.clone())
            .unwrap();
        assert_eq!(
            resolver.resolve_principal("Bob").unwrap().record,
            Some(bob_v1)
        );

        // An edge label.
        let carol_v4 = record_of(carol_pin, 4, vec![pay_to(0xC4)]);
        resolver
            .observe_edge_name("Carol", carol_pin, carol_v4.clone())
            .unwrap();
        assert_eq!(
            resolver.observe_edge_name(
                "Carol",
                carol_pin,
                record_of(carol_pin, 3, vec![pay_to(0xC3)])
            ),
            Err(petname_rollback("Carol", 4, 3))
        );
        assert_eq!(
            resolver.observe_edge_name(
                "Carol",
                carol_pin,
                record_of(carol_pin, 4, vec![pay_to(0xFF)])
            ),
            Err(petname_rollback("Carol", 5, 4))
        );
        resolver
            .observe_edge_name("Carol", carol_pin, carol_v4)
            .unwrap();
        let carol_v6 = record_of(carol_pin, 6, vec![pay_to(0xC6)]);
        resolver
            .observe_edge_name("Carol", carol_pin, carol_v6.clone())
            .unwrap();
        let carol = resolver.resolve_principal("Carol").unwrap();
        assert_eq!(carol.tier, ZookoTier::EdgeName);
        assert_eq!(carol.record, Some(carol_v6));

        // A directory handle.
        let dave_v2 = record_of(
            dave_pin,
            2,
            vec![
                pay_to(0xD2),
                RoutedCapSlot::SubDirectoryMount {
                    segment: "ops".to_string(),
                    child_owner_root: erin_pin,
                    attenuated_ops_mask: u64::MAX,
                },
            ],
        );
        resolver
            .register_directory_record("@dave", dave_pin, dave_v2.clone())
            .unwrap();
        assert_eq!(
            resolver.register_directory_record(
                "dave",
                dave_pin,
                record_of(dave_pin, 1, vec![pay_to(0xD1)])
            ),
            Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 2,
                got: 1
            })
        );
        assert_eq!(
            resolver.register_directory_record(
                "dave",
                dave_pin,
                record_of(dave_pin, 2, vec![pay_to(0xFF)])
            ),
            Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 3,
                got: 2
            })
        );
        let other_v7 = record_of(other_pin, 7, vec![pay_to(0x67)]);
        assert_eq!(
            resolver.register_directory_record("dave", other_pin, other_v7.clone()),
            Err(NamingError::Petname(PetnameError::PinnedOwnerMismatch {
                petname: "@dave".to_string(),
                expected_owner: dave_pin,
                resolved_owner: other_pin,
            }))
        );
        let dave = resolver.resolve_principal("@dave").unwrap();
        assert_eq!(dave.tier, ZookoTier::DirectoryName);
        assert_eq!(dave.record, Some(dave_v2));

        // A mount.
        let erin_v2 = record_of(erin_pin, 2, vec![pay_to(0xE2)]);
        assert_eq!(
            resolver.register_sub_directory_record(dave_pin, "nope", erin_pin, erin_v2.clone()),
            Err(NamingError::NameNotRegistered)
        );
        resolver
            .register_sub_directory_record(dave_pin, "ops", erin_pin, erin_v2.clone())
            .unwrap();
        assert_eq!(
            resolver.register_sub_directory_record(
                dave_pin,
                "ops",
                erin_pin,
                record_of(erin_pin, 1, vec![pay_to(0xE1)])
            ),
            Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 2,
                got: 1
            })
        );
        assert_eq!(
            resolver.register_sub_directory_record(
                dave_pin,
                "ops",
                erin_pin,
                record_of(erin_pin, 2, vec![pay_to(0xFF)])
            ),
            Err(NamingError::ExpectedRecordSeqMismatch {
                expected: 3,
                got: 2
            })
        );
        resolver
            .register_sub_directory_record(dave_pin, "ops", erin_pin, erin_v2)
            .unwrap();
        assert_eq!(
            resolver
                .resolve_hierarchical_slot("@dave/ops/pay", 0)
                .unwrap()
                .slot,
            pay_to(0xE2)
        );
        resolver
            .register_sub_directory_record(
                dave_pin,
                "ops",
                erin_pin,
                record_of(erin_pin, 3, vec![pay_to(0xE3)]),
            )
            .unwrap();
        assert_eq!(
            resolver
                .resolve_hierarchical_slot("@dave/ops/pay", 0)
                .unwrap()
                .slot,
            pay_to(0xE3)
        );

        // A handle that changed hands is kept again only once it has been forgotten.
        assert!(resolver.forget_directory_record("@dave"));
        assert!(!resolver.forget_directory_record("@dave"));
        resolver
            .register_directory_record("dave", other_pin, other_v7.clone())
            .unwrap();
        assert_eq!(
            resolver.resolve_principal("@dave").unwrap().record,
            Some(other_v7)
        );
    }
}
