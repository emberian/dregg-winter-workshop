// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pillar V.1 — `NameLocator`, `LivingPrincipalRecord`, `RoutedCapSlot`, and `ZookoNameResolver`.
//!
//! Each directory entry opens (solely to holders of `K_enc`) to a versioned capability router
//! [`LivingPrincipalRecord`] carrying typed [`RoutedCapSlot`] endpoints (`/pay`, `/custody`,
//! `/chain/...`, `/agent`, `/guard`, `/sub/<seg>`). Client resolution enforces strict Zooko
//! priority (`LocalPetname > EdgeName > DirectoryName > Direct`) so neither global directory
//! renames nor peer-asserted edge labels can override a user's local petname pin.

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

const SSEC_KEY_V2_TAG: &[u8] = b"DRGNAME/SSEC/KEY/v2";
const SSEC_AEAD_V2_TAG: &[u8] = b"DRGNAME/SSEC/AEAD/v2";
const SPUB_KEY_V2_TAG: &[u8] = b"DRGNAME/SPUB/KEY/v2";
const SPUB_AEAD_V2_TAG: &[u8] = b"DRGNAME/SPUB/AEAD/v2";

const LIVING_WIRE_MAGIC: &[u8; 8] = b"DRGLPR02";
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

impl NameLocator {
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
                let nk = clamp_digest50_open_domain(tshake50(&[
                    SSEC_KEY_V2_TAG,
                    salt256,
                    &len_le,
                    path.as_bytes(),
                ]));
                let mut k_enc = Zeroizing::new([0u8; 32]);
                tshake_into(
                    &[SSEC_AEAD_V2_TAG, salt256, &len_le, path.as_bytes()],
                    &mut k_enc[..],
                );
                Ok((nk, k_enc))
            }
            Self::ScopedPublic { owner_root, path } => {
                let len_le = (path.len() as u64).to_le_bytes();
                let nk = clamp_digest50_open_domain(tshake50(&[
                    SPUB_KEY_V2_TAG,
                    owner_root,
                    &len_le,
                    path.as_bytes(),
                ]));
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
        for (idx, seat) in quorum_seats.iter().enumerate() {
            let mut seat_seed = *blind_seed;
            seat_seed[0] ^= (idx as u8).wrapping_add(0xA5);
            seat_seed[31] ^= seat.seat_id() as u8;
            // Each seat independently checks the caller's rate-limit token on a clone of admission
            // state, advancing `admission` once across the broadcast request.
            let resp = if idx == 0 {
                seat.evaluate_blind(params, &req, &quorum_ids, admission, &seat_seed)?
            } else {
                let mut replica = admission.clone_without_last_consume();
                seat.evaluate_blind(params, &req, &quorum_ids, &mut replica, &seat_seed)?
            };
            evals.push(resp);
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
    /// `/pay`: `DRGDISC2` `ML-KEM-1024` stealth key digest + split-key FMD / `ObliviousSync` tag -> `DRGPOOL5`.
    ShieldedPay {
        mlkem1024_ek_digest: [u8; 32],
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
                mlkem1024_ek_digest,
                fmd_detect_tag,
                pool_home,
            } => {
                out.push(Self::TAG_SHIELDED_PAY);
                out.extend_from_slice(mlkem1024_ek_digest);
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
                let mlkem1024_ek_digest = take(pos, 32)?.try_into().unwrap();
                let fmd_detect_tag = take(pos, 32)?.try_into().unwrap();
                let pool_home = take(pos, 32)?.try_into().unwrap();
                Self::ShieldedPay {
                    mlkem1024_ek_digest,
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

    /// Canonical deterministic binary serialization (`DRGLPR02`).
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

    /// Decode from canonical `DRGLPR02` binary bytes, rejecting any trailing bytes or duplicates.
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

    /// Deterministic sealing under explicit 24-byte `nonce`, padding plaintext to a uniform
    /// 64-byte block multiple (`u32_le(plain_len) || canonical_bytes || zero_pad`) to hide slot counts.
    pub fn seal_with_nonce(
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

/// Authenticated peer-asserted edge label cached from prior verified interactions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeNameEntry {
    pub display_label: String,
    pub skeleton: String,
    pub principal_pin: PrincipalPin,
    pub last_record_seq: u64,
}

/// Output of resolving a root principal through [`ZookoNameResolver`].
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
#[derive(Clone, Debug, Default)]
pub struct ZookoNameResolver {
    petnames: PetnameBook,
    edge_by_skeleton: BTreeMap<String, EdgeNameEntry>,
    records_by_pin: BTreeMap<PrincipalPin, LivingPrincipalRecord>,
    directory_by_handle: BTreeMap<String, LivingPrincipalRecord>,
    sub_mounts: BTreeMap<(PrincipalPin, String), LivingPrincipalRecord>,
}

impl ZookoNameResolver {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn petnames(&self) -> &PetnameBook {
        &self.petnames
    }

    /// Pin a local human petname (`LocalPetname`, highest Zooko priority).
    /// Also caches `record` under `principal_pin` if supplied.
    pub fn pin_local_petname(
        &mut self,
        display_petname: &str,
        principal_pin: PrincipalPin,
        pinned_name_key: Digest50,
        record: Option<LivingPrincipalRecord>,
    ) -> Result<(), NamingError> {
        let min_seq = record.as_ref().map_or(1, |r| r.record_seq);
        self.petnames.pin_petname(
            display_petname,
            principal_pin,
            pinned_name_key,
            None,
            min_seq,
        )?;
        if let Some(rec) = record {
            if !ct_eq_32(&rec.principal_pin, &principal_pin) {
                return Err(NamingError::PrincipalKeyMismatch);
            }
            self.records_by_pin.insert(principal_pin, rec);
        }
        Ok(())
    }

    /// Cache a peer-asserted `EdgeName` (tier 2: strictly below `LocalPetname`, above `DirectoryName`).
    pub fn observe_edge_name(
        &mut self,
        edge_label: &str,
        record: LivingPrincipalRecord,
    ) -> Result<(), NamingError> {
        record.validate()?;
        let skeleton = petname_confusable_skeleton(edge_label)?;
        if let Some(existing) = self.edge_by_skeleton.get(&skeleton) {
            // Do not allow silent takeover of an existing edge skeleton by a different principal
            // or sequence rollback on the same principal.
            if !ct_eq_32(&existing.principal_pin, &record.principal_pin) {
                return Err(NamingError::Petname(
                    PetnameError::ConfusableSkeletonCollision {
                        proposed: edge_label.to_string(),
                        existing: existing.display_label.clone(),
                        skeleton,
                    },
                ));
            }
            if record.record_seq < existing.last_record_seq {
                return Err(NamingError::Petname(
                    PetnameError::RecordSequenceRollback {
                        petname: existing.display_label.clone(),
                        min_seq: existing.last_record_seq,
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
                principal_pin: record.principal_pin,
                last_record_seq: record.record_seq,
            },
        );
        self.records_by_pin.insert(record.principal_pin, record);
        Ok(())
    }

    /// Index a `vPIR`-resolved global/web directory entry (`DirectoryName`, tier 3).
    pub fn register_directory_record(
        &mut self,
        handle: &str,
        record: LivingPrincipalRecord,
    ) -> Result<(), NamingError> {
        record.validate()?;
        let key = handle.strip_prefix('@').unwrap_or(handle).to_string();
        if let Some(prev) = self.records_by_pin.get(&record.principal_pin) {
            if record.record_seq < prev.record_seq {
                return Err(NamingError::ExpectedRecordSeqMismatch {
                    expected: prev.record_seq,
                    got: record.record_seq,
                });
            }
        }
        self.records_by_pin
            .insert(record.principal_pin, record.clone());
        self.directory_by_handle.insert(key, record);
        Ok(())
    }

    /// Index an SDSI child sub-directory record `@<parent_pin>/<segment>` for hierarchical mounts.
    pub fn register_sub_directory_record(
        &mut self,
        parent_pin: PrincipalPin,
        segment: &str,
        child_record: LivingPrincipalRecord,
    ) -> Result<(), NamingError> {
        child_record.validate()?;
        validate_canonical_path(segment)?;
        self.records_by_pin
            .insert(child_record.principal_pin, child_record.clone());
        self.sub_mounts
            .insert((parent_pin, segment.to_string()), child_record);
        Ok(())
    }

    /// Resolve a root label or direct `0x<64-hex>` principal pin strictly following Zooko priority:
    /// `LocalPetname > EdgeName > DirectoryName > Direct`.
    pub fn resolve_principal(&self, query: &str) -> Result<ZookoPrincipalResolution, NamingError> {
        let trimmed = query.trim();
        let bare = trimmed.strip_prefix('@').unwrap_or(trimmed);

        // Tier 1: LocalPetname (highest priority — checked by confusable homograph skeleton!).
        if let Ok(Some(pet)) = self.petnames.get_by_petname(bare) {
            let rec = self.records_by_pin.get(&pet.owner_auth_root).cloned();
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

        // Tier 2: EdgeName (authenticated peer label, only if unshadowed by LocalPetname).
        if let Ok(skel) = petname_confusable_skeleton(bare) {
            if let Some(edge) = self.edge_by_skeleton.get(&skel) {
                return Ok(ZookoPrincipalResolution {
                    tier: ZookoTier::EdgeName,
                    display_name: edge.display_label.clone(),
                    principal_pin: edge.principal_pin,
                    record: self.records_by_pin.get(&edge.principal_pin).cloned(),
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
                        record: self.records_by_pin.get(&pin).cloned(),
                    });
                }
            }
        }

        Err(NamingError::NameNotRegistered)
    }

    /// Resolve a hierarchical capability path `<root>/<sub_1>/.../<slot_key>` (such as
    /// `@alice/ops/agent`, `Alice/treasury/pay`, or `@org/eng/bot/agent`), verifying every
    /// `SubDirectoryMount`'s child `principal_pin` and monotonically attenuating `effective_ops_mask`!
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
                .or_else(|| self.records_by_pin.get(&expected_child_pin))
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
                    mlkem1024_ek_digest: [0x11; 32],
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
            .pin_local_petname("Alice", honest_alice_pin, [0xA1; 50], Some(alice_rec))
            .unwrap();

        // 2. Peer asserts EdgeName "BobPeer", and Directory holds "@charlie".
        resolver.observe_edge_name("BobPeer", bob_rec).unwrap();
        resolver
            .register_directory_record("charlie", charlie_rec)
            .unwrap();

        // 3. Attacker hijacks "@alice" in global DirectoryName AND broadcasts EdgeName "аlice"
        //    (Cyrillic 'а' U+0430 homograph) AND "@bobpeer" in DirectoryName!
        resolver
            .register_directory_record("alice", attacker_rec.clone())
            .unwrap();
        resolver
            .observe_edge_name("\u{0430}lice", attacker_rec.clone())
            .unwrap();
        resolver
            .register_directory_record("bobpeer", attacker_rec)
            .unwrap();

        // LocalPetname unconditionally defeats both global directory "@alice" AND Cyrillic homograph "аlice"!
        let r_ascii = resolver.resolve_principal("alice").unwrap();
        assert_eq!(r_ascii.tier, ZookoTier::LocalPetname);
        assert_eq!(r_ascii.principal_pin, honest_alice_pin);

        let r_homograph = resolver.resolve_principal("\u{0430}l1ce").unwrap();
        assert_eq!(r_homograph.tier, ZookoTier::LocalPetname);
        assert_eq!(r_homograph.principal_pin, honest_alice_pin);

        // EdgeName beats DirectoryName for "bobpeer".
        let r_bob = resolver.resolve_principal("@bobpeer").unwrap();
        assert_eq!(r_bob.tier, ZookoTier::EdgeName);
        assert_eq!(r_bob.principal_pin, peer_bob_pin);

        // DirectoryName resolves "@charlie".
        let r_charlie = resolver.resolve_principal("@charlie").unwrap();
        assert_eq!(r_charlie.tier, ZookoTier::DirectoryName);
        assert_eq!(r_charlie.principal_pin, dir_charlie_pin);

        // Direct hex resolves raw 32-byte key when unshadowed.
        let direct_hex = format!("0x{}", "7f".repeat(32));
        let r_direct = resolver.resolve_principal(&direct_hex).unwrap();
        assert_eq!(r_direct.tier, ZookoTier::Direct);
        assert_eq!(r_direct.principal_pin, [0x7F; 32]);
    }

    #[test]
    fn hierarchical_sub_directory_mount_delegates_and_strictly_attenuates_ops_mask() {
        let mut resolver = ZookoNameResolver::new();
        let owner_pin = [0x10; 32];
        let ops_pin = [0x20; 32];
        let bot_pin = [0x30; 32];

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
                    mlkem1024_ek_digest: [0xAA; 32],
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

        resolver
            .register_directory_record("aurora", root_rec)
            .unwrap();
        resolver
            .register_sub_directory_record(owner_pin, "ops", ops_rec)
            .unwrap();
        resolver
            .register_sub_directory_record(ops_pin, "bot", bot_rec)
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

        // Forged child record whose `principal_pin != child_owner_root` is REFUSED!
        let forged_bot = LivingPrincipalRecord {
            record_seq: 2,
            principal_pin: [0x99; 32],
            edge_label: None,
            slots: vec![RoutedCapSlot::AgentSoonPort {
                agent_home: [0xDD; 32],
                constraint_book_vk: [0xEE; 50],
                ops_mask: u64::MAX,
            }],
        };
        resolver
            .register_sub_directory_record(ops_pin, "bot", forged_bot)
            .unwrap();
        assert_eq!(
            resolver.resolve_hierarchical_slot("@aurora/ops/bot/agent", 0b0010),
            Err(NamingError::PrincipalKeyMismatch)
        );
    }
}
