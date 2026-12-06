//! Unlinkable channel-scoped passkey-to-`DRGCHN01` delegation wire codecs and verifier (`DRGDEL02`),
//! matching `PanZk.Passkey.Delegation` (`lean/PanZk/Passkey/Delegation.lean`).
//!
//! A [`DelegationBundle`] binds an off-chain Ed25519 channel key `pk_chan` for `epoch` and
//! explicit [`ChannelDelegationScope`] `(channel_id, spend_cap, expiry_epoch)` to a per-channel
//! blinded WebAuthn ES256 credential commitment `key_commitment = SHA-256(COSE_Key || commitment_blind)`,
//! where `commitment_blind = SHA-256("DRGDEL/KEY-COMMIT" || salt || pk_chan || epoch || scope)` (or
//! fresh 32-byte per-channel CSPRNG randomness) is kept off the wire so two channels delegated from
//! the same hardware passkey share **zero linkable bytes**.
//!
//! Verification checks [`ZkPasskeySystem`] on:
//! ```text
//! challenge = SHA-256(
//!     "DRGCHN/PASSKEY-DELEGATE/v2"
//!     || pk_chan (32)
//!     || epoch (u64 LE)
//!     || channel_id (32)
//!     || spend_cap (u64 LE)
//!     || expiry_epoch (u64 LE)
//! )
//! ```
//! optionally paired with a signed `127`-byte `DRGCHN/STATE/v1` channel state voucher under `pk_chan`
//! whose `channel` equals `scope.channel_id` and whose `cum_fee <= scope.spend_cap`. Neither
//! `credentialId`, `commitment_blind`, nor any `WebAuthn prf` secret appears in the bundle.

use dsig_realcrypto::sha256::sha256;

use crate::PasskeyError;
pub use crate::statement::{
    BLAKE3_KEYED_ROOT_FLAGS, BLAKE3_UNKEYED_ROOT_FLAGS, DEFAULT_POOL_DEPTH, FAST_POOL_DEPTH,
    MAX_POOL_DEPTH, POOL_DOM_CHANYM, POOL_DOM_IDLEAF, POOL_DOM_NULLIF, POOL_DOM_PKHASH,
    POOL_NK_DOMAIN, POOL_REDELEGATE_NONCE_DOMAIN, POOL_SCOPED_NK_DOMAIN, POOL_SPEND_NONCE_DOMAIN,
    PoolStatement, PoolWitness, blake3_pair, derive_nullifier_key, derive_pool_nullifier_key,
    pool_chan_nym, pool_id_leaf, pool_merkle_root, pool_nullifier, pool_pk_hash,
    redelegation_ticket_nonce, spend_ticket_nonce,
};
use crate::statement::{Assertion, COSE_CONSTANTS, COSE_KEY_LEN, COSE_X, COSE_Y, Statement};
use crate::zk_passkey::{PasskeyProfile, ZkPasskeySystem, ZkSpinePasskeyProof};

/// Domain tag for channel-scoped passkey-to-channel delegation challenges (`26` bytes).
pub const DELEGATE_DOMAIN: &[u8] = b"DRGCHN/PASSKEY-DELEGATE/v2";

/// Domain tag for deriving per-channel unlinkable 32-byte commitment blinds (`17` bytes).
pub const KEY_COMMIT_DOMAIN: &[u8] = b"DRGDEL/KEY-COMMIT";

/// Domain tag for `127`-byte `DRGCHN01` co-signed channel states (`15` bytes).
pub const STATE_DOMAIN: &[u8; 15] = b"DRGCHN/STATE/v1";

/// Exact byte length of a `DRGCHN/STATE/v1` channel state message (`15 + 32 + 8 + 8 + 32 + 32`).
pub const STATE_MESSAGE_LEN: usize = 127;

/// Wire magic for a serialized [`DelegationBundle`] (`8` bytes).
pub const DELEGATION_BUNDLE_MAGIC: &[u8; 8] = b"DRGDEL02";

/// Current pinned-key [`DelegationBundle`] wire format version (`DRGDEL02` v2).
pub const DELEGATION_BUNDLE_VERSION: u8 = 2;

/// Anonymous Merkle-pool [`PoolDelegationBundle`] wire format version (`DRGDEL02` v3).
pub const POOL_DELEGATION_BUNDLE_VERSION: u8 = 3;

/// Default memory base used by browser and node passkey statements (`1 MiB`).
pub const DEFAULT_STATEMENT_BASE: u64 = 1 << 20;

/// Explicit channel authority scope bound into every `DRGDEL02` delegation challenge so one
/// passkey tap can never be replayed across channels, inflate a spend cap, or outlive its expiry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelDelegationScope {
    /// Target `DRGCHN01` channel identifier (`32` bytes, must be non-zero).
    pub channel_id: [u8; 32],
    /// Maximum cumulative spend (lamports / base units) authorized on this channel.
    pub spend_cap: u64,
    /// Inclusive final epoch authorized by this delegation (`expiry_epoch >= epoch`).
    pub expiry_epoch: u64,
}

impl ChannelDelegationScope {
    /// Check structural invariants of the scope against the bundle's `epoch`.
    pub fn validate(&self, epoch: u64) -> Result<(), PasskeyError> {
        if self.channel_id == [0u8; 32] {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-scope",
                reason: "channel_id in delegation scope must be non-zero".into(),
            });
        }
        if epoch > self.expiry_epoch {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-scope",
                reason: format!(
                    "delegation epoch {epoch} exceeds scope expiry_epoch {}",
                    self.expiry_epoch
                ),
            });
        }
        Ok(())
    }

    /// Check that a `DRGCHN/STATE/v1` voucher stays strictly inside this delegated channel scope.
    pub fn admits_voucher(&self, payload: &ChannelVoucherPayload) -> Result<(), PasskeyError> {
        if payload.channel != self.channel_id {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-scope",
                reason: "voucher channel_id does not match delegated scope.channel_id".into(),
            });
        }
        if payload.cum_fee > self.spend_cap {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-scope",
                reason: format!(
                    "voucher cum_fee {} exceeds delegated spend_cap {}",
                    payload.cum_fee, self.spend_cap
                ),
            });
        }
        Ok(())
    }
}

/// Build the canonical `77`-byte CTAP2 ES256 `COSE_Key` encoding for uncompressed P-256
/// coordinates `(qx, qy)`, matching `PanZk.Passkey.es256Template`.
pub fn es256_cose_key(qx: &[u8; 32], qy: &[u8; 32]) -> [u8; COSE_KEY_LEN] {
    let mut cose = [0u8; COSE_KEY_LEN];
    for &(off, byte) in COSE_CONSTANTS.iter() {
        cose[off] = byte;
    }
    cose[COSE_X..COSE_X + 32].copy_from_slice(qx);
    cose[COSE_Y..COSE_Y + 32].copy_from_slice(qy);
    cose
}

/// Derive a per-channel unlinkable `32`-byte `commitment_blind` from secret blinding entropy
/// `salt` bound to `(pk_chan, epoch, scope)`:
/// `SHA-256("DRGDEL/KEY-COMMIT" || salt || pk_chan || epoch_le8 || channel_id || spend_cap_le8 || expiry_epoch_le8)`.
///
/// Matching `PanZk.Passkey.Delegation.deriveChannelBlind`, feeding this derived blind into
/// [`blinded_key_commitment`] ensures every `(channel_id, epoch)` yields an independent,
/// unlinkable `key_commitment` verified inside [`ZkPasskeySystem`].
pub fn derive_commitment_blind(
    salt: &[u8; 32],
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
) -> [u8; 32] {
    let mut pre = Vec::with_capacity(KEY_COMMIT_DOMAIN.len() + 32 + 32 + 8 + 32 + 8 + 8);
    pre.extend_from_slice(KEY_COMMIT_DOMAIN);
    pre.extend_from_slice(salt);
    pre.extend_from_slice(pk_chan);
    pre.extend_from_slice(&epoch.to_le_bytes());
    pre.extend_from_slice(&scope.channel_id);
    pre.extend_from_slice(&scope.spend_cap.to_le_bytes());
    pre.extend_from_slice(&scope.expiry_epoch.to_le_bytes());
    sha256(&pre)
}

/// Compute the ZK passkey statement's salted credential key commitment
/// `SHA-256(es256_cose_key(qx, qy) || commitment_blind)`, matching
/// `PanZk.Passkey.Delegation.blindedKeyCommitment` and `PanZk.Passkey.Relation.verifies`.
pub fn blinded_key_commitment(
    qx: &[u8; 32],
    qy: &[u8; 32],
    commitment_blind: &[u8; 32],
) -> [u8; 32] {
    let cose = es256_cose_key(qx, qy);
    let mut pre = [0u8; COSE_KEY_LEN + 32];
    pre[..COSE_KEY_LEN].copy_from_slice(&cose);
    pre[COSE_KEY_LEN..].copy_from_slice(commitment_blind);
    sha256(&pre)
}

/// Derive both the per-channel `commitment_blind` and the corresponding unlinkable
/// `key_commitment` for a channel delegation.
pub fn channel_key_commitment(
    qx: &[u8; 32],
    qy: &[u8; 32],
    salt: &[u8; 32],
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
) -> ([u8; 32], [u8; 32]) {
    let blind = derive_commitment_blind(salt, pk_chan, epoch, scope);
    let commit = blinded_key_commitment(qx, qy, &blind);
    (blind, commit)
}

/// Compute the `114`-byte preimage digest:
/// `SHA-256("DRGCHN/PASSKEY-DELEGATE/v2" || pk_chan || epoch_le8 || channel_id || spend_cap_le8 || expiry_epoch_le8)`,
/// matching `PanZk.Passkey.Delegation.delegationChallenge`.
pub fn delegation_challenge(
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
) -> [u8; 32] {
    let mut pre = Vec::with_capacity(DELEGATE_DOMAIN.len() + 32 + 8 + 32 + 8 + 8);
    pre.extend_from_slice(DELEGATE_DOMAIN);
    pre.extend_from_slice(pk_chan);
    pre.extend_from_slice(&epoch.to_le_bytes());
    pre.extend_from_slice(&scope.channel_id);
    pre.extend_from_slice(&scope.spend_cap.to_le_bytes());
    pre.extend_from_slice(&scope.expiry_epoch.to_le_bytes());
    sha256(&pre)
}

/// Decoded payload of a `127`-byte `DRGCHN/STATE/v1` channel state voucher, byte-compatible with
/// `dreggference_wire::channel::ChannelState::message` and `keygate` `TAG_SIGN_CHANNEL_STATE = 4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelVoucherPayload {
    pub channel: [u8; 32],
    pub seq: u64,
    pub cum_fee: u64,
    pub mmr_root: [u8; 32],
    pub receipt_leaf: [u8; 32],
}

impl ChannelVoucherPayload {
    /// Encode the canonical `127`-byte `DRGCHN/STATE/v1` message.
    pub fn encode(&self) -> [u8; STATE_MESSAGE_LEN] {
        let mut out = [0u8; STATE_MESSAGE_LEN];
        out[..15].copy_from_slice(STATE_DOMAIN);
        out[15..47].copy_from_slice(&self.channel);
        out[47..55].copy_from_slice(&self.seq.to_le_bytes());
        out[55..63].copy_from_slice(&self.cum_fee.to_le_bytes());
        out[63..95].copy_from_slice(&self.mmr_root);
        out[95..127].copy_from_slice(&self.receipt_leaf);
        out
    }

    /// Strictly decode a `127`-byte `DRGCHN/STATE/v1` message, rejecting any other length or domain.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != STATE_MESSAGE_LEN || &bytes[..15] != STATE_DOMAIN {
            return None;
        }
        Some(Self {
            channel: bytes[15..47].try_into().ok()?,
            seq: u64::from_le_bytes(bytes[47..55].try_into().ok()?),
            cum_fee: u64::from_le_bytes(bytes[55..63].try_into().ok()?),
            mmr_root: bytes[63..95].try_into().ok()?,
            receipt_leaf: bytes[95..127].try_into().ok()?,
        })
    }
}

/// A `127`-byte `DRGCHN/STATE/v1` state voucher paired with its `64`-byte Ed25519 signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedChannelVoucher {
    pub payload: ChannelVoucherPayload,
    pub signature: [u8; 64],
}

/// Self-contained unlinkable passkey-to-channel delegation bundle (`DRGDEL02`) ready for
/// verification by `dreggference-node`, `keygate`, or another browser client.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DelegationBundle {
    pub profile: PasskeyProfile,
    pub base: u64,
    pub rp_id: Vec<u8>,
    pub origin: String,
    /// Per-channel blinded commitment `SHA-256(COSE_Key || commitment_blind)`.
    pub key_commitment: [u8; 32],
    pub require_uv: bool,
    pub stored_sign_count: u32,
    pub cdj_len: usize,
    pub pk_chan: [u8; 32],
    pub epoch: u64,
    pub scope: ChannelDelegationScope,
    pub proof: ZkSpinePasskeyProof,
    pub voucher: Option<SignedChannelVoucher>,
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u32).to_le_bytes());
    out.extend_from_slice(b);
}

fn take_bytes<'a>(rest: &mut &'a [u8], what: &str) -> Result<&'a [u8], PasskeyError> {
    let err = |reason: String| PasskeyError::Rejected { coprocessor: "delegation-codec", reason };
    if rest.len() < 4 {
        return Err(err(format!("truncated {what} length")));
    }
    let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
    *rest = &rest[4..];
    if rest.len() < n {
        return Err(err(format!("truncated {what} body")));
    }
    let (head, tail) = rest.split_at(n);
    *rest = tail;
    Ok(head)
}

fn take_fixed<const N: usize>(rest: &mut &[u8], what: &str) -> Result<[u8; N], PasskeyError> {
    if rest.len() < N {
        return Err(PasskeyError::Rejected {
            coprocessor: "delegation-codec",
            reason: format!("truncated {what} ({N} B)"),
        });
    }
    let (head, tail) = rest.split_at(N);
    *rest = tail;
    Ok(head.try_into().unwrap())
}

impl DelegationBundle {
    /// Derive the exact WebAuthn [`Statement`] for `(self.pk_chan, self.epoch, self.scope)` without
    /// trusting any externally supplied challenge bytes.
    pub fn statement(&self) -> Statement {
        Statement {
            base: self.base,
            rp_id: self.rp_id.clone(),
            challenge: delegation_challenge(&self.pk_chan, self.epoch, &self.scope).to_vec(),
            origin: self.origin.clone(),
            stored_sign_count: self.stored_sign_count,
            require_uv: self.require_uv,
            key_commitment: self.key_commitment,
            cdj_len: self.cdj_len,
        }
    }

    /// Encode this bundle into canonical `DRGDEL02` wire bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.proof.to_bytes();
        let mut out = Vec::with_capacity(
            176 + self.rp_id.len() + self.origin.len() + proof_bytes.len() + 192,
        );
        out.extend_from_slice(DELEGATION_BUNDLE_MAGIC);
        out.push(DELEGATION_BUNDLE_VERSION);
        out.push(self.profile.tag());
        out.extend_from_slice(&self.base.to_le_bytes());
        put_bytes(&mut out, &self.rp_id);
        put_bytes(&mut out, self.origin.as_bytes());
        out.extend_from_slice(&self.key_commitment);
        out.push(u8::from(self.require_uv));
        out.extend_from_slice(&self.stored_sign_count.to_le_bytes());
        out.extend_from_slice(&(self.cdj_len as u32).to_le_bytes());
        out.extend_from_slice(&self.pk_chan);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.scope.channel_id);
        out.extend_from_slice(&self.scope.spend_cap.to_le_bytes());
        out.extend_from_slice(&self.scope.expiry_epoch.to_le_bytes());
        put_bytes(&mut out, &proof_bytes);
        match &self.voucher {
            None => out.push(0),
            Some(v) => {
                out.push(1);
                out.extend_from_slice(&v.payload.encode());
                out.extend_from_slice(&v.signature);
            }
        }
        out
    }

    /// Decode a canonical `DRGDEL02` wire bundle, rejecting legacy/unknown versions, invalid scopes,
    /// profile mismatches, malformed UTF-8, invalid voucher headers, out-of-scope vouchers, or
    /// trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PasskeyError> {
        let err = |reason: &str| PasskeyError::Rejected {
            coprocessor: "delegation-codec",
            reason: reason.into(),
        };
        let mut rest = bytes;
        let magic = take_fixed::<8>(&mut rest, "magic")?;
        if &magic != DELEGATION_BUNDLE_MAGIC {
            return Err(err("invalid DRGDEL02 magic"));
        }
        let [ver] = take_fixed::<1>(&mut rest, "version")?;
        if ver != DELEGATION_BUNDLE_VERSION {
            return Err(err("unsupported DRGDEL02 version"));
        }
        let [ptag] = take_fixed::<1>(&mut rest, "profile")?;
        let profile = PasskeyProfile::from_tag(ptag).ok_or_else(|| err("unknown PasskeyProfile tag"))?;
        let base = u64::from_le_bytes(take_fixed::<8>(&mut rest, "base")?);
        let rp_id = take_bytes(&mut rest, "rp_id")?.to_vec();
        let origin_bytes = take_bytes(&mut rest, "origin")?;
        let origin = String::from_utf8(origin_bytes.to_vec()).map_err(|_| err("origin is not UTF-8"))?;
        let key_commitment = take_fixed::<32>(&mut rest, "key_commitment")?;
        let [uv_byte] = take_fixed::<1>(&mut rest, "require_uv")?;
        if uv_byte > 1 {
            return Err(err("non-canonical require_uv flag"));
        }
        let stored_sign_count = u32::from_le_bytes(take_fixed::<4>(&mut rest, "stored_sign_count")?);
        let cdj_len = u32::from_le_bytes(take_fixed::<4>(&mut rest, "cdj_len")?) as usize;
        let pk_chan = take_fixed::<32>(&mut rest, "pk_chan")?;
        let epoch = u64::from_le_bytes(take_fixed::<8>(&mut rest, "epoch")?);
        let channel_id = take_fixed::<32>(&mut rest, "scope.channel_id")?;
        let spend_cap = u64::from_le_bytes(take_fixed::<8>(&mut rest, "scope.spend_cap")?);
        let expiry_epoch = u64::from_le_bytes(take_fixed::<8>(&mut rest, "scope.expiry_epoch")?);
        let scope = ChannelDelegationScope { channel_id, spend_cap, expiry_epoch };
        scope.validate(epoch)?;
        let proof_bytes = take_bytes(&mut rest, "proof")?;
        let proof = ZkSpinePasskeyProof::from_bytes(proof_bytes)?;
        if proof.profile != profile {
            return Err(err("bundle profile tag disagrees with inner ZkSpinePasskeyProof"));
        }
        let [has_voucher] = take_fixed::<1>(&mut rest, "has_voucher")?;
        let voucher = match has_voucher {
            0 => None,
            1 => {
                let msg = take_fixed::<STATE_MESSAGE_LEN>(&mut rest, "voucher_msg")?;
                let payload = ChannelVoucherPayload::decode(&msg)
                    .ok_or_else(|| err("voucher message does not begin with DRGCHN/STATE/v1"))?;
                scope.admits_voucher(&payload)?;
                let signature = take_fixed::<64>(&mut rest, "voucher_sig")?;
                Some(SignedChannelVoucher { payload, signature })
            }
            _ => return Err(err("non-canonical has_voucher tag")),
        };
        if !rest.is_empty() {
            return Err(err("trailing bytes after DRGDEL02 bundle"));
        }
        Ok(Self {
            profile,
            base,
            rp_id,
            origin,
            key_commitment,
            require_uv: uv_byte == 1,
            stored_sign_count,
            cdj_len,
            pk_chan,
            epoch,
            scope,
            proof,
            voucher,
        })
    }

    /// Verify the zero-knowledge passkey delegation proof over
    /// `delegation_challenge(&pk_chan, epoch, &scope)` and, if present, verify that the attached
    /// `127`-byte `DRGCHN/STATE/v1` voucher sits inside `scope` and verifies under `pk_chan`.
    pub fn verify_with<F>(&self, verify_ed25519: F) -> Result<Option<ChannelVoucherPayload>, PasskeyError>
    where
        F: FnOnce(&[u8; 32], &[u8], &[u8; 64]) -> bool,
    {
        self.scope.validate(self.epoch)?;
        if self.proof.profile != self.profile {
            return Err(PasskeyError::Rejected {
                coprocessor: "profile",
                reason: "bundle profile mismatches proof profile".into(),
            });
        }
        let stmt = self.statement();
        let sys = ZkPasskeySystem::new(&stmt)?;
        sys.verify_spine_with_profile(&stmt, self.profile, &self.proof)?;
        match &self.voucher {
            None => Ok(None),
            Some(v) => {
                self.scope.admits_voucher(&v.payload)?;
                let msg = v.payload.encode();
                if !verify_ed25519(&self.pk_chan, &msg, &v.signature) {
                    return Err(PasskeyError::Rejected {
                        coprocessor: "ed25519-voucher",
                        reason: "DRGCHN01 voucher signature rejected under delegated pk_chan".into(),
                    });
                }
                Ok(Some(v.payload))
            }
        }
    }
}

/// Known-key-unlinkable anonymous Merkle-pool `DRGDEL02` delegation bundle (wire version `3`).
///
/// Proves in zero knowledge that the WebAuthn passkey signing `delegation_challenge(pk_chan,
/// epoch, scope)` has its identity leaf `id_leaf = BLAKE3(BLAKE3(qx || qy) || nk)` committed in
/// `pool.pool_root` at depth `pool.depth` (`DEFAULT_POOL_DEPTH = 20` for `1,048,576` users,
/// `FAST_POOL_DEPTH = 10` for `1,024` users), together with:
/// * `pool.chan_nym = BLAKE3(nk || scope.channel_id)` (unlinkable across channels even if an
///   adversary knows `(qx, qy)`!),
/// * `pool.nullifier = BLAKE3(nk || pool.ticket_nonce)` (prevents double-spending a pool deposit).
///
/// Neither `(qx, qy)`, `key_commitment`, `nk`, the Merkle siblings/directions, `credentialId`,
/// nor `prf` appears anywhere on the wire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolDelegationBundle {
    pub profile: PasskeyProfile,
    pub base: u64,
    pub rp_id: Vec<u8>,
    pub origin: String,
    pub require_uv: bool,
    pub stored_sign_count: u32,
    pub cdj_len: usize,
    pub pk_chan: [u8; 32],
    pub epoch: u64,
    pub scope: ChannelDelegationScope,
    pub pool: PoolStatement,
    pub proof: ZkSpinePasskeyProof,
    pub voucher: Option<SignedChannelVoucher>,
}

impl PoolDelegationBundle {
    /// Derive the WebAuthn [`Statement`] for `(self.pk_chan, self.epoch, self.scope)` (with
    /// unused `key_commitment` zeroed because anonymous-pool mode omits `CALL_SHA_KEY`).
    pub fn statement(&self) -> Statement {
        Statement {
            base: self.base,
            rp_id: self.rp_id.clone(),
            challenge: delegation_challenge(&self.pk_chan, self.epoch, &self.scope).to_vec(),
            origin: self.origin.clone(),
            stored_sign_count: self.stored_sign_count,
            require_uv: self.require_uv,
            key_commitment: [0u8; 32],
            cdj_len: self.cdj_len,
        }
    }

    /// Prove a fresh anonymous-pool `DRGDEL02` bundle end-to-end from a live WebAuthn assertion
    /// and private [`PoolWitness`].
    #[allow(clippy::too_many_arguments)]
    pub fn prove(
        profile: PasskeyProfile,
        base: u64,
        rp_id: Vec<u8>,
        origin: String,
        require_uv: bool,
        stored_sign_count: u32,
        pk_chan: [u8; 32],
        epoch: u64,
        scope: ChannelDelegationScope,
        pool_id: [u8; 32],
        pool_root: [u8; 32],
        ticket_nonce: [u8; 32],
        assertion: &Assertion,
        pool_witness: &PoolWitness,
        seed: [u8; 32],
        voucher: Option<SignedChannelVoucher>,
    ) -> Result<Self, PasskeyError> {
        scope.validate(epoch)?;
        if pool_id == [0u8; 32] {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "pool_id must be non-zero".into(),
            });
        }
        if let Some(v) = &voucher {
            scope.admits_voucher(&v.payload)?;
        }
        let depth = pool_witness.merkle_sibs.len();
        if depth == 0 || depth > MAX_POOL_DEPTH || pool_witness.merkle_dirs.len() != depth {
            return Err(PasskeyError::Witness("invalid pool witness Merkle depth".into()));
        }
        let pool = PoolStatement {
            depth,
            pool_id,
            pool_root,
            channel_pda: scope.channel_id,
            ticket_nonce,
            chan_nym: pool_chan_nym(&pool_witness.nk, &scope.channel_id),
            nullifier: pool_nullifier(&pool_witness.nk, &ticket_nonce),
        };
        let stmt = Statement {
            base,
            rp_id: rp_id.clone(),
            challenge: delegation_challenge(&pk_chan, epoch, &scope).to_vec(),
            origin: origin.clone(),
            stored_sign_count,
            require_uv,
            key_commitment: [0u8; 32],
            cdj_len: assertion.client_data_json.len(),
        };
        let sys = ZkPasskeySystem::new_pool(&stmt, depth)?;
        let proof = sys.prove_pool_spine_with_profile(
            &stmt,
            &pool,
            assertion,
            pool_witness,
            profile,
            seed,
        )?;
        Ok(Self {
            profile,
            base,
            rp_id,
            origin,
            require_uv,
            stored_sign_count,
            cdj_len: assertion.client_data_json.len(),
            pk_chan,
            epoch,
            scope,
            pool,
            proof,
            voucher,
        })
    }

    /// Encode this anonymous-pool bundle into canonical `DRGDEL02` v3 wire bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.proof.to_bytes();
        let mut out = Vec::with_capacity(
            320 + self.rp_id.len() + self.origin.len() + proof_bytes.len() + 192,
        );
        out.extend_from_slice(DELEGATION_BUNDLE_MAGIC);
        out.push(POOL_DELEGATION_BUNDLE_VERSION);
        out.push(self.profile.tag());
        out.extend_from_slice(&self.base.to_le_bytes());
        put_bytes(&mut out, &self.rp_id);
        put_bytes(&mut out, self.origin.as_bytes());
        out.push(u8::from(self.require_uv));
        out.extend_from_slice(&self.stored_sign_count.to_le_bytes());
        out.extend_from_slice(&(self.cdj_len as u32).to_le_bytes());
        out.extend_from_slice(&self.pk_chan);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.scope.channel_id);
        out.extend_from_slice(&self.scope.spend_cap.to_le_bytes());
        out.extend_from_slice(&self.scope.expiry_epoch.to_le_bytes());
        out.push(self.pool.depth as u8);
        out.extend_from_slice(&self.pool.pool_id);
        out.extend_from_slice(&self.pool.pool_root);
        out.extend_from_slice(&self.pool.channel_pda);
        out.extend_from_slice(&self.pool.ticket_nonce);
        out.extend_from_slice(&self.pool.chan_nym);
        out.extend_from_slice(&self.pool.nullifier);
        put_bytes(&mut out, &proof_bytes);
        match &self.voucher {
            None => out.push(0),
            Some(v) => {
                out.push(1);
                out.extend_from_slice(&v.payload.encode());
                out.extend_from_slice(&v.signature);
            }
        }
        out
    }

    /// Decode a canonical `DRGDEL02` v3 anonymous-pool bundle, rejecting malformed headers,
    /// out-of-range depths, mismatched `channel_pda != scope.channel_id`, out-of-scope vouchers,
    /// or trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PasskeyError> {
        let err = |reason: &str| PasskeyError::Rejected {
            coprocessor: "delegation-codec",
            reason: reason.into(),
        };
        let mut rest = bytes;
        let magic = take_fixed::<8>(&mut rest, "magic")?;
        if &magic != DELEGATION_BUNDLE_MAGIC {
            return Err(err("invalid DRGDEL02 magic"));
        }
        let [ver] = take_fixed::<1>(&mut rest, "version")?;
        if ver != POOL_DELEGATION_BUNDLE_VERSION {
            return Err(err("unsupported DRGDEL02 anonymous-pool version"));
        }
        let [ptag] = take_fixed::<1>(&mut rest, "profile")?;
        let profile = PasskeyProfile::from_tag(ptag).ok_or_else(|| err("unknown PasskeyProfile tag"))?;
        let base = u64::from_le_bytes(take_fixed::<8>(&mut rest, "base")?);
        let rp_id = take_bytes(&mut rest, "rp_id")?.to_vec();
        let origin_bytes = take_bytes(&mut rest, "origin")?;
        let origin = String::from_utf8(origin_bytes.to_vec()).map_err(|_| err("origin is not UTF-8"))?;
        let [uv_byte] = take_fixed::<1>(&mut rest, "require_uv")?;
        if uv_byte > 1 {
            return Err(err("non-canonical require_uv flag"));
        }
        let stored_sign_count = u32::from_le_bytes(take_fixed::<4>(&mut rest, "stored_sign_count")?);
        let cdj_len = u32::from_le_bytes(take_fixed::<4>(&mut rest, "cdj_len")?) as usize;
        let pk_chan = take_fixed::<32>(&mut rest, "pk_chan")?;
        let epoch = u64::from_le_bytes(take_fixed::<8>(&mut rest, "epoch")?);
        let channel_id = take_fixed::<32>(&mut rest, "scope.channel_id")?;
        let spend_cap = u64::from_le_bytes(take_fixed::<8>(&mut rest, "scope.spend_cap")?);
        let expiry_epoch = u64::from_le_bytes(take_fixed::<8>(&mut rest, "scope.expiry_epoch")?);
        let scope = ChannelDelegationScope { channel_id, spend_cap, expiry_epoch };
        scope.validate(epoch)?;

        let [depth_u8] = take_fixed::<1>(&mut rest, "pool.depth")?;
        let depth = usize::from(depth_u8);
        if depth == 0 || depth > MAX_POOL_DEPTH {
            return Err(err("pool depth out of range (1..=MAX_POOL_DEPTH)"));
        }
        let pool_id = take_fixed::<32>(&mut rest, "pool.pool_id")?;
        if pool_id == [0u8; 32] {
            return Err(err("pool.pool_id must be non-zero"));
        }
        let pool_root = take_fixed::<32>(&mut rest, "pool.pool_root")?;
        let channel_pda = take_fixed::<32>(&mut rest, "pool.channel_pda")?;
        if channel_pda != scope.channel_id {
            return Err(err("pool.channel_pda does not match scope.channel_id"));
        }
        let ticket_nonce = take_fixed::<32>(&mut rest, "pool.ticket_nonce")?;
        let chan_nym = take_fixed::<32>(&mut rest, "pool.chan_nym")?;
        let nullifier = take_fixed::<32>(&mut rest, "pool.nullifier")?;
        let pool = PoolStatement {
            depth,
            pool_id,
            pool_root,
            channel_pda,
            ticket_nonce,
            chan_nym,
            nullifier,
        };

        let proof_bytes = take_bytes(&mut rest, "proof")?;
        let proof = ZkSpinePasskeyProof::from_bytes(proof_bytes)?;
        if proof.profile != profile {
            return Err(err("bundle profile tag disagrees with inner ZkSpinePasskeyProof"));
        }
        let [has_voucher] = take_fixed::<1>(&mut rest, "has_voucher")?;
        let voucher = match has_voucher {
            0 => None,
            1 => {
                let msg = take_fixed::<STATE_MESSAGE_LEN>(&mut rest, "voucher_msg")?;
                let payload = ChannelVoucherPayload::decode(&msg)
                    .ok_or_else(|| err("voucher message does not begin with DRGCHN/STATE/v1"))?;
                scope.admits_voucher(&payload)?;
                let signature = take_fixed::<64>(&mut rest, "voucher_sig")?;
                Some(SignedChannelVoucher { payload, signature })
            }
            _ => return Err(err("non-canonical has_voucher tag")),
        };
        if !rest.is_empty() {
            return Err(err("trailing bytes after DRGDEL02 anonymous-pool bundle"));
        }
        Ok(Self {
            profile,
            base,
            rp_id,
            origin,
            require_uv: uv_byte == 1,
            stored_sign_count,
            cdj_len,
            pk_chan,
            epoch,
            scope,
            pool,
            proof,
            voucher,
        })
    }

    /// Verify the anonymous Merkle-pool ZK passkey delegation proof against pinned
    /// `(expected_depth, expected_pool_id)` and verify any attached `DRGCHN/STATE/v1` voucher
    /// under `pk_chan`.
    pub fn verify_with<F>(
        &self,
        expected_depth: usize,
        expected_pool_id: &[u8; 32],
        verify_ed25519: F,
    ) -> Result<Option<ChannelVoucherPayload>, PasskeyError>
    where
        F: FnOnce(&[u8; 32], &[u8], &[u8; 64]) -> bool,
    {
        self.scope.validate(self.epoch)?;
        if expected_depth == 0 || expected_depth > MAX_POOL_DEPTH {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "expected_depth out of range (1..=MAX_POOL_DEPTH)".into(),
            });
        }
        if *expected_pool_id == [0u8; 32] {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "expected_pool_id must be non-zero".into(),
            });
        }
        if self.pool.depth != expected_depth {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: format!(
                    "pool depth {} does not match pinned expected_depth {expected_depth}",
                    self.pool.depth
                ),
            });
        }
        if self.pool.pool_id != *expected_pool_id {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "pool.pool_id does not match pinned expected_pool_id".into(),
            });
        }
        if self.pool.channel_pda != self.scope.channel_id {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "pool.channel_pda does not match scope.channel_id".into(),
            });
        }
        if self.pool.chan_nym == [0u8; 32] || self.pool.nullifier == [0u8; 32] {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "pool.chan_nym and pool.nullifier must be non-zero".into(),
            });
        }
        if self.cdj_len == 0 || self.cdj_len > crate::glue_gen::MAX_CDJ_LEN {
            return Err(PasskeyError::Rejected {
                coprocessor: "statement",
                reason: format!("cdj_len {} exceeds MAX_CDJ_LEN", self.cdj_len),
            });
        }
        if self.proof.profile != self.profile {
            return Err(PasskeyError::Rejected {
                coprocessor: "profile",
                reason: "bundle profile mismatches proof profile".into(),
            });
        }
        let stmt = self.statement();
        let sys = ZkPasskeySystem::new_pool(&stmt, expected_depth)?;
        sys.verify_pool_spine_with_profile(&stmt, &self.pool, self.profile, &self.proof)?;
        match &self.voucher {
            None => Ok(None),
            Some(v) => {
                self.scope.admits_voucher(&v.payload)?;
                let msg = v.payload.encode();
                if !verify_ed25519(&self.pk_chan, &msg, &v.signature) {
                    return Err(PasskeyError::Rejected {
                        coprocessor: "ed25519-voucher",
                        reason: "DRGCHN01 voucher signature rejected under delegated pk_chan".into(),
                    });
                }
                Ok(Some(v.payload))
            }
        }
    }
}

/// Unified `DRGDEL02` bundle enum supporting both pinned-key (`v2`) and anonymous Merkle-pool
/// (`v3`) modes over one wire magic (`DRGDEL02`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnifiedDelegationBundle {
    Pinned(DelegationBundle),
    AnonPool(PoolDelegationBundle),
}

impl UnifiedDelegationBundle {
    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Pinned(b) => b.to_bytes(),
            Self::AnonPool(b) => b.to_bytes(),
        }
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PasskeyError> {
        if bytes.len() < 9 || &bytes[0..8] != DELEGATION_BUNDLE_MAGIC {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-codec",
                reason: "invalid DRGDEL02 magic".into(),
            });
        }
        match bytes[8] {
            DELEGATION_BUNDLE_VERSION => Ok(Self::Pinned(DelegationBundle::from_bytes(bytes)?)),
            POOL_DELEGATION_BUNDLE_VERSION => Ok(Self::AnonPool(PoolDelegationBundle::from_bytes(bytes)?)),
            _ => Err(PasskeyError::Rejected {
                coprocessor: "delegation-codec",
                reason: format!("unsupported DRGDEL02 version {}", bytes[8]),
            }),
        }
    }

    pub fn verify_with<F>(
        &self,
        expected_pool: Option<(usize, &[u8; 32])>,
        verify_ed25519: F,
    ) -> Result<Option<ChannelVoucherPayload>, PasskeyError>
    where
        F: FnOnce(&[u8; 32], &[u8], &[u8; 64]) -> bool,
    {
        match self {
            Self::Pinned(b) => b.verify_with(verify_ed25519),
            Self::AnonPool(b) => {
                let Some((depth, pool_id)) = expected_pool else {
                    return Err(PasskeyError::Rejected {
                        coprocessor: "pool-statement",
                        reason: "anonymous-pool bundle requires pinned (expected_depth, expected_pool_id)".into(),
                    });
                };
                b.verify_with(depth, pool_id, verify_ed25519)
            }
        }
    }

    pub fn profile(&self) -> PasskeyProfile {
        match self {
            Self::Pinned(b) => b.profile,
            Self::AnonPool(b) => b.profile,
        }
    }

    pub fn pk_chan(&self) -> [u8; 32] {
        match self {
            Self::Pinned(b) => b.pk_chan,
            Self::AnonPool(b) => b.pk_chan,
        }
    }

    pub fn epoch(&self) -> u64 {
        match self {
            Self::Pinned(b) => b.epoch,
            Self::AnonPool(b) => b.epoch,
        }
    }

    pub fn scope(&self) -> ChannelDelegationScope {
        match self {
            Self::Pinned(b) => b.scope,
            Self::AnonPool(b) => b.scope,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_scope() -> ChannelDelegationScope {
        ChannelDelegationScope {
            channel_id: [0xC4; 32],
            spend_cap: 100_000,
            expiry_epoch: 12,
        }
    }

    #[test]
    fn voucher_payload_roundtrip_and_domain_guard() {
        let p = ChannelVoucherPayload {
            channel: [0xC4; 32],
            seq: 7,
            cum_fee: 12_500,
            mmr_root: [0xAA; 32],
            receipt_leaf: [0xBB; 32],
        };
        let enc = p.encode();
        assert_eq!(enc.len(), STATE_MESSAGE_LEN);
        assert_eq!(&enc[..15], STATE_DOMAIN);
        assert_eq!(ChannelVoucherPayload::decode(&enc), Some(p));
        assert!(ChannelVoucherPayload::decode(&enc[..126]).is_none());
        let mut wrong_dom = enc;
        wrong_dom[0] ^= 1;
        assert!(ChannelVoucherPayload::decode(&wrong_dom).is_none());
    }

    #[test]
    fn delegation_challenge_binds_all_scope_fields() {
        let pk = [0x11; 32];
        let scope = sample_scope();
        let base = delegation_challenge(&pk, 7, &scope);

        assert_ne!(base, delegation_challenge(&[0x12; 32], 7, &scope));
        assert_ne!(base, delegation_challenge(&pk, 8, &scope));
        assert_ne!(
            base,
            delegation_challenge(&pk, 7, &ChannelDelegationScope { channel_id: [0xC5; 32], ..scope })
        );
        assert_ne!(
            base,
            delegation_challenge(&pk, 7, &ChannelDelegationScope { spend_cap: 100_001, ..scope })
        );
        assert_ne!(
            base,
            delegation_challenge(&pk, 7, &ChannelDelegationScope { expiry_epoch: 13, ..scope })
        );
    }

    #[test]
    fn channel_salted_key_commitments_are_unlinkable_across_channels_and_epochs() {
        let qx = [0x33; 32];
        let qy = [0x44; 32];
        let root_salt = [0x99; 32];
        let pk_a = [0xA1; 32];
        let pk_b = [0xB2; 32];
        let scope_a = ChannelDelegationScope {
            channel_id: [0x10; 32],
            spend_cap: 50_000,
            expiry_epoch: 10,
        };
        let scope_b = ChannelDelegationScope {
            channel_id: [0x20; 32],
            spend_cap: 50_000,
            expiry_epoch: 10,
        };

        let (blind_a, commit_a) = channel_key_commitment(&qx, &qy, &root_salt, &pk_a, 1, &scope_a);
        let (blind_b, commit_b) = channel_key_commitment(&qx, &qy, &root_salt, &pk_b, 1, &scope_b);
        let (blind_a_ep2, commit_a_ep2) =
            channel_key_commitment(&qx, &qy, &root_salt, &pk_a, 2, &scope_a);
        let (blind_other_salt, commit_other_salt) =
            channel_key_commitment(&qx, &qy, &[0x9A; 32], &pk_a, 1, &scope_a);

        // Two channels or two epochs from the SAME hardware passkey share zero linkable commitment bytes.
        assert_ne!(blind_a, blind_b);
        assert_ne!(commit_a, commit_b);
        assert_ne!(blind_a, blind_a_ep2);
        assert_ne!(commit_a, commit_a_ep2);
        assert_ne!(blind_a, blind_other_salt);
        assert_ne!(commit_a, commit_other_salt);

        // And the commitment matches SHA-256(es256_cose_key(qx, qy) || commitment_blind) exactly.
        assert_eq!(commit_a, blinded_key_commitment(&qx, &qy, &blind_a));
    }

    #[test]
    fn scope_validation_rejects_zero_channel_expired_epoch_and_out_of_scope_vouchers() {
        let scope = sample_scope();
        assert!(scope.validate(12).is_ok());
        assert!(scope.validate(13).is_err());
        assert!(
            ChannelDelegationScope { channel_id: [0; 32], ..scope }
                .validate(1)
                .is_err()
        );

        let good_voucher = ChannelVoucherPayload {
            channel: scope.channel_id,
            seq: 1,
            cum_fee: scope.spend_cap,
            mmr_root: [0xAA; 32],
            receipt_leaf: [0xBB; 32],
        };
        assert!(scope.admits_voucher(&good_voucher).is_ok());

        let wrong_channel = ChannelVoucherPayload { channel: [0xC5; 32], ..good_voucher };
        assert!(scope.admits_voucher(&wrong_channel).is_err());

        let over_cap = ChannelVoucherPayload { cum_fee: scope.spend_cap + 1, ..good_voucher };
        assert!(scope.admits_voucher(&over_cap).is_err());
    }
}
