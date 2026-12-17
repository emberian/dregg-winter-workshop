//! Unlinkable tab-scoped passkey-to-`DRGTAB01` delegation wire codecs and verifier (`DRGDEL02`),
//! matching `PanZk.Passkey.Delegation` (`lean/PanZk/Passkey/Delegation.lean`).
//!
//! A [`DelegationBundle`] binds a delegated session authority key `pk_chan` for `epoch` and
//! explicit [`ChannelDelegationScope`] `(channel_id, spend_cap, expiry_epoch)` (where `channel_id`
//! names the on-chain `DRGTAB01` escrow PDA `[b"pqtab", payer, nonce]`) to a per-tab
//! blinded WebAuthn ES256 credential commitment `key_commitment = SHA-256(COSE_Key || commitment_blind)`,
//! where `commitment_blind = SHA-256("DRGDEL/KEY-COMMIT" || salt || pk_chan || epoch || scope)` (or
//! fresh 32-byte per-tab CSPRNG randomness) is kept off the wire so two tabs delegated from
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
//! optionally paired with a post-quantum `DRGTAB01` [`TabVoucherBinding`] (`184 B` carrying a
//! `108 B` `DVCH0001` [`TabTickVoucher`] backed by [`dregg_tab`], plus `(chain_id, pay_root,
//! max_ticks, unit_price)`) whose whole deposit `max_ticks * unit_price` the scope's grant admits
//! on the voucher's escrow ([`ChannelDelegationScope::admits_tab_voucher`]), and whose preimage satisfies
//! `H^{tick}(preimage) == pay_root` with zero Ed25519 per-voucher signatures. Neither
//! `credentialId`, `commitment_blind`, nor any `WebAuthn prf` secret appears in the bundle.
//!
//! A verified bundle proves a classical ES256 (P-256) assertion and nothing post-quantum. It is
//! one leg of an authorization, not a custody root on its own: `keygate` admits a delegation
//! (a root custody action) only when the same `challenge` is also signed by the post-quantum
//! `Baggy` key enrolled with the pinned root (`keygate_solana_policy::passkey::verify_root_authorization`).
//!
//! **The scope is an Authmesh grant** (`PanZk.Passkey.DelegationGrant`). A
//! [`ChannelDelegationScope`] is the public statement of the grant
//! [`ChannelDelegationScope::grant`]: root the passkey ([`passkey_principal`]), holder the channel
//! key ([`channel_key_principal`]), scope the channel's object ([`channel_target`]), spending
//! only ([`SPEND_OP`]), the units `[0, spend_cap)`, until `expiry_epoch`. Whether a delegation is
//! live at its epoch and whether it admits a tab voucher are the linked decisions of
//! `dregg-authmesh` on that grant's words ([`ChannelDelegationScope::live_at`],
//! [`ChannelDelegationScope::admits_spend`]); this module holds no comparison of its own.
//! `liveAt_iff` and `admitsSpend_iff` state what they decide: `epoch <= expiry_epoch`, and a
//! deposit within `spend_cap` on the channel's own escrow, compared on all 32 bytes of the
//! address.
//!
//! **Where the principals come from.** The root is the principal of the passkey's `COSE_Key`
//! ([`dregg_authmesh::PrincipalGenesis::of_key`] of [`es256_cose_key`]): a verifier names it from
//! the credential it pinned or opened a commitment to, never from a bundle's `key_commitment` or
//! blind, which the presenter chooses. The holder is the principal of `pk_chan`, the key the
//! passkey's signature is over, so a presenter without the passkey cannot choose it. The
//! `COSE_Key` bytes carry the key type, algorithm and curve, and the digest is length-framed, so
//! no P-256 key shares a principal with a key of another kind.

pub use dregg_tab::{
    CheckpointedTabPayer, DEFAULT_MAX_STEP_TICKS, Digest32, MAX_ALLOWANCE_TICKS,
    PAYWORD_INPUT_BYTES, StackTabPayer, TAB_PAYWORD_TAG, TAB_TICK_WIRE_BYTES, TAB_TICK_WIRE_MAGIC,
    TAB_VOUCHER_WIRE_BYTES, TAB_VOUCHER_WIRE_MAGIC, TabTickFrame, TabTickVerifier, TabTickVoucher,
    TabVoucherError, ct_eq_32, keccak256_single_block, payword_input, payword_iterate,
    payword_step,
};
use dregg_authmesh::word::{self, SpendWords};
use dregg_authmesh::{AuthGrant, BushelId, GrantScope, ObjectName, PrincipalGenesis, PrincipalId, Target};
use dsig_realcrypto::sha256::sha256;

use crate::PasskeyError;
pub use crate::statement::{
    BLAKE3_KEYED_ROOT_FLAGS, BLAKE3_UNKEYED_ROOT_FLAGS, DEFAULT_POOL_DEPTH, FAST_POOL_DEPTH,
    MAX_POOL_DEPTH, POOL_DOM_CHANYM, POOL_DOM_IDLEAF, POOL_DOM_NULLIF, POOL_DOM_PKHASH,
    POOL_DOM_PQBIND, POOL_NK_DOMAIN, POOL_REDELEGATE_NONCE_DOMAIN, POOL_SCOPED_NK_DOMAIN,
    POOL_SPEND_NONCE_DOMAIN, PoolStatement, PoolWitness, blake3_pair, derive_nullifier_key,
    derive_pool_nullifier_key, pool_chan_nym, pool_id_leaf, pool_merkle_root, pool_nullifier,
    pool_pk_hash, pool_pq_bind, redelegation_ticket_nonce, spend_ticket_nonce,
};
use crate::statement::{Assertion, COSE_CONSTANTS, COSE_KEY_LEN, COSE_X, COSE_Y, Statement};
use crate::zk_passkey::{PasskeyProfile, ZkPasskeySystem, ZkSpinePasskeyProof};

/// Domain tag for channel-scoped passkey-to-channel delegation challenges (`26` bytes).
pub const DELEGATE_DOMAIN: &[u8] = b"DRGCHN/PASSKEY-DELEGATE/v2";
/// Domain tag for deployment-bound challenges (`26` bytes).
pub const DELEGATE_DEPLOYMENT_DOMAIN: &[u8] = b"DRGCHN/PASSKEY-DELEGATE/v3";

/// The settlement program and cluster whose statements a relying party accepts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DelegationDeployment {
    pub program_id: [u8; 32],
    pub cluster_genesis: [u8; 32],
}

impl DelegationDeployment {
    pub const fn new(program_id: [u8; 32], cluster_genesis: [u8; 32]) -> Self {
        Self { program_id, cluster_genesis }
    }
}

/// Domain tag for deriving per-tab unlinkable 32-byte commitment blinds (`17` bytes).
pub const KEY_COMMIT_DOMAIN: &[u8] = b"DRGDEL/KEY-COMMIT";

/// On-chain `DRGTAB01` post-quantum PayWord escrow discriminator (`8` bytes).
pub const DRGTAB_DISC: [u8; 8] = *b"DRGTAB01";

/// Domain of the on-chain-derived `DRGTAB01` PayWord `chain_id` (`15` bytes), matching
/// `dreggference_wire::tab_escrow::CHAIN_ID_DOMAIN`.
pub const DRGTAB_CHAIN_ID_DOMAIN: &[u8] = b"DRGTAB/CHAIN/v1";

/// Exact canonical byte length of a [`TabVoucherBinding`] (`108 + 32 + 32 + 4 + 8 = 184 B`).
pub const TAB_VOUCHER_BINDING_LEN: usize = TAB_VOUCHER_WIRE_BYTES + 32 + 32 + 4 + 8;

/// Wire magic for a serialized [`DelegationBundle`] (`8` bytes).
pub const DELEGATION_BUNDLE_MAGIC: &[u8; 8] = b"DRGDEL02";

/// Current pinned-key [`DelegationBundle`] wire format version (`DRGDEL02` v2).
pub const DELEGATION_BUNDLE_VERSION: u8 = 2;

/// Anonymous Merkle-pool [`PoolDelegationBundle`] wire format version (`DRGDEL02` v4, binding
/// per-deposit post-quantum `Baggy` `pq_key_id` inside `id_leaf`; refuses P-256-only v3 bundles).
pub const POOL_DELEGATION_BUNDLE_VERSION: u8 = 4;

/// Default memory base used by browser and node passkey statements (`1 MiB`).
pub const DEFAULT_STATEMENT_BASE: u64 = 1 << 20;

/// The operation bit of spending a channel's deposit (`PanZk.Passkey.Delegation.spendBit`).
pub const SPEND_OP: u32 = 0;

/// The operations a delegation grants: spending and nothing else (`spendMask`).
pub const SPEND_MASK: u64 = 1 << SPEND_OP;

/// The bushel `DRGTAB01` escrows are named in (`PanZk.Passkey.Delegation.channelBushel`): the
/// little-endian word of the bytes `DRGTAB01`. A delegation's verifier keeps no registry, so the
/// word is fixed; it keeps escrow names apart from those of other kinds of object.
pub const CHANNEL_BUSHEL: BushelId = u64::from_le_bytes(*b"DRGTAB01");

/// The Authmesh object of the `DRGTAB01` escrow at `channel_id` (`channelTarget`): the 32-byte
/// address is its own name, zero-padded to 50 bytes, so two escrows have one object only when
/// they have one address (`channelTarget_inj`).
pub fn channel_target(channel_id: &[u8; 32]) -> Target {
    Target::new(CHANNEL_BUSHEL, ObjectName::from_bytes(channel_id).expect("32 of 50 bytes"))
}

/// The principal of the P-256 passkey `(qx, qy)`: [`PrincipalGenesis::of_key`] of its `COSE_Key`.
pub fn passkey_principal(qx: &[u8; 32], qy: &[u8; 32]) -> PrincipalId {
    PrincipalGenesis::of_key(&es256_cose_key(qx, qy)).id()
}

/// The principal of the verifying key with canonical bytes `key` ([`PrincipalGenesis::of_key`]).
pub fn key_principal(key: &[u8]) -> PrincipalId {
    PrincipalGenesis::of_key(key).id()
}

/// The principal of the channel key `pk_chan`.
pub fn channel_key_principal(pk_chan: &[u8; 32]) -> PrincipalId {
    key_principal(pk_chan)
}

/// The grant a custody root holds on itself for the channels it enrolls (`custodyGrant`): every
/// object, spending, the units `[0, ceiling)`, no expiry, no caveat. A channel enrolled under the
/// root is within its ceiling when the channel's grant attenuates this one
/// (`grant_attenuates_custody_iff`: exactly when `spend_cap <= ceiling`).
pub fn custody_grant(root: PrincipalId, ceiling: u64) -> AuthGrant {
    AuthGrant {
        root,
        holder: root,
        scope: GrantScope::Any,
        ops_mask: SPEND_MASK,
        offset: 0,
        cap: ceiling,
        expiry_era: u64::MAX,
        caveats: Vec::new(),
    }
}

/// Whether a channel of `scope`, delegated by `root` to the channel key `pk_chan`, is within
/// the root's `ceiling`: its grant attenuates the root's [`custody_grant`]
/// (`grant_attenuates_custody_iff`).
pub fn within_ceiling(root: PrincipalId, pk_chan: &[u8; 32], scope: &ChannelDelegationScope, ceiling: u64) -> bool {
    scope.grant(root, channel_key_principal(pk_chan)).attenuates(&custody_grant(root, ceiling))
}

/// Explicit `DRGTAB01` escrow authority scope bound into every `DRGDEL02` delegation challenge so
/// one passkey tap can never be replayed across escrows, inflate a spend cap, or outlive its
/// expiry. It is the statement of an Authmesh grant ([`Self::grant`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelDelegationScope {
    /// Target `DRGTAB01` escrow PDA `tab_id` (`["pqtab", payer, nonce]`, `32` bytes, non-zero).
    pub channel_id: [u8; 32],
    /// The grant's slice length: maximum cumulative spend (lamports / atomic mint units).
    pub spend_cap: u64,
    /// The grant's expiry: the last epoch at which the delegation is live.
    pub expiry_epoch: u64,
}

impl ChannelDelegationScope {
    /// The grant's scope: the channel's object.
    pub fn object_scope(&self) -> GrantScope {
        GrantScope::on(channel_target(&self.channel_id))
    }

    fn spend_words(&self) -> SpendWords {
        SpendWords {
            scope: self.object_scope(),
            ops_mask: SPEND_MASK,
            cap: self.spend_cap,
            expiry_era: self.expiry_epoch,
        }
    }

    /// The grant this scope states (`ChannelDelegationScope.grant`): on the channel, `holder` may
    /// act for `root` on spending, the units `[0, spend_cap)`, until `expiry_epoch`.
    pub fn grant(&self, root: PrincipalId, holder: PrincipalId) -> AuthGrant {
        AuthGrant {
            root,
            holder,
            scope: self.object_scope(),
            ops_mask: SPEND_MASK,
            offset: 0,
            cap: self.spend_cap,
            expiry_era: self.expiry_epoch,
            caveats: Vec::new(),
        }
    }

    /// Whether the grant is live at `epoch` (`liveAt_iff`: `epoch <= expiry_epoch`).
    pub fn live_at(&self, epoch: u64) -> bool {
        word::live(epoch, self.expiry_epoch)
    }

    /// Whether the grant admits a tab of total deposit `amount` on escrow `tab_id` at `epoch`
    /// (`admitsSpend_iff`): live, the escrow named as the channel, `amount <= spend_cap`.
    pub fn admits_spend(&self, epoch: u64, tab_id: &[u8; 32], amount: u64) -> bool {
        word::spend_admits(&self.spend_words(), epoch, channel_target(tab_id), u64::from(SPEND_OP), 0, amount)
    }

    /// A delegation of this scope at `epoch`: a non-zero channel, and the grant live at `epoch`.
    pub fn check_live(&self, epoch: u64) -> Result<(), PasskeyError> {
        if self.channel_id == [0u8; 32] {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-scope",
                reason: "channel_id in delegation scope must be non-zero".into(),
            });
        }
        if !self.live_at(epoch) {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-scope",
                reason: format!("delegation expired at epoch {}, before epoch {epoch}", self.expiry_epoch),
            });
        }
        Ok(())
    }

    /// A `DRGTAB01` [`TabVoucherBinding`] under this scope at `epoch`: well-formed terms, and a
    /// tab whose whole deposit `max_ticks * unit_price` the grant admits on the voucher's escrow.
    pub fn admits_tab_voucher(&self, epoch: u64, binding: &TabVoucherBinding) -> Result<(), PasskeyError> {
        binding.validate_terms()?;
        let max_spend = binding.max_spend().ok_or_else(|| PasskeyError::Rejected {
            coprocessor: "delegation-scope",
            reason: "tab voucher max_ticks * unit_price overflows u64".into(),
        })?;
        if !self.admits_spend(epoch, &binding.voucher.tab_id, max_spend) {
            return Err(PasskeyError::Rejected {
                coprocessor: "delegation-scope",
                reason: format!(
                    "tab of deposit {max_spend} at epoch {epoch} is outside the delegated grant \
                     (channel, spend_cap {}, expiry_epoch {})",
                    self.spend_cap, self.expiry_epoch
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

/// Compute the deployment-bound `178`-byte preimage digest:
/// `SHA-256("DRGCHN/PASSKEY-DELEGATE/v3" || program_id || cluster_genesis || pk_chan || epoch_le8 || channel_id || spend_cap_le8 || expiry_epoch_le8)`.
/// The deployment is verifier-supplied, not asserted by the untrusted bundle.
pub fn delegation_challenge_in(
    deployment: &DelegationDeployment,
    pk_chan: &[u8; 32],
    epoch: u64,
    scope: &ChannelDelegationScope,
) -> [u8; 32] {
    let mut pre = Vec::with_capacity(DELEGATE_DEPLOYMENT_DOMAIN.len() + 32 * 3 + 8 + 32 + 8 + 8);
    pre.extend_from_slice(DELEGATE_DEPLOYMENT_DOMAIN);
    pre.extend_from_slice(&deployment.program_id);
    pre.extend_from_slice(&deployment.cluster_genesis);
    pre.extend_from_slice(pk_chan);
    pre.extend_from_slice(&epoch.to_le_bytes());
    pre.extend_from_slice(&scope.channel_id);
    pre.extend_from_slice(&scope.spend_cap.to_le_bytes());
    pre.extend_from_slice(&scope.expiry_epoch.to_le_bytes());
    sha256(&pre)
}

/// Derive the on-chain `DRGTAB01` PayWord `chain_id`:
/// `SHA-256("DRGTAB/CHAIN/v1" || tab_id || allowance_id || payer_pq_root || worker || worker_ed448_id)`,
/// byte-identical to `dreggference_wire::tab_escrow::tab_chain_id`.
pub fn drgtab_chain_id(
    tab_id: &[u8; 32],
    allowance_id: &[u8; 32],
    payer_pq_root: &[u8; 32],
    worker: &[u8; 32],
    worker_ed448_id: &[u8; 32],
) -> [u8; 32] {
    let mut pre = Vec::with_capacity(DRGTAB_CHAIN_ID_DOMAIN.len() + 32 * 5);
    pre.extend_from_slice(DRGTAB_CHAIN_ID_DOMAIN);
    pre.extend_from_slice(tab_id);
    pre.extend_from_slice(allowance_id);
    pre.extend_from_slice(payer_pq_root);
    pre.extend_from_slice(worker);
    pre.extend_from_slice(worker_ed448_id);
    sha256(&pre)
}

/// Canonical `184`-byte `DRGTAB01` post-quantum PayWord voucher attachment backed directly by
/// [`dregg_tab::TabTickVoucher`] (`DVCH0001`), byte-compatible with `dreggference-wire`'s
/// `TabEscrow` settlement and `keygate` `TAG_RELEASE_TAB_TICK = 4`:
///
/// ```text
/// voucher (108 B: "DVCH0001" || tab_id || allowance_id || tick_le4 || preimage)
/// || chain_id (32) || pay_root (32) || max_ticks (4 LE) || unit_price (8 LE)
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabVoucherBinding {
    pub voucher: TabTickVoucher,
    pub chain_id: [u8; 32],
    pub pay_root: [u8; 32],
    pub max_ticks: u32,
    pub unit_price: u64,
}

impl TabVoucherBinding {
    /// Exact canonical wire length (`184 B`).
    pub const LEN: usize = TAB_VOUCHER_BINDING_LEN;

    /// Total deposit (`max_ticks * unit_price`) committed by `pay_root`, or `None` on overflow.
    #[inline]
    pub const fn max_spend(&self) -> Option<u64> {
        (self.max_ticks as u64).checked_mul(self.unit_price)
    }

    /// Cumulative payout (`voucher.tick * unit_price`) proven by this voucher, or `None` on overflow.
    #[inline]
    pub const fn accrued_fee(&self) -> Option<u64> {
        (self.voucher.tick as u64).checked_mul(self.unit_price)
    }

    /// Validate structural `DRGTAB01` invariants without hashing the PayWord chain.
    pub fn validate_terms(&self) -> Result<(), PasskeyError> {
        let err = |reason: &str| PasskeyError::Rejected {
            coprocessor: "drgtab-voucher",
            reason: reason.into(),
        };
        if self.voucher.tab_id == [0u8; 32]
            || self.voucher.allowance_id == [0u8; 32]
            || self.chain_id == [0u8; 32]
            || self.pay_root == [0u8; 32]
        {
            return Err(err("DRGTAB01 voucher identifiers and pay_root must be non-zero"));
        }
        if self.max_ticks == 0 || self.max_ticks > MAX_ALLOWANCE_TICKS {
            return Err(err("DRGTAB01 max_ticks out of range (1..=MAX_ALLOWANCE_TICKS)"));
        }
        if self.unit_price == 0 {
            return Err(err("DRGTAB01 unit_price must be non-zero"));
        }
        if self.voucher.tick > self.max_ticks {
            return Err(err("DRGTAB01 voucher tick exceeds max_ticks"));
        }
        if self.max_spend().is_none() {
            return Err(err("DRGTAB01 max_ticks * unit_price overflows u64"));
        }
        Ok(())
    }

    /// Verify `H^{voucher.tick}(voucher.preimage) == pay_root` using `dregg-tab`'s single-block
    /// Keccak-256 PayWord chain (zero Ed25519 signatures). The binding arrives from whoever
    /// presents the bundle, so a voucher more than
    /// [`UNTRUSTED_ROOT_VERIFY_MAX_STEPS`](dregg_tab::UNTRUSTED_ROOT_VERIFY_MAX_STEPS) ticks from
    /// its root is refused unhashed.
    pub fn verify_payword(&self) -> Result<(), PasskeyError> {
        self.validate_terms()?;
        self.voucher
            .verify_against_root_capped(
                &self.chain_id,
                &self.pay_root,
                dregg_tab::UNTRUSTED_ROOT_VERIFY_MAX_STEPS,
            )
            .map_err(|e| PasskeyError::Rejected {
                coprocessor: "drgtab-voucher",
                reason: format!("DRGTAB01 PayWord preimage verification failed: {e:?}"),
            })
    }

    /// Encode into the canonical `184`-byte wire representation.
    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..TAB_VOUCHER_WIRE_BYTES].copy_from_slice(&self.voucher.to_wire_bytes());
        out[108..140].copy_from_slice(&self.chain_id);
        out[140..172].copy_from_slice(&self.pay_root);
        out[172..176].copy_from_slice(&self.max_ticks.to_le_bytes());
        out[176..184].copy_from_slice(&self.unit_price.to_le_bytes());
        out
    }

    /// Strictly decode a `184`-byte `DVCH0001` [`TabVoucherBinding`], rejecting malformed headers,
    /// wrong magic, zero identifiers, out-of-range ticks, or deposit overflow.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::LEN {
            return None;
        }
        let voucher = TabTickVoucher::from_wire_bytes(&bytes[0..TAB_VOUCHER_WIRE_BYTES]).ok()?;
        let binding = Self {
            voucher,
            chain_id: bytes[108..140].try_into().ok()?,
            pay_root: bytes[140..172].try_into().ok()?,
            max_ticks: u32::from_le_bytes(bytes[172..176].try_into().ok()?),
            unit_price: u64::from_le_bytes(bytes[176..184].try_into().ok()?),
        };
        binding.validate_terms().ok()?;
        Some(binding)
    }
}

/// Self-contained unlinkable passkey-to-`DRGTAB01` delegation bundle (`DRGDEL02`) ready for
/// verification by `dreggference-node`, `keygate`, or another browser client.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DelegationBundle {
    pub profile: PasskeyProfile,
    pub base: u64,
    pub rp_id: Vec<u8>,
    pub origin: String,
    /// Per-tab blinded commitment `SHA-256(COSE_Key || commitment_blind)`.
    pub key_commitment: [u8; 32],
    pub require_uv: bool,
    pub stored_sign_count: u32,
    pub cdj_len: usize,
    pub pk_chan: [u8; 32],
    pub epoch: u64,
    pub scope: ChannelDelegationScope,
    pub proof: ZkSpinePasskeyProof,
    pub voucher: Option<TabVoucherBinding>,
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

    /// Derive the statement for a verifier-pinned settlement program and cluster.
    pub fn statement_in(&self, deployment: &DelegationDeployment) -> Statement {
        let mut statement = self.statement();
        statement.challenge =
            delegation_challenge_in(deployment, &self.pk_chan, self.epoch, &self.scope).to_vec();
        statement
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
                out.extend_from_slice(&v.encode());
            }
        }
        out
    }

    /// Decode a canonical `DRGDEL02` wire bundle, rejecting legacy/unknown versions, invalid scopes,
    /// profile mismatches, malformed UTF-8, invalid `DVCH0001` voucher bindings, out-of-scope
    /// vouchers, or trailing bytes.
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
        scope.check_live(epoch)?;
        let proof_bytes = take_bytes(&mut rest, "proof")?;
        let proof = ZkSpinePasskeyProof::from_bytes(proof_bytes)?;
        if proof.profile != profile {
            return Err(err("bundle profile tag disagrees with inner ZkSpinePasskeyProof"));
        }
        let [has_voucher] = take_fixed::<1>(&mut rest, "has_voucher")?;
        let voucher = match has_voucher {
            0 => None,
            1 => {
                let raw = take_fixed::<TAB_VOUCHER_BINDING_LEN>(&mut rest, "tab_voucher")?;
                let binding = TabVoucherBinding::decode(&raw)
                    .ok_or_else(|| err("invalid DVCH0001 DRGTAB01 voucher binding"))?;
                scope.admits_tab_voucher(epoch, &binding)?;
                Some(binding)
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
    /// `184`-byte `DVCH0001` [`TabVoucherBinding`] sits inside `scope` and satisfies
    /// `H^{tick}(preimage) == pay_root` under `dregg-tab`.
    pub fn verify(&self) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        self.verify_statement(self.statement())
    }

    /// Verify against a deployment supplied by the relying party. The same bundle fails under any
    /// other `(program_id, cluster_genesis)` because the proof's public challenge changes.
    pub fn verify_in(
        &self,
        deployment: &DelegationDeployment,
    ) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        self.verify_statement(self.statement_in(deployment))
    }

    fn verify_statement(&self, stmt: Statement) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        self.scope.check_live(self.epoch)?;
        if self.proof.profile != self.profile {
            return Err(PasskeyError::Rejected {
                coprocessor: "profile",
                reason: "bundle profile mismatches proof profile".into(),
            });
        }
        let sys = ZkPasskeySystem::new(&stmt)?;
        sys.verify_spine_with_profile(&stmt, self.profile, &self.proof)?;
        match &self.voucher {
            None => Ok(None),
            Some(v) => {
                self.scope.admits_tab_voucher(self.epoch, v)?;
                v.verify_payword()?;
                Ok(Some(*v))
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
/// * `pool.chan_nym = BLAKE3(nk || scope.channel_id)` (unlinkable across tabs even if an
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
    pub voucher: Option<TabVoucherBinding>,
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

    /// Derive the anonymous-pool statement for a verifier-pinned deployment.
    pub fn statement_in(&self, deployment: &DelegationDeployment) -> Statement {
        let mut statement = self.statement();
        statement.challenge =
            delegation_challenge_in(deployment, &self.pk_chan, self.epoch, &self.scope).to_vec();
        statement
    }

    /// Prove a fresh legacy anonymous-pool bundle. Deployment-facing callers use [`Self::prove_in`].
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
        pq_key_id: [u8; 32],
        assertion: &Assertion,
        pool_witness: &PoolWitness,
        seed: [u8; 32],
        voucher: Option<TabVoucherBinding>,
    ) -> Result<Self, PasskeyError> {
        Self::prove_inner(
            None, profile, base, rp_id, origin, require_uv, stored_sign_count, pk_chan, epoch,
            scope, pool_id, pool_root, ticket_nonce, pq_key_id, assertion, pool_witness, seed,
            voucher,
        )
    }

    /// Prove a fresh anonymous-pool bundle whose WebAuthn challenge binds `deployment`.
    #[allow(clippy::too_many_arguments)]
    pub fn prove_in(
        deployment: &DelegationDeployment,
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
        pq_key_id: [u8; 32],
        assertion: &Assertion,
        pool_witness: &PoolWitness,
        seed: [u8; 32],
        voucher: Option<TabVoucherBinding>,
    ) -> Result<Self, PasskeyError> {
        Self::prove_inner(
            Some(deployment), profile, base, rp_id, origin, require_uv, stored_sign_count, pk_chan,
            epoch, scope, pool_id, pool_root, ticket_nonce, pq_key_id, assertion, pool_witness,
            seed, voucher,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_inner(
        deployment: Option<&DelegationDeployment>,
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
        pq_key_id: [u8; 32],
        assertion: &Assertion,
        pool_witness: &PoolWitness,
        seed: [u8; 32],
        voucher: Option<TabVoucherBinding>,
    ) -> Result<Self, PasskeyError> {
        scope.check_live(epoch)?;
        if pool_id == [0u8; 32] {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "pool_id must be non-zero".into(),
            });
        }
        if pq_key_id == [0u8; 32] {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "pq_key_id must be non-zero".into(),
            });
        }
        if let Some(v) = &voucher {
            scope.admits_tab_voucher(epoch, v)?;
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
            pq_key_id,
        };
        let challenge = match deployment {
            Some(domain) => delegation_challenge_in(domain, &pk_chan, epoch, &scope),
            None => delegation_challenge(&pk_chan, epoch, &scope),
        };
        let stmt = Statement {
            base,
            rp_id: rp_id.clone(),
            challenge: challenge.to_vec(),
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
            320 + self.rp_id.len() + self.origin.len() + proof_bytes.len() + TAB_VOUCHER_BINDING_LEN + 1,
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
        out.extend_from_slice(&self.pool.pq_key_id);
        put_bytes(&mut out, &proof_bytes);
        match &self.voucher {
            None => out.push(0),
            Some(v) => {
                out.push(1);
                out.extend_from_slice(&v.encode());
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
        scope.check_live(epoch)?;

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
        let pq_key_id = take_fixed::<32>(&mut rest, "pool.pq_key_id")?;
        if pq_key_id == [0u8; 32] {
            return Err(err("pool.pq_key_id must be non-zero"));
        }
        let pool = PoolStatement {
            depth,
            pool_id,
            pool_root,
            channel_pda,
            ticket_nonce,
            chan_nym,
            nullifier,
            pq_key_id,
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
                let raw = take_fixed::<TAB_VOUCHER_BINDING_LEN>(&mut rest, "tab_voucher")?;
                let binding = TabVoucherBinding::decode(&raw)
                    .ok_or_else(|| err("invalid DVCH0001 DRGTAB01 voucher binding"))?;
                scope.admits_tab_voucher(epoch, &binding)?;
                Some(binding)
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
    /// `(expected_depth, expected_pool_id)` and verify any attached `184`-byte `DVCH0001`
    /// [`TabVoucherBinding`] against `scope` and `dregg-tab` (`H^{tick}(preimage) == pay_root`).
    pub fn verify(
        &self,
        expected_depth: usize,
        expected_pool_id: &[u8; 32],
    ) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        self.verify_statement(expected_depth, expected_pool_id, self.statement())
    }

    /// Verify the pool statement and proof in a verifier-pinned deployment.
    pub fn verify_in(
        &self,
        expected_depth: usize,
        expected_pool_id: &[u8; 32],
        deployment: &DelegationDeployment,
    ) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        self.verify_statement(expected_depth, expected_pool_id, self.statement_in(deployment))
    }

    fn verify_statement(
        &self,
        expected_depth: usize,
        expected_pool_id: &[u8; 32],
        stmt: Statement,
    ) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        self.scope.check_live(self.epoch)?;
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
        if self.pool.chan_nym == [0u8; 32]
            || self.pool.nullifier == [0u8; 32]
            || self.pool.pq_key_id == [0u8; 32]
        {
            return Err(PasskeyError::Rejected {
                coprocessor: "pool-statement",
                reason: "pool.chan_nym, pool.nullifier, and pool.pq_key_id must be non-zero".into(),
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
        let sys = ZkPasskeySystem::new_pool(&stmt, expected_depth)?;
        sys.verify_pool_spine_with_profile(&stmt, &self.pool, self.profile, &self.proof)?;
        match &self.voucher {
            None => Ok(None),
            Some(v) => {
                self.scope.admits_tab_voucher(self.epoch, v)?;
                v.verify_payword()?;
                Ok(Some(*v))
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

    pub fn verify(
        &self,
        expected_pool: Option<(usize, &[u8; 32])>,
    ) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        match self {
            Self::Pinned(b) => b.verify(),
            Self::AnonPool(b) => {
                let Some((depth, pool_id)) = expected_pool else {
                    return Err(PasskeyError::Rejected {
                        coprocessor: "pool-statement",
                        reason: "anonymous-pool bundle requires pinned (expected_depth, expected_pool_id)".into(),
                    });
                };
                b.verify(depth, pool_id)
            }
        }
    }

    /// Verify either bundle form in a verifier-pinned deployment.
    pub fn verify_in(
        &self,
        expected_pool: Option<(usize, &[u8; 32])>,
        deployment: &DelegationDeployment,
    ) -> Result<Option<TabVoucherBinding>, PasskeyError> {
        match self {
            Self::Pinned(b) => b.verify_in(deployment),
            Self::AnonPool(b) => {
                let Some((depth, pool_id)) = expected_pool else {
                    return Err(PasskeyError::Rejected {
                        coprocessor: "pool-statement",
                        reason: "anonymous-pool bundle requires pinned (expected_depth, expected_pool_id)".into(),
                    });
                };
                b.verify_in(depth, pool_id, deployment)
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
    fn tab_voucher_binding_roundtrip_payword_verify_and_domain_guard() {
        let tab_id = [0xC4; 32];
        let allowance_id = [0xA1; 32];
        let chain_id = drgtab_chain_id(&tab_id, &allowance_id, &[0xB2; 32], &[0xC3; 32], &[0xD4; 32]);
        let (mut payer, pay_root) =
            StackTabPayer::new(tab_id, allowance_id, chain_id, 40, [0x77; 32]).unwrap();
        let frame = payer.issue_tick(7).unwrap();
        let binding = TabVoucherBinding {
            voucher: TabTickVoucher {
                tab_id: frame.tab_id,
                allowance_id: frame.allowance_id,
                tick: frame.tick,
                preimage: frame.preimage,
            },
            chain_id,
            pay_root,
            max_ticks: 40,
            unit_price: 2_500,
        };
        let enc = binding.encode();
        assert_eq!(enc.len(), TAB_VOUCHER_BINDING_LEN);
        assert_eq!(&enc[..8], &TAB_VOUCHER_WIRE_MAGIC);
        assert_eq!(TabVoucherBinding::decode(&enc), Some(binding));
        assert!(TabVoucherBinding::decode(&enc[..TAB_VOUCHER_BINDING_LEN - 1]).is_none());
        let mut wrong_magic = enc;
        wrong_magic[0] ^= 1;
        assert!(TabVoucherBinding::decode(&wrong_magic).is_none());
        assert_eq!(binding.max_spend(), Some(100_000));
        assert_eq!(binding.accrued_fee(), Some(17_500));
        binding.verify_payword().unwrap();

        let mut bad_preimage = binding;
        bad_preimage.voucher.preimage[0] ^= 1;
        assert!(bad_preimage.verify_payword().is_err());

        let mut wrong_chain = binding;
        wrong_chain.chain_id[0] ^= 1;
        assert!(wrong_chain.verify_payword().is_err());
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
    fn deployment_challenge_binds_program_genesis_and_all_scope_fields() {
        let pk = [0x11; 32];
        let scope = sample_scope();
        let deployment = DelegationDeployment::new([0xA1; 32], [0xB2; 32]);
        let base = delegation_challenge_in(&deployment, &pk, 7, &scope);
        assert_ne!(base, delegation_challenge(&pk, 7, &scope));
        assert_ne!(
            base,
            delegation_challenge_in(&DelegationDeployment::new([0xA2; 32], [0xB2; 32]), &pk, 7, &scope)
        );
        assert_ne!(
            base,
            delegation_challenge_in(&DelegationDeployment::new([0xA1; 32], [0xB3; 32]), &pk, 7, &scope)
        );
        assert_ne!(base, delegation_challenge_in(&deployment, &[0x12; 32], 7, &scope));
        assert_ne!(base, delegation_challenge_in(&deployment, &pk, 8, &scope));
        assert_ne!(
            base,
            delegation_challenge_in(&deployment, &pk, 7, &ChannelDelegationScope { channel_id: [0xC5; 32], ..scope })
        );
        assert_ne!(
            base,
            delegation_challenge_in(&deployment, &pk, 7, &ChannelDelegationScope { spend_cap: 100_001, ..scope })
        );
        assert_ne!(
            base,
            delegation_challenge_in(&deployment, &pk, 7, &ChannelDelegationScope { expiry_epoch: 13, ..scope })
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
    fn the_scope_grant_decides_liveness_channel_and_cap_as_the_lean_states() {
        let scope = sample_scope();
        assert!(scope.check_live(12).is_ok());
        assert!(scope.check_live(13).is_err());
        assert!(ChannelDelegationScope { channel_id: [0; 32], ..scope }.check_live(1).is_err());

        let allowance_id = [0xA1; 32];
        let chain_id = drgtab_chain_id(&scope.channel_id, &allowance_id, &[0xB2; 32], &[0xC3; 32], &[0xD4; 32]);
        let (mut payer, pay_root) =
            StackTabPayer::new(scope.channel_id, allowance_id, chain_id, 40, [0x77; 32]).unwrap();
        let frame = payer.issue_tick(3).unwrap();
        let good_voucher = TabVoucherBinding {
            voucher: TabTickVoucher {
                tab_id: frame.tab_id,
                allowance_id: frame.allowance_id,
                tick: frame.tick,
                preimage: frame.preimage,
            },
            chain_id,
            pay_root,
            max_ticks: 40,
            unit_price: 2_500, // 40 * 2_500 = 100_000 == scope.spend_cap
        };
        assert!(scope.admits_tab_voucher(12, &good_voucher).is_ok());
        // The expiry is inclusive: live at `expiry_epoch`, not after.
        assert!(scope.admits_tab_voucher(13, &good_voucher).is_err());

        let mut wrong_tab = good_voucher;
        wrong_tab.voucher.tab_id = [0xC5; 32];
        assert!(scope.admits_tab_voucher(12, &wrong_tab).is_err());

        let over_cap = TabVoucherBinding { unit_price: 2_501, ..good_voucher };
        assert!(scope.admits_tab_voucher(12, &over_cap).is_err());

        // `admitsSpend_iff` on the linked decision, at the edges of each clause.
        let tab = scope.channel_id;
        assert!(scope.admits_spend(12, &tab, 100_000));
        assert!(scope.admits_spend(0, &tab, 0));
        assert!(!scope.admits_spend(12, &tab, 100_001));
        assert!(!scope.admits_spend(13, &tab, 1));
        assert!(!scope.admits_spend(12, &[0xC5; 32], 1));
        assert!(!scope.admits_spend(u64::MAX, &tab, 1));
    }

    #[test]
    fn the_grant_a_scope_states_is_the_lean_grant() {
        let scope = sample_scope();
        let (qx, qy) = ([0x33; 32], [0x44; 32]);
        let root = passkey_principal(&qx, &qy);
        let holder = channel_key_principal(&[0x11; 32]);
        assert_ne!(root, holder);
        let g = scope.grant(root, holder);
        assert_eq!(g.scope, scope.object_scope());
        assert!(g.scope.covers(channel_target(&scope.channel_id)));
        assert!(!g.scope.covers(channel_target(&[0xC5; 32])));
        for k in 0..32 {
            let mut near = scope.channel_id;
            near[k] ^= 1;
            assert!(!g.scope.covers(channel_target(&near)), "escrow byte {k}");
        }
        assert!(g.permits(SPEND_OP) && !g.permits(SPEND_OP + 1));
        assert_eq!((g.offset, g.cap, g.expiry_era), (0, scope.spend_cap, scope.expiry_epoch));
        assert!(g.live(12) && !g.live(13));
        // A custody root's own grant of [0, ceiling): the channel's attenuates it exactly when
        // `spend_cap <= ceiling` (`grant_attenuates_custody_iff`).
        let custody = |ceiling| custody_grant(root, ceiling);
        assert!(g.attenuates(&custody(100_000)));
        assert!(!g.attenuates(&custody(99_999)));
    }
}
