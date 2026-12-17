//! `DRGTAB01` post-quantum `PayWord` inference-tab tick release (`TAG_RELEASE_TAB_TICK = 4`) and
//! `OPEN_PQ_TAB` / `OPEN_ANON_POOL_TAB` term authorization, backed directly by [`dregg_tab`] and
//! [`dreggference_wire::tab_escrow`].
//!
//! An agent that streams many delay-tolerant prompts to one bonded worker pays
//! through a `DRGTAB01` post-quantum PayWord escrow: after each verified
//! response it asks the broker to release the next `108 B` `DTIK0001` PayWord
//! preimage (`H^{max_ticks - tick}(pay_seed)`). The agent never sees `pay_seed`
//! (which would let a prompt-injected agent drain the entire escrow in one tick).
//! This module is the closed grammar and the stateful policy under which the
//! broker releases each tick preimage and validates escrow-opening terms.
//!
//! # Action grammar
//!
//! Canonical dCBOR (RFC 8949 §4.2), exactly this 7-element array and nothing else:
//!
//! ```text
//! [4, tab_id: bstr .size 32, tick: uint (u32), delta_ticks: uint (u32),
//!  cum_fee: uint (u64), delta_fee: uint (u64), settled_freivalds_ok: 0 / 1]
//! ```
//!
//! The fixed-width 32-byte `tab_id` byte string keeps this grammar strictly
//! disjoint from [`crate::DcborTreeAut`], which refuses every byte string, so
//! neither vault signer accepts the other's actions.
//!
//! # Released payment frame (`dregg-tab` `DTIK0001`, `108 B`)
//!
//! ```text
//! "DTIK0001" || tab_id (32) || allowance_id (32) || tick (u32 LE) || preimage (32)
//! ```
//!
//! Zero per-tick Ed25519 signatures: the worker checks `H^{delta}(preimage)` in
//! `dregg-tab` (`TabTickVerifier`) and settles checkpoints on chain via
//! `CLAIM_PQ_TAB_TICKS` (`sol_keccak256`).
//!
//! # What the policy bounds, and what it does not
//!
//! `settled_freivalds_ok` is the caller's own statement that it checked the
//! response. The broker holds no weights or masks and cannot check it: the
//! flag stops an honest client from paying for a response it has not settled,
//! and nothing more. Against a hostile caller the bounds are the monotonic
//! tick counter, the `max_ticks` chain length, the `MAX_TICK_STEP` step cap,
//! exact `delta_ticks * unit_price` and cumulative-fee accounting, the
//! per-prompt cap, the deposit cap, the sliding-window velocity cap, and the policy's
//! `expiry_epoch` on the broker's clock ([`custody_epoch`]): past it, no tab opens and no tick
//! is released until the owner authorizes a later policy.
//!
//! # Settlement domain
//!
//! A policy names one deployment by [`settle_dom`] (program id and cluster genesis hash). The
//! signature covers it, an update cannot change it, an open for another deployment is refused,
//! and the broker derives the PayWord seed under it.

pub use dregg_tab::{
    TabTickFrame, TabTickVerifier, TabTickVoucher, TabVoucherError, MAX_ALLOWANCE_TICKS,
    TAB_TICK_WIRE_BYTES, TAB_TICK_WIRE_MAGIC, TAB_VOUCHER_WIRE_BYTES, TAB_VOUCHER_WIRE_MAGIC,
};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::receipt::sha256;
pub use dreggference_wire::tab_escrow::{
    pool_tab_nonce, tab_chain_id, OpenPqTabArgs, PoolTabTerms, TabEscrow, TabEscrowError,
    CHAIN_ID_DOMAIN, MAX_CLAIM_STEP_TICKS, MIN_CLAIM_GRACE_SLOTS, POOL_NONCE_DOMAIN, PQ_TAB_DISC,
};
use dsig_field::dcbor::{self, Cbor};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use thiserror::Error;

/// Action tag for releasing a `DRGTAB01` (`DTIK0001`) PayWord tick preimage.
pub const TAG_RELEASE_TAB_TICK: u8 = 4;
/// Longest canonical dCBOR encoding of a [`TabTickRelease`] action (every
/// integer at its widest: `1 + 1 + 34 + 5 + 5 + 9 + 9 + 1 = 65 B`).
pub const MAX_TAB_ACTION_DCBOR_BYTES: usize = 65;
/// Domain of the owner's signature over a [`ChannelPolicy`]. `v2` is the `320 B` layout that
/// carries `settle_dom` and `expiry_epoch`; a `v1` (`280 B`) policy does not decode.
pub const CHANNEL_POLICY_SIGN_DOMAIN: &str = "keygate-solana-policy/drgtab-policy/v2";
/// Canonical encoded length of a [`ChannelPolicy`] (`8 * 32 + 7 * 8 + 2 * 4 = 320 B`).
pub const CHANNEL_POLICY_LEN: usize = 8 * 32 + 7 * 8 + 2 * 4;
/// Canonical encoded length of a [`SignedChannelPolicy`] (`320 + 64 = 384 B`).
pub const SIGNED_CHANNEL_POLICY_LEN: usize = CHANNEL_POLICY_LEN + 64;
/// Domain of [`settle_dom`].
pub const SETTLE_DOM_DOMAIN: &[u8] = b"keygate-solana-policy/drgtab-settle-dom/v1";
/// Length of one custody epoch on the broker's clock: one UTC day.
pub const CUSTODY_EPOCH_SECS: u64 = 86_400;
/// `expiry_epoch` of a policy its owner signed with no expiry.
pub const NO_EXPIRY_EPOCH: u64 = u64::MAX;

/// The custody epoch a Unix time falls in. `ChannelPolicy::expiry_epoch` and the `expiry_epoch`
/// of a `DRGDEL02` delegation scope are counted in these.
#[inline]
pub const fn custody_epoch(unix_s: u64) -> u64 {
    unix_s / CUSTODY_EPOCH_SECS
}

/// The settlement domain of one deployment of the tab program:
/// `SHA-256("keygate-solana-policy/drgtab-settle-dom/v1" || program_id || genesis_hash)`.
/// `genesis_hash` names the cluster, so the same program id on a test cluster and on mainnet
/// gives two domains.
pub fn settle_dom(program_id: &[u8; 32], genesis_hash: &[u8; 32]) -> [u8; 32] {
    sha256(&[SETTLE_DOM_DOMAIN, program_id, genesis_hash])
}
/// Longest velocity window an owner can ask for (one year).
pub const MAX_WINDOW_SECS: u64 = 366 * 24 * 60 * 60;
/// Largest forward jump of `tick` in one release, pinned to `DRGTAB01`'s on-chain
/// `MAX_CLAIM_STEP_TICKS` (`4,096`) so one release never jumps past a single
/// on-chain `CLAIM_PQ_TAB_TICKS` checkpoint.
pub const MAX_TICK_STEP: u32 = MAX_CLAIM_STEP_TICKS;
/// The velocity window is kept as this many buckets, which bounds the ledger.
const WINDOW_BUCKETS: u64 = 64;
/// Most buckets that can overlap one window.
pub const MAX_WINDOW_ENTRIES: usize = WINDOW_BUCKETS as usize + 2;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ChannelError {
    #[error("tab action exceeds {MAX_TAB_ACTION_DCBOR_BYTES} bytes")]
    PayloadTooLarge,
    #[error("malformed or non-canonical dCBOR encoding")]
    InvalidDcbor,
    #[error("not a tab-tick release action: {0}")]
    Grammar(&'static str),
    #[error("invalid tab policy: {0}")]
    InvalidPolicy(&'static str),
    #[error("invalid owner Ed25519 signature on tab policy")]
    InvalidOwnerSignature,
    #[error("policy update must strictly increase policy_version (got {got}, current {current})")]
    StalePolicyVersion { got: u64, current: u64 },
    #[error("policy update changed immutable tab identity or DRGTAB01 escrow terms")]
    PolicyIdentityMismatch,
    #[error("action names a different DRGTAB01 tab")]
    ChannelMismatch,
    #[error("response is not settled (settled_freivalds_ok = false); refusing to release tick")]
    UnsettledResponse,
    #[error("tick must advance: got {got}, last released {last}")]
    TickNotAdvanced { got: u32, last: u32 },
    #[error("tick {got} exceeds DRGTAB01 max_ticks {max_ticks}")]
    TickExceedsMax { got: u32, max_ticks: u32 },
    #[error("tick jump too large: got {got}, last released {last} (step limit {MAX_TICK_STEP})")]
    TickStepTooLarge { got: u32, last: u32 },
    #[error("delta_ticks must equal {expected}, got {got}")]
    DeltaTicksMismatch { got: u32, expected: u32 },
    #[error("delta_fee must equal delta_ticks * unit_price ({expected}), got {got}")]
    DeltaFeeMismatch { got: u64, expected: u64 },
    #[error("per-prompt fee cap exceeded: {delta_fee} > {max_fee}")]
    PerPromptFeeExceeded { delta_fee: u64, max_fee: u64 },
    #[error("cumulative fee must equal {last} + {delta_fee}, got {got}")]
    CumulativeFeeMismatch { got: u64, last: u64, delta_fee: u64 },
    #[error("cumulative fee {cum_fee} exceeds the deposit cap {deposit_cap}")]
    DepositCapExceeded { cum_fee: u64, deposit_cap: u64 },
    #[error("spend velocity cap exceeded: {projected} > {cap} over {window_secs} s")]
    VelocityExceeded {
        projected: u64,
        cap: u64,
        window_secs: u64,
    },
    #[error("DRGTAB01 open terms rejected: {0}")]
    InvalidTabOpen(&'static str),
    #[error("tab policy expired: custody epoch {current_epoch} is past expiry_epoch {expiry_epoch}")]
    PolicyExpired { current_epoch: u64, expiry_epoch: u64 },
    #[error("tab policy is bound to another settlement domain (program and cluster)")]
    SettlementDomainMismatch,
    #[error("arithmetic overflow in tab accounting")]
    ArithmeticOverflow,
    #[error("prepared release is stale; the tab moved on")]
    StalePrepared,
    #[error("invalid tab ledger: {0}")]
    InvalidLedger(&'static str),
}

/// The one thing a tab caller can ask for: release the `DTIK0001` PayWord preimage at `tick`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabTickRelease {
    pub tab_id: [u8; 32],
    pub tick: u32,
    pub delta_ticks: u32,
    pub cum_fee: u64,
    pub delta_fee: u64,
    pub settled_freivalds_ok: bool,
}

impl TabTickRelease {
    pub fn to_dcbor_bytes(&self) -> Vec<u8> {
        dcbor::encode_to_vec(&Cbor::Array(vec![
            Cbor::Uint(u64::from(TAG_RELEASE_TAB_TICK)),
            Cbor::Bytes(self.tab_id.to_vec()),
            Cbor::Uint(u64::from(self.tick)),
            Cbor::Uint(u64::from(self.delta_ticks)),
            Cbor::Uint(self.cum_fee),
            Cbor::Uint(self.delta_fee),
            Cbor::Uint(u64::from(self.settled_freivalds_ok)),
        ]))
    }

    /// Strict decoding: canonical dCBOR of exactly the documented 7-element shape.
    pub fn from_dcbor_bytes(bytes: &[u8]) -> Result<Self, ChannelError> {
        if bytes.len() > MAX_TAB_ACTION_DCBOR_BYTES {
            return Err(ChannelError::PayloadTooLarge);
        }
        let Cbor::Array(items) = dcbor::decode(bytes).ok_or(ChannelError::InvalidDcbor)? else {
            return Err(ChannelError::Grammar("root is not an array"));
        };
        let [tag, tab_id, tick, delta_ticks, cum_fee, delta_fee, ok] = items.as_slice() else {
            return Err(ChannelError::Grammar("arity is not 7"));
        };
        if *tag != Cbor::Uint(u64::from(TAG_RELEASE_TAB_TICK)) {
            return Err(ChannelError::Grammar("tag is not 4"));
        }
        let uint = |node: &Cbor| match node {
            Cbor::Uint(v) => Ok(*v),
            _ => Err(ChannelError::Grammar("expected an unsigned integer")),
        };
        let uint32 = |node: &Cbor| {
            u32::try_from(uint(node)?).map_err(|_| ChannelError::Grammar("u32 integer overflow"))
        };
        let digest = |node: &Cbor| match node {
            Cbor::Bytes(b) => <[u8; 32]>::try_from(b.as_slice())
                .map_err(|_| ChannelError::Grammar("byte string is not 32 bytes")),
            _ => Err(ChannelError::Grammar("expected a 32-byte string")),
        };
        Ok(Self {
            tab_id: digest(tab_id)?,
            tick: uint32(tick)?,
            delta_ticks: uint32(delta_ticks)?,
            cum_fee: uint(cum_fee)?,
            delta_fee: uint(delta_fee)?,
            settled_freivalds_ok: match uint(ok)? {
                0 => false,
                1 => true,
                _ => return Err(ChannelError::Grammar("flag is not 0 or 1")),
            },
        })
    }
}

/// Owner-authored spend/velocity policy pinned to one `DRGTAB01` post-quantum PayWord escrow.
/// Fees are in the escrow's payment mint's atomic units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelPolicy {
    /// On-chain `DRGTAB01` escrow PDA (`tab_id`, `["pqtab", payer, nonce]`).
    pub channel_id: [u8; 32],
    /// `DRGTAB01` `allowance_id` carried in every `DTIK0001` frame: the channel's `chan_nym` for a
    /// passkey-enrolled channel, or the spent pool note's `nullifier` for an anonymous pool tab.
    pub allowance_id: [u8; 32],
    /// `DRGTAB01` PayWord domain `SHA256("DRGTAB/CHAIN/v1" || tab_id || allowance_id || payer_pq_root || worker || worker_ed448_id)`.
    pub chain_id: [u8; 32],
    /// [`settle_dom`] of the one deployment (program and cluster) this policy spends on. The
    /// broker's PayWord seed is derived under it, so ticks released for one deployment are not
    /// preimages of the chain a twin deployment's escrow commits to.
    pub settle_dom: [u8; 32],
    /// Committed `DRGTAB01` PayWord root `H^{max_ticks}(pay_seed)`, checked against the broker's
    /// derived seed on install and boot.
    pub pay_root: [u8; 32],
    /// Selects the broker-held authority and PayWord seed derivation slot.
    pub key_id: [u8; 32],
    pub owner_pubkey: [u8; 32],
    /// Public key of the broker-held tab authority for `key_id` (committed in `DRGDEL02` challenges).
    pub broker_pubkey: [u8; 32],
    pub policy_version: u64,
    /// Last [`custody_epoch`] in which this policy opens a tab or releases a tick
    /// ([`NO_EXPIRY_EPOCH`] for none). For a passkey or pool enrollment it is the `expiry_epoch`
    /// of the delegation scope the owner's two custody legs signed.
    pub expiry_epoch: u64,
    /// `DRGTAB01` PayWord chain length (`1..=MAX_ALLOWANCE_TICKS`).
    pub max_ticks: u32,
    /// Atomic units of the payment mint per tick (`> 0`).
    pub unit_price: u64,
    /// Ceiling on cumulative fees released by the broker (may attenuate below `max_ticks * unit_price`).
    pub deposit_cap: u64,
    pub max_fee_per_prompt: u64,
    pub window_secs: u64,
    /// Ceiling on fees newly released within any `window_secs`.
    pub window_fee_cap: u64,
    /// The one peer uid that may ask for PayWord ticks on this tab.
    pub agent_uid: u32,
}

impl ChannelPolicy {
    /// Full escrow deposit `max_ticks * unit_price` committed by `pay_root`.
    #[inline]
    pub const fn escrow_deposit(&self) -> Option<u64> {
        (self.max_ticks as u64).checked_mul(self.unit_price)
    }

    pub fn validate(&self) -> Result<(), ChannelError> {
        if self.channel_id == [0; 32] {
            return Err(ChannelError::InvalidPolicy("zero tab_id / channel_id"));
        }
        if self.allowance_id == [0; 32] || self.chain_id == [0; 32] || self.pay_root == [0; 32] {
            return Err(ChannelError::InvalidPolicy(
                "zero allowance_id, chain_id, or pay_root",
            ));
        }
        if self.settle_dom == [0; 32] {
            return Err(ChannelError::InvalidPolicy("zero settle_dom"));
        }
        if self.owner_pubkey == [0; 32] || self.broker_pubkey == [0; 32] {
            return Err(ChannelError::InvalidPolicy("zero owner or broker pubkey"));
        }
        if self.policy_version == 0 {
            return Err(ChannelError::InvalidPolicy("policy_version must be >= 1"));
        }
        if self.max_ticks == 0 || self.max_ticks > MAX_ALLOWANCE_TICKS {
            return Err(ChannelError::InvalidPolicy("max_ticks out of range"));
        }
        if self.unit_price == 0 {
            return Err(ChannelError::InvalidPolicy("unit_price must be >= 1"));
        }
        if self.escrow_deposit().is_none() {
            return Err(ChannelError::InvalidPolicy("max_ticks * unit_price overflow"));
        }
        if self.window_secs == 0 || self.window_secs > MAX_WINDOW_SECS {
            return Err(ChannelError::InvalidPolicy("window_secs out of range"));
        }
        Ok(())
    }

    /// Refuse once the custody clock has passed `expiry_epoch`: the Authmesh grant the policy
    /// installs is live at `current_epoch` (`live64`).
    pub fn check_not_expired(&self, current_epoch: u64) -> Result<(), ChannelError> {
        if !dregg_authmesh::word::live(current_epoch, self.expiry_epoch) {
            return Err(ChannelError::PolicyExpired {
                current_epoch,
                expiry_epoch: self.expiry_epoch,
            });
        }
        Ok(())
    }

    /// Authorize an on-chain `OPEN_PQ_TAB` body against this policy, enforcing exact `DRGTAB01`
    /// term binding (`allowance_id`, `pay_root`, `max_ticks`, `unit_price`, derived `chain_id`),
    /// `OpenPqTabArgs::validate`, and `deposit <= self.deposit_cap`. `target_settle_dom` is the
    /// [`settle_dom`] of the deployment the instruction is being built for, and `current_epoch`
    /// the caller's [`custody_epoch`]: a policy for another deployment, or an expired one,
    /// authorizes nothing.
    pub fn authorize_open_pq_tab(
        &self,
        worker: &[u8; 32],
        args: &OpenPqTabArgs,
        now_slot: u64,
        payment_mint: &[u8; 32],
        target_settle_dom: &[u8; 32],
        current_epoch: u64,
    ) -> Result<u64, ChannelError> {
        self.validate()?;
        if *target_settle_dom != self.settle_dom {
            return Err(ChannelError::SettlementDomainMismatch);
        }
        self.check_not_expired(current_epoch)?;
        let deposit = args
            .validate(now_slot, payment_mint)
            .map_err(|_| ChannelError::InvalidTabOpen("OpenPqTabArgs failed DRGTAB01 validation"))?;
        if args.allowance_id != self.allowance_id {
            return Err(ChannelError::InvalidTabOpen("allowance_id mismatch"));
        }
        if args.pay_root != self.pay_root {
            return Err(ChannelError::InvalidTabOpen("pay_root mismatch"));
        }
        if args.max_ticks != self.max_ticks {
            return Err(ChannelError::InvalidTabOpen("max_ticks mismatch"));
        }
        if args.unit_price != self.unit_price {
            return Err(ChannelError::InvalidTabOpen("unit_price mismatch"));
        }
        let expected_chain = tab_chain_id(
            sha256,
            &self.channel_id,
            &args.allowance_id,
            &args.payer_pq_root,
            worker,
            &args.worker_ed448_id,
        );
        if expected_chain != self.chain_id {
            return Err(ChannelError::InvalidTabOpen("derived DRGTAB01 chain_id mismatch"));
        }
        // The tab's whole deposit is a charge on the grant's slice `[0, deposit_cap)`.
        if !dregg_authmesh::Meter::default().charge_within(self.deposit_cap, deposit) {
            return Err(ChannelError::DepositCapExceeded {
                cum_fee: deposit,
                deposit_cap: self.deposit_cap,
            });
        }
        Ok(deposit)
    }

    /// Authorize compact `OPEN_ANON_POOL_TAB` [`PoolTabTerms`] against this policy: expands the
    /// terms via [`PoolTabTerms::expand`] (binding `allowance_id = nullifier`, `unit_price =
    /// denomination / max_ticks`, and `nonce = pool_tab_nonce`), validates `OpenPqTabArgs` under
    /// native SOL, and checks exact policy + spend-cap conformance.
    #[allow(clippy::too_many_arguments)]
    pub fn authorize_open_anon_pool_tab(
        &self,
        worker: &[u8; 32],
        worker_ed448_id: &[u8; 32],
        refund_owner: &[u8; 32],
        denomination: u64,
        nullifier: &[u8; 32],
        terms: &PoolTabTerms,
        now_slot: u64,
        target_settle_dom: &[u8; 32],
        current_epoch: u64,
    ) -> Result<OpenPqTabArgs, ChannelError> {
        let expanded = terms
            .expand(sha256, denomination, nullifier, worker_ed448_id, refund_owner)
            .ok_or(ChannelError::InvalidTabOpen(
                "PoolTabTerms max_ticks does not divide pool denomination",
            ))?;
        self.authorize_open_pq_tab(
            worker,
            &expanded,
            now_slot,
            &NATIVE_SOL_MINT,
            target_settle_dom,
            current_epoch,
        )?;
        Ok(expanded)
    }

    pub fn to_canonical_bytes(&self) -> [u8; CHANNEL_POLICY_LEN] {
        let mut out = [0u8; CHANNEL_POLICY_LEN];
        out[0..32].copy_from_slice(&self.channel_id);
        out[32..64].copy_from_slice(&self.allowance_id);
        out[64..96].copy_from_slice(&self.chain_id);
        out[96..128].copy_from_slice(&self.settle_dom);
        out[128..160].copy_from_slice(&self.pay_root);
        out[160..192].copy_from_slice(&self.key_id);
        out[192..224].copy_from_slice(&self.owner_pubkey);
        out[224..256].copy_from_slice(&self.broker_pubkey);
        out[256..264].copy_from_slice(&self.policy_version.to_le_bytes());
        out[264..272].copy_from_slice(&self.expiry_epoch.to_le_bytes());
        out[272..276].copy_from_slice(&self.max_ticks.to_le_bytes());
        out[276..284].copy_from_slice(&self.unit_price.to_le_bytes());
        out[284..292].copy_from_slice(&self.deposit_cap.to_le_bytes());
        out[292..300].copy_from_slice(&self.max_fee_per_prompt.to_le_bytes());
        out[300..308].copy_from_slice(&self.window_secs.to_le_bytes());
        out[308..316].copy_from_slice(&self.window_fee_cap.to_le_bytes());
        out[316..320].copy_from_slice(&self.agent_uid.to_le_bytes());
        out
    }

    pub fn from_canonical_bytes(bytes: &[u8; CHANNEL_POLICY_LEN]) -> Self {
        let key = |at: usize| <[u8; 32]>::try_from(&bytes[at..at + 32]).expect("32");
        let word =
            |at: usize| u64::from_le_bytes(<[u8; 8]>::try_from(&bytes[at..at + 8]).expect("8"));
        let half =
            |at: usize| u32::from_le_bytes(<[u8; 4]>::try_from(&bytes[at..at + 4]).expect("4"));
        Self {
            channel_id: key(0),
            allowance_id: key(32),
            chain_id: key(64),
            settle_dom: key(96),
            pay_root: key(128),
            key_id: key(160),
            owner_pubkey: key(192),
            broker_pubkey: key(224),
            policy_version: word(256),
            expiry_epoch: word(264),
            max_ticks: half(272),
            unit_price: word(276),
            deposit_cap: word(284),
            max_fee_per_prompt: word(292),
            window_secs: word(300),
            window_fee_cap: word(308),
            agent_uid: half(316),
        }
    }

    pub fn signing_digest(&self) -> [u8; 32] {
        blake3::derive_key(CHANNEL_POLICY_SIGN_DOMAIN, &self.to_canonical_bytes())
    }
}

/// A [`ChannelPolicy`] under its owner's Ed25519 signature (or broker-derived custody-root key
/// after conjunctive WebAuthn passkey + post-quantum `Baggy` verification).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedChannelPolicy {
    pub policy: ChannelPolicy,
    pub owner_signature: [u8; 64],
}

impl SignedChannelPolicy {
    pub fn sign(policy: ChannelPolicy, owner: &Ed25519KeyPair) -> Result<Self, ChannelError> {
        policy.validate()?;
        if owner.public_key().as_ref() != policy.owner_pubkey.as_slice() {
            return Err(ChannelError::InvalidOwnerSignature);
        }
        let owner_signature = owner
            .sign(&policy.signing_digest())
            .as_ref()
            .try_into()
            .map_err(|_| ChannelError::InvalidOwnerSignature)?;
        Ok(Self {
            policy,
            owner_signature,
        })
    }

    pub fn verify(&self) -> Result<(), ChannelError> {
        self.policy.validate()?;
        signature::UnparsedPublicKey::new(&signature::ED25519, &self.policy.owner_pubkey)
            .verify(&self.policy.signing_digest(), &self.owner_signature)
            .map_err(|_| ChannelError::InvalidOwnerSignature)
    }

    /// [`Self::verify`], and refuse a policy that is already expired at `now_unix_s`. The check
    /// a broker makes before it installs a policy or replaces one.
    pub fn verify_for_install(&self, now_unix_s: u64) -> Result<(), ChannelError> {
        self.verify()?;
        self.policy.check_not_expired(custody_epoch(now_unix_s))
    }

    pub fn to_bytes(&self) -> [u8; SIGNED_CHANNEL_POLICY_LEN] {
        let mut out = [0u8; SIGNED_CHANNEL_POLICY_LEN];
        out[..CHANNEL_POLICY_LEN].copy_from_slice(&self.policy.to_canonical_bytes());
        out[CHANNEL_POLICY_LEN..].copy_from_slice(&self.owner_signature);
        out
    }

    /// Decode and verify.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ChannelError> {
        let bytes: &[u8; SIGNED_CHANNEL_POLICY_LEN] = bytes
            .try_into()
            .map_err(|_| ChannelError::InvalidPolicy("wrong encoded length"))?;
        let signed = Self {
            policy: ChannelPolicy::from_canonical_bytes(
                bytes[..CHANNEL_POLICY_LEN].try_into().expect("policy"),
            ),
            owner_signature: bytes[CHANNEL_POLICY_LEN..].try_into().expect("64"),
        };
        signed.verify()?;
        Ok(signed)
    }
}

/// Everything the policy must remember between tick releases. The broker makes
/// it durable before releasing a PayWord preimage.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChannelLedger {
    pub last_tick: u32,
    pub last_cum_fee: u64,
    /// Latest time seen; the window never runs backwards from it.
    pub last_unix_s: u64,
    /// `(bucket start, fees released in the bucket)`, oldest first.
    pub window: Vec<(u64, u64)>,
}

impl ChannelLedger {
    pub fn validate(&self) -> Result<(), ChannelError> {
        if self.window.len() > MAX_WINDOW_ENTRIES {
            return Err(ChannelError::InvalidLedger("too many window entries"));
        }
        if self.window.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
            return Err(ChannelError::InvalidLedger("window entries out of order"));
        }
        Ok(())
    }
}

/// An admitted tick release and the ledger that results from releasing it.
#[derive(Clone, Debug)]
pub struct PreparedTabRelease {
    pub release: TabTickRelease,
    pub policy_version: u64,
    pub next: ChannelLedger,
    base_tick: u32,
    policy_hash: [u8; 32],
}

/// Deterministic stateful policy for one `DRGTAB01` PayWord tab. Time is an
/// argument; the broker supplies its own clock, never the caller's.
#[derive(Clone, Debug)]
pub struct ChannelPolicyEngine {
    signed: SignedChannelPolicy,
    ledger: ChannelLedger,
}

impl ChannelPolicyEngine {
    pub fn new(signed: SignedChannelPolicy, ledger: ChannelLedger) -> Result<Self, ChannelError> {
        signed.verify()?;
        ledger.validate()?;
        if ledger.last_tick > signed.policy.max_ticks {
            return Err(ChannelError::InvalidLedger(
                "ledger last_tick exceeds policy max_ticks",
            ));
        }
        Ok(Self { signed, ledger })
    }

    pub fn policy(&self) -> &ChannelPolicy {
        &self.signed.policy
    }

    pub fn signed_policy(&self) -> &SignedChannelPolicy {
        &self.signed
    }

    pub fn ledger(&self) -> &ChannelLedger {
        &self.ledger
    }

    /// Check that `next` may replace the current policy (keeping immutable `DRGTAB01` escrow
    /// identity & PayWord chain parameters fixed).
    pub fn check_update(&self, next: &SignedChannelPolicy) -> Result<(), ChannelError> {
        next.verify()?;
        let current = &self.signed.policy;
        if next.policy.channel_id != current.channel_id
            || next.policy.allowance_id != current.allowance_id
            || next.policy.chain_id != current.chain_id
            || next.policy.settle_dom != current.settle_dom
            || next.policy.pay_root != current.pay_root
            || next.policy.key_id != current.key_id
            || next.policy.owner_pubkey != current.owner_pubkey
            || next.policy.broker_pubkey != current.broker_pubkey
            || next.policy.max_ticks != current.max_ticks
            || next.policy.unit_price != current.unit_price
        {
            return Err(ChannelError::PolicyIdentityMismatch);
        }
        if next.policy.policy_version <= current.policy_version {
            return Err(ChannelError::StalePolicyVersion {
                got: next.policy.policy_version,
                current: current.policy_version,
            });
        }
        Ok(())
    }

    /// Replace the policy, keeping the ledger. Spend already recorded in the
    /// window is re-bucketed at its latest possible time, so changing
    /// `window_secs` never forgets it early.
    pub fn update_policy(&mut self, next: SignedChannelPolicy) -> Result<(), ChannelError> {
        self.check_update(&next)?;
        let old_width = bucket_width(self.signed.policy.window_secs);
        let new_width = bucket_width(next.policy.window_secs);
        if old_width != new_width {
            let now = self.ledger.last_unix_s;
            let oldest = now.saturating_sub(self.signed.policy.window_secs);
            let spent = self
                .ledger
                .window
                .iter()
                .filter(|&&(start, _)| start.saturating_add(old_width - 1) >= oldest)
                .try_fold(0u64, |sum, &(_, fee)| sum.checked_add(fee))
                .ok_or(ChannelError::ArithmeticOverflow)?;
            self.ledger.window = if spent == 0 {
                Vec::new()
            } else {
                vec![(now - now % new_width, spent)]
            };
        }
        self.signed = next;
        Ok(())
    }

    /// Admit `release` at time `now_unix_s` without changing anything. The policy's
    /// `expiry_epoch` is checked against the later of `now_unix_s` and the latest time the ledger
    /// has seen, so a clock that steps back does not revive an expired policy.
    pub fn prepare(
        &self,
        release: TabTickRelease,
        now_unix_s: u64,
    ) -> Result<PreparedTabRelease, ChannelError> {
        let policy = &self.signed.policy;
        let ledger = &self.ledger;
        if release.tab_id != policy.channel_id {
            return Err(ChannelError::ChannelMismatch);
        }
        policy.check_not_expired(custody_epoch(now_unix_s.max(ledger.last_unix_s)))?;
        if !release.settled_freivalds_ok {
            return Err(ChannelError::UnsettledResponse);
        }
        if release.tick <= ledger.last_tick {
            return Err(ChannelError::TickNotAdvanced {
                got: release.tick,
                last: ledger.last_tick,
            });
        }
        if release.tick > policy.max_ticks {
            return Err(ChannelError::TickExceedsMax {
                got: release.tick,
                max_ticks: policy.max_ticks,
            });
        }
        let delta_ticks = release.tick - ledger.last_tick;
        if release.delta_ticks != delta_ticks {
            return Err(ChannelError::DeltaTicksMismatch {
                got: release.delta_ticks,
                expected: delta_ticks,
            });
        }
        if delta_ticks > MAX_TICK_STEP {
            return Err(ChannelError::TickStepTooLarge {
                got: release.tick,
                last: ledger.last_tick,
            });
        }
        let expected_delta_fee = u64::from(delta_ticks)
            .checked_mul(policy.unit_price)
            .ok_or(ChannelError::ArithmeticOverflow)?;
        if release.delta_fee != expected_delta_fee {
            return Err(ChannelError::DeltaFeeMismatch {
                got: release.delta_fee,
                expected: expected_delta_fee,
            });
        }
        if release.delta_fee > policy.max_fee_per_prompt {
            return Err(ChannelError::PerPromptFeeExceeded {
                delta_fee: release.delta_fee,
                max_fee: policy.max_fee_per_prompt,
            });
        }
        let cum_fee = ledger
            .last_cum_fee
            .checked_add(release.delta_fee)
            .ok_or(ChannelError::ArithmeticOverflow)?;
        if release.cum_fee != cum_fee {
            return Err(ChannelError::CumulativeFeeMismatch {
                got: release.cum_fee,
                last: ledger.last_cum_fee,
                delta_fee: release.delta_fee,
            });
        }
        // The release is a charge on the grant's slice `[0, deposit_cap)` of which the ledger's
        // cumulative fee is used (`chargeFits64_iff`).
        if !dregg_authmesh::Meter::at(ledger.last_cum_fee)
            .charge_within(policy.deposit_cap, release.delta_fee)
        {
            return Err(ChannelError::DepositCapExceeded {
                cum_fee,
                deposit_cap: policy.deposit_cap,
            });
        }

        // A bucket counts while its last second is still inside the window,
        // so the sum can only overstate the spend of the true window.
        let now = now_unix_s.max(ledger.last_unix_s);
        let width = bucket_width(policy.window_secs);
        let oldest = now.saturating_sub(policy.window_secs);
        let mut window: Vec<(u64, u64)> = ledger
            .window
            .iter()
            .copied()
            .filter(|&(start, _)| start.saturating_add(width - 1) >= oldest)
            .collect();
        let projected = window
            .iter()
            .try_fold(release.delta_fee, |sum, &(_, fee)| sum.checked_add(fee))
            .ok_or(ChannelError::ArithmeticOverflow)?;
        if projected > policy.window_fee_cap {
            return Err(ChannelError::VelocityExceeded {
                projected,
                cap: policy.window_fee_cap,
                window_secs: policy.window_secs,
            });
        }
        if release.delta_fee > 0 {
            let start = now - now % width;
            match window.last_mut() {
                Some((last, fee)) if *last >= start => {
                    *fee = fee
                        .checked_add(release.delta_fee)
                        .ok_or(ChannelError::ArithmeticOverflow)?;
                }
                _ => window.push((start, release.delta_fee)),
            }
        }

        Ok(PreparedTabRelease {
            release,
            policy_version: policy.policy_version,
            next: ChannelLedger {
                last_tick: release.tick,
                last_cum_fee: cum_fee,
                last_unix_s: now,
                window,
            },
            base_tick: ledger.last_tick,
            policy_hash: policy.signing_digest(),
        })
    }

    /// Advance to a prepared ledger. Refused if the tab or policy moved
    /// since [`Self::prepare`].
    pub fn commit(&mut self, prepared: &PreparedTabRelease) -> Result<(), ChannelError> {
        if prepared.base_tick != self.ledger.last_tick
            || prepared.policy_hash != self.signed.policy.signing_digest()
        {
            return Err(ChannelError::StalePrepared);
        }
        self.ledger = prepared.next.clone();
        Ok(())
    }
}

fn bucket_width(window_secs: u64) -> u64 {
    window_secs.div_ceil(WINDOW_BUCKETS).max(1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AgentVaultAction, SchemaError};
    use dregg_tab::{keccak256_single_block, payword_input, CheckpointedTabPayer};
    use dreggference_wire::tab_escrow::ClaimPqTabArgs;

    const TAB: [u8; 32] = [0xC1; 32];
    const ALLOWANCE: [u8; 32] = [0xA1; 32];
    const WORKER: [u8; 32] = [0xD1; 32];
    const WORKER_ED448: [u8; 32] = [0xE1; 32];
    const PAYER_PQ_ROOT: [u8; 32] = [0xF1; 32];
    const T0: u64 = 1_800_000_000;
    const SETTLE: [u8; 32] = [0x5D; 32];
    const EPOCH0: u64 = custody_epoch(T0);

    fn owner() -> Ed25519KeyPair {
        Ed25519KeyPair::from_seed_unchecked(&[0x11; 32]).unwrap()
    }

    fn test_chain_id() -> [u8; 32] {
        tab_chain_id(
            sha256,
            &TAB,
            &ALLOWANCE,
            &PAYER_PQ_ROOT,
            &WORKER,
            &WORKER_ED448,
        )
    }

    fn policy() -> ChannelPolicy {
        let chain_id = test_chain_id();
        let (_, pay_root) =
            CheckpointedTabPayer::new(TAB, ALLOWANCE, chain_id, 10_000, [0x99; 32]).unwrap();
        ChannelPolicy {
            channel_id: TAB,
            allowance_id: ALLOWANCE,
            chain_id,
            settle_dom: SETTLE,
            pay_root,
            key_id: [0x0D; 32],
            owner_pubkey: owner().public_key().as_ref().try_into().unwrap(),
            broker_pubkey: [0x22; 32],
            policy_version: 1,
            expiry_epoch: NO_EXPIRY_EPOCH,
            max_ticks: 10_000,
            unit_price: 10,
            deposit_cap: 1_000,
            max_fee_per_prompt: 100,
            window_secs: 3_600,
            window_fee_cap: 250,
            agent_uid: 1000,
        }
    }

    fn engine_with(policy: ChannelPolicy, ledger: ChannelLedger) -> ChannelPolicyEngine {
        let signed = SignedChannelPolicy::sign(policy, &owner()).unwrap();
        ChannelPolicyEngine::new(signed, ledger).unwrap()
    }

    fn req(tick: u32, delta_ticks: u32, cum_fee: u64, delta_fee: u64) -> TabTickRelease {
        TabTickRelease {
            tab_id: TAB,
            tick,
            delta_ticks,
            cum_fee,
            delta_fee,
            settled_freivalds_ok: true,
        }
    }

    fn admit(
        engine: &mut ChannelPolicyEngine,
        release: TabTickRelease,
        now: u64,
    ) -> Result<(), ChannelError> {
        let prepared = engine.prepare(release, now)?;
        engine.commit(&prepared)
    }

    #[test]
    fn authorize_open_pq_tab_and_anon_pool_tab_settle_on_drgtab01_escrow() {
        let chain_id = test_chain_id();
        let (mut payer, pay_root) =
            CheckpointedTabPayer::new(TAB, ALLOWANCE, chain_id, 100, [0x77; 32]).unwrap();
        let mut pol = policy();
        pol.pay_root = pay_root;
        pol.max_ticks = 100;
        pol.unit_price = 10;
        pol.deposit_cap = 1_000;

        let args = OpenPqTabArgs {
            nonce: [7; 32],
            allowance_id: ALLOWANCE,
            pay_root,
            max_ticks: 100,
            unit_price: 10,
            expiry_slot: 5_000,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            payer_pq_root: PAYER_PQ_ROOT,
            worker_ed448_id: WORKER_ED448,
            model_id: 7,
            payment_decimals: 9,
        };
        assert_eq!(
            pol.authorize_open_pq_tab(&WORKER, &args, 100, &NATIVE_SOL_MINT, &SETTLE, EPOCH0),
            Ok(1_000)
        );
        // Tampered pay_root or excessive deposit fails closed.
        let bad_root = OpenPqTabArgs {
            pay_root: [0x55; 32],
            ..args
        };
        assert!(matches!(
            pol.authorize_open_pq_tab(&WORKER, &bad_root, 100, &NATIVE_SOL_MINT, &SETTLE, EPOCH0),
            Err(ChannelError::InvalidTabOpen(_))
        ));
        let tighter = ChannelPolicy {
            deposit_cap: 999,
            ..pol
        };
        assert!(matches!(
            tighter.authorize_open_pq_tab(&WORKER, &args, 100, &NATIVE_SOL_MINT, &SETTLE, EPOCH0),
            Err(ChannelError::DepositCapExceeded { .. })
        ));

        // PoolTabTerms expansion matches exact DRGTAB01 OPEN_ANON_POOL_TAB terms.
        let pool_terms = PoolTabTerms {
            pay_root,
            payer_pq_root: PAYER_PQ_ROOT,
            max_ticks: 100,
            expiry_slot: 5_000,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            model_id: 7,
        };
        let expanded = pol
            .authorize_open_anon_pool_tab(
                &WORKER,
                &WORKER_ED448,
                &[0x33; 32],
                1_000,
                &ALLOWANCE,
                &pool_terms,
                100,
                &SETTLE,
                EPOCH0,
            )
            .expect("pool terms authorize");
        assert_eq!(expanded.nonce, pool_tab_nonce(sha256, &expanded, &[0x33; 32]));

        // Frame emitted under this policy settles directly on TabEscrow::claim.
        let mut escrow =
            TabEscrow::opened(sha256, &TAB, [0x33; 32], WORKER, &expanded, NATIVE_SOL_MINT, 254, 0);
        let frame = payer.issue_tick(5).unwrap();
        let host_keccak = |i: &[u8; 104]| keccak256_single_block(i).unwrap();
        assert_eq!(
            escrow.claim(
                &ClaimPqTabArgs {
                    tick: frame.tick,
                    preimage: frame.preimage
                },
                host_keccak
            ),
            Ok(50)
        );
        let _ = payword_input(&TAB, &chain_id, &frame.preimage);
    }

    #[test]
    fn dcbor_roundtrips_at_both_integer_extremes() {
        for (t, f) in [(0u32, 0u64), (23, 23), (24, 24), (u32::MAX, u64::MAX)] {
            let wide = req(t, t, f, f);
            let bytes = wide.to_dcbor_bytes();
            assert!(bytes.len() <= MAX_TAB_ACTION_DCBOR_BYTES);
            assert_eq!(TabTickRelease::from_dcbor_bytes(&bytes), Ok(wide));
        }
        assert_eq!(
            req(u32::MAX, u32::MAX, u64::MAX, u64::MAX)
                .to_dcbor_bytes()
                .len(),
            MAX_TAB_ACTION_DCBOR_BYTES
        );
    }

    #[test]
    fn rejects_malformed_and_non_canonical_dcbor() {
        let good = req(1, 1, 10, 10).to_dcbor_bytes();
        let decode = TabTickRelease::from_dcbor_bytes;

        let mut trailing = good.clone();
        trailing.push(0);
        assert_eq!(decode(&trailing), Err(ChannelError::InvalidDcbor));
        assert_eq!(
            decode(&good[..good.len() - 1]),
            Err(ChannelError::InvalidDcbor)
        );

        // Non-minimal integer: tag 4 as `0x18 0x04`.
        let mut long_tag = vec![good[0], 0x18, 0x04];
        long_tag.extend_from_slice(&good[2..]);
        assert_eq!(decode(&long_tag), Err(ChannelError::InvalidDcbor));

        // Indefinite-length array and a CBOR boolean for the flag.
        let mut indefinite = good.clone();
        indefinite[0] = 0x9f;
        indefinite.push(0xff);
        assert_eq!(decode(&indefinite), Err(ChannelError::InvalidDcbor));
        let mut boolean = good.clone();
        *boolean.last_mut().unwrap() = 0xf5;
        assert_eq!(decode(&boolean), Err(ChannelError::InvalidDcbor));
        let mut two = good.clone();
        *two.last_mut().unwrap() = 2;
        assert!(matches!(decode(&two), Err(ChannelError::Grammar(_))));

        assert_eq!(
            decode(&[0u8; MAX_TAB_ACTION_DCBOR_BYTES + 1]),
            Err(ChannelError::PayloadTooLarge)
        );

        let Some(Cbor::Array(items)) = dcbor::decode(&good) else {
            panic!("array")
        };
        let reshaped = |edit: &dyn Fn(&mut Vec<Cbor>)| {
            let mut items = items.clone();
            edit(&mut items);
            decode(&dcbor::encode_to_vec(&Cbor::Array(items)))
        };
        for edit in [
            &(|v: &mut Vec<Cbor>| v[0] = Cbor::Uint(0)) as &dyn Fn(&mut Vec<Cbor>),
            &|v| v[1] = Cbor::Bytes(vec![0xC1; 31]),
            &|v| v[1] = Cbor::Uint(1),
            &|v| v[2] = Cbor::Uint(u64::from(u32::MAX) + 1),
            &|v| v[3] = Cbor::Nint(0),
            &|v| v[4] = Cbor::Text(b"drain".to_vec()),
            &|v| {
                v.pop();
            },
        ] {
            assert!(matches!(reshaped(edit), Err(ChannelError::Grammar(_))));
        }
    }

    #[test]
    fn vault_and_tab_grammars_refuse_each_other() {
        let tab = req(1, 1, 10, 10).to_dcbor_bytes();
        assert_eq!(
            AgentVaultAction::from_dcbor_bytes(&tab),
            Err(SchemaError::FreeTextOrBytesForbidden)
        );
        let vault = AgentVaultAction::EmergencyPause {
            deadline_slot: 9,
            nonce: 1,
        }
        .to_dcbor_bytes();
        assert!(matches!(
            TabTickRelease::from_dcbor_bytes(&vault),
            Err(ChannelError::Grammar(_))
        ));
    }

    #[test]
    fn rejects_tick_rollback_replay_step_cap_and_max_ticks() {
        let mut p = policy();
        p.deposit_cap = u64::MAX;
        p.max_fee_per_prompt = u64::MAX;
        p.window_fee_cap = u64::MAX;
        let mut engine = engine_with(p, ChannelLedger::default());
        assert_eq!(
            admit(&mut engine, req(0, 0, 0, 0), T0),
            Err(ChannelError::TickNotAdvanced { got: 0, last: 0 })
        );
        admit(&mut engine, req(7, 7, 70, 70), T0).unwrap();
        for stale in [7, 6, 1] {
            assert_eq!(
                admit(&mut engine, req(stale, 1, 80, 10), T0),
                Err(ChannelError::TickNotAdvanced { got: stale, last: 7 })
            );
        }
        assert_eq!(
            admit(&mut engine, req(10_001, 9_994, 100_010, 99_940), T0),
            Err(ChannelError::TickExceedsMax {
                got: 10_001,
                max_ticks: 10_000
            })
        );
        assert_eq!(
            admit(
                &mut engine,
                req(7 + MAX_TICK_STEP + 1, MAX_TICK_STEP + 1, u64::from(7 + MAX_TICK_STEP + 1) * 10, u64::from(MAX_TICK_STEP + 1) * 10),
                T0
            ),
            Err(ChannelError::TickStepTooLarge {
                got: 7 + MAX_TICK_STEP + 1,
                last: 7
            })
        );
        admit(
            &mut engine,
            req(
                7 + MAX_TICK_STEP,
                MAX_TICK_STEP,
                u64::from(7 + MAX_TICK_STEP) * 10,
                u64::from(MAX_TICK_STEP) * 10,
            ),
            T0,
        )
        .unwrap();
    }

    #[test]
    fn rejects_unsettled_response_and_other_tab() {
        let engine = engine_with(policy(), ChannelLedger::default());
        let mut unsettled = req(1, 1, 10, 10);
        unsettled.settled_freivalds_ok = false;
        assert_eq!(
            engine.prepare(unsettled, T0).unwrap_err(),
            ChannelError::UnsettledResponse
        );
        let mut elsewhere = req(1, 1, 10, 10);
        elsewhere.tab_id = [0xC2; 32];
        assert_eq!(
            engine.prepare(elsewhere, T0).unwrap_err(),
            ChannelError::ChannelMismatch
        );
    }

    #[test]
    fn rejects_fee_misaccounting_cap_breach_and_overflow() {
        let mut roomy = policy();
        roomy.window_fee_cap = u64::MAX;
        let mut engine = engine_with(roomy, ChannelLedger::default());
        assert_eq!(
            admit(&mut engine, req(11, 11, 110, 110), T0),
            Err(ChannelError::PerPromptFeeExceeded {
                delta_fee: 110,
                max_fee: 100
            })
        );
        assert_eq!(
            admit(&mut engine, req(10, 9, 100, 100), T0),
            Err(ChannelError::DeltaTicksMismatch {
                got: 9,
                expected: 10
            })
        );
        assert_eq!(
            admit(&mut engine, req(10, 10, 90, 90), T0),
            Err(ChannelError::DeltaFeeMismatch {
                got: 90,
                expected: 100
            })
        );
        admit(&mut engine, req(10, 10, 100, 100), T0).unwrap();
        for claimed in [99, 100, 151, 0] {
            assert_eq!(
                admit(&mut engine, req(15, 5, claimed, 50), T0),
                Err(ChannelError::CumulativeFeeMismatch {
                    got: claimed,
                    last: 100,
                    delta_fee: 50
                })
            );
        }
        for step in 2..=10u32 {
            admit(&mut engine, req(step * 10, 10, u64::from(step) * 100, 100), T0).unwrap();
        }
        assert_eq!(
            admit(&mut engine, req(101, 1, 1_010, 10), T0),
            Err(ChannelError::DepositCapExceeded {
                cum_fee: 1_010,
                deposit_cap: 1_000
            })
        );

        let mut unbounded = policy();
        unbounded.deposit_cap = u64::MAX;
        unbounded.max_fee_per_prompt = u64::MAX;
        unbounded.window_fee_cap = u64::MAX;
        let full = ChannelLedger {
            last_tick: 1,
            last_cum_fee: u64::MAX - 5,
            last_unix_s: T0,
            window: Vec::new(),
        };
        assert_eq!(
            engine_with(unbounded, full)
                .prepare(req(2, 1, 0, 10), T0)
                .unwrap_err(),
            ChannelError::ArithmeticOverflow
        );
    }

    #[test]
    fn velocity_window_binds_expires_and_ignores_clock_rollback() {
        let mut engine = engine_with(policy(), ChannelLedger::default());
        admit(&mut engine, req(10, 10, 100, 100), T0).unwrap();
        admit(&mut engine, req(20, 10, 200, 100), T0 + 10).unwrap();
        let breach = Err(ChannelError::VelocityExceeded {
            projected: 300,
            cap: 250,
            window_secs: 3_600,
        });
        assert_eq!(admit(&mut engine, req(30, 10, 300, 100), T0 + 20), breach);
        assert_eq!(admit(&mut engine, req(30, 10, 300, 100), T0 + 3_600), breach);
        assert_eq!(admit(&mut engine, req(30, 10, 300, 100), 0), breach);
        admit(&mut engine, req(30, 10, 300, 100), T0 + 3_600 + 70).unwrap();
        assert!(engine.ledger().window.len() <= MAX_WINDOW_ENTRIES);
    }

    #[test]
    fn velocity_never_undercounts_and_the_ledger_stays_bounded() {
        let mut p = policy();
        p.unit_price = 1;
        p.deposit_cap = u64::MAX;
        p.window_secs = 1_000;
        p.window_fee_cap = 50;
        let mut engine = engine_with(p, ChannelLedger::default());
        let mut accepted: Vec<u64> = Vec::new();
        let (mut tick, mut cum) = (0u32, 0u64);
        for step in 0..5_000u64 {
            let now = T0 + step * 7;
            if admit(&mut engine, req(tick + 1, 1, cum + 1, 1), now).is_ok() {
                tick += 1;
                cum += 1;
                accepted.push(now);
            }
            let in_window = accepted.iter().filter(|&&t| t + 1_000 >= now).count();
            assert!(in_window <= 50, "step {step}: {in_window}");
            assert!(engine.ledger().window.len() <= MAX_WINDOW_ENTRIES);
        }
        assert!(accepted.len() > 1_000, "the window must keep reopening");
    }

    #[test]
    fn prepared_releases_go_stale() {
        let mut engine = engine_with(policy(), ChannelLedger::default());
        let first = engine.prepare(req(1, 1, 10, 10), T0).unwrap();
        let rival = engine.prepare(req(2, 2, 20, 20), T0).unwrap();
        engine.commit(&first).unwrap();
        assert_eq!(engine.commit(&rival), Err(ChannelError::StalePrepared));

        let next = engine.prepare(req(2, 1, 20, 10), T0).unwrap();
        let mut tighter = policy();
        tighter.policy_version = 2;
        tighter.deposit_cap = 15;
        engine
            .update_policy(SignedChannelPolicy::sign(tighter, &owner()).unwrap())
            .unwrap();
        assert_eq!(engine.commit(&next), Err(ChannelError::StalePrepared));
    }

    #[test]
    fn policy_updates_need_the_owner_and_keep_recorded_spend() {
        let mut engine = engine_with(policy(), ChannelLedger::default());
        admit(&mut engine, req(10, 10, 100, 100), T0).unwrap();
        admit(&mut engine, req(20, 10, 200, 100), T0).unwrap();

        let stranger = Ed25519KeyPair::from_seed_unchecked(&[0x99; 32]).unwrap();
        let mut forged = policy();
        forged.policy_version = 2;
        forged.owner_pubkey = stranger.public_key().as_ref().try_into().unwrap();
        assert_eq!(
            engine.update_policy(SignedChannelPolicy::sign(forged, &stranger).unwrap()),
            Err(ChannelError::PolicyIdentityMismatch)
        );
        // Changing pay_root or unit_price is also rejected!
        let mut changed_root = policy();
        changed_root.policy_version = 2;
        changed_root.pay_root[0] ^= 1;
        assert_eq!(
            engine.update_policy(SignedChannelPolicy::sign(changed_root, &owner()).unwrap()),
            Err(ChannelError::PolicyIdentityMismatch)
        );

        let signed = SignedChannelPolicy::sign(policy(), &owner()).unwrap();
        assert_eq!(
            engine.update_policy(signed),
            Err(ChannelError::StalePolicyVersion { got: 1, current: 1 })
        );
        let mut tampered = signed.to_bytes();
        tampered[284] ^= 1;
        assert_eq!(
            SignedChannelPolicy::from_bytes(&tampered),
            Err(ChannelError::InvalidOwnerSignature)
        );
        assert_eq!(
            SignedChannelPolicy::from_bytes(&signed.to_bytes()),
            Ok(signed)
        );

        let mut longer = policy();
        longer.policy_version = 2;
        longer.window_secs = 86_400;
        engine
            .update_policy(SignedChannelPolicy::sign(longer, &owner()).unwrap())
            .unwrap();
        assert!(matches!(
            admit(&mut engine, req(30, 10, 300, 100), T0 + 40_000),
            Err(ChannelError::VelocityExceeded { projected: 300, .. })
        ));
    }

    fn open_args(pay_root: [u8; 32]) -> OpenPqTabArgs {
        OpenPqTabArgs {
            nonce: [7; 32],
            allowance_id: ALLOWANCE,
            pay_root,
            max_ticks: 10_000,
            unit_price: 10,
            expiry_slot: 5_000,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            payer_pq_root: PAYER_PQ_ROOT,
            worker_ed448_id: WORKER_ED448,
            model_id: 7,
            payment_decimals: 9,
        }
    }

    #[test]
    fn an_expired_policy_opens_no_tab_and_releases_no_tick() {
        let mut p = policy();
        p.deposit_cap = 100_000;
        p.expiry_epoch = EPOCH0;
        let args = open_args(p.pay_root);
        let pool_terms = PoolTabTerms {
            pay_root: p.pay_root,
            payer_pq_root: PAYER_PQ_ROOT,
            max_ticks: 10_000,
            expiry_slot: 5_000,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            model_id: 7,
        };
        let pool_open = |epoch: u64| {
            p.authorize_open_anon_pool_tab(
                &WORKER,
                &WORKER_ED448,
                &[0x33; 32],
                100_000,
                &ALLOWANCE,
                &pool_terms,
                100,
                &SETTLE,
                epoch,
            )
        };
        let expired = ChannelError::PolicyExpired {
            current_epoch: EPOCH0 + 1,
            expiry_epoch: EPOCH0,
        };

        // The final epoch is inclusive; the one after it is refused on both open paths.
        assert_eq!(
            p.authorize_open_pq_tab(&WORKER, &args, 100, &NATIVE_SOL_MINT, &SETTLE, EPOCH0),
            Ok(100_000)
        );
        assert!(pool_open(EPOCH0).is_ok());
        assert_eq!(
            p.authorize_open_pq_tab(&WORKER, &args, 100, &NATIVE_SOL_MINT, &SETTLE, EPOCH0 + 1),
            Err(expired.clone())
        );
        assert_eq!(pool_open(EPOCH0 + 1), Err(expired.clone()));

        // Tick release: the last second of the final epoch is admitted, the next second is not.
        let last_second = (EPOCH0 + 1) * CUSTODY_EPOCH_SECS - 1;
        let mut engine = engine_with(p, ChannelLedger::default());
        admit(&mut engine, req(1, 1, 10, 10), last_second).unwrap();
        assert_eq!(
            engine.prepare(req(2, 1, 20, 10), last_second + 1).unwrap_err(),
            expired
        );
        assert_eq!(engine.ledger().last_tick, 1);

        // A clock stepped back behind a ledger that has seen the expired epoch revives nothing.
        let seen_late = ChannelLedger {
            last_unix_s: last_second + 1,
            ..ChannelLedger::default()
        };
        assert_eq!(
            engine_with(p, seen_late).prepare(req(1, 1, 10, 10), T0).unwrap_err(),
            expired
        );

        // Install is refused once expired, and a later owner-signed policy restores release.
        let signed = SignedChannelPolicy::sign(p, &owner()).unwrap();
        assert_eq!(signed.verify_for_install(last_second), Ok(()));
        assert_eq!(signed.verify_for_install(last_second + 1), Err(expired));
        let mut renewed = p;
        renewed.policy_version = 2;
        renewed.expiry_epoch = EPOCH0 + 1;
        engine
            .update_policy(SignedChannelPolicy::sign(renewed, &owner()).unwrap())
            .unwrap();
        admit(&mut engine, req(2, 1, 20, 10), last_second + 1).unwrap();
    }

    #[test]
    fn a_policy_spends_only_in_its_own_settlement_domain() {
        let program = [0xAB; 32];
        let test_cluster = settle_dom(&program, &[0x01; 32]);
        let mainnet = settle_dom(&program, &[0x02; 32]);
        assert_ne!(test_cluster, mainnet);
        assert_ne!(test_cluster, settle_dom(&[0xAC; 32], &[0x01; 32]));

        let mut p = policy();
        p.deposit_cap = 100_000;
        p.settle_dom = test_cluster;
        let args = open_args(p.pay_root);
        assert_eq!(
            p.authorize_open_pq_tab(&WORKER, &args, 100, &NATIVE_SOL_MINT, &test_cluster, EPOCH0),
            Ok(100_000)
        );
        assert_eq!(
            p.authorize_open_pq_tab(&WORKER, &args, 100, &NATIVE_SOL_MINT, &mainnet, EPOCH0),
            Err(ChannelError::SettlementDomainMismatch)
        );

        // The owner signature covers the domain and the expiry.
        let signed = SignedChannelPolicy::sign(p, &owner()).unwrap();
        let mut retargeted = signed;
        retargeted.policy.settle_dom = mainnet;
        assert_eq!(retargeted.verify(), Err(ChannelError::InvalidOwnerSignature));
        let mut extended = signed;
        extended.policy.expiry_epoch -= 1;
        assert_eq!(extended.verify(), Err(ChannelError::InvalidOwnerSignature));

        // An installed tab cannot be moved to another deployment, even by its owner.
        let mut engine = engine_with(p, ChannelLedger::default());
        let mut moved = p;
        moved.policy_version = 2;
        moved.settle_dom = mainnet;
        assert_eq!(
            engine.update_policy(SignedChannelPolicy::sign(moved, &owner()).unwrap()),
            Err(ChannelError::PolicyIdentityMismatch)
        );
        let mut unbound = p;
        unbound.settle_dom = [0; 32];
        assert_eq!(
            unbound.validate(),
            Err(ChannelError::InvalidPolicy("zero settle_dom"))
        );
    }
}
