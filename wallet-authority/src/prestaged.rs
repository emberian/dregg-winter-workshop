// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tickets staged ahead of their block: the devices sign early, the trader names the trade one slot before it runs.
//!
//! In a ticketed encrypted mempool the whole transaction is fixed when its ticket is bought, two blocks before
//! it runs. Here the devices sign an envelope of bounds instead, and what runs is named one block before.
//!
//! * **Stage 0, before `B[n]`.** The wallet's device quorum approves a [`TicketEnvelope`]: [`IntentBounds`]
//!   (parties, assets, the most that may leave, a floor on what a swap returns, an expiry), a key `k_late`, and
//!   the public halves of two one-time keys of the trader. A [`PreStagedTicket`] commits to it on chain; the
//!   envelope sealed under `k_ticket` is gossiped beside it.
//! * **Stage 1, at `B[n]`.** A watcher that is always online holds the ticket's one-time key and `k_ticket`. It
//!   seals `k_ticket` to the slot committee of `B[n]` and signs a [`SpentTicketEtx`]. It can read the envelope,
//!   `k_late` included. It cannot name an intent, and two statements under its key void the ticket only while
//!   `B[n+1]` has not committed its inbox.
//! * **Stage 2, at `B[n+1]`.** The block must be in the slot after `B[n]`, or the ticket is void without a
//!   revert. The trader posts `y_blob`: the transaction under `k_late`, signed with its one-time key of the
//!   round. If the payload of `B[n+1]` is rejected, see [`TwoBatchRecovery`]: an inbox its header committed is
//!   carried into the next block unchanged; a fresh inbox is taken only under a [`RefusalCertificate`] of that
//!   very block.
//! * **Stage 3, at the top of the next block.** `k_ticket` is unwrapped, the envelope opened and checked against
//!   the ticket and the devices' approval under the keys of now, the first blob of the committed inbox that
//!   opens under `k_late` and carries the trader's signature is decoded, and its effects pass the bounds and
//!   then the wallet's own floor ([`State`]). Anything else leaves the state as it was.
//!
//! Lean `PanZk.Bushel.WalletAuthority` has the machine and what holds of it: `prestaged_watcher_compromise_safe`,
//! `asymmetric_adjacency_kills_case4`, `case3_requires_same_slot_equivocation`,
//! `refusal_certificate_binds_release`, `prestaged_no_endogenous_option`.
//!
//! A ticket runs once because its number is in the set the caller keeps (`consumed_tickets`); that set is
//! chain state and belongs with it.

use std::collections::{BTreeMap, BTreeSet};
use std::hint::black_box;

use chacha20poly1305::aead::{AeadInPlace, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Key, Nonce};
use dsig_realcrypto::mldsa65;
use panzk_zkvm::solana_slot::partial_zk::{COMPUTE_BUDGET_PROGRAM_ID, parse_solana_message};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven, SigClaim};
use pqtr_core::merkle::Path as MerklePath;
use pqtr_core::{Hash, Slot, keccak, shake256, take};
use pqtr_sched::{
    Access, Commitment, Epoch, Kind, Master, OneTimeKey, OneTimeSignature, PublishedKey, Release,
    Tag, sealed_under,
};
use rlp::Rlp;
use zeroize::Zeroizing;

use crate::decode_evm::{Permit2Single, TokenPermit};
use crate::effect::{Asset, Party, Payload, SemanticEffect, effects_digest};
use crate::floor::{Holding, Quote, State, Tier};
use crate::policy::Charter;
use crate::quorum::{Approval, LeafSignature, Proof, signers};
use crate::settle::{Checked, Lock, VoucherMember};
use crate::wire::Wire;
use crate::{Digest, Refusal};

const LATE_INTENT_DOMAIN: &[u8; 39] = b"wallet-authority/prestaged/late-body/v1";
const BLINDED_LOCATOR_LEN: usize = 16;
/// A late intent is signed once at `B[n+1]` and, after a rejected payload that committed nothing, once more.
pub const LATE_AUTH_ROUNDS: usize = 2;
const SHAKE_MAC_LEN: usize = 32;

#[inline]
fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut acc = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc |= black_box(x ^ y);
    }
    black_box(acc) == 0
}

// ============================================================================
// Authenticated Symmetric Encryption (ChaCha20Poly1305 & Post-Quantum SHAKE-AEAD)
// ============================================================================

/// Symmetric AEAD cipher used for `c_sidecar` (`k_ticket`) and `y_blob` (`k_late`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum AeadCipher {
    ChaCha20Poly1305 = 0,
    Shake256 = 1,
}

impl AeadCipher {
    fn from_u8(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::ChaCha20Poly1305),
            1 => Some(Self::Shake256),
            _ => None,
        }
    }
}

fn shake_aead_mac(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], ciphertext: &[u8]) -> [u8; SHAKE_MAC_LEN] {
    let aad_len = (aad.len() as u64).to_le_bytes();
    let ct_len = (ciphertext.len() as u64).to_le_bytes();
    let mut tag = [0u8; SHAKE_MAC_LEN];
    shake256(
        &[
            b"wallet-authority/prestaged/shake-aead-mac/v1",
            key,
            nonce,
            &aad_len,
            aad,
            &ct_len,
            ciphertext,
        ],
        &mut tag,
    );
    tag
}

pub fn aead_seal(
    cipher: AeadCipher,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
) -> Result<Vec<u8>, Refusal> {
    match cipher {
        AeadCipher::ChaCha20Poly1305 => {
            let mut buf = plaintext.to_vec();
            let aead = ChaCha20Poly1305::new(Key::from_slice(key));
            aead.encrypt_in_place(Nonce::from_slice(nonce), aad, &mut buf)
                .map_err(|_| Refusal::Malformed("ChaCha20Poly1305 encryption failed".into()))?;
            Ok(buf)
        }
        AeadCipher::Shake256 => {
            let mut pad = Zeroizing::new(vec![0u8; plaintext.len()]);
            shake256(&[b"wallet-authority/prestaged/shake-aead-pad/v1", key, nonce], &mut pad);
            let mut out = Vec::with_capacity(plaintext.len() + SHAKE_MAC_LEN);
            for (&p, &m) in plaintext.iter().zip(pad.iter()) {
                out.push(p ^ m);
            }
            let tag = shake_aead_mac(key, nonce, aad, &out);
            out.extend_from_slice(&tag);
            Ok(out)
        }
    }
}

pub fn aead_open(
    cipher: AeadCipher,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ciphertext: &[u8],
) -> Result<Vec<u8>, Refusal> {
    match cipher {
        AeadCipher::ChaCha20Poly1305 => {
            let mut buf = ciphertext.to_vec();
            let aead = ChaCha20Poly1305::new(Key::from_slice(key));
            aead.decrypt_in_place(Nonce::from_slice(nonce), aad, &mut buf)
                .map_err(|_| Refusal::Malformed("ChaCha20Poly1305 authentication failed".into()))?;
            Ok(buf)
        }
        AeadCipher::Shake256 => {
            let (body, got_tag) = ciphertext
                .split_at_checked(ciphertext.len().checked_sub(SHAKE_MAC_LEN).ok_or_else(|| Refusal::Malformed("truncated SHAKE-AEAD".into()))?)
                .ok_or_else(|| Refusal::Malformed("truncated SHAKE-AEAD".into()))?;
            let want_tag = shake_aead_mac(key, nonce, aad, body);
            if !ct_eq_bytes(got_tag, &want_tag) {
                return Err(Refusal::Malformed("SHAKE-AEAD authentication failed".into()));
            }
            let mut pad = Zeroizing::new(vec![0u8; body.len()]);
            shake256(&[b"wallet-authority/prestaged/shake-aead-pad/v1", key, nonce], &mut pad);
            Ok(body.iter().zip(pad.iter()).map(|(&c, &m)| c ^ m).collect())
        }
    }
}

// ============================================================================
// Stage 0: Pre-Staged Envelope Ticket, IntentBounds Sub-Charter & Sidecar
// ============================================================================

/// Wallet authorization tier of a pre-staged envelope ticket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TicketTier {
    Hot = 0,
    Standard = 1,
    Cold = 2,
}

impl TicketTier {
    fn from_u8(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Hot),
            1 => Some(Self::Standard),
            2 => Some(Self::Cold),
            _ => None,
        }
    }

    pub const fn floor_tier(self) -> Tier {
        match self {
            Self::Hot => Tier::Hot,
            Self::Standard => Tier::Standard,
            Self::Cold => Tier::Cold,
        }
    }
}

/// Sub-charter constraining what the Stage-2 `y_blob` payload may do when unwrapped at Stage 3.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntentBounds {
    /// Permitted DEX / AMM programs, router contracts, or payment recipients.
    pub allowed_targets: Vec<Party>,
    /// Permitted outflow / sell / fee assets (must be non-empty).
    pub allowed_sell_assets: Vec<Asset>,
    /// Upper bound on total value leaving or approved across all effects of the transaction.
    pub max_spend_delta: u128,
    /// Optional swap output floor `(buy_asset, minimum_min_out)` enforced on top of wallet slippage.
    pub min_out_floor: Option<(Asset, u128)>,
    /// Whether `SemanticEffect::Approve` is permitted inside this ticket.
    pub allow_approvals: bool,
    /// Latest execution slot `B[n+2]` (or recovery `B[n+3]`) at which this ticket may execute.
    pub expires_slot: u64,
}

/// Specific reason an unwrapped Stage-2 payload violated [`IntentBounds`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundsViolation {
    DisallowedTarget,
    DisallowedAsset,
    ApprovalsForbidden,
    AuthorityChangeForbidden,
    SpendDeltaExceeded { got: u128, max: u128 },
    MinOutFloorUnmet,
}

const MAX_TICKET_ITEMS: usize = 1_024;

impl IntentBounds {
    pub fn validate(&self) -> Result<(), Refusal> {
        if self.allowed_targets.len() > MAX_TICKET_ITEMS || self.allowed_sell_assets.len() > MAX_TICKET_ITEMS {
            return Err(Refusal::Limits("too many ticket bounds"));
        }
        if self.allowed_targets.is_empty() || self.allowed_sell_assets.is_empty() || self.expires_slot == 0 {
            return Err(Refusal::Limits("IntentBounds requires non-empty targets, assets, and expiry"));
        }
        Ok(())
    }

    pub fn check(&self, effects: &[SemanticEffect]) -> Result<(), BoundsViolation> {
        let mut total_delta: u128 = 0;
        let mut saw_min_out = self.min_out_floor.is_none();

        let add_delta = |cur: u128, more: u128| -> Result<u128, BoundsViolation> {
            let next = cur
                .checked_add(more)
                .ok_or(BoundsViolation::SpendDeltaExceeded { got: u128::MAX, max: self.max_spend_delta })?;
            if next > self.max_spend_delta {
                return Err(BoundsViolation::SpendDeltaExceeded {
                    got: next,
                    max: self.max_spend_delta,
                });
            }
            Ok(next)
        };

        for e in effects {
            match e {
                SemanticEffect::Transfer { asset, to, amount } => {
                    if !self.allowed_targets.contains(to) {
                        return Err(BoundsViolation::DisallowedTarget);
                    }
                    if !self.allowed_sell_assets.contains(asset) {
                        return Err(BoundsViolation::DisallowedAsset);
                    }
                    total_delta = add_delta(total_delta, *amount)?;
                }
                SemanticEffect::Fee { asset, amount } => {
                    if !self.allowed_sell_assets.contains(asset) {
                        return Err(BoundsViolation::DisallowedAsset);
                    }
                    total_delta = add_delta(total_delta, *amount)?;
                }
                SemanticEffect::Swap {
                    venue,
                    sell,
                    amount_in,
                    buy,
                    min_out,
                    ..
                } => {
                    if !self.allowed_targets.contains(venue) {
                        return Err(BoundsViolation::DisallowedTarget);
                    }
                    if !self.allowed_sell_assets.contains(sell) {
                        return Err(BoundsViolation::DisallowedAsset);
                    }
                    total_delta = add_delta(total_delta, *amount_in)?;
                    if let Some((want_buy, floor_out)) = &self.min_out_floor
                        && buy == want_buy
                        && *min_out >= *floor_out
                    {
                        saw_min_out = true;
                    }
                }
                SemanticEffect::Approve {
                    asset, spender, amount, ..
                } => {
                    if !self.allow_approvals {
                        return Err(BoundsViolation::ApprovalsForbidden);
                    }
                    if !self.allowed_targets.contains(spender) {
                        return Err(BoundsViolation::DisallowedTarget);
                    }
                    if !self.allowed_sell_assets.contains(asset) {
                        return Err(BoundsViolation::DisallowedAsset);
                    }
                    total_delta = add_delta(total_delta, *amount)?;
                }
                SemanticEffect::Revoke { .. } => {}
                SemanticEffect::AuthorityChange { .. } => {
                    return Err(BoundsViolation::AuthorityChangeForbidden);
                }
                SemanticEffect::Call { contract, .. } => {
                    if !self.allowed_targets.contains(contract) {
                        return Err(BoundsViolation::DisallowedTarget);
                    }
                }
            }
        }
        if !saw_min_out {
            return Err(BoundsViolation::MinOutFloorUnmet);
        }
        Ok(())
    }

    fn write(&self, w: &mut Wire) {
        w.list(&self.allowed_targets, |w, p| p.write(w));
        w.list(&self.allowed_sell_assets, |w, a| a.write(w));
        w.u128(self.max_spend_delta);
        w.option(self.min_out_floor.as_ref(), |w, (asset, floor)| {
            asset.write(w);
            w.u128(*floor);
        });
        w.u8(self.allow_approvals as u8).u64(self.expires_slot);
    }
}

/// Standing Stage-0 ticket posted on-chain before `B[n]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreStagedTicket {
    pub ticket_id: Hash,
    pub wallet_charter_digest: Digest,
    pub max_gas: u64,
    pub ticket_spending_ots_pk: Hash,
    pub com_env: Hash,
}

impl PreStagedTicket {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + 50 + 8 + 32 + 32);
        out.extend_from_slice(&self.ticket_id);
        out.extend_from_slice(&self.wallet_charter_digest);
        out.extend_from_slice(&self.max_gas.to_le_bytes());
        out.extend_from_slice(&self.ticket_spending_ots_pk);
        out.extend_from_slice(&self.com_env);
        out
    }
}

/// Encrypted envelope `tx_env` committed inside [`PreStagedTicket::com_env`] and sealed in `c_sidecar`.
#[derive(Clone, Debug)]
pub struct TicketEnvelope {
    pub ticket_id: Hash,
    pub wallet_charter_digest: Digest,
    pub key_epoch: u64,
    pub freeze_epoch: u64,
    pub limits_digest: Digest,
    pub tier: TicketTier,
    pub cipher: AeadCipher,
    /// Hides the late intent until the slot's key is out. Whoever holds `k_ticket` reads it.
    pub k_late: Zeroizing<[u8; 32]>,
    /// The one-time keys a late intent is signed under, one a round. Their secrets are the trader's alone.
    pub late_auth_pks: [Hash; LATE_AUTH_ROUNDS],
    pub env_salt: [u8; 32],
    pub bounds: IntentBounds,
    pub approval: Approval,
    pub witnesses: Approval,
}

impl PartialEq for TicketEnvelope {
    fn eq(&self, other: &Self) -> bool {
        self.ticket_id == other.ticket_id
            && self.wallet_charter_digest == other.wallet_charter_digest
            && self.key_epoch == other.key_epoch
            && self.freeze_epoch == other.freeze_epoch
            && self.limits_digest == other.limits_digest
            && self.tier == other.tier
            && self.cipher == other.cipher
            && ct_eq_bytes(&*self.k_late, &*other.k_late)
            && self.late_auth_pks == other.late_auth_pks
            && self.env_salt == other.env_salt
            && self.bounds == other.bounds
            && self.approval == other.approval
            && self.witnesses == other.witnesses
    }
}
impl Eq for TicketEnvelope {}

/// Pre-gossiped encrypted sidecar `c_sidecar = AEAD(k_ticket, tx_env)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreStagedSidecar {
    pub ticket_id: Hash,
    pub cipher: AeadCipher,
    pub c_sidecar: Vec<u8>,
}

impl PreStagedSidecar {
    pub fn digest(&self) -> Hash {
        keccak(&[
            b"wallet-authority/prestaged/sidecar-digest/v1",
            &self.ticket_id,
            &[self.cipher as u8],
            &self.c_sidecar,
        ])
    }
}

/// What the wallet's post-quantum device quorum signs at Stage 0 to authorize `(k_late, bounds)`.
#[allow(clippy::too_many_arguments)]
pub fn envelope_signing_digest(
    charter: &Charter,
    state: &State,
    ticket_id: &Hash,
    max_gas: u64,
    ticket_spending_ots_pk: &Hash,
    tier: TicketTier,
    cipher: AeadCipher,
    k_late: &[u8; 32],
    late_auth_pks: &[Hash; LATE_AUTH_ROUNDS],
    env_salt: &[u8; 32],
    bounds: &IntentBounds,
) -> Digest {
    let freeze_bound = if tier == TicketTier::Cold { 0 } else { state.freeze_epoch };
    let mut w = Wire::default();
    w.raw(&charter.digest())
        .u64(state.key_epoch)
        .u64(freeze_bound)
        .raw(&state.limits.digest())
        .raw(ticket_id)
        .u64(max_gas)
        .raw(ticket_spending_ots_pk)
        .u8(tier as u8)
        .u8(cipher as u8)
        .raw(k_late)
        .raw(&late_auth_pks[0])
        .raw(&late_auth_pks[1])
        .raw(env_salt);
    bounds.write(&mut w);
    w.digest(b"wallet-authority.prestaged-envelope/v1")
}

pub fn compute_com_env(
    ticket_id: &Hash,
    wallet_charter_digest: &Digest,
    max_gas: u64,
    ticket_spending_ots_pk: &Hash,
    tx_env_bytes: &[u8],
) -> Hash {
    keccak(&[
        b"wallet-authority/prestaged/com-env/v1",
        ticket_id,
        wallet_charter_digest,
        &max_gas.to_le_bytes(),
        ticket_spending_ots_pk,
        tx_env_bytes,
    ])
}

fn sidecar_nonce(ticket_id: &Hash) -> [u8; 12] {
    let mut nonce = [0u8; 12];
    shake256(&[b"wallet-authority/prestaged/sidecar-nonce/v1", ticket_id], &mut nonce);
    nonce
}

fn sidecar_aad(ticket_id: &Hash, wallet_charter_digest: &Digest, max_gas: u64, ticket_spending_ots_pk: &Hash) -> Vec<u8> {
    let mut aad = Vec::with_capacity(32 + 50 + 8 + 32);
    aad.extend_from_slice(ticket_id);
    aad.extend_from_slice(wallet_charter_digest);
    aad.extend_from_slice(&max_gas.to_le_bytes());
    aad.extend_from_slice(ticket_spending_ots_pk);
    aad
}

/// What the always-online watcher holds for Stage 1: the ticket's one-time key and `k_ticket`.
///
/// `k_ticket` opens the pre-gossiped sidecar, so the watcher reads the envelope: the bounds and `k_late`. It
/// holds no device key and neither of the trader's late-intent keys. With these credentials one can void the
/// ticket before `B[n+1]` commits its inbox, and read the late intent one slot early; one cannot name an intent.
pub struct WatcherCredentials {
    pub ticket: PreStagedTicket,
    pub sidecar_digest: Hash,
    ticket_spending_ots_sk: Option<OneTimeKey>,
    k_ticket: Zeroizing<[u8; 32]>,
}

/// The trader's side for Stage 2: `k_late`, and the one-time key of each round that signs the late intent.
pub struct TraderTicketHandle {
    pub ticket_id: Hash,
    pub cipher: AeadCipher,
    pub bounds: IntentBounds,
    k_late: Zeroizing<[u8; 32]>,
    late_auth: [Option<OneTimeKey>; LATE_AUTH_ROUNDS],
}

fn late_auth_key(seed: &[u8; 32], ticket_id: &Hash, round: u8) -> OneTimeKey {
    let mut s = Zeroizing::new([0u8; 32]);
    shake256(&[b"wallet-authority/prestaged/late-auth-seed/v1", seed, ticket_id, &[round]], &mut *s);
    OneTimeKey::from_seed(s)
}

/// The public halves of the trader's late-intent keys for a ticket: what the devices sign into its envelope.
pub fn late_auth_holders(seed: &[u8; 32], ticket_id: &Hash) -> [Hash; LATE_AUTH_ROUNDS] {
    [late_auth_key(seed, ticket_id, 0).holder(), late_auth_key(seed, ticket_id, 1).holder()]
}

/// What a late intent's signature is over: the ticket, the block it was sealed to, the round, the intent.
fn late_intent_digest(ticket_id: &Hash, block_n: BlockRef, recovery_round: u8, encoded_intent: &[u8]) -> Hash {
    keccak(&[
        b"wallet-authority/prestaged/late-intent-sig/v1",
        ticket_id,
        &block_n.slot.to_le_bytes(),
        &block_n.blockhash,
        &[recovery_round],
        encoded_intent,
    ])
}

impl TraderTicketHandle {
    /// The handle again, from what the trader keeps. Each round's key signs one intent: a handle restored
    /// after it signed, and made to sign another intent for that round, gives the key away.
    pub fn restore(ticket_id: Hash, cipher: AeadCipher, bounds: IntentBounds, k_late: Zeroizing<[u8; 32]>, late_auth_seed: &[u8; 32]) -> Self {
        Self {
            ticket_id,
            cipher,
            bounds,
            k_late,
            late_auth: [Some(late_auth_key(late_auth_seed, &ticket_id, 0)), Some(late_auth_key(late_auth_seed, &ticket_id, 1))],
        }
    }
}

/// Verify the wallet device quorum signatures inside `tx_env` against `(charter, state, keys)`.
fn verify_envelope_quorum(
    charter: &Charter,
    state: &State,
    keys: &DeviceKeys,
    max_gas: u64,
    ticket_spending_ots_pk: &Hash,
    tx_env: &TicketEnvelope,
) -> Result<Vec<SigClaim>, Refusal> {
    if tx_env.wallet_charter_digest != charter.digest() {
        return Err(Refusal::Charter("envelope names another wallet charter"));
    }
    if tx_env.key_epoch != state.key_epoch {
        return Err(Refusal::Approval("envelope signed under an older key epoch"));
    }
    if tx_env.tier != TicketTier::Cold && tx_env.freeze_epoch != state.freeze_epoch {
        return Err(Refusal::Approval("envelope revoked by a freeze"));
    }
    if tx_env.limits_digest != state.limits.digest() {
        return Err(Refusal::Approval("envelope signed under superseded limits"));
    }
    tx_env.bounds.validate()?;

    let digest = envelope_signing_digest(
        charter,
        state,
        &tx_env.ticket_id,
        max_gas,
        ticket_spending_ots_pk,
        tx_env.tier,
        tx_env.cipher,
        &tx_env.k_late,
        &tx_env.late_auth_pks,
        &tx_env.env_salt,
        &tx_env.bounds,
    );
    let gate = match tx_env.tier {
        TicketTier::Hot => &state.keys.hot,
        TicketTier::Standard => &state.keys.standard,
        TicketTier::Cold => &state.keys.cold,
    };
    let (set, mut claims) = signers(keys, &state.keys.devices, &digest, &tx_env.approval)?;
    if !gate.open(set) {
        return Err(Refusal::GateClosed);
    }
    if tx_env.tier == TicketTier::Cold {
        let (w_set, w_claims) = signers(keys, &charter.witnesses, &digest, &tx_env.witnesses)?;
        if w_set.count_ones() < charter.need_witnesses as u32 {
            return Err(Refusal::Approval("too few witnesses on cold envelope"));
        }
        claims.extend(w_claims);
    } else if !tx_env.witnesses.is_empty() {
        return Err(Refusal::Approval("unexpected witness signatures on non-cold envelope"));
    }
    Ok(claims)
}

/// Stage 0: Build and verify a standing [`PreStagedTicket`], its encrypted [`PreStagedSidecar`],
/// the isolated low-value [`WatcherCredentials`], and the [`TraderTicketHandle`].
#[allow(clippy::too_many_arguments)]
pub fn stage_envelope_ticket(
    charter: &Charter,
    state: &State,
    device_keys: &DeviceKeys,
    ticket_id: Hash,
    max_gas: u64,
    ots_seed: Zeroizing<[u8; 32]>,
    k_ticket: Zeroizing<[u8; 32]>,
    k_late: Zeroizing<[u8; 32]>,
    late_auth_seed: Zeroizing<[u8; 32]>,
    env_salt: [u8; 32],
    tier: TicketTier,
    cipher: AeadCipher,
    bounds: IntentBounds,
    approval: Approval,
    witnesses: Approval,
) -> Result<(PreStagedTicket, PreStagedSidecar, WatcherCredentials, TraderTicketHandle), Refusal> {
    if max_gas == 0 {
        return Err(Refusal::Limits("ticket max_gas cannot be zero"));
    }
    bounds.validate()?;
    let ots_sk = OneTimeKey::from_seed(ots_seed);
    let ticket_spending_ots_pk = ots_sk.holder();
    let tx_env = TicketEnvelope {
        ticket_id,
        wallet_charter_digest: charter.digest(),
        key_epoch: state.key_epoch,
        freeze_epoch: if tier == TicketTier::Cold { 0 } else { state.freeze_epoch },
        limits_digest: state.limits.digest(),
        tier,
        cipher,
        k_late,
        late_auth_pks: late_auth_holders(&late_auth_seed, &ticket_id),
        env_salt,
        bounds,
        approval,
        witnesses,
    };
    let _ = verify_envelope_quorum(charter, state, device_keys, max_gas, &ticket_spending_ots_pk, &tx_env)?;

    let env_bytes = Zeroizing::new(encode_ticket_envelope(&tx_env));
    let wallet_charter_digest = charter.digest();
    let com_env = compute_com_env(&ticket_id, &wallet_charter_digest, max_gas, &ticket_spending_ots_pk, &env_bytes);
    let ticket = PreStagedTicket {
        ticket_id,
        wallet_charter_digest,
        max_gas,
        ticket_spending_ots_pk,
        com_env,
    };
    let aad = sidecar_aad(&ticket_id, &wallet_charter_digest, max_gas, &ticket_spending_ots_pk);
    let c_sidecar = aead_seal(cipher, &k_ticket, &sidecar_nonce(&ticket_id), &aad, &env_bytes)?;
    let sidecar = PreStagedSidecar {
        ticket_id,
        cipher,
        c_sidecar,
    };
    let sidecar_digest = sidecar.digest();
    let watcher = WatcherCredentials {
        ticket: ticket.clone(),
        sidecar_digest,
        ticket_spending_ots_sk: Some(ots_sk),
        k_ticket,
    };
    let trader = TraderTicketHandle::restore(ticket_id, cipher, tx_env.bounds, tx_env.k_late, &late_auth_seed);
    Ok((ticket, sidecar, watcher, trader))
}

// ============================================================================
// Stage 1: Zero-Interaction Watcher Auto-Encapsulation at B[n] Arrival
// ============================================================================

/// Canonical slot and blockhash identity `(slot(B[n]), blockhash(B[n]))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockRef {
    pub slot: u64,
    pub blockhash: Hash,
}

pub fn slot_schedule_tag(chain_id: u64, epoch: u64, slot: u64) -> Tag {
    Tag::new(
        Kind::OwnChain,
        Slot {
            chain_id,
            epoch,
            round: slot,
            outcome: 0,
        },
    )
}

pub fn slot_binding_context(ticket_id: &Hash, block_n: BlockRef, sidecar_digest: &Hash) -> [u8; 32] {
    keccak(&[
        b"wallet-authority/prestaged/slot-ctx/v1",
        ticket_id,
        &block_n.slot.to_le_bytes(),
        &block_n.blockhash,
        sidecar_digest,
    ])
}

/// Setup-free `(t, N)` ML-KEM-768 slot threshold committee member with GGM slot erasure.
pub struct SlotThresholdMember {
    pub member: u32,
    master: Master,
    epoch_sched: Epoch,
    /// What this member did about the key of each slot. It releases, or refuses one block, and after a
    /// refusal releases only for a block built on the one it refused.
    decisions: BTreeMap<u64, SlotDecision>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotDecision {
    Released,
    Refused(BlockRef),
}

/// The FIPS 204 context of a committee member's refusal.
pub const REFUSAL_CTX: &[u8] = b"wallet-authority/prestaged/refusal/v1";

/// What a member signs to refuse: no share of the key of `block_n` on the strength of the beacon block `refused`.
pub fn refusal_statement(chain_id: u64, epoch: u64, member: u32, block_n: BlockRef, refused: BlockRef) -> Hash {
    keccak(&[
        b"wallet-authority/prestaged/refusal-statement/v1",
        &chain_id.to_le_bytes(),
        &epoch.to_le_bytes(),
        &member.to_le_bytes(),
        &block_n.slot.to_le_bytes(),
        &block_n.blockhash,
        &refused.slot.to_le_bytes(),
        &refused.blockhash,
    ])
}

/// A member's refusal, bound to the beacon block it refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotRefusal {
    pub member: u32,
    pub signature: Vec<u8>,
}

/// The committee as a block that carries refusals is checked against: the members' ML-DSA-65 keys, how many
/// shares open a slot's key, and how many members may be corrupt.
#[derive(Clone, Debug)]
pub struct RefusalRoster {
    pub keys: Vec<Vec<u8>>,
    pub threshold: usize,
    pub max_faulty: usize,
}

impl RefusalRoster {
    /// So many refusals that the members left over, with every corrupt one, are fewer than the threshold
    /// (Lean `refusalQuorum`). None if the corrupt alone could open the key or the committee is too small.
    pub fn quorum(&self) -> Option<usize> {
        if self.threshold == 0 || self.max_faulty >= self.threshold {
            return None;
        }
        let q = self.keys.len().checked_sub(self.threshold)?.checked_add(self.max_faulty)?.checked_add(1)?;
        (q <= self.keys.len()).then_some(q)
    }
}

/// Refusals of one beacon block by enough members that the key of `B[n]` has not come out on its strength,
/// and comes out later only for a block built on it (Lean `refusal_certificate_binds_release`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefusalCertificate {
    pub refused: BlockRef,
    pub refusals: Vec<SlotRefusal>,
}

impl RefusalCertificate {
    pub fn verify(&self, roster: &RefusalRoster, chain_id: u64, epoch: u64, block_n: BlockRef) -> bool {
        let Some(quorum) = roster.quorum() else {
            return false;
        };
        let mut seen = BTreeSet::new();
        for r in &self.refusals {
            let Some(pk) = roster.keys.get(r.member as usize) else {
                return false;
            };
            let statement = refusal_statement(chain_id, epoch, r.member, block_n, self.refused);
            if !seen.insert(r.member) || !mldsa65::verify(pk, &statement, REFUSAL_CTX, &r.signature) {
                return false;
            }
        }
        seen.len() >= quorum
    }
}

impl SlotThresholdMember {
    pub fn new(member: u32, secret: Zeroizing<[u8; 32]>, chain_id: u64, epoch: u64, slots: impl IntoIterator<Item = u64>) -> Result<Self, Refusal> {
        let master = Master::from_secret(secret);
        let tags: Vec<Tag> = slots.into_iter().map(|s| slot_schedule_tag(chain_id, epoch, s)).collect();
        let epoch_sched = master.commit(member, &tags).map_err(|e| Refusal::Voucher(match e {
            pqtr_sched::Error::InvalidEpoch => "invalid slot schedule epoch",
            _ => "failed to commit slot schedule",
        }))?;
        Ok(Self {
            member,
            master,
            epoch_sched,
            decisions: BTreeMap::new(),
        })
    }

    pub fn commitment(&self) -> Commitment {
        self.epoch_sched.commitment()
    }

    pub fn publish_slot_key(&self, chain_id: u64, epoch: u64, slot: u64) -> Result<(Commitment, PublishedKey), Refusal> {
        let pk = self
            .epoch_sched
            .publish(slot_schedule_tag(chain_id, epoch, slot))
            .map_err(|_| Refusal::Voucher("unknown slot in schedule"))?;
        Ok((self.commitment(), pk))
    }

    /// Release the member's slot seed for `slot` AFTER `B[n+1]` confirms, immediately puncturing
    /// the slot lane in the member's GGM tree for forward erasure.
    pub fn release_and_erase_slot(&mut self, chain_id: u64, epoch: u64, slot: u64) -> Result<Release, Refusal> {
        if let Some(SlotDecision::Refused(_)) = self.decisions.get(&slot) {
            return Err(Refusal::Latch("this member refused a block for the slot: it releases only for a block built on it".into()));
        }
        self.release_slot(chain_id, epoch, slot)
    }

    /// Refuse to release the key of `block_n` on the strength of the beacon block `refused`, the block after
    /// it whose payload was rejected with no inbox committed. A member refuses one block for a slot, and none
    /// after it released.
    pub fn refuse_release(
        &mut self,
        chain_id: u64,
        epoch: u64,
        block_n: BlockRef,
        refused: BlockRef,
        sign: impl FnOnce(&Hash) -> Vec<u8>,
    ) -> Result<SlotRefusal, Refusal> {
        if refused.slot != block_n.slot.checked_add(1).ok_or(Refusal::Overflow)? {
            return Err(Refusal::Clock("a refusal is of the block in the slot after B[n]"));
        }
        match self.decisions.get(&block_n.slot) {
            Some(SlotDecision::Released) => return Err(Refusal::Latch("this member released the slot's key".into())),
            Some(SlotDecision::Refused(b)) if *b != refused => {
                return Err(Refusal::Latch("this member refused another block for the slot".into()));
            }
            _ => {}
        }
        self.decisions.insert(block_n.slot, SlotDecision::Refused(refused));
        let statement = refusal_statement(chain_id, epoch, self.member, block_n, refused);
        Ok(SlotRefusal { member: self.member, signature: sign(&statement) })
    }

    /// Release after a refusal: only for a block whose parent is the block this member refused.
    pub fn release_after_refusal(&mut self, chain_id: u64, epoch: u64, slot: u64, recovery_parent: &Hash) -> Result<Release, Refusal> {
        match self.decisions.get(&slot) {
            Some(SlotDecision::Refused(b)) if ct_eq_bytes(&b.blockhash, recovery_parent) => self.release_slot(chain_id, epoch, slot),
            Some(SlotDecision::Refused(_)) => Err(Refusal::Latch("the block is not built on the one this member refused".into())),
            _ => Err(Refusal::Latch("this member refused no block for the slot".into())),
        }
    }

    fn release_slot(&mut self, chain_id: u64, epoch: u64, slot: u64) -> Result<Release, Refusal> {
        let tag = slot_schedule_tag(chain_id, epoch, slot);
        let rel = self
            .master
            .release(&self.epoch_sched, tag)
            .map_err(|_| Refusal::Latch("slot already punctured or unavailable".into()))?;
        self.master.puncture_lane(tag);
        self.decisions.insert(slot, SlotDecision::Released);
        Ok(rel)
    }

    pub fn holds_slot(&self, chain_id: u64, epoch: u64, slot: u64) -> bool {
        self.master.covers(slot_schedule_tag(chain_id, epoch, slot))
    }
}

/// Stage-1 ciphertext emitted by the low-value watcher upon seeing `B[n]`, signed under WOTS+C.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpentTicketEtx {
    pub ticket_id: Hash,
    pub block_n: BlockRef,
    pub sidecar_digest: Hash,
    pub encapsulated_k_ticket: Vec<u8>,
    pub ots_signature: OneTimeSignature,
}

impl SpentTicketEtx {
    pub fn signing_digest(&self) -> Hash {
        keccak(&[
            b"wallet-authority/prestaged/spent-etx/v1",
            &self.ticket_id,
            &self.block_n.slot.to_le_bytes(),
            &self.block_n.blockhash,
            &self.sidecar_digest,
            &self.encapsulated_k_ticket,
        ])
    }

    /// Public PTC / block admission check: verifies the WOTS+C signature against
    /// `ticket.ticket_spending_ots_pk` and checks `sealed_under` binds `(ticket_id, B[n], sidecar)`.
    pub fn verify_admission(&self, ticket: &PreStagedTicket, expected_block_n: BlockRef, expected_sidecar_digest: &Hash) -> bool {
        if self.ticket_id != ticket.ticket_id
            || self.block_n != expected_block_n
            || !ct_eq_bytes(&self.sidecar_digest, expected_sidecar_digest)
        {
            return false;
        }
        let ctx = slot_binding_context(&self.ticket_id, self.block_n, &self.sidecar_digest);
        if sealed_under(&self.encapsulated_k_ticket, &ctx) != Ok(true) {
            return false;
        }
        self.ots_signature.verify(&ticket.ticket_spending_ots_pk, &self.signing_digest())
    }
}

/// Self-proving watcher equivocation evidence: two distinct [`SpentTicketEtx`] statements signed
/// under the single-use `ticket_spending_ots_pk`, deterministically voiding the ticket.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WatcherEquivocationEvidence(pub SpentTicketEtx, pub SpentTicketEtx);

impl WatcherEquivocationEvidence {
    pub fn verify(&self, ticket: &PreStagedTicket) -> bool {
        if self.0.ticket_id != ticket.ticket_id || self.1.ticket_id != ticket.ticket_id {
            return false;
        }
        let d0 = self.0.signing_digest();
        let d1 = self.1.signing_digest();
        !ct_eq_bytes(&d0, &d1)
            && self.0.ots_signature.verify(&ticket.ticket_spending_ots_pk, &d0)
            && self.1.ots_signature.verify(&ticket.ticket_spending_ots_pk, &d1)
    }
}

impl WatcherCredentials {
    /// Zero-interaction Stage-1 auto-encapsulation on `B[n]` arrival. Consumes the single-use
    /// WOTS+C spending key so an honest watcher can never sign a second block.
    pub fn auto_encapsulate_on_arrival(
        &mut self,
        chain_id: u64,
        epoch: u64,
        block_n: BlockRef,
        threshold: usize,
        slot_keys: &[(Commitment, PublishedKey)],
    ) -> Result<SpentTicketEtx, Refusal> {
        let ots_sk = self
            .ticket_spending_ots_sk
            .take()
            .ok_or(Refusal::Latch("watcher WOTS+C spending key already consumed".into()))?;
        let tag = slot_schedule_tag(chain_id, epoch, block_n.slot);
        let access = Access::threshold(tag, threshold, slot_keys).map_err(|_| Refusal::Voucher("invalid slot threshold roster"))?;
        let ctx = slot_binding_context(&self.ticket.ticket_id, block_n, &self.sidecar_digest);
        let encapsulated_k_ticket = access
            .encrypt(&ctx, &*self.k_ticket)
            .map_err(|_| Refusal::Voucher("slot threshold encapsulation failed"))?;
        let mut etx = SpentTicketEtx {
            ticket_id: self.ticket.ticket_id,
            block_n,
            sidecar_digest: self.sidecar_digest,
            encapsulated_k_ticket,
            ots_signature: OneTimeSignature {
                public: [0u8; 24],
                salt: 0,
                chains: [[0u8; 24]; 24],
            },
        };
        let digest = etx.signing_digest();
        etx.ots_signature = ots_sk.sign(&digest);
        Ok(etx)
    }

    /// Test-only helper modeling a compromised watcher that swapped `k_ticket` or double-signed.
    #[cfg(test)]
    fn corrupt_encapsulate_with_fake_key(
        ticket: &PreStagedTicket,
        sidecar_digest: Hash,
        ots_seed: Zeroizing<[u8; 32]>,
        fake_k_ticket: &[u8; 32],
        chain_id: u64,
        epoch: u64,
        block_n: BlockRef,
        threshold: usize,
        slot_keys: &[(Commitment, PublishedKey)],
    ) -> SpentTicketEtx {
        let ots_sk = OneTimeKey::from_seed(ots_seed);
        let tag = slot_schedule_tag(chain_id, epoch, block_n.slot);
        let access = Access::threshold(tag, threshold, slot_keys).unwrap();
        let ctx = slot_binding_context(&ticket.ticket_id, block_n, &sidecar_digest);
        let encapsulated_k_ticket = access.encrypt(&ctx, fake_k_ticket).unwrap();
        let mut etx = SpentTicketEtx {
            ticket_id: ticket.ticket_id,
            block_n,
            sidecar_digest,
            encapsulated_k_ticket,
            ots_signature: OneTimeSignature {
                public: [0u8; 24],
                salt: 0,
                chains: [[0u8; 24]; 24],
            },
        };
        let digest = etx.signing_digest();
        etx.ots_signature = ots_sk.sign(&digest);
        etx
    }
}

// ============================================================================
// Stage 2: 1-Slot-Fresh Encrypted Intent Drop + Asymmetric Slot Adjacency + TwoBatchRecovery
// ============================================================================

/// Uniform-looking encrypted intent blob posted to `B[n+1]`'s public inbox:
/// `16-byte blinded PRF locator || AEAD(k_late, LATE_INTENT_DOMAIN || ticket_id || signature || encoded_intent)`,
/// the signature by the round's late-intent key over the ticket, `B[n]`, the round and the intent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncryptedIntentBlob(pub Vec<u8>);

pub fn inbox_commitment(blobs: &[EncryptedIntentBlob]) -> Hash {
    let mut h_inputs: Vec<[u8; 32]> = Vec::with_capacity(blobs.len());
    for b in blobs {
        h_inputs.push(keccak(&[b"wallet-authority/prestaged/inbox-item/v1", &b.0]));
    }
    let len = (blobs.len() as u64).to_le_bytes();
    keccak(&[b"wallet-authority/prestaged/inbox-root/v1", &len, h_inputs.as_flattened()])
}

fn derive_blinded_locator(k_late: &[u8; 32], ticket_id: &Hash, block_n: BlockRef, recovery_round: u8) -> [u8; BLINDED_LOCATOR_LEN] {
    let mut loc = [0u8; BLINDED_LOCATOR_LEN];
    shake256(
        &[
            b"wallet-authority/prestaged/locator/v1",
            k_late,
            ticket_id,
            &block_n.slot.to_le_bytes(),
            &block_n.blockhash,
            &[recovery_round],
        ],
        &mut loc,
    );
    loc
}

fn derive_late_nonce(ticket_id: &Hash, block_n: BlockRef, recovery_round: u8) -> [u8; 12] {
    let mut nonce = [0u8; 12];
    shake256(
        &[
            b"wallet-authority/prestaged/late-nonce/v1",
            ticket_id,
            &block_n.slot.to_le_bytes(),
            &block_n.blockhash,
            &[recovery_round],
        ],
        &mut nonce,
    );
    nonce
}

fn derive_late_aad(ticket_id: &Hash, block_n: BlockRef, recovery_round: u8) -> [u8; 73] {
    let mut aad = [0u8; 73];
    aad[..32].copy_from_slice(ticket_id);
    aad[32..40].copy_from_slice(&block_n.slot.to_le_bytes());
    aad[40..72].copy_from_slice(&block_n.blockhash);
    aad[72] = recovery_round;
    aad
}

impl TraderTicketHandle {
    /// Encrypt a fresh 1-slot-latency EVM or Solana swap/transfer [`Payload`] (and optional
    /// standard-tier [`Quote`]) under `k_late` for `B[n+1]`'s public inbox (`recovery_round = 0`)
    /// or a [`TwoBatchRecovery::DeferredReleaseResubmit`] inbox (`recovery_round = 1`).
    pub fn encrypt_fresh_intent(
        &mut self,
        block_n: BlockRef,
        recovery_round: u8,
        payload: &Payload,
        quote: Option<&Quote>,
    ) -> Result<EncryptedIntentBlob, Refusal> {
        if quote.is_some_and(|q| q.0.len() > MAX_TICKET_ITEMS) {
            return Err(Refusal::Limits("too many quoted holdings"));
        }
        let key = self
            .late_auth
            .get_mut(recovery_round as usize)
            .ok_or(Refusal::Voucher("no such round of a late intent"))?
            .take()
            .ok_or(Refusal::Latch("the late-intent key of this round has signed".into()))?;
        let encoded_intent = encode_late_intent(payload, quote);
        let signature = key.sign(&late_intent_digest(&self.ticket_id, block_n, recovery_round, &encoded_intent));
        let mut plaintext =
            Zeroizing::new(Vec::with_capacity(LATE_INTENT_DOMAIN.len() + 32 + OneTimeSignature::LEN + encoded_intent.len()));
        plaintext.extend_from_slice(LATE_INTENT_DOMAIN);
        plaintext.extend_from_slice(&self.ticket_id);
        plaintext.extend_from_slice(&signature.encode());
        plaintext.extend_from_slice(&encoded_intent);

        let locator = derive_blinded_locator(&self.k_late, &self.ticket_id, block_n, recovery_round);
        let nonce = derive_late_nonce(&self.ticket_id, block_n, recovery_round);
        let aad = derive_late_aad(&self.ticket_id, block_n, recovery_round);
        let ct = aead_seal(self.cipher, &self.k_late, &nonce, &aad, &plaintext)?;

        let mut blob = Vec::with_capacity(BLINDED_LOCATOR_LEN + ct.len());
        blob.extend_from_slice(&locator);
        blob.extend_from_slice(&ct);
        Ok(EncryptedIntentBlob(blob))
    }
}

/// Execution payload status of a child beacon block `B[n+1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PayloadStatus {
    /// Beacon header attested AND execution payload valid.
    Valid,
    /// Beacon header attested at `slot == s + 1`, execution payload rejected (ePBS empty/rejected payload).
    Rejected { attested_inbox_root: Option<Hash> },
}

/// Child block `B[n+1]` observed at Stage 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChildBlock {
    pub slot: u64,
    pub blockhash: Hash,
    pub parent_hash: Hash,
    pub etx_seen: bool,
    pub payload_status: PayloadStatus,
    pub inbox: Vec<EncryptedIntentBlob>,
}

/// Two-batch recovery path when `B[n+1]`'s beacon header was attested at `slot(B[n]) + 1`
/// and its execution payload was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TwoBatchRecovery {
    /// `B[n+1]`'s attested beacon header committed `attested_inbox_root = Some(root)`:
    /// `B[n+2]` (`slot == s + 2`) carries forward the exact `s + 1` inbox matching `root` and
    /// unwraps Batch 1 (`B[n]`) alongside Batch 2 at top-of-block.
    AttestedInboxCarryover { carried_inbox: Vec<EncryptedIntentBlob> },
    /// `B[n+1]`'s beacon header committed no inbox root, and `refusals` shows that enough members refused
    /// that very block: `B[n+2]` (`slot == s + 2`) commits a fresh `recovery_round = 1` `y_blob` inbox, the
    /// members that refused release for it, and the ticket unwraps at `B[n+3]`.
    DeferredReleaseResubmit {
        refusals: RefusalCertificate,
        recovery_inbox: Vec<EncryptedIntentBlob>,
    },
}

/// Reason a pre-staged ticket transitioned to [`TicketOutcome::VoidRefunded`] without revert burn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VoidReason {
    /// `slot(B[n+1]) > slot(B[n]) + 1`: asymmetric slot-adjacency guard blocked delayed-fork Reorg Case 4.
    MissedAdjacentSlot { ticket_slot: u64, child_slot: u64 },
    /// `SpentTicketEtx` was not marked seen by `B[n+1]`'s PTC bitfield.
    EtxUnseen,
    /// `WatcherEquivocationEvidence` convicted the low-value watcher of double-signing.
    WatcherEquivocated,
    /// `TwoBatchRecovery` missed the adjacent recovery slot `s + 2` or suffered a second payload rejection.
    TwoBatchRecoveryExpired { expected_slot: u64, got_slot: u64 },
}

/// Terminal deterministic outcome of a [`PreStagedTicket`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TicketOutcome {
    /// Voided and gas refunded cleanly with zero EVM/Solana revert burn.
    VoidRefunded(VoidReason),
    /// Unwrapped cleanly and no matching `y_blob` was posted in `B[n+1]`'s inbox: zero state mutation.
    NoOpClean,
    /// Rejected deterministically at Stage 3 without mutating [`State`].
    RejectedInvalidEncapsulation,
    RejectedInvalidSidecar,
    RejectedCommitmentMismatch,
    RejectedExpired { exec_slot: u64, expires_slot: u64 },
    RejectedGasLimitExceeded { got_gas: u64, max_gas: u64 },
    RejectedBounds(BoundsViolation),
    RejectedWalletPolicy(Refusal),
    /// Admitted through `decode_evm` / `decode_solana`, [`IntentBounds`], and [`State`] spend floors.
    Executed {
        payload: Payload,
        effects: Vec<SemanticEffect>,
        next_commitment: Digest,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum MachineState {
    Staged,
    Encapsulated {
        chain_id: u64,
        epoch: u64,
        etx: std::sync::Arc<SpentTicketEtx>,
    },
    AwaitingTwoBatchRecovery {
        chain_id: u64,
        epoch: u64,
        etx: std::sync::Arc<SpentTicketEtx>,
        b_n1_slot: u64,
        b_n1_hash: Hash,
        attested_inbox_root: Option<Hash>,
    },
    ReadyForTopOfBlock {
        chain_id: u64,
        epoch: u64,
        etx: std::sync::Arc<SpentTicketEtx>,
        inbox: Vec<EncryptedIntentBlob>,
        recovery_round: u8,
        min_exec_slot: u64,
    },
    Finalized(TicketOutcome),
}

/// Deterministic 4-stage state machine for one [`PreStagedTicket`].
#[derive(Clone, Debug)]
pub struct PreStagedTicketMachine {
    pub ticket: PreStagedTicket,
    pub sidecar: PreStagedSidecar,
    state: MachineState,
}

impl PreStagedTicketMachine {
    pub fn new(ticket: PreStagedTicket, sidecar: PreStagedSidecar) -> Result<Self, Refusal> {
        if ticket.ticket_id != sidecar.ticket_id || ticket.max_gas == 0 {
            return Err(Refusal::Malformed("ticket and sidecar mismatch".into()));
        }
        Ok(Self {
            ticket,
            sidecar,
            state: MachineState::Staged,
        })
    }

    pub fn outcome(&self) -> Option<&TicketOutcome> {
        match &self.state {
            MachineState::Finalized(o) => Some(o),
            _ => None,
        }
    }

    /// Void on [`WatcherEquivocationEvidence`], while `B[n+1]` has not committed its inbox.
    pub fn slash_watcher_equivocation(&mut self, evidence: &WatcherEquivocationEvidence) -> Result<TicketOutcome, Refusal> {
        // Once `B[n+1]` has committed its inbox the ticket runs whatever the watcher signs: evidence taken
        // later would let the holder of the one-time key read what the released key opens and then withdraw.
        if !matches!(self.state, MachineState::Staged | MachineState::Encapsulated { .. }) {
            return Err(Refusal::Voucher("the inbox is committed or the ticket is done: the watcher's statements no longer count"));
        }
        if !evidence.verify(&self.ticket) {
            return Err(Refusal::Approval("invalid watcher equivocation evidence"));
        }
        let out = TicketOutcome::VoidRefunded(VoidReason::WatcherEquivocated);
        self.state = MachineState::Finalized(out.clone());
        Ok(out)
    }

    /// Stage 1 transition: admit `etx` at `B[n]` after verifying its WOTS+C spending signature
    /// and ML-KEM-768 slot context binding.
    pub fn admit_stage1_etx(&mut self, chain_id: u64, epoch: u64, block_n: BlockRef, etx: SpentTicketEtx) -> Result<(), Refusal> {
        if !matches!(self.state, MachineState::Staged) {
            return Err(Refusal::Voucher("ticket is not in Stage 0"));
        }
        let sidecar_digest = self.sidecar.digest();
        if !etx.verify_admission(&self.ticket, block_n, &sidecar_digest) {
            return Err(Refusal::Approval("SpentTicketEtx failed WOTS+C or slot context admission"));
        }
        self.state = MachineState::Encapsulated {
            chain_id,
            epoch,
            etx: std::sync::Arc::new(etx),
        };
        Ok(())
    }

    /// Stage 2 transition at child block `B[n+1]`: enforces **Asymmetric Slot Adjacency**
    /// (`slot(B[n+1]) == slot(B[n]) + 1`), transitioning missed-slot delays (`slot > s + 1`)
    /// deterministically to [`TicketOutcome::VoidRefunded`].
    pub fn on_child_block(&mut self, child: ChildBlock) -> Result<Option<TicketOutcome>, Refusal> {
        let MachineState::Encapsulated { chain_id, epoch, etx } = &self.state else {
            return Err(Refusal::Voucher("ticket is not awaiting B[n+1]"));
        };
        let block_n = etx.block_n;
        if child.parent_hash != block_n.blockhash {
            return Err(Refusal::Malformed("B[n+1] parent_hash does not match B[n]".into()));
        }
        if child.slot <= block_n.slot {
            return Err(Refusal::Clock("B[n+1] slot does not advance past B[n]"));
        }
        // Asymmetric Slot Adjacency: any missed slot (slot > s + 1) voids cleanly without revert burn.
        if child.slot > block_n.slot + 1 {
            let out = TicketOutcome::VoidRefunded(VoidReason::MissedAdjacentSlot {
                ticket_slot: block_n.slot,
                child_slot: child.slot,
            });
            self.state = MachineState::Finalized(out.clone());
            return Ok(Some(out));
        }
        if !child.etx_seen {
            let out = TicketOutcome::VoidRefunded(VoidReason::EtxUnseen);
            self.state = MachineState::Finalized(out.clone());
            return Ok(Some(out));
        }
        match child.payload_status {
            PayloadStatus::Valid => {
                self.state = MachineState::ReadyForTopOfBlock {
                    chain_id: *chain_id,
                    epoch: *epoch,
                    etx: etx.clone(),
                    inbox: child.inbox,
                    recovery_round: 0,
                    min_exec_slot: child.slot.checked_add(1).ok_or(Refusal::Overflow)?,
                };
                Ok(None)
            }
            PayloadStatus::Rejected { attested_inbox_root } => {
                self.state = MachineState::AwaitingTwoBatchRecovery {
                    chain_id: *chain_id,
                    epoch: *epoch,
                    etx: etx.clone(),
                    b_n1_slot: child.slot,
                    b_n1_hash: child.blockhash,
                    attested_inbox_root,
                };
                Ok(None)
            }
        }
    }

    /// Complete Stage 2 via [`TwoBatchRecovery`] at `B[n+2]` (`slot == s + 2`) when `B[n+1]`'s
    /// beacon header was attested at `s + 1` and its execution payload was rejected.
    pub fn on_two_batch_recovery(
        &mut self,
        b_n2_slot: u64,
        b_n2_parent_hash: Hash,
        b_n2_payload_valid: bool,
        recovery: TwoBatchRecovery,
        roster: &RefusalRoster,
    ) -> Result<Option<TicketOutcome>, Refusal> {
        let MachineState::AwaitingTwoBatchRecovery {
            chain_id,
            epoch,
            etx,
            b_n1_slot,
            b_n1_hash,
            attested_inbox_root,
        } = &self.state
        else {
            return Err(Refusal::Voucher("ticket is not awaiting TwoBatchRecovery"));
        };
        if b_n2_parent_hash != *b_n1_hash {
            return Err(Refusal::Malformed("recovery block parent_hash does not match attested B[n+1]".into()));
        }
        if b_n2_slot <= *b_n1_slot {
            return Err(Refusal::Clock("recovery block slot does not advance"));
        }
        let want_slot = b_n1_slot + 1;
        if b_n2_slot > want_slot || !b_n2_payload_valid {
            let out = TicketOutcome::VoidRefunded(VoidReason::TwoBatchRecoveryExpired {
                expected_slot: want_slot,
                got_slot: b_n2_slot,
            });
            self.state = MachineState::Finalized(out.clone());
            return Ok(Some(out));
        }
        match recovery {
            TwoBatchRecovery::AttestedInboxCarryover { carried_inbox } => {
                let Some(want_root) = attested_inbox_root else {
                    return Err(Refusal::Voucher("B[n+1] beacon header committed no attested_inbox_root"));
                };
                if !ct_eq_bytes(&inbox_commitment(&carried_inbox), want_root) {
                    return Err(Refusal::Malformed("carried inbox does not match B[n+1] attested_inbox_root".into()));
                }
                self.state = MachineState::ReadyForTopOfBlock {
                    chain_id: *chain_id,
                    epoch: *epoch,
                    etx: etx.clone(),
                    inbox: carried_inbox,
                    recovery_round: 0,
                    min_exec_slot: b_n2_slot,
                };
                Ok(None)
            }
            TwoBatchRecovery::DeferredReleaseResubmit { refusals, recovery_inbox } => {
                // An inbox the header committed is carried, never replaced: members may have released for it.
                if attested_inbox_root.is_some() {
                    return Err(Refusal::Voucher("B[n+1] committed an inbox: it is carried forward, not replaced"));
                }
                // Nobody's word that the key is not out: the refusals of this very block by a quorum.
                let refused = BlockRef { slot: *b_n1_slot, blockhash: *b_n1_hash };
                if refusals.refused != refused || !refusals.verify(roster, *chain_id, *epoch, etx.block_n) {
                    return Err(Refusal::Voucher("no certificate of refusals of the rejected B[n+1]"));
                }
                self.state = MachineState::ReadyForTopOfBlock {
                    chain_id: *chain_id,
                    epoch: *epoch,
                    etx: etx.clone(),
                    inbox: recovery_inbox,
                    recovery_round: 1,
                    min_exec_slot: b_n2_slot.checked_add(1).ok_or(Refusal::Overflow)?,
                };
                Ok(None)
            }
        }
    }

    /// Stage 3 Top-of-Block deterministic resolution:
    /// unwraps `k_ticket` -> decrypts `c_sidecar` -> checks `com_env` -> verifies Stage-0 wallet
    /// device quorum -> unwraps `k_late` -> opens `y_blob` (or no-ops cleanly) -> enforces `max_gas`
    /// -> runs fail-closed `decode_evm` / `decode_solana` -> enforces [`IntentBounds`] and [`State`]
    /// sliding-window spend/allowance caps.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_top_of_block(
        &mut self,
        exec_slot: u64,
        threshold: usize,
        slot_keys: &[(Commitment, PublishedKey)],
        releases: &[Release],
        charter: &Charter,
        wallet_state: &mut State,
        device_keys: &DeviceKeys,
        proven: &Proven,
        consumed_tickets: &mut BTreeSet<Hash>,
    ) -> Result<TicketOutcome, Refusal> {
        let (outcome, next) = self.resolve_top_of_block(
            exec_slot, threshold, slot_keys, releases, charter, wallet_state, device_keys, proven, consumed_tickets,
        )?;
        if let Some(next) = next {
            *wallet_state = next;
        }
        Ok(outcome)
    }

    // Only fresh execution produces state. A cached outcome can be queried again without a second turn.
    #[allow(clippy::too_many_arguments)]
    fn resolve_top_of_block(
        &mut self,
        exec_slot: u64,
        threshold: usize,
        slot_keys: &[(Commitment, PublishedKey)],
        releases: &[Release],
        charter: &Charter,
        wallet_state: &State,
        device_keys: &DeviceKeys,
        proven: &Proven,
        consumed_tickets: &mut BTreeSet<Hash>,
    ) -> Result<(TicketOutcome, Option<State>), Refusal> {
        if let MachineState::Finalized(done) = &self.state {
            return Ok((done.clone(), None));
        }
        let MachineState::ReadyForTopOfBlock {
            chain_id,
            epoch,
            etx,
            inbox,
            recovery_round,
            min_exec_slot,
        } = &self.state
        else {
            return Err(Refusal::Voucher("ticket is not ready for Stage 3 top-of-block execution"));
        };
        if exec_slot < *min_exec_slot {
            return Err(Refusal::Clock("Stage 3 execution attempted before key-release slot"));
        }
        // 1. Unwrap k_ticket via (t, N) ML-KEM-768 threshold schedule (with deterministic FO wrap re-check).
        // A roster that cannot be used refuses the call and leaves the ticket as it was.
        let tag = slot_schedule_tag(*chain_id, *epoch, etx.block_n.slot);
        let access = Access::threshold(tag, threshold, slot_keys).map_err(|_| Refusal::Voucher("invalid slot threshold roster"))?;
        if !consumed_tickets.insert(self.ticket.ticket_id) {
            return Err(Refusal::Voucher("duplicate ticket_id replay"));
        }

        let finish = |this: &mut Self, outcome: TicketOutcome| {
            this.state = MachineState::Finalized(outcome.clone());
            Ok((outcome, None))
        };

        let ctx = slot_binding_context(&self.ticket.ticket_id, etx.block_n, &etx.sidecar_digest);
        let unwrapped_raw = match access.decrypt(&ctx, &etx.encapsulated_k_ticket, releases) {
            Ok(bytes) => Zeroizing::new(bytes),
            Err(pqtr_sched::Error::InsufficientReleases) => {
                consumed_tickets.remove(&self.ticket.ticket_id);
                return Err(Refusal::Voucher("insufficient slot key releases to execute block"));
            }
            Err(_) => return finish(self, TicketOutcome::RejectedInvalidEncapsulation),
        };
        if unwrapped_raw.len() != 32 {
            return finish(self, TicketOutcome::RejectedInvalidEncapsulation);
        }
        let mut k_ticket = Zeroizing::new([0u8; 32]);
        k_ticket.copy_from_slice(&unwrapped_raw);

        // 2. Decrypt c_sidecar and verify com_env in constant time.
        let aad = sidecar_aad(
            &self.ticket.ticket_id,
            &self.ticket.wallet_charter_digest,
            self.ticket.max_gas,
            &self.ticket.ticket_spending_ots_pk,
        );
        let Ok(env_bytes) = aead_open(
            self.sidecar.cipher,
            &k_ticket,
            &sidecar_nonce(&self.ticket.ticket_id),
            &aad,
            &self.sidecar.c_sidecar,
        )
        .map(Zeroizing::new) else {
            return finish(self, TicketOutcome::RejectedInvalidSidecar);
        };

        let expected_com = compute_com_env(
            &self.ticket.ticket_id,
            &self.ticket.wallet_charter_digest,
            self.ticket.max_gas,
            &self.ticket.ticket_spending_ots_pk,
            &env_bytes,
        );
        if !ct_eq_bytes(&expected_com, &self.ticket.com_env) {
            return finish(self, TicketOutcome::RejectedCommitmentMismatch);
        }

        let Some(tx_env) = decode_ticket_envelope(&env_bytes) else {
            return finish(self, TicketOutcome::RejectedInvalidSidecar);
        };
        if tx_env.ticket_id != self.ticket.ticket_id || tx_env.cipher != self.sidecar.cipher {
            return finish(self, TicketOutcome::RejectedCommitmentMismatch);
        }
        if exec_slot > tx_env.bounds.expires_slot {
            return finish(
                self,
                TicketOutcome::RejectedExpired {
                    exec_slot,
                    expires_slot: tx_env.bounds.expires_slot,
                },
            );
        }

        // 3. Verify Stage-0 wallet device quorum authorization and stripped-signature claims.
        let claims = match verify_envelope_quorum(
            charter,
            wallet_state,
            device_keys,
            self.ticket.max_gas,
            &self.ticket.ticket_spending_ots_pk,
            &tx_env,
        ) {
            Ok(c) => c,
            Err(r) => return finish(self, TicketOutcome::RejectedWalletPolicy(r)),
        };
        if !claims.iter().all(|c| proven.holds(c)) {
            return finish(
                self,
                TicketOutcome::RejectedWalletPolicy(Refusal::Aggregate("a stripped signature that nothing proves".into())),
            );
        }

        // 4. Locate and open y_blob under k_late, or clean No-Op if no valid y_blob was posted.
        let want_locator = derive_blinded_locator(&tx_env.k_late, &self.ticket.ticket_id, etx.block_n, *recovery_round);
        let late_nonce = derive_late_nonce(&self.ticket.ticket_id, etx.block_n, *recovery_round);
        let late_aad = derive_late_aad(&self.ticket.ticket_id, etx.block_n, *recovery_round);
        let Some(late_auth_pk) = tx_env.late_auth_pks.get(*recovery_round as usize) else {
            return finish(self, TicketOutcome::NoOpClean);
        };

        let mut opened_body: Option<Zeroizing<Vec<u8>>> = None;
        for blob in inbox {
            if blob.0.len() <= BLINDED_LOCATOR_LEN {
                continue;
            }
            let (loc, ct) = blob.0.split_at(BLINDED_LOCATOR_LEN);
            if !ct_eq_bytes(loc, &want_locator) {
                continue;
            }
            if let Ok(plain) = aead_open(tx_env.cipher, &tx_env.k_late, &late_nonce, &late_aad, ct) {
                let plain = Zeroizing::new(plain);
                let prefix_len = LATE_INTENT_DOMAIN.len() + 32;
                let body_at = prefix_len + OneTimeSignature::LEN;
                if plain.len() < body_at
                    || !ct_eq_bytes(&plain[..LATE_INTENT_DOMAIN.len()], LATE_INTENT_DOMAIN)
                    || !ct_eq_bytes(&plain[LATE_INTENT_DOMAIN.len()..prefix_len], &self.ticket.ticket_id)
                {
                    continue;
                }
                // A blob that opens under `k_late` is anybody's who read the envelope. The intent is the
                // trader's only if the round's late-intent key signed it.
                let Ok(signature) = OneTimeSignature::decode(&plain[prefix_len..body_at]) else {
                    continue;
                };
                let signed = late_intent_digest(&self.ticket.ticket_id, etx.block_n, *recovery_round, &plain[body_at..]);
                if signature.verify(late_auth_pk, &signed) {
                    opened_body = Some(Zeroizing::new(plain[body_at..].to_vec()));
                    break;
                }
            }
        }

        let Some(late_bytes) = opened_body else {
            return finish(self, TicketOutcome::NoOpClean);
        };
        let Some((payload, quote)) = decode_late_intent(&late_bytes) else {
            return finish(
                self,
                TicketOutcome::RejectedWalletPolicy(Refusal::Malformed("malformed late intent body".into())),
            );
        };

        // 5. Enforce PreStagedTicket.max_gas before and alongside fail-closed semantic decoding.
        let got_gas = match payload_gas_units(&payload) {
            Ok(g) => g,
            Err(r) => return finish(self, TicketOutcome::RejectedWalletPolicy(r)),
        };
        if got_gas > self.ticket.max_gas {
            return finish(
                self,
                TicketOutcome::RejectedGasLimitExceeded {
                    got_gas,
                    max_gas: self.ticket.max_gas,
                },
            );
        }

        // 6. Run decode_evm / decode_solana fail-closed semantic decoding.
        let effects = match payload.decode(charter, &wallet_state.limits, wallet_state.clock) {
            Ok(eff) => eff,
            Err(r) => return finish(self, TicketOutcome::RejectedWalletPolicy(r)),
        };

        // 7. Enforce IntentBounds sub-charter.
        if let Err(violation) = tx_env.bounds.check(&effects) {
            return finish(self, TicketOutcome::RejectedBounds(violation));
        }

        // 8. Enforce floor::State freeze + sliding-window spend/allowance/slippage/drawdown caps atomically.
        let mut next_state = wallet_state.clone();
        if tx_env.tier != TicketTier::Cold && next_state.clock < next_state.frozen_until {
            return finish(self, TicketOutcome::RejectedWalletPolicy(Refusal::Frozen(next_state.frozen_until)));
        }
        if tx_env.tier == TicketTier::Cold {
            let Some(n) = next_state.cold_nonce.checked_add(1) else {
                return finish(self, TicketOutcome::RejectedWalletPolicy(Refusal::Overflow));
            };
            next_state.cold_nonce = n;
        } else {
            let Some(n) = next_state.nonce.checked_add(1) else {
                return finish(self, TicketOutcome::RejectedWalletPolicy(Refusal::Overflow));
            };
            next_state.nonce = n;
        }
        if let Err(r) = next_state.spend(charter, tx_env.tier.floor_tier(), &effects, quote.as_ref()) {
            return finish(self, TicketOutcome::RejectedWalletPolicy(r));
        }
        let Some(turns) = next_state.turns.checked_add(1) else {
            return finish(self, TicketOutcome::RejectedWalletPolicy(Refusal::Overflow));
        };
        next_state.turns = turns;
        let step_digest = Wire::default()
            .raw(&self.ticket.ticket_id)
            .raw(&payload.digest())
            .digest(b"wallet-authority.prestaged-turn/v1");
        next_state.history = Wire::default()
            .raw(&wallet_state.history)
            .raw(&step_digest)
            .digest(b"wallet-authority.history/v1");
        let next_commitment = next_state.commitment();
        let outcome = TicketOutcome::Executed { payload, effects, next_commitment };
        self.state = MachineState::Finalized(outcome.clone());
        Ok((outcome, Some(next_state)))
    }
}

impl VoucherMember {
    /// Run a ticket against this member's own copy of the wallet. If it ran effects the member has checked a
    /// turn: the transaction the trader named, which the committee's voucher carries to the chain outside.
    #[allow(clippy::too_many_arguments)]
    pub fn check_ticket(
        &self,
        machine: &mut PreStagedTicketMachine,
        exec_slot: u64,
        threshold: usize,
        slot_keys: &[(Commitment, PublishedKey)],
        releases: &[Release],
        keys: &DeviceKeys,
        proven: &Proven,
        consumed_tickets: &mut BTreeSet<Hash>,
        expires: u64,
    ) -> Result<(TicketOutcome, Option<Checked>), Refusal> {
        if self.state.clock > expires {
            return Err(Refusal::Voucher("expired"));
        }
        let (outcome, next) =
            machine.resolve_top_of_block(exec_slot, threshold, slot_keys, releases, &self.charter, &self.state, keys, proven, consumed_tickets)?;
        let checked = match (&outcome, next) {
            (TicketOutcome::Executed { payload, effects, next_commitment }, Some(next)) => Some(Checked {
                lock: Lock {
                    wallet: self.charter.digest(),
                    policy: self.state.limits.digest(),
                    effects: effects_digest(effects),
                    payload: payload.digest(),
                    turn: self.state.turns,
                    after: *next_commitment,
                    expires,
                },
                message: payload.signing_bytes(&self.state.limits)?,
                next,
            }),
            _ => None,
        };
        Ok((outcome, checked))
    }
}

/// Extract gas limit (EVM EIP-2930/EIP-1559) or compute-unit ceiling (Solana) to enforce `PreStagedTicket::max_gas`.
fn payload_gas_units(payload: &Payload) -> Result<u64, Refusal> {
    match payload {
        Payload::Evm(tx) => {
            let (kind, body) = tx.split_first().ok_or_else(|| Refusal::Malformed("empty EVM tx".into()))?;
            let gas_at = match kind {
                1 => 3,
                2 => 4,
                _ => return Err(Refusal::Unknown("a transaction of another type")),
            };
            let r = Rlp::new(body);
            let b = r
                .at(gas_at)
                .and_then(|x| x.data())
                .map_err(|e| Refusal::Malformed(e.to_string()))?;
            if b.first() == Some(&0) || b.len() > 8 {
                return Err(Refusal::Malformed("malformed EVM gas limit".into()));
            }
            let mut buf = [0u8; 8];
            buf[8 - b.len()..].copy_from_slice(b);
            Ok(u64::from_be_bytes(buf))
        }
        Payload::Solana(message) => {
            let m = parse_solana_message(message).map_err(Refusal::Malformed)?;
            let mut explicit_cu: Option<u64> = None;
            let mut non_budget_ixs: u64 = 0;
            for ix in &m.instructions {
                let prog = m
                    .static_keys
                    .get(ix.program_idx as usize)
                    .ok_or_else(|| Refusal::Malformed("program index out of bounds".into()))?;
                if *prog == COMPUTE_BUDGET_PROGRAM_ID {
                    if ix.data.len() == 5 && ix.data[0] == 2 {
                        let cu = u32::from_le_bytes(ix.data[1..5].try_into().expect("four bytes")) as u64;
                        explicit_cu = Some(cu);
                    }
                } else {
                    non_budget_ixs = non_budget_ixs.saturating_add(1);
                }
            }
            Ok(explicit_cu.unwrap_or_else(|| non_budget_ixs.saturating_mul(200_000)))
        }
        Payload::TokenPermit(_) | Payload::Permit2(_) => Ok(0),
    }
}

// ============================================================================
// Canonical Binary Encoding for TicketEnvelope and LateIntent
// ============================================================================

fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_u128(out: &mut Vec<u8>, v: u128) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    put_u64(out, b.len() as u64);
    out.extend_from_slice(b);
}

fn get_u8(b: &mut &[u8]) -> Option<u8> {
    take::<1>(b).map(|[x]| x)
}

fn get_u64(b: &mut &[u8]) -> Option<u64> {
    take::<8>(b).map(u64::from_le_bytes)
}

fn get_u128(b: &mut &[u8]) -> Option<u128> {
    take::<16>(b).map(u128::from_le_bytes)
}

fn get_bytes(b: &mut &[u8]) -> Option<Vec<u8>> {
    let len = usize::try_from(get_u64(b)?).ok()?;
    let (chunk, rest) = b.split_at_checked(len)?;
    *b = rest;
    Some(chunk.to_vec())
}

fn encode_party(out: &mut Vec<u8>, p: &Party) {
    match p {
        Party::Solana(a) => {
            out.push(0);
            out.extend_from_slice(a);
        }
        Party::Evm { chain_id, address } => {
            out.push(1);
            put_u64(out, *chain_id);
            out.extend_from_slice(address);
        }
    }
}

fn decode_party(b: &mut &[u8]) -> Option<Party> {
    match get_u8(b)? {
        0 => Some(Party::Solana(take(b)?)),
        1 => Some(Party::Evm {
            chain_id: get_u64(b)?,
            address: take(b)?,
        }),
        _ => None,
    }
}

fn encode_asset(out: &mut Vec<u8>, a: &Asset) {
    match a {
        Asset::Sol => out.push(0),
        Asset::Spl(m) => {
            out.push(1);
            out.extend_from_slice(m);
        }
        Asset::EvmNative(c) => {
            out.push(2);
            put_u64(out, *c);
        }
        Asset::Erc20 { chain_id, token } => {
            out.push(3);
            put_u64(out, *chain_id);
            out.extend_from_slice(token);
        }
    }
}

fn decode_asset(b: &mut &[u8]) -> Option<Asset> {
    match get_u8(b)? {
        0 => Some(Asset::Sol),
        1 => Some(Asset::Spl(take(b)?)),
        2 => Some(Asset::EvmNative(get_u64(b)?)),
        3 => Some(Asset::Erc20 {
            chain_id: get_u64(b)?,
            token: take(b)?,
        }),
        _ => None,
    }
}

fn encode_approval(out: &mut Vec<u8>, approval: &Approval) {
    put_u64(out, approval.len() as u64);
    for (idx, proof) in approval {
        out.push(*idx);
        match proof {
            Proof::Signature(sig) => {
                out.push(0);
                put_bytes(out, sig);
            }
            Proof::Stripped(c) => {
                out.push(1);
                out.extend_from_slice(c);
            }
            Proof::Leaf(leaf) => {
                out.push(2);
                put_bytes(out, &leaf.signature.encode());
                out.extend_from_slice(&leaf.path.index.to_le_bytes());
                put_u64(out, leaf.path.siblings.len() as u64);
                out.extend_from_slice(leaf.path.siblings.as_flattened());
            }
            Proof::Jorts(wire) => {
                out.push(4);
                put_bytes(out, wire);
            }
            Proof::ZkPasskey(zk) => {
                out.push(3);
                put_bytes(out, &zk.to_bytes());
            }
        }
    }
}

fn decode_approval(b: &mut &[u8]) -> Option<Approval> {
    let count = usize::try_from(get_u64(b)?).ok()?;
    if count > 32 {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let idx = get_u8(b)?;
        let proof = match get_u8(b)? {
            0 => Proof::Signature(get_bytes(b)?),
            4 => {
                let wire = get_bytes(b)?;
                if wire.len() != dregg_belt::jorts_keccak::Profile::Std128Jorts.wire_bytes() {
                    return None;
                }
                Proof::Jorts(wire)
            }
            1 => Proof::Stripped(take(b)?),
            2 => {
                let sig_bytes = get_bytes(b)?;
                let signature = OneTimeSignature::decode(&sig_bytes).ok()?;
                let index = u32::from_le_bytes(take(b)?);
                let depth = usize::try_from(get_u64(b)?).ok()?;
                if depth > 32 {
                    return None;
                }
                let siblings = (0..depth).map(|_| take::<32>(b)).collect::<Option<Vec<_>>>()?;
                Proof::Leaf(Box::new(LeafSignature {
                    signature,
                    path: MerklePath { index, siblings },
                }))
            }
            3 => {
                let raw = get_bytes(b)?;
                Proof::ZkPasskey(Box::new(crate::quorum::ZkPasskeyApproval::from_bytes(&raw)?))
            }
            _ => return None,
        };
        out.push((idx, proof));
    }
    Some(out)
}

pub fn encode_ticket_envelope(env: &TicketEnvelope) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&env.ticket_id);
    out.extend_from_slice(&env.wallet_charter_digest);
    put_u64(&mut out, env.key_epoch);
    put_u64(&mut out, env.freeze_epoch);
    out.extend_from_slice(&env.limits_digest);
    out.push(env.tier as u8);
    out.push(env.cipher as u8);
    out.extend_from_slice(&*env.k_late);
    out.extend_from_slice(env.late_auth_pks.as_flattened());
    out.extend_from_slice(&env.env_salt);

    put_u64(&mut out, env.bounds.allowed_targets.len() as u64);
    for p in &env.bounds.allowed_targets {
        encode_party(&mut out, p);
    }
    put_u64(&mut out, env.bounds.allowed_sell_assets.len() as u64);
    for a in &env.bounds.allowed_sell_assets {
        encode_asset(&mut out, a);
    }
    put_u128(&mut out, env.bounds.max_spend_delta);
    match &env.bounds.min_out_floor {
        None => out.push(0),
        Some((asset, floor)) => {
            out.push(1);
            encode_asset(&mut out, asset);
            put_u128(&mut out, *floor);
        }
    }
    out.push(env.bounds.allow_approvals as u8);
    put_u64(&mut out, env.bounds.expires_slot);

    encode_approval(&mut out, &env.approval);
    encode_approval(&mut out, &env.witnesses);
    out
}

pub fn decode_ticket_envelope(mut b: &[u8]) -> Option<TicketEnvelope> {
    let ticket_id: Hash = take(&mut b)?;
    let wallet_charter_digest: Digest = take(&mut b)?;
    let key_epoch = get_u64(&mut b)?;
    let freeze_epoch = get_u64(&mut b)?;
    let limits_digest: Digest = take(&mut b)?;
    let tier = TicketTier::from_u8(get_u8(&mut b)?)?;
    let cipher = AeadCipher::from_u8(get_u8(&mut b)?)?;
    let k_late_raw: [u8; 32] = take(&mut b)?;
    let k_late = Zeroizing::new(k_late_raw);
    let late_auth_pks: [Hash; LATE_AUTH_ROUNDS] = [take(&mut b)?, take(&mut b)?];
    let env_salt: [u8; 32] = take(&mut b)?;

    let t_count = usize::try_from(get_u64(&mut b)?).ok()?;
    if t_count > MAX_TICKET_ITEMS {
        return None;
    }
    let mut allowed_targets = Vec::with_capacity(t_count);
    for _ in 0..t_count {
        allowed_targets.push(decode_party(&mut b)?);
    }

    let a_count = usize::try_from(get_u64(&mut b)?).ok()?;
    if a_count > MAX_TICKET_ITEMS {
        return None;
    }
    let mut allowed_sell_assets = Vec::with_capacity(a_count);
    for _ in 0..a_count {
        allowed_sell_assets.push(decode_asset(&mut b)?);
    }

    let max_spend_delta = get_u128(&mut b)?;
    let min_out_floor = match get_u8(&mut b)? {
        0 => None,
        1 => Some((decode_asset(&mut b)?, get_u128(&mut b)?)),
        _ => return None,
    };
    let allow_approvals = match get_u8(&mut b)? {
        0 => false,
        1 => true,
        _ => return None,
    };
    let expires_slot = get_u64(&mut b)?;
    let approval = decode_approval(&mut b)?;
    let witnesses = decode_approval(&mut b)?;
    if !b.is_empty() {
        return None;
    }

    Some(TicketEnvelope {
        ticket_id,
        wallet_charter_digest,
        key_epoch,
        freeze_epoch,
        limits_digest,
        tier,
        cipher,
        k_late,
        late_auth_pks,
        env_salt,
        bounds: IntentBounds {
            allowed_targets,
            allowed_sell_assets,
            max_spend_delta,
            min_out_floor,
            allow_approvals,
            expires_slot,
        },
        approval,
        witnesses,
    })
}

pub fn encode_late_intent(payload: &Payload, quote: Option<&Quote>) -> Vec<u8> {
    let mut out = Vec::new();
    match payload {
        Payload::Solana(m) => {
            out.push(0);
            put_bytes(&mut out, m);
        }
        Payload::Evm(tx) => {
            out.push(1);
            put_bytes(&mut out, tx);
        }
        Payload::TokenPermit(p) => {
            out.push(2);
            put_u64(&mut out, p.chain_id);
            out.extend_from_slice(&p.token);
            out.extend_from_slice(&p.owner);
            out.extend_from_slice(&p.spender);
            out.extend_from_slice(&p.value);
            put_u64(&mut out, p.nonce);
            put_u64(&mut out, p.deadline);
        }
        Payload::Permit2(p) => {
            out.push(3);
            put_u64(&mut out, p.chain_id);
            out.extend_from_slice(&p.permit2);
            out.extend_from_slice(&p.token);
            out.extend_from_slice(&p.spender);
            out.extend_from_slice(&p.amount);
            put_u64(&mut out, p.expiration);
            put_u64(&mut out, p.nonce);
            put_u64(&mut out, p.deadline);
        }
    }
    match quote {
        None => out.push(0),
        Some(q) => {
            out.push(1);
            put_u64(&mut out, q.0.len() as u64);
            for h in &q.0 {
                encode_asset(&mut out, &h.asset);
                put_u128(&mut out, h.balance);
                put_u64(&mut out, h.price);
            }
        }
    }
    out
}

pub fn decode_late_intent(mut b: &[u8]) -> Option<(Payload, Option<Quote>)> {
    let payload = match get_u8(&mut b)? {
        0 => Payload::Solana(get_bytes(&mut b)?),
        1 => Payload::Evm(get_bytes(&mut b)?),
        2 => Payload::TokenPermit(TokenPermit {
            chain_id: get_u64(&mut b)?,
            token: take(&mut b)?,
            owner: take(&mut b)?,
            spender: take(&mut b)?,
            value: take(&mut b)?,
            nonce: get_u64(&mut b)?,
            deadline: get_u64(&mut b)?,
        }),
        3 => Payload::Permit2(Permit2Single {
            chain_id: get_u64(&mut b)?,
            permit2: take(&mut b)?,
            token: take(&mut b)?,
            spender: take(&mut b)?,
            amount: take(&mut b)?,
            expiration: get_u64(&mut b)?,
            nonce: get_u64(&mut b)?,
            deadline: get_u64(&mut b)?,
        }),
        _ => return None,
    };
    let quote = match get_u8(&mut b)? {
        0 => None,
        1 => {
            let count = usize::try_from(get_u64(&mut b)?).ok()?;
            if count > MAX_TICKET_ITEMS {
                return None;
            }
            let mut holdings = Vec::with_capacity(count);
            for _ in 0..count {
                holdings.push(Holding {
                    asset: decode_asset(&mut b)?,
                    balance: get_u128(&mut b)?,
                    price: get_u64(&mut b)?,
                });
            }
            Some(Quote(holdings))
        }
        _ => return None,
    };
    if !b.is_empty() {
        return None;
    }
    Some((payload, quote))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode_evm::{Argument, EvmCall, PermitDomain};
    use crate::decode_solana::{AmmAccount, SolanaAmm, TokenAccount};
    use crate::policy::{AssetLimit, Keys, Limits};
    use crate::recovery::clock_event;
    use crate::turn::{Envelope, Turn};
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    use panzk_zkvm::solana_squared::guarded_wallet::{Formula as GuardFormula, Policy as Recovery, event};
    use panzk_zkvm::solana_squared::pq_wallet::WALLET_CTX;

    const WALLET_SOL: [u8; 32] = [0xA1; 32];
    const WALLET_USDC: [u8; 32] = [0xA2; 32];
    const WALLET_BONK: [u8; 32] = [0xA3; 32];
    const USDC: [u8; 32] = [0x11; 32];
    const BONK: [u8; 32] = [0x12; 32];
    const AMM: [u8; 32] = [0xD1; 32];
    const POOL: [u8; 32] = [0xD2; 32];
    const SHOP: [u8; 32] = [0xB1; 32];
    const HAVEN: [u8; 32] = [0xC1; 32];
    const EVM_WALLET: [u8; 20] = [0xA1; 20];
    const EVM_HAVEN: [u8; 20] = [0xC1; 20];
    const DAI: [u8; 20] = [0x21; 20];
    const WETH: [u8; 20] = [0x22; 20];
    const ROUTER: [u8; 20] = [0x23; 20];
    const SWAP_SEL: [u8; 4] = [0x04, 0xe4, 0x5a, 0xaf];
    const APPROVE_SEL: [u8; 4] = [0x09, 0x5e, 0xa7, 0xb3];
    const HOUR: u64 = 3_600;
    const DAY: u64 = 24 * HOUR;

    struct TestDev {
        sk: ExpandedSigningKey<MlDsa65>,
        pk: Vec<u8>,
    }

    impl TestDev {
        fn new(seed_b: u8) -> Self {
            let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([seed_b; 32]));
            let pk = sk.verifying_key().encode().as_slice().to_vec();
            Self { sk, pk }
        }
        fn authority(&self) -> crate::Authority {
            crate::Authority::MlDsa65(DeviceKeys::default().add(&self.pk).unwrap())
        }
        fn raw(&self, message: &[u8], ctx: &[u8]) -> Vec<u8> {
            self.sk.sign_deterministic(message, ctx).unwrap().encode().as_slice().to_vec()
        }
        fn sign(&self, d: &Digest) -> Proof {
            Proof::Signature(self.raw(d, WALLET_CTX))
        }
    }

    fn addr_word(a: [u8; 20]) -> [u8; 32] {
        std::array::from_fn(|i| if i < 12 { 0 } else { a[i - 12] })
    }

    fn num_word(n: u128) -> [u8; 32] {
        std::array::from_fn(|i| if i < 16 { 0 } else { n.to_be_bytes()[i - 16] })
    }

    fn evm_tx(chain_id: u64, to: [u8; 20], gas: u64, data: &[u8]) -> Payload {
        let mut r = rlp::RlpStream::new_list(9);
        r.append(&chain_id)
            .append(&0u64)
            .append(&1_000_000_000u64)
            .append(&30_000_000_000u64)
            .append(&gas)
            .append(&to.as_slice())
            .append(&0u64)
            .append(&data)
            .begin_list(0);
        Payload::Evm([&[2], &r.out()[..]].concat())
    }

    fn evm_swap_tx(amount_in: u128, min_out: u128, gas: u64) -> Payload {
        let words = [
            addr_word(DAI),
            addr_word(WETH),
            num_word(500),
            addr_word(EVM_WALLET),
            num_word(amount_in),
            num_word(min_out),
            num_word(0),
        ];
        let data = [&SWAP_SEL[..], words.as_flattened()].concat();
        evm_tx(1, ROUTER, gas, &data)
    }

    fn solana_amm_swap(amount_in: u64, min_out: u64) -> Payload {
        let keys = [WALLET_SOL, WALLET_USDC, WALLET_BONK, POOL, [9u8; 32], AMM];
        let mut m = vec![1, 0, 0, keys.len() as u8];
        for k in &keys {
            m.extend_from_slice(k);
        }
        m.extend_from_slice(&[0x5A; 32]);
        m.push(1); // 1 ix
        m.extend_from_slice(&[5, 5, 0, 1, 2, 3, 4]);
        let data = [&[0xF8, 0xC6][..], &amount_in.to_le_bytes(), &min_out.to_le_bytes(), &[1]].concat();
        m.push(data.len() as u8);
        m.extend_from_slice(&data);
        Payload::Solana(m)
    }

    fn fixture() -> (Charter, State, DeviceKeys, Vec<TestDev>) {
        let devs: Vec<TestDev> = (0..3).map(|i| TestDev::new(0x10 + i)).collect();
        let wits: Vec<TestDev> = (0..3).map(|i| TestDev::new(0x30 + i)).collect();
        let mut ring = DeviceKeys::default();
        for d in devs.iter().chain(wits.iter()) {
            ring.add(&d.pk).unwrap();
        }
        let mk_comm = |m: u32, is_clock: bool| {
            let master = Master::from_secret(Zeroizing::new([m as u8; 32]));
            let blank = Commitment {
                member: m,
                chain_id: 1,
                epoch: 1,
                count: 0,
                root: [0; 32],
            };
            let tags: Vec<Tag> = (0..8)
                .map(|l| if is_clock { clock_event(&blank, l) } else { event(&blank, l) })
                .collect();
            master.commit(m, &tags).unwrap().commitment()
        };
        let charter = Charter {
            name: [7; 32],
            solana: Some(WALLET_SOL),
            evm: Some(EVM_WALLET),
            window: DAY,
            freeze_for: 12 * HOUR,
            vetoes: 1,
            witnesses: wits.iter().map(TestDev::authority).collect(),
            need_witnesses: 2,
            clocks: vec![mk_comm(1, true), mk_comm(2, true)],
            need_clocks: 2,
            tick: HOUR,
            anonymous_guardians: None,
            recovery: Recovery {
                guardians: vec![mk_comm(11, false), mk_comm(12, false)],
                posters: vec![DeviceKeys::default().add(&TestDev::new(0x70).pk).unwrap()],
                recovery: GuardFormula::Threshold(2, vec![GuardFormula::Guardian(0), GuardFormula::Guardian(1)]),
                delay: 2 * DAY,
            },
            haven: vec![Party::Solana(HAVEN), Party::Evm { chain_id: 1, address: EVM_HAVEN }],
        };
        let dai = Asset::Erc20 { chain_id: 1, token: DAI };
        let weth = Asset::Erc20 { chain_id: 1, token: WETH };
        let limits = Limits {
            assets: vec![
                AssetLimit { asset: Asset::Sol, decimals: 9, tx_cap: 100_000, hot_cap: 1_000_000, cap: 5_000_000 },
                AssetLimit { asset: Asset::Spl(USDC), decimals: 6, tx_cap: 2_000, hot_cap: 5_000, cap: 100_000 },
                AssetLimit { asset: Asset::Spl(BONK), decimals: 6, tx_cap: 2_000, hot_cap: 5_000, cap: 100_000 },
                AssetLimit { asset: Asset::EvmNative(1), decimals: 18, tx_cap: 10u128.pow(16), hot_cap: 10u128.pow(17), cap: 10u128.pow(18) },
                AssetLimit { asset: dai, decimals: 6, tx_cap: 2_000, hot_cap: 5_000, cap: 100_000 },
                AssetLimit { asset: weth, decimals: 6, tx_cap: 2_000, hot_cap: 5_000, cap: 100_000 },
            ],
            pinned: vec![Party::Solana(AMM), Party::Solana(SHOP), Party::Evm { chain_id: 1, address: ROUTER }],
            token_accounts: vec![
                TokenAccount { address: WALLET_USDC, mint: USDC },
                TokenAccount { address: WALLET_BONK, mint: BONK },
            ],
            amms: vec![SolanaAmm {
                program: AMM,
                discriminator: vec![0xF8, 0xC6],
                min_out_first: false,
                tail: vec![1],
                sell: USDC,
                buy: BONK,
                accounts: vec![
                    AmmAccount::Wallet,
                    AmmAccount::Source,
                    AmmAccount::Destination,
                    AmmAccount::Pinned(POOL),
                    AmmAccount::Any,
                ],
            }],
            calls: vec![EvmCall {
                chain_id: 1,
                contract: ROUTER,
                selector: SWAP_SEL,
                words: vec![
                    Argument::Fixed(addr_word(DAI)),
                    Argument::Fixed(addr_word(WETH)),
                    Argument::Fixed(num_word(500)),
                    Argument::Wallet,
                    Argument::AmountIn,
                    Argument::MinOut,
                    Argument::Fixed(num_word(0)),
                ],
                swap: Some((DAI, WETH)),
            }],
            permits: vec![PermitDomain { chain_id: 1, token: DAI, name: "Dai".into(), version: "1".into() }],
            permit2: vec![],
            max_permit: HOUR,
            max_slippage_bps: 100,
            max_drawdown_bps: 500,
        };
        let keys = Keys::thresholds(devs.iter().map(TestDev::authority).collect(), [1, 2, 2]).unwrap();
        let state = State::genesis(&charter, keys, limits, DAY).unwrap();
        (charter, state, ring, devs)
    }

    fn full_quote() -> Quote {
        let dai = Asset::Erc20 { chain_id: 1, token: DAI };
        let weth = Asset::Erc20 { chain_id: 1, token: WETH };
        Quote(vec![
            Holding { asset: Asset::Sol, balance: 10_000_000, price: 1 },
            Holding { asset: Asset::Spl(USDC), balance: 1_000_000, price: 1_000_000 },
            Holding { asset: Asset::Spl(BONK), balance: 0, price: 1_000_000 },
            Holding { asset: Asset::EvmNative(1), balance: 10u128.pow(18), price: 1 },
            Holding { asset: dai, balance: 1_000_000, price: 1_000_000 },
            Holding { asset: weth, balance: 0, price: 1_000_000 },
        ])
    }

    fn committee_4(chain_id: u64, epoch: u64) -> Vec<SlotThresholdMember> {
        (0..4u32)
            .map(|m| SlotThresholdMember::new(m, Zeroizing::new([0x60 + m as u8; 32]), chain_id, epoch, 100..110).unwrap())
            .collect()
    }

    #[test]
    fn ticket_collection_limits_agree_before_a_key_is_spent() {
        let payload = solana_amm_swap(900, 895);
        let mut env = TicketEnvelope {
            ticket_id: [1; 32], wallet_charter_digest: [2; 50], key_epoch: 1, freeze_epoch: 1,
            limits_digest: [3; 50], tier: TicketTier::Hot, cipher: AeadCipher::ChaCha20Poly1305,
            k_late: Zeroizing::new([4; 32]), late_auth_pks: [[5; 32]; LATE_AUTH_ROUNDS], env_salt: [6; 32],
            bounds: IntentBounds {
                allowed_targets: vec![], allowed_sell_assets: vec![], max_spend_delta: 6_800,
                min_out_floor: None, allow_approvals: false, expires_slot: 108,
            },
            approval: vec![], witnesses: vec![],
        };
        let mut quote = full_quote();
        for n in [1023, 1024] {
            env.bounds.allowed_targets.resize(n, Party::Solana(AMM));
            env.bounds.allowed_sell_assets.resize(n, Asset::Sol);
            env.bounds.validate().unwrap();
            assert!(decode_ticket_envelope(&encode_ticket_envelope(&env)).as_ref() == Some(&env));
            quote.0.resize(n, quote.0[0]);
            let decoded = decode_late_intent(&encode_late_intent(&payload, Some(&quote))).unwrap();
            assert_eq!(decoded, (payload.clone(), Some(quote.clone())));
        }
        env.bounds.allowed_targets.push(Party::Solana(AMM));
        assert!(env.bounds.validate().is_err());
        assert!(decode_ticket_envelope(&encode_ticket_envelope(&env)).is_none());
        env.bounds.allowed_targets.pop();
        env.bounds.allowed_sell_assets.push(Asset::Sol);
        assert!(env.bounds.validate().is_err());
        assert!(decode_ticket_envelope(&encode_ticket_envelope(&env)).is_none());
        env.bounds.allowed_sell_assets.pop();
        let mut trader = TraderTicketHandle::restore(env.ticket_id, env.cipher, env.bounds, env.k_late, &[7; 32]);
        let block = BlockRef { slot: 100, blockhash: [8; 32] };
        quote.0.push(quote.0[0]);
        assert!(decode_late_intent(&encode_late_intent(&payload, Some(&quote))).is_none());
        assert!(matches!(trader.encrypt_fresh_intent(block, 0, &payload, Some(&quote)), Err(Refusal::Limits(_))));
        quote.0.pop();
        trader.encrypt_fresh_intent(block, 0, &payload, Some(&quote)).unwrap();
    }

    #[test]
    fn stage0_to_stage3_solana_and_evm_swaps_execute_and_enforce_caps() {
        for cipher in [AeadCipher::ChaCha20Poly1305, AeadCipher::Shake256] {
            let (charter, mut state, ring, devs) = fixture();
            let dai = Asset::Erc20 { chain_id: 1, token: DAI };
            let weth = Asset::Erc20 { chain_id: 1, token: WETH };

            // First grant DAI router allowance via normal standard turn so EVM swap through_allowance works.
            let approve_data = [&APPROVE_SEL[..], [addr_word(ROUTER), num_word(10_000)].as_flattened()].concat();
            let approve_turn = Turn::Spend {
                hot: false,
                payload: evm_tx(1, DAI, 100_000, &approve_data),
                quote: Some(full_quote()),
            };
            let d_app = state.signing_digest(&charter, &approve_turn).unwrap();
            state = state
                .admit(
                    &charter,
                    &ring,
                    &Envelope {
                        turn: approve_turn,
                        approval: vec![(0, devs[0].sign(&d_app)), (1, devs[1].sign(&d_app))],
                        witnesses: vec![],
                    },
                )
                .unwrap()
                .settle(&Proven::default())
                .unwrap();

            // Stage 0: Standard 2-of-3 device quorum authorizes a PreStagedTicket for Solana AMM or EVM router.
            let ticket_id = [0x11 + cipher as u8; 32];
            let ots_seed = Zeroizing::new([0x22; 32]);
            let ots_pk = OneTimeKey::from_seed(ots_seed.clone()).holder();
            let k_ticket = Zeroizing::new([0x33; 32]);
            let k_late = Zeroizing::new([0x44; 32]);
            let late_seed = Zeroizing::new([0x46; 32]);
            let env_salt = [0x55; 32];
            let bounds = IntentBounds {
                allowed_targets: vec![Party::Solana(AMM), Party::Evm { chain_id: 1, address: ROUTER }],
                allowed_sell_assets: vec![Asset::Sol, Asset::Spl(USDC), Asset::EvmNative(1), dai],
                max_spend_delta: 10u128.pow(16),
                min_out_floor: Some((weth, 2_980)),
                allow_approvals: false,
                expires_slot: 105,
            };
            let sig_digest = envelope_signing_digest(
                &charter,
                &state,
                &ticket_id,
                150_000,
                &ots_pk,
                TicketTier::Standard,
                cipher,
                &k_late,
                &late_auth_holders(&late_seed, &ticket_id),
                &env_salt,
                &bounds,
            );
            let approval = vec![(0, devs[0].sign(&sig_digest)), (2, devs[2].sign(&sig_digest))];
            let (ticket, sidecar, mut watcher, mut trader) = stage_envelope_ticket(
                &charter,
                &state,
                &ring,
                ticket_id,
                150_000,
                ots_seed,
                k_ticket,
                k_late,
                late_seed,
                env_salt,
                TicketTier::Standard,
                cipher,
                bounds,
                approval,
                vec![],
            )
            .unwrap();

            let mut committee = committee_4(1, 1);
            let slot_keys: Vec<_> = committee.iter().map(|m| m.publish_slot_key(1, 1, 100).unwrap()).collect();

            // Stage 1: B[n] arrives at slot 100. Watcher auto-encapsulates with zero hardware interaction.
            let b_n = BlockRef { slot: 100, blockhash: [0xA0; 32] };
            let etx = watcher.auto_encapsulate_on_arrival(1, 1, b_n, 3, &slot_keys).unwrap();
            assert!(watcher.auto_encapsulate_on_arrival(1, 1, b_n, 3, &slot_keys).is_err(), "single-use WOTS+C");

            let mut machine = PreStagedTicketMachine::new(ticket, sidecar).unwrap();
            machine.admit_stage1_etx(1, 1, b_n, etx).unwrap();

            // Stage 2: At B[n+1] (slot 101 == 100 + 1), trader posts 1-slot-fresh EVM swap y_blob.
            let y_blob = trader
                .encrypt_fresh_intent(b_n, 0, &evm_swap_tx(3_000, 2_990, 100_000), Some(&full_quote()))
                .unwrap();
            let noise_blob = EncryptedIntentBlob(vec![0xFE; 96]);
            let step2 = machine
                .on_child_block(ChildBlock {
                    slot: 101,
                    blockhash: [0xA1; 32],
                    parent_hash: b_n.blockhash,
                    etx_seen: true,
                    payload_status: PayloadStatus::Valid,
                    inbox: vec![noise_blob, y_blob],
                })
                .unwrap();
            assert!(step2.is_none());

            // Committee releases B[n] keys ONLY after B[n+1] confirms, erasing slot 100 in GGM.
            let releases: Vec<_> = committee[..3].iter_mut().map(|m| m.release_and_erase_slot(1, 1, 100).unwrap()).collect();
            assert!(!committee[0].holds_slot(1, 1, 100));

            // Stage 3: B[n+2] top-of-block unwraps, decodes, checks IntentBounds & floor::State.
            let mut consumed = BTreeSet::new();
            let outcome = machine
                .execute_top_of_block(102, 3, &slot_keys, &releases, &charter, &mut state, &ring, &Proven::default(), &mut consumed)
                .unwrap();
            assert!(matches!(outcome, TicketOutcome::Executed { .. }));
            assert_eq!(state.grants[0].left, 7_000);
        }

        // Also test Solana AMM swap + clean No-Op when trader posts no y_blob.
        let (charter, mut state, ring, devs) = fixture();
        let ticket_id = [0x91; 32];
        let ots_seed = Zeroizing::new([0x92; 32]);
        let ots_pk = OneTimeKey::from_seed(ots_seed.clone()).holder();
        let bounds = IntentBounds {
            allowed_targets: vec![Party::Solana(AMM)],
            allowed_sell_assets: vec![Asset::Sol, Asset::Spl(USDC)],
            // 5_000 lamports Solana signature fee + 1_500 micro-USDC swap input = 6_500 <= 7_000.
            max_spend_delta: 7_000,
            min_out_floor: Some((Asset::Spl(BONK), 1_490)),
            allow_approvals: false,
            expires_slot: 105,
        };
        let sig_digest = envelope_signing_digest(
            &charter,
            &state,
            &ticket_id,
            250_000,
            &ots_pk,
            TicketTier::Standard,
            AeadCipher::ChaCha20Poly1305,
            &[0x94; 32],
            &late_auth_holders(&[0x96; 32], &ticket_id),
            &[0x95; 32],
            &bounds,
        );
        let bounds_kept = bounds.clone();
        let (ticket, sidecar, mut watcher, mut trader) = stage_envelope_ticket(
            &charter,
            &state,
            &ring,
            ticket_id,
            250_000,
            ots_seed,
            Zeroizing::new([0x93; 32]),
            Zeroizing::new([0x94; 32]),
            Zeroizing::new([0x96; 32]),
            [0x95; 32],
            TicketTier::Standard,
            AeadCipher::ChaCha20Poly1305,
            bounds,
            vec![(0, devs[0].sign(&sig_digest)), (1, devs[1].sign(&sig_digest))],
            vec![],
        )
        .unwrap();
        let mut committee = committee_4(1, 1);
        let slot_keys: Vec<_> = committee.iter().map(|m| m.publish_slot_key(1, 1, 100).unwrap()).collect();
        let b_n = BlockRef { slot: 100, blockhash: [0xB0; 32] };
        let etx = watcher.auto_encapsulate_on_arrival(1, 1, b_n, 3, &slot_keys).unwrap();

        // Branch 1: Solana swap executes cleanly.
        let mut machine_exec = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
        machine_exec.admit_stage1_etx(1, 1, b_n, etx.clone()).unwrap();
        let sol_blob = trader.encrypt_fresh_intent(b_n, 0, &solana_amm_swap(1_500, 1_495), Some(&full_quote())).unwrap();
        machine_exec
            .on_child_block(ChildBlock {
                slot: 101,
                blockhash: [0xB1; 32],
                parent_hash: b_n.blockhash,
                etx_seen: true,
                payload_status: PayloadStatus::Valid,
                inbox: vec![sol_blob],
            })
            .unwrap();
        let releases: Vec<_> = committee[..3].iter_mut().map(|m| m.release_and_erase_slot(1, 1, 100).unwrap()).collect();
        let mut consumed = BTreeSet::new();
        let out_exec = machine_exec
            .execute_top_of_block(102, 3, &slot_keys, &releases, &charter, &mut state, &ring, &Proven::default(), &mut consumed)
            .unwrap();
        assert!(matches!(out_exec, TicketOutcome::Executed { .. }));
        assert_eq!(state.exposure(DAY, &Asset::Spl(USDC)).unwrap(), 1_500);

        // Branch 2: the watcher's theft. Whoever holds `k_ticket` opens the sidecar and reads `k_late`, so it
        // can post a blob that opens under it: here the same swap, made with every key of the envelope and
        // another late-intent key. It is not the trader's, so nothing runs and the state is as it was.
        let before_noop = state.clone();
        let mut thief =
            TraderTicketHandle::restore(ticket_id, AeadCipher::ChaCha20Poly1305, bounds_kept, Zeroizing::new([0x94; 32]), &[0xEE; 32]);
        let forged_blob = thief.encrypt_fresh_intent(b_n, 0, &solana_amm_swap(1_500, 1_495), Some(&full_quote())).unwrap();
        assert!(trader.encrypt_fresh_intent(b_n, 0, &solana_amm_swap(1, 1), None).is_err(), "one intent a round");
        let mut machine_noop = PreStagedTicketMachine::new(ticket, sidecar).unwrap();
        machine_noop.admit_stage1_etx(1, 1, b_n, etx).unwrap();
        machine_noop
            .on_child_block(ChildBlock {
                slot: 101,
                blockhash: [0xB1; 32],
                parent_hash: b_n.blockhash,
                etx_seen: true,
                payload_status: PayloadStatus::Valid,
                inbox: vec![forged_blob],
            })
            .unwrap();
        let mut consumed_noop = BTreeSet::new();
        let out_noop = machine_noop
            .execute_top_of_block(102, 3, &slot_keys, &releases, &charter, &mut state, &ring, &Proven::default(), &mut consumed_noop)
            .unwrap();
        assert_eq!(out_noop, TicketOutcome::NoOpClean);
        assert_eq!(state, before_noop);
    }

    #[test]
    fn asymmetric_slot_adjacency_compromised_watcher_and_two_batch_recovery() {
        let (charter, mut state, ring, devs) = fixture();
        let ticket_id = [0x71; 32];
        let ots_seed = Zeroizing::new([0x72; 32]);
        let ots_pk = OneTimeKey::from_seed(ots_seed.clone()).holder();
        let bounds = IntentBounds {
            allowed_targets: vec![Party::Solana(AMM)],
            allowed_sell_assets: vec![Asset::Sol, Asset::Spl(USDC)],
            // 5_000 lamports Solana signature fee + up to 1_800 micro-USDC swap input = 6_800.
            max_spend_delta: 6_800,
            min_out_floor: None,
            allow_approvals: false,
            expires_slot: 108,
        };
        let sig_digest = envelope_signing_digest(
            &charter,
            &state,
            &ticket_id,
            250_000,
            &ots_pk,
            TicketTier::Hot,
            AeadCipher::ChaCha20Poly1305,
            &[0x74; 32],
            &late_auth_holders(&[0x76; 32], &ticket_id),
            &[0x75; 32],
            &bounds,
        );
        // Each case below is another history of the same ticket, so each takes the trader's handle afresh.
        let bounds_kept = bounds.clone();
        let trader = || {
            TraderTicketHandle::restore(ticket_id, AeadCipher::ChaCha20Poly1305, bounds_kept.clone(), Zeroizing::new([0x74; 32]), &[0x76; 32])
        };
        let member_devs: Vec<TestDev> = (0..4).map(|i| TestDev::new(0x80 + i)).collect();
        let roster = RefusalRoster { keys: member_devs.iter().map(|d| d.pk.clone()).collect(), threshold: 3, max_faulty: 1 };
        assert_eq!(roster.quorum(), Some(3));
        let (ticket, sidecar, mut watcher, _) = stage_envelope_ticket(
            &charter,
            &state,
            &ring,
            ticket_id,
            250_000,
            ots_seed.clone(),
            Zeroizing::new([0x73; 32]),
            Zeroizing::new([0x74; 32]),
            Zeroizing::new([0x76; 32]),
            [0x75; 32],
            TicketTier::Hot,
            AeadCipher::ChaCha20Poly1305,
            bounds,
            vec![(2, devs[2].sign(&sig_digest))],
            vec![],
        )
        .unwrap();

        let mut committee = committee_4(1, 1);
        let slot_keys: Vec<_> = committee.iter().map(|m| m.publish_slot_key(1, 1, 100).unwrap()).collect();
        let b_n = BlockRef { slot: 100, blockhash: [0xC0; 32] };
        let etx = watcher.auto_encapsulate_on_arrival(1, 1, b_n, 3, &slot_keys).unwrap();

        // Exercise the slot arithmetic after admission with the same encapsulation fixture.
        for slot in [u64::MAX - 1, u64::MAX] {
            let mut machine = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
            let mut near = etx.clone();
            near.block_n.slot = slot - 1;
            machine.state = MachineState::Encapsulated { chain_id: 1, epoch: 1, etx: near.into() };
            let before = machine.state.clone();
            let result = machine.on_child_block(ChildBlock {
                slot, blockhash: [1; 32], parent_hash: b_n.blockhash, etx_seen: true,
                payload_status: PayloadStatus::Valid, inbox: vec![],
            });
            if slot == u64::MAX {
                assert_eq!(result, Err(Refusal::Overflow));
                assert_eq!(machine.state, before);
            } else {
                assert_eq!(result, Ok(None));
                assert!(matches!(machine.state, MachineState::ReadyForTopOfBlock { min_exec_slot: u64::MAX, .. }));
            }
            let mut near = etx.clone();
            near.block_n.slot = slot - 2;
            let refused = BlockRef { slot: slot - 1, blockhash: [2; 32] };
            let mut voters = committee_4(1, 1);
            let refusals = voters[..3].iter_mut().zip(&member_devs).map(|(v, dev)| {
                v.refuse_release(1, 1, near.block_n, refused, |s| dev.raw(s, REFUSAL_CTX)).unwrap()
            }).collect();
            machine.state = MachineState::AwaitingTwoBatchRecovery {
                chain_id: 1, epoch: 1, etx: near.into(), b_n1_slot: refused.slot,
                b_n1_hash: refused.blockhash, attested_inbox_root: None,
            };
            let before = machine.state.clone();
            let deferred = TwoBatchRecovery::DeferredReleaseResubmit {
                refusals: RefusalCertificate { refused, refusals }, recovery_inbox: vec![],
            };
            let result = machine.on_two_batch_recovery(slot, refused.blockhash, true, deferred, &roster);
            if slot == u64::MAX {
                assert_eq!(result, Err(Refusal::Overflow));
                assert_eq!(machine.state, before);
            } else {
                assert_eq!(result, Ok(None));
                assert!(matches!(machine.state, MachineState::ReadyForTopOfBlock { min_exec_slot: u64::MAX, .. }));
            }
        }
        let last = BlockRef { slot: u64::MAX, ..b_n };
        assert!(matches!(
            committee[0].refuse_release(1, 1, last, BlockRef { slot: 0, ..b_n }, |_| unreachable!()),
            Err(Refusal::Overflow)
        ));

        // 1. Asymmetric Slot Adjacency: missed slot 101 (B[n+1] at slot 102 > 100 + 1) -> VoidRefunded!
        let mut m_missed = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
        m_missed.admit_stage1_etx(1, 1, b_n, etx.clone()).unwrap();
        let missed_out = m_missed
            .on_child_block(ChildBlock {
                slot: 102,
                blockhash: [0xC2; 32],
                parent_hash: b_n.blockhash,
                etx_seen: true,
                payload_status: PayloadStatus::Valid,
                inbox: vec![],
            })
            .unwrap();
        assert_eq!(
            missed_out,
            Some(TicketOutcome::VoidRefunded(VoidReason::MissedAdjacentSlot {
                ticket_slot: 100,
                child_slot: 102
            }))
        );

        // 2. Compromised watcher substituting a fake k_ticket: equivocation slashes to VoidRefunded,
        //    and if admitted alone, fails sidecar/com_env check and NEVER alters k_late or IntentBounds.
        let fake_etx = WatcherCredentials::corrupt_encapsulate_with_fake_key(
            &ticket,
            sidecar.digest(),
            ots_seed,
            &[0xFF; 32],
            1,
            1,
            b_n,
            3,
            &slot_keys,
        );
        let ev = WatcherEquivocationEvidence(etx.clone(), fake_etx.clone());
        assert!(ev.verify(&ticket));
        let mut m_slash = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
        assert_eq!(
            m_slash.slash_watcher_equivocation(&ev).unwrap(),
            TicketOutcome::VoidRefunded(VoidReason::WatcherEquivocated)
        );

        let releases: Vec<_> = committee[..3].iter_mut().map(|m| m.release_and_erase_slot(1, 1, 100).unwrap()).collect();
        let mut m_fake = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
        m_fake.admit_stage1_etx(1, 1, b_n, fake_etx).unwrap();
        m_fake
            .on_child_block(ChildBlock {
                slot: 101,
                blockhash: [0xC1; 32],
                parent_hash: b_n.blockhash,
                etx_seen: true,
                payload_status: PayloadStatus::Valid,
                inbox: vec![],
            })
            .unwrap();
        // The inbox is committed: two statements of the watcher now change nothing.
        assert!(m_fake.slash_watcher_equivocation(&ev).is_err());
        let mut c1 = BTreeSet::new();
        let fake_out = m_fake
            .execute_top_of_block(102, 3, &slot_keys, &releases, &charter, &mut state, &ring, &Proven::default(), &mut c1)
            .unwrap();
        assert_eq!(fake_out, TicketOutcome::RejectedInvalidSidecar);

        // 3. TwoBatchRecovery (DeferredReleaseResubmit) when B[n+1]'s beacon header at slot 101 was attested
        //    and its execution payload rejected, with B[n] keys held until B[n+2] confirms.
        let mut m_rec = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
        m_rec.admit_stage1_etx(1, 1, b_n, etx.clone()).unwrap();
        assert!(
            m_rec
                .on_child_block(ChildBlock {
                    slot: 101,
                    blockhash: [0xD1; 32],
                    parent_hash: b_n.blockhash,
                    etx_seen: true,
                    payload_status: PayloadStatus::Rejected { attested_inbox_root: None },
                    inbox: vec![],
                })
                .unwrap()
                .is_none()
        );
        // A fresh inbox at B[n+2] needs refusals of this very B[n+1] by a quorum of the committee, here three
        // of four. This history has its own committee: in it nobody has released yet.
        let refused = BlockRef { slot: 101, blockhash: [0xD1; 32] };
        let mut committee_r = committee_4(1, 1);
        let refuse = |m: &mut SlotThresholdMember, of: BlockRef| {
            let dev = &member_devs[m.member as usize];
            m.refuse_release(1, 1, b_n, of, |st| dev.raw(st, REFUSAL_CTX)).unwrap()
        };
        let mut refusals: Vec<SlotRefusal> = committee_r[..2].iter_mut().map(|m| refuse(m, refused)).collect();
        let rec_blob = trader().encrypt_fresh_intent(b_n, 1, &solana_amm_swap(900, 895), Some(&full_quote())).unwrap();
        let deferred = |refusals: &[SlotRefusal], of: BlockRef| TwoBatchRecovery::DeferredReleaseResubmit {
            refusals: RefusalCertificate { refused: of, refusals: refusals.to_vec() },
            recovery_inbox: vec![rec_blob.clone()],
        };
        // Two refusals are not a certificate.
        assert!(m_rec.on_two_batch_recovery(102, [0xD1; 32], true, deferred(&refusals, refused), &roster).is_err());
        refusals.push(refuse(&mut committee_r[2], refused));
        // Refusals of another block in the slot, by the same three members, are not refusals of this one.
        let elsewhere = BlockRef { slot: 101, blockhash: [0xDD; 32] };
        let mut committee_e = committee_4(1, 1);
        let of_another: Vec<SlotRefusal> = committee_e[..3].iter_mut().map(|m| refuse(m, elsewhere)).collect();
        assert!(m_rec.on_two_batch_recovery(102, [0xD1; 32], true, deferred(&of_another, refused), &roster).is_err());
        assert!(m_rec.on_two_batch_recovery(102, [0xD1; 32], true, deferred(&of_another, elsewhere), &roster).is_err());
        // A member that refused does not refuse a second block, and releases only for a block built on the first.
        assert!(committee_r[0].refuse_release(1, 1, b_n, elsewhere, |_| vec![]).is_err());
        assert!(committee_r[0].release_and_erase_slot(1, 1, 100).is_err());
        assert!(committee_r[0].release_after_refusal(1, 1, 100, &[0xDD; 32]).is_err());
        assert!(m_rec.on_two_batch_recovery(102, [0xD1; 32], true, deferred(&refusals, refused), &roster).unwrap().is_none());
        let releases_r: Vec<_> = committee_r[..3].iter_mut().map(|m| m.release_after_refusal(1, 1, 100, &[0xD1; 32]).unwrap()).collect();
        // And a member that released refuses nothing afterwards.
        assert!(committee_r[0].refuse_release(1, 1, b_n, refused, |_| vec![]).is_err());
        let mut c2 = BTreeSet::new();
        let rec_out = m_rec
            .execute_top_of_block(103, 3, &slot_keys, &releases_r, &charter, &mut state, &ring, &Proven::default(), &mut c2)
            .unwrap();
        assert!(matches!(rec_out, TicketOutcome::Executed { .. }));

        // 4. Bounds & floor enforcement: swap exceeding IntentBounds.max_spend_delta (6_800 = 5_000 SOL fee + 1_800 USDC)
        //    is rejected without mutating state.
        let before_bad = state.clone();
        let mut m_over = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
        m_over.admit_stage1_etx(1, 1, b_n, etx.clone()).unwrap();
        let over_blob = trader()
            .encrypt_fresh_intent(b_n, 0, &solana_amm_swap(1_900, 1_890), Some(&full_quote()))
            .unwrap();
        let root_over = inbox_commitment(std::slice::from_ref(&over_blob));
        m_over
            .on_child_block(ChildBlock {
                slot: 101,
                blockhash: [0xE1; 32],
                parent_hash: b_n.blockhash,
                etx_seen: true,
                payload_status: PayloadStatus::Rejected {
                    attested_inbox_root: Some(root_over),
                },
                inbox: vec![],
            })
            .unwrap();
        // The header committed an inbox, so it is carried: a fresh one is refused even under a certificate.
        let mut committee_o = committee_4(1, 1);
        let rejected_o = BlockRef { slot: 101, blockhash: [0xE1; 32] };
        let cert_o: Vec<SlotRefusal> = committee_o[..3].iter_mut().map(|m| refuse(m, rejected_o)).collect();
        assert!(m_over.on_two_batch_recovery(102, [0xE1; 32], true, deferred(&cert_o, rejected_o), &roster).is_err());
        // And what is carried is that inbox and no other.
        assert!(
            m_over
                .on_two_batch_recovery(102, [0xE1; 32], true, TwoBatchRecovery::AttestedInboxCarryover { carried_inbox: vec![] }, &roster)
                .is_err()
        );
        m_over
            .on_two_batch_recovery(
                102,
                [0xE1; 32],
                true,
                TwoBatchRecovery::AttestedInboxCarryover {
                    carried_inbox: vec![over_blob],
                },
                &roster,
            )
            .unwrap();
        let mut c3 = BTreeSet::new();
        let over_out = m_over
            .execute_top_of_block(102, 3, &slot_keys, &releases, &charter, &mut state, &ring, &Proven::default(), &mut c3)
            .unwrap();
        assert!(matches!(over_out, TicketOutcome::RejectedBounds(BoundsViolation::SpendDeltaExceeded { .. })));
        assert_eq!(state, before_bad);

        // 5. Slippage / wallet floor enforcement & duplicate ticket_id replay refusal.
        let mut m_slip = PreStagedTicketMachine::new(ticket.clone(), sidecar.clone()).unwrap();
        m_slip.admit_stage1_etx(1, 1, b_n, etx.clone()).unwrap();
        let slip_blob = trader()
            .encrypt_fresh_intent(b_n, 0, &solana_amm_swap(1_000, 900), Some(&full_quote()))
            .unwrap();
        m_slip
            .on_child_block(ChildBlock {
                slot: 101,
                blockhash: [0xE2; 32],
                parent_hash: b_n.blockhash,
                etx_seen: true,
                payload_status: PayloadStatus::Valid,
                inbox: vec![slip_blob],
            })
            .unwrap();
        // Already-consumed ticket_id is refused before decrypting.
        assert_eq!(
            m_slip.execute_top_of_block(102, 3, &slot_keys, &releases, &charter, &mut state, &ring, &Proven::default(), &mut c3),
            Err(Refusal::Voucher("duplicate ticket_id replay"))
        );
        let mut c4 = BTreeSet::new();
        let slip_out = m_slip
            .execute_top_of_block(102, 3, &slot_keys, &releases, &charter, &mut state, &ring, &Proven::default(), &mut c4)
            .unwrap();
        assert_eq!(slip_out, TicketOutcome::RejectedWalletPolicy(Refusal::Slippage));
        assert_eq!(state, before_bad);

        // 6. TwoBatchRecovery missed recovery slot (slot 103 > 101 + 1) voids cleanly without revert burn.
        let mut m_rec_exp = PreStagedTicketMachine::new(ticket, sidecar).unwrap();
        m_rec_exp.admit_stage1_etx(1, 1, b_n, etx).unwrap();
        m_rec_exp
            .on_child_block(ChildBlock {
                slot: 101,
                blockhash: [0xE3; 32],
                parent_hash: b_n.blockhash,
                etx_seen: true,
                payload_status: PayloadStatus::Rejected { attested_inbox_root: None },
                inbox: vec![],
            })
            .unwrap();
        let rec_exp_out = m_rec_exp
            .on_two_batch_recovery(
                103,
                [0xE3; 32],
                true,
                TwoBatchRecovery::DeferredReleaseResubmit {
                    refusals: RefusalCertificate { refused: BlockRef { slot: 101, blockhash: [0xE3; 32] }, refusals: vec![] },
                    recovery_inbox: vec![],
                },
                &roster,
            )
            .unwrap();
        assert_eq!(
            rec_exp_out,
            Some(TicketOutcome::VoidRefunded(VoidReason::TwoBatchRecoveryExpired {
                expected_slot: 102,
                got_slot: 103
            }))
        );
    }
}
