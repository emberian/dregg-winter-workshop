// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` Interchain / Multichain Post-Quantum `DreggFi` Codec & Settlement Engine
//! (`Solana DRGPOOL5 <-> Layerless Spine <-> EVM DreggFiVault <-> pqtlsn GramPredicateAttestation`).
//!
//! Bit-exact ABI and pure-Keccak-256 hash parity with `dreggference/evm/src/{DreggFiTypes.sol,
//! DreggFiVault.sol, DreggFiSpineBridge.sol}` and `PanZk.ZkLean.SemVmBook` (`DRGLINK/BUS/v1` `commit48`).

#[cfg(feature = "alloc")]
use alloc::collections::{BTreeMap, BTreeSet};

pub use dsig_field::drglink::{drglink_bus_commit48, ts12_words, DOM_DRGLINK_A, DOM_DRGLINK_B};

use crate::anon_pool::keccak256_hash;
use crate::pool5::pool5_scope;

/// Native ETH / native asset sentinel (`[0u8; 32]`), matching `DreggFiTypes.NATIVE_ASSET` and `NATIVE_SOL_MINT`.
pub const INTERCHAIN_NATIVE_ASSET: [u8; 32] = [0u8; 32];

/// Pure-Keccak 4-ary EVM shielded note tree depth of `DreggFiVault` (`4^16 = 2^32` notes).
pub const EVM_QUAD_DEPTH: usize = 16;

/// Domain separators matching `DreggFiTypes.sol` byte-for-byte.
pub const EVM_POOL_SCOPE_DOMAIN: &[u8] = crate::pool5_joinsplit_evm::EVM_SCOPE_TAG;
pub const SPINE_SCOPE_DOMAIN: &[u8] = b"DRGPOOL5/SPINE/SCOPE/v1";
pub const PQTLSN_SCOPE_DOMAIN: &[u8] = b"DRGPOOL5/PQTLSN/SCOPE/v1";
pub use crate::pool5_joinsplit_evm::EVM_NOTE_TAG;
pub use crate::pool5_joinsplit_evm::EVM_NODE_TAG as EVM_QUAD_NODE_TAG;
pub const EVM_NULLIFIER_TAG: &[u8; 7] = b"DRGNF5K";
pub const EVM_PROCEEDS_SALT_DOMAIN: &[u8] = b"DRGCOREC/EVM/PSALT/v1";
pub const EVM_REMAINDER_SALT_DOMAIN: &[u8] = b"DRGCOREC/EVM/RSALT/v1";
pub const EVM_LOCAL_TERMS_DOMAIN: &[u8] = b"DRGCOREC/EVM/TERMS/v1";
pub const XC_TERMS_DOMAIN: &[u8] = b"DRGXC/TERMS/v1";
pub const XC_FILLKEY_DOMAIN: &[u8] = b"DRGXC/FILLKEY/v1";
pub const EVM_SPINE_TIP_DOMAIN: &[u8] = b"DRGSPT04/EVM/TIP/v1";
pub const EVM_OUTBOX_LEAF_DOMAIN: &[u8] = b"DRGSPV02/EVM/OUTBOX/v1";
pub const EVM_MERKLE_NODE_DOMAIN: &[u8] = b"DRGSPV02/EVM/NODE/v1";
pub const PQTLSN_GRAM_PREDICATE_DOMAIN: &[u8] = b"DRGFI/PQTLSN/GRAM/v1";

/// Settlement rail / chain family identifier.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainKind {
    Evm = 1,
    Solana = 2,
    LayerlessSpine = 3,
    PqtlsnRail = 4,
}

/// Errors raised by cross-chain `CoReceipt` validation, `pqtlsn` predicate matching, and settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterchainError {
    InvalidTerms,
    ScopeMismatch,
    OrderExpired,
    NotYetExpired,
    ShortfallBuyDelivered,
    ProceedsCommitmentMismatch,
    BusCommitMismatch,
    UnknownOutboxRoot,
    OutboxNonceAlreadySpent,
    InvalidMerkleProof,
    IntentAlreadyExists,
    IntentNotOpen,
    IntentAlreadySettled,
    FillAfterExpiry,
    InvalidTipRoot,
    RefundNotRequested,
    RefundChallengeWindowOpen,
    Overflow,
}

#[inline]
fn ct_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..a.len() {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

#[inline]
fn is_zero_bytes(b: &[u8]) -> bool {
    let mut acc = 0u8;
    for &x in b {
        acc |= x;
    }
    acc == 0
}

#[inline]
fn keccak_cat_512(parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = [0u8; 512];
    let mut at = 0usize;
    for p in parts {
        buf[at..at + p.len()].copy_from_slice(p);
        at += p.len();
    }
    keccak256_hash(&buf[..at])
}

// -------------------------------------------------------------------------------------------------
// Chain & Pool Scope Constructors (Disjoint Domain Prefixes)
// -------------------------------------------------------------------------------------------------

/// Domain-separated EVM `DreggFiVault` `poolScope`, bit-identical to `DreggFiTypes.evmPoolScope`:
/// `keccak256("DRGPOOL5/EVM/SCOPE/v1" || chain_id_be8 || vault_addr_20 || pool_id_32)`.
pub use crate::pool5_joinsplit_evm::evm_pool_scope;

/// Canonical Solana `DRGPOOL5` `pool_scope` (reuses `crate::pool5::pool5_scope`).
pub fn solana_pool_scope(
    program_id: &[u8; 32],
    cluster_genesis: &[u8; 32],
    pool_id: &[u8; 32],
) -> [u8; 32] {
    pool5_scope(program_id, cluster_genesis, pool_id)
}

/// Domain-separated Layerless Spine scope, bit-identical to `DreggFiSpineBridge.spineScope`:
/// `keccak256("DRGPOOL5/SPINE/SCOPE/v1" || spine_id_32 || genesis_tip_root_32)`.
pub fn layerless_spine_scope(spine_id: &[u8; 32], genesis_tip_root: &[u8; 32]) -> [u8; 32] {
    keccak_cat_512(&[SPINE_SCOPE_DOMAIN, spine_id, genesis_tip_root])
}

/// Domain-separated `pqtlsn` off-chain fiat settlement rail scope (Wise / SEPA / bank API):
/// `keccak256("DRGPOOL5/PQTLSN/SCOPE/v1" || seat_pins_digest_32 || server_name_hash_32)`, where
/// `seat_pins_digest` is the digest of the pinned notary seat list
/// (`panzk_zktls::pqtlsn_receipt::seat_pins_digest`, the statement's `seat_keys`) and
/// `server_name_hash` is [`pqtlsn_server_name_hash`] of the server's DNS name. A rail is named by
/// its server's name, not its certificate key, so it outlives the provider's key rotations.
pub fn pqtlsn_rail_scope(seat_pins_digest: &[u8; 32], server_name_hash: &[u8; 32]) -> [u8; 32] {
    keccak_cat_512(&[PQTLSN_SCOPE_DOMAIN, seat_pins_digest, server_name_hash])
}

/// `keccak256` of a `pqtlsn` server's DNS name, lowercased (`DreggFiVault.t.sol` scopes a rail by
/// `keccak256("api.wise.com")`).
pub fn pqtlsn_server_name_hash(server_name: &[u8]) -> [u8; 32] {
    keccak_cat_512(&[&server_name.to_ascii_lowercase()])
}

/// Encode a 20-byte EVM ERC-20 address as a 32-byte canonical asset ID (left-padded with 12 zeros,
/// bit-identical to `DreggFiTypes.assetFromToken`).
pub fn evm_asset_from_token(token_addr: &[u8; 20]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[12..32].copy_from_slice(token_addr);
    out
}

// -------------------------------------------------------------------------------------------------
// Pure-Keccak EVM `DRGPOOL5`-Compatible Note, 4-ary Tree, Nullifier & B1-Hardened Salts
// -------------------------------------------------------------------------------------------------

/// `DRGPOOL5`-compatible shielded note for EVM pure-Keccak custody (`amount: u128` fits both
/// 18-decimal wei and Solana 64-bit lamports/SPL units losslessly).
pub use crate::pool5_joinsplit_evm::EvmNote as EvmDreggFiNote;
pub use crate::pool5_joinsplit_evm::evm_quad_node as evm_quad_node_hash;

/// Empty-subtree roots `zeros[0..=EVM_QUAD_DEPTH]` matching `DreggFiVault.zeroHashes`.
pub fn evm_quad_zero_hashes() -> [[u8; 32]; EVM_QUAD_DEPTH + 1] {
    let mut zeros = [[0u8; 32]; EVM_QUAD_DEPTH + 1];
    let mut lvl = 1;
    while lvl <= EVM_QUAD_DEPTH {
        zeros[lvl] = evm_quad_node_hash(&[zeros[lvl - 1]; 4]);
        lvl += 1;
    }
    zeros
}

/// Bit-identical to `DreggFiTypes.noteNullifier`.
pub fn evm_note_nullifier(
    sk_or_fill_key: &[u8; 32],
    cm: &[u8; 32],
    leaf_index: u64,
    pool_scope: &[u8; 32],
) -> [u8; 32] {
    keccak_cat_512(&[EVM_NULLIFIER_TAG, sk_or_fill_key, cm, &leaf_index.to_be_bytes(), pool_scope])
}

/// B1-hardened deterministic 24-byte proceeds salt, bit-identical to `DreggFiTypes.deriveProceedsSalt`.
pub fn evm_derive_proceeds_salt(
    fill_tag: &[u8; 32],
    nullifier: &[u8; 32],
    pool_scope: &[u8; 32],
) -> [u8; 24] {
    let h = keccak_cat_512(&[EVM_PROCEEDS_SALT_DOMAIN, fill_tag, nullifier, pool_scope]);
    let mut out = [0u8; 24];
    out.copy_from_slice(&h[0..24]);
    out
}

/// Deterministic 24-byte remainder salt, bit-identical to `DreggFiTypes.deriveRemainderSalt`.
pub fn evm_derive_remainder_salt(
    nullifier: &[u8; 32],
    rem_after: u128,
    pool_scope: &[u8; 32],
) -> [u8; 24] {
    let h = keccak_cat_512(&[EVM_REMAINDER_SALT_DOMAIN, nullifier, &rem_after.to_be_bytes(), pool_scope]);
    let mut out = [0u8; 24];
    out.copy_from_slice(&h[0..24]);
    out
}

/// Local EVM `CoReceipt` terms matching `DreggFiTypes.LocalCoReceiptTerms`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvmLocalCoReceiptTerms {
    pub sell_asset: [u8; 32],
    pub buy_asset: [u8; 32],
    pub total_sell: u128,
    pub start_min_buy: u128,
    pub end_min_buy: u128,
    pub auction_start: u64,
    pub auction_end: u64,
    pub expiry_timestamp: u64,
    pub min_lot: u128,
    pub receive_precommit: [u8; 32],
    pub owner_root: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub nonce: [u8; 32],
}

/// Scale by n/d with the same precision as a 256-bit product, rounding up only for fills.
fn scale_quote(x: u128, n: u128, d: u128, up: bool) -> u128 {
    debug_assert!(d != 0 && n <= d);
    if n == d {
        return x;
    }
    if let Some(product) = x.checked_mul(n) {
        return product / d + u128::from(up && product % d != 0);
    }

    // After each bit, q*d + r = prefix(x)*n with r < d. Since n <= d, q fits
    // in the prefix. Subtract before adding whenever the remainder would carry.
    let (mut q, mut r) = (0u128, 0u128);
    for bit in (0..128).rev() {
        q *= 2;
        if r >= d - r {
            r -= d - r;
            q += 1;
        } else {
            r += r;
        }
        if (x >> bit) & 1 != 0 {
            if r >= d - n {
                r -= d - n;
                q += 1;
            } else {
                r += n;
            }
        }
    }
    q + u128::from(up && r != 0)
}

impl EvmLocalCoReceiptTerms {
    /// Bit-identical to `DreggFiTypes.localCoReceiptAppTag`.
    pub fn app_tag(&self) -> [u8; 32] {
        keccak_cat_512(&[
            EVM_LOCAL_TERMS_DOMAIN,
            &self.sell_asset,
            &self.buy_asset,
            &self.total_sell.to_be_bytes(),
            &self.start_min_buy.to_be_bytes(),
            &self.end_min_buy.to_be_bytes(),
            &self.auction_start.to_be_bytes(),
            &self.auction_end.to_be_bytes(),
            &self.expiry_timestamp.to_be_bytes(),
            &self.min_lot.to_be_bytes(),
            &self.receive_precommit,
            &self.owner_root,
            &self.bus_port_commit,
            &self.nonce,
        ])
    }

    /// Exact integer ceiling Dutch-auction floor matching `DreggFiTypes.minBuyForFill`.
    pub fn min_buy_for_fill(&self, sold: u128, now_ts: u64) -> Result<u128, InterchainError> {
        if ct_eq_slice(&self.sell_asset, &self.buy_asset)
            || self.total_sell == 0
            || self.end_min_buy == 0
            || self.start_min_buy < self.end_min_buy
            || self.min_lot == 0
            || self.min_lot > self.total_sell
            || self.auction_start > self.auction_end
            || self.auction_end > self.expiry_timestamp
            || is_zero_bytes(&self.receive_precommit)
            || is_zero_bytes(&self.owner_root)
            || is_zero_bytes(&self.nonce)
        {
            return Err(InterchainError::InvalidTerms);
        }
        if now_ts > self.expiry_timestamp {
            return Err(InterchainError::OrderExpired);
        }
        if sold == 0 || sold > self.total_sell {
            return Err(InterchainError::InvalidTerms);
        }
        let full_floor: u128 = if now_ts <= self.auction_start || self.auction_start == self.auction_end {
            self.start_min_buy
        } else if now_ts >= self.auction_end {
            self.end_min_buy
        } else {
            let elapsed = u128::from(now_ts - self.auction_start);
            let span = u128::from(self.auction_end - self.auction_start);
            let drop = self.start_min_buy - self.end_min_buy;
            self.start_min_buy - scale_quote(drop, elapsed, span, false)
        };
        Ok(scale_quote(full_floor, sold, self.total_sell, true))
    }
}

// -------------------------------------------------------------------------------------------------
// Canonical `DRGLINK/BUS/v1` `commit48` Bridge (Bit-Exact Parity with `panzk-zkvm` / Lean SemVmBook)
// -------------------------------------------------------------------------------------------------

/// Split a `48 B` `DRGLINK/BUS/v1` commitment into `(lo32, hi16)` for Solidity calldata.
pub fn split_commit48(c: &[u8; 48]) -> ([u8; 32], [u8; 16]) {
    let mut lo = [0u8; 32];
    let mut hi = [0u8; 16];
    lo.copy_from_slice(&c[0..32]);
    hi.copy_from_slice(&c[32..48]);
    (lo, hi)
}

/// Join `(lo32, hi16)` from Solidity calldata back into a `48 B` `DRGLINK/BUS/v1` commitment.
pub fn join_commit48(lo: &[u8; 32], hi: &[u8; 16]) -> [u8; 48] {
    let mut out = [0u8; 48];
    out[0..32].copy_from_slice(lo);
    out[32..48].copy_from_slice(hi);
    out
}

// -------------------------------------------------------------------------------------------------
// Cross-Chain `CoReceipt` Terms (`Solana <-> Layerless Spine <-> EVM <-> pqtlsn`)
// -------------------------------------------------------------------------------------------------

/// Construct from configured pools independently of submitted terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolanaToEvmScope {
    origin: [u8; 32],
    target: [u8; 32],
}

impl SolanaToEvmScope {
    pub fn new(
        program_id: &[u8; 32],
        cluster_genesis: &[u8; 32],
        origin_pool: &[u8; 32],
        chain_id: u64,
        vault: &[u8; 20],
        target_pool: &[u8; 32],
    ) -> Self {
        Self {
            origin: solana_pool_scope(program_id, cluster_genesis, origin_pool),
            target: evm_pool_scope(chain_id, vault, target_pool),
        }
    }

    pub(crate) fn check_terms(
        self,
        terms: &CrossChainCoReceiptTerms,
        expected_nonce: [u8; 32],
    ) -> Result<u64, InterchainError> {
        if terms.origin_chain_scope != self.origin
            || terms.target_chain_scope != self.target
            || terms.nonce != expected_nonce
        {
            return Err(InterchainError::ScopeMismatch);
        }
        u64::try_from(terms.sell_amount).map_err(|_| InterchainError::Overflow)
    }
}

/// A solver selected before funding. The EVM alias is independent of the
/// full origin payout account. Open solver selection needs a different ABI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolanaEvmPayoutRoute {
    pub payout_account: [u8; 32],
    pub solver_alias: [u8; 20],
    pub salt: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolanaOriginPayout {
    pub account: [u8; 32],
    pub asset: [u8; 32],
    pub amount: u64,
}

impl SolanaEvmPayoutRoute {
    /// Use a fresh salt and set terms.nonce before computing the intent ID or
    /// funding the escrow. Both the intent and fill key then cover this route
    /// without changing the existing 376-byte terms or 516-byte EVM call.
    pub fn intent_nonce(&self, scope: SolanaToEvmScope) -> Result<[u8; 32], InterchainError> {
        if is_zero_bytes(&self.payout_account)
            || is_zero_bytes(&self.solver_alias)
            || is_zero_bytes(&self.salt)
        {
            return Err(InterchainError::InvalidTerms);
        }
        Ok(keccak_cat_512(&[
            b"DRGXC/SOLANA-EVM/PAYOUT/v1",
            &scope.origin,
            &scope.target,
            &self.payout_account,
            &self.solver_alias,
            &self.salt,
        ]))
    }

    fn check(
        &self,
        scope: SolanaToEvmScope,
        terms: &CrossChainCoReceiptTerms,
    ) -> Result<u64, InterchainError> {
        scope.check_terms(terms, self.intent_nonce(scope)?)
    }

    pub fn evm_target_fill(
        &self,
        scope: SolanaToEvmScope,
        terms: &CrossChainCoReceiptTerms,
        delivered: u128,
    ) -> Result<([u8; 516], EvmDreggFiNote), InterchainError> {
        self.check(scope, terms)?;
        terms.evm_target_fill(&scope.target, delivered, &self.solver_alias)
    }
}

/// Open solver selection. The maker commits the mode and both configured
/// pools before funding, leaving the payout key to the destination fill.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolanaOpenOrder {
    pub salt: [u8; 32],
}

impl SolanaOpenOrder {
    pub fn intent_nonce(&self, scope: SolanaToEvmScope) -> Result<[u8; 32], InterchainError> {
        if is_zero_bytes(&self.salt) {
            return Err(InterchainError::InvalidTerms);
        }
        Ok(keccak_cat_512(&[
            b"DRGXC/SOLANA-EVM/OPEN/v1",
            &scope.origin,
            &scope.target,
            &self.salt,
        ]))
    }
}

/// Canonical cross-chain `CoReceipt` terms shared bit-for-bit between Solana `DRGPOOL5`, Layerless
/// Spine, EVM `DreggFiVault`, and `pqtlsn` off-chain fiat rails!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossChainCoReceiptTerms {
    pub origin_chain_scope: [u8; 32],
    pub target_chain_scope: [u8; 32],
    pub origin_nullifier: [u8; 32],
    pub sell_asset: [u8; 32],
    pub sell_amount: u128,
    pub buy_asset: [u8; 32],
    pub min_buy_amount: u128,
    pub receive_precommit: [u8; 32],
    pub owner_root: [u8; 32],
    pub target_proceeds_cm: [u8; 32],
    pub expiry_timestamp: u64,
    pub drglink_bus_commit48: [u8; 48],
    pub nonce: [u8; 32],
}

impl CrossChainCoReceiptTerms {
    /// Exact canonical packed byte length (`376 B`, matching Solidity `abi.encodePacked` field order).
    pub const LEN: usize = 32 * 9 + 16 * 2 + 8 + 48;

    pub fn validate(&self) -> Result<(), InterchainError> {
        if is_zero_bytes(&self.origin_chain_scope)
            || is_zero_bytes(&self.target_chain_scope)
            || ct_eq_slice(&self.origin_chain_scope, &self.target_chain_scope)
            || is_zero_bytes(&self.origin_nullifier)
            || self.sell_amount == 0
            || self.min_buy_amount == 0
            || is_zero_bytes(&self.receive_precommit)
            || is_zero_bytes(&self.owner_root)
            || self.expiry_timestamp == 0
            || is_zero_bytes(&self.nonce)
        {
            return Err(InterchainError::InvalidTerms);
        }
        Ok(())
    }

    /// Encode in exact Solidity `abi.encodePacked` big-endian field layout (`376 B`).
    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        let mut p = 0usize;
        out[p..p + 32].copy_from_slice(&self.origin_chain_scope);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.target_chain_scope);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.origin_nullifier);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.sell_asset);
        p += 32;
        out[p..p + 16].copy_from_slice(&self.sell_amount.to_be_bytes());
        p += 16;
        out[p..p + 32].copy_from_slice(&self.buy_asset);
        p += 32;
        out[p..p + 16].copy_from_slice(&self.min_buy_amount.to_be_bytes());
        p += 16;
        out[p..p + 32].copy_from_slice(&self.receive_precommit);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.owner_root);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.target_proceeds_cm);
        p += 32;
        out[p..p + 8].copy_from_slice(&self.expiry_timestamp.to_be_bytes());
        p += 8;
        out[p..p + 48].copy_from_slice(&self.drglink_bus_commit48);
        p += 48;
        out[p..p + 32].copy_from_slice(&self.nonce);
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        fn take32(src: &[u8], p: &mut usize) -> [u8; 32] {
            let mut a = [0u8; 32];
            a.copy_from_slice(&src[*p..*p + 32]);
            *p += 32;
            a
        }
        let mut p = 0usize;
        let origin_chain_scope = take32(src, &mut p);
        let target_chain_scope = take32(src, &mut p);
        let origin_nullifier = take32(src, &mut p);
        let sell_asset = take32(src, &mut p);
        let sell_amount = u128::from_be_bytes(src[p..p + 16].try_into().ok()?);
        p += 16;
        let buy_asset = take32(src, &mut p);
        let min_buy_amount = u128::from_be_bytes(src[p..p + 16].try_into().ok()?);
        p += 16;
        let receive_precommit = take32(src, &mut p);
        let owner_root = take32(src, &mut p);
        let target_proceeds_cm = take32(src, &mut p);
        let expiry_timestamp = u64::from_be_bytes(src[p..p + 8].try_into().ok()?);
        p += 8;
        let mut drglink_bus_commit48 = [0u8; 48];
        drglink_bus_commit48.copy_from_slice(&src[p..p + 48]);
        p += 48;
        let nonce = take32(src, &mut p);
        Some(Self {
            origin_chain_scope,
            target_chain_scope,
            origin_nullifier,
            sell_asset,
            sell_amount,
            buy_asset,
            min_buy_amount,
            receive_precommit,
            owner_root,
            target_proceeds_cm,
            expiry_timestamp,
            drglink_bus_commit48,
            nonce,
        })
    }

    /// Canonical `32 B` `intentId`, bit-identical to `DreggFiTypes.crossChainIntentId`.
    pub fn intent_id(&self) -> [u8; 32] {
        let enc = self.encode();
        keccak_cat_512(&[XC_TERMS_DOMAIN, &enc])
    }

    /// Canonical `32 B` `fillKey`, bit-identical to `DreggFiTypes.crossChainFillKey`.
    pub fn fill_key(&self) -> [u8; 32] {
        let id = self.intent_id();
        keccak_cat_512(&[XC_FILLKEY_DOMAIN, &id, &self.target_chain_scope])
    }

    /// Recover the vault note from the actual amount received by the target.
    /// The opening is derivable from public terms. Spending still needs the
    /// key for `receive_precommit`. Check inclusion under a published root.
    pub fn evm_proceeds(&self, delivered: u128) -> EvmDreggFiNote {
        let salt = evm_derive_proceeds_salt(&self.fill_key(), &self.origin_nullifier, &self.target_chain_scope);
        EvmDreggFiNote::standard(self.buy_asset, delivered, self.receive_precommit, salt)
    }

    pub fn expected_evm_target_proceeds_cm(&self, buy_delivered: u128) -> [u8; 32] {
        self.evm_proceeds(buy_delivered).commitment()
    }

    /// Build target fill calldata and the corresponding note. Use the exact
    /// delivered amount as msg.value for native ETH and zero for ERC-20.
    /// This checks terms only. It does not attest origin funding or finality.
    pub fn evm_target_fill(
        &self, target_scope: &[u8; 32], delivered: u128, solver_recipient: &[u8; 20],
    ) -> Result<([u8; 516], EvmDreggFiNote), InterchainError> {
        self.validate()?;
        if self.target_chain_scope != *target_scope {
            return Err(InterchainError::ScopeMismatch);
        }
        // An EVM buy asset is either native ETH or a left-padded token address.
        // The origin asset can still be a full 32-byte Solana mint.
        if !is_zero_bytes(&self.buy_asset[..12]) {
            return Err(InterchainError::InvalidTerms);
        }
        if delivered < self.min_buy_amount {
            return Err(InterchainError::ShortfallBuyDelivered);
        }
        let note = self.evm_proceeds(delivered);
        if self.target_proceeds_cm != [0; 32] && self.target_proceeds_cm != note.commitment() {
            return Err(InterchainError::ProceedsCommitmentMismatch);
        }
        // Same fourteen static ABI words as DreggFiVaultCrossChain. Numeric
        // fields are right aligned, the final bytes16 of commit48 is left aligned.
        let mut call = [0; 516];
        call[..4].copy_from_slice(&[0x11, 0xd4, 0x6f, 0xda]);
        for (slot, bytes) in call[4..].chunks_exact_mut(32).zip([
            self.origin_chain_scope, self.target_chain_scope, self.origin_nullifier, self.sell_asset,
            [0; 32], self.buy_asset, [0; 32], self.receive_precommit, self.owner_root, self.target_proceeds_cm,
        ]) {
            slot.copy_from_slice(&bytes);
        }
        call[148..164].copy_from_slice(&self.sell_amount.to_be_bytes());
        call[212..228].copy_from_slice(&self.min_buy_amount.to_be_bytes());
        call[348..356].copy_from_slice(&self.expiry_timestamp.to_be_bytes());
        call[356..404].copy_from_slice(&self.drglink_bus_commit48);
        call[420..452].copy_from_slice(&self.nonce);
        call[468..484].copy_from_slice(&delivered.to_be_bytes());
        call[496..516].copy_from_slice(solver_recipient);
        Ok((call, note))
    }
}

// -------------------------------------------------------------------------------------------------
// `pqtlsn` `GramPredicateAttestation` (Wise / SEPA Fiat Settlement Discharge over `DRGLINK/BUS/v1`)
// -------------------------------------------------------------------------------------------------

/// A `pqtlsn` HTTPS predicate attestation discharging an off-chain fiat payment (e.g., Wise / SEPA
/// instant transfer) against a `CrossChainCoReceiptTerms` via matching 48-byte `DRGLINK/BUS/v1`
/// commitment. `seat_pins_digest` names the pinned notary seats ([`pqtlsn_rail_scope`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GramPredicateAttestation {
    pub seat_pins_digest: [u8; 32],
    /// [`pqtlsn_server_name_hash`] of the server's name.
    pub server_name_hash: [u8; 32],
    pub template_hash: [u8; 32],
    pub predicate_id: u64,
    pub amount_minor_units: u128,
    pub currency_iso3: [u8; 4],
    pub payment_ref_hash: [u8; 32],
    pub attested_timestamp: u64,
    pub bus_schema: u64,
    pub bus_salt: [u64; 4],
}

impl GramPredicateAttestation {
    pub fn rail_scope(&self) -> [u8; 32] {
        pqtlsn_rail_scope(&self.seat_pins_digest, &self.server_name_hash)
    }

    pub fn statement_digest(&self) -> [u8; 32] {
        keccak_cat_512(&[
            PQTLSN_GRAM_PREDICATE_DOMAIN,
            &self.seat_pins_digest,
            &self.server_name_hash,
            &self.template_hash,
            &self.predicate_id.to_be_bytes(),
            &self.amount_minor_units.to_be_bytes(),
            &self.currency_iso3,
            &self.payment_ref_hash,
            &self.attested_timestamp.to_be_bytes(),
        ])
    }

    /// Canonical 48-byte `DRGLINK/BUS/v1` commitment derived from `statement_digest` and `bus_salt`.
    pub fn drglink_bus_commit48(&self) -> [u8; 48] {
        let d = self.statement_digest();
        let payload: [u64; 4] = [
            u64::from_le_bytes(d[0..8].try_into().unwrap()),
            u64::from_le_bytes(d[8..16].try_into().unwrap()),
            u64::from_le_bytes(d[16..24].try_into().unwrap()),
            u64::from_le_bytes(d[24..32].try_into().unwrap()),
        ];
        drglink_bus_commit48(self.bus_schema, payload, self.bus_salt)
    }

    /// Verify that this `pqtlsn` fiat attestation legally discharges `terms` before expiry.
    pub fn verify_against_terms(
        &self,
        terms: &CrossChainCoReceiptTerms,
    ) -> Result<(), InterchainError> {
        terms.validate()?;
        if !ct_eq_slice(&self.rail_scope(), &terms.target_chain_scope) {
            return Err(InterchainError::ScopeMismatch);
        }
        if self.attested_timestamp > terms.expiry_timestamp {
            return Err(InterchainError::FillAfterExpiry);
        }
        if self.amount_minor_units < terms.min_buy_amount {
            return Err(InterchainError::ShortfallBuyDelivered);
        }
        let commit48 = self.drglink_bus_commit48();
        if !ct_eq_slice(&commit48, &terms.drglink_bus_commit48) {
            return Err(InterchainError::BusCommitMismatch);
        }
        Ok(())
    }
}

// -------------------------------------------------------------------------------------------------
// EVM `DreggFiSpineBridge` Tip & Outbox Parity + Interchain Settlement Verifier
// -------------------------------------------------------------------------------------------------

/// Bit-exact Rust twin of `DreggFiTypes.SpineTipFields`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvmSpineTipFields {
    pub height: u64,
    pub prev_tip_root: [u8; 32],
    pub tip_root: [u8; 32],
    pub outbox_root: [u8; 32],
    pub nft_root: [u8; 32],
    pub receipts_commitment: [u8; 32],
    pub lane_vk_commitment: [u8; 32],
    pub prev_agent_state_root: [u8; 32],
    pub agent_state_root: [u8; 32],
    pub payouts_total: u128,
    pub outbox_count: u64,
    pub batch_count: u32,
}

impl EvmSpineTipFields {
    /// Bit-identical to `DreggFiTypes.spineTipRoot`.
    pub fn compute_tip_root(&self) -> [u8; 32] {
        keccak_cat_512(&[
            EVM_SPINE_TIP_DOMAIN,
            &self.height.to_be_bytes(),
            &self.prev_tip_root,
            &self.outbox_root,
            &self.nft_root,
            &self.receipts_commitment,
            &self.lane_vk_commitment,
            &self.prev_agent_state_root,
            &self.agent_state_root,
            &self.payouts_total.to_be_bytes(),
            &self.outbox_count.to_be_bytes(),
            &self.batch_count.to_be_bytes(),
        ])
    }

    pub fn with_computed_root(mut self) -> Self {
        self.tip_root = self.compute_tip_root();
        self
    }

    pub fn root_matches(&self) -> bool {
        ct_eq_slice(&self.tip_root, &self.compute_tip_root())
    }
}

/// Bit-exact Rust twin of `DreggFiTypes.OutboxPayoutClaim`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvmOutboxPayoutClaim {
    pub outbox_root: [u8; 32],
    pub spine_scope: [u8; 32],
    pub target_chain_scope: [u8; 32],
    pub intent_id: [u8; 32],
    pub fill_key: [u8; 32],
    pub asset: [u8; 32],
    pub recipient: [u8; 20],
    pub amount: u128,
    pub payout_nonce: [u8; 32],
    pub fill_timestamp: u64,
    pub drglink_bus_commit48: [u8; 48],
}

impl EvmOutboxPayoutClaim {
    /// Bit-identical to `DreggFiTypes.outboxLeafHash`.
    pub fn leaf_hash(&self) -> [u8; 32] {
        let (lo, hi) = split_commit48(&self.drglink_bus_commit48);
        keccak_cat_512(&[
            EVM_OUTBOX_LEAF_DOMAIN,
            &self.spine_scope,
            &self.target_chain_scope,
            &self.intent_id,
            &self.fill_key,
            &self.asset,
            &self.recipient,
            &self.amount.to_be_bytes(),
            &self.payout_nonce,
            &self.fill_timestamp.to_be_bytes(),
            &lo,
            &hi,
        ])
    }

    /// Verify Keccak binary Merkle proof against `self.outbox_root` (bit-identical to `DreggFiTypes.verifyBinaryMerkle`).
    pub fn verify_merkle_proof(&self, leaf_index: u64, siblings: &[[u8; 32]]) -> bool {
        ct_eq_slice(&outbox_path_root(self.leaf_hash(), leaf_index, siblings), &self.outbox_root)
    }
}

/// New destination outbox format. The destination must append this leaf
/// atomically with the successful fill. The existing 20-byte claim recipient
/// stays an EVM alias. A legacy outbox proof cannot attest this new leaf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolanaOpenFill {
    pub claim: EvmOutboxPayoutClaim,
    pub payout_account: [u8; 32],
}

impl SolanaOpenFill {
    pub fn leaf_hash(&self) -> [u8; 32] {
        keccak_cat_512(&[
            b"DRGXC/SOLANA-EVM/FILL/v1",
            &self.claim.leaf_hash(),
            &self.payout_account,
        ])
    }
}

fn outbox_path_root(mut cur: [u8; 32], mut idx: u64, siblings: &[[u8; 32]]) -> [u8; 32] {
    for sib in siblings {
        cur = if (idx & 1) == 0 {
            evm_merkle_node_hash(&cur, sib)
        } else {
            evm_merkle_node_hash(sib, &cur)
        };
        idx >>= 1;
    }
    cur
}

/// Bit-identical to `DreggFiTypes.merkleNodeHash`.
pub fn evm_merkle_node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    keccak_cat_512(&[EVM_MERKLE_NODE_DOMAIN, left, right])
}

/// Draw `24` fresh random bytes from the OS CSPRNG (`/dev/urandom`) for shielded note salts.
#[cfg(feature = "std")]
pub fn fresh_os_salt24() -> std::io::Result<[u8; 24]> {
    use std::io::Read as _;
    let mut f = std::fs::File::open("/dev/urandom")?;
    let mut out = [0u8; 24];
    f.read_exact(&mut out)?;
    Ok(out)
}

/// Stateful cross-chain settlement verifier enforcing mutual exclusion between target-chain solver
/// settlement and post-expiry origin-chain maker refund across Solana, Layerless Spine, EVM, and `pqtlsn`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct InterchainSettlementVerifier {
    pub spine_scope: [u8; 32],
    pub finality_grace_period: u64,
    pub finalized_outbox_roots: BTreeSet<[u8; 32]>,
    pub spent_outbox_nonces: BTreeSet<[u8; 32]>,
    pub escrows: BTreeMap<[u8; 32], (CrossChainCoReceiptTerms, EscrowLifecycle)>,
    pub filled_on_target: BTreeSet<[u8; 32]>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EscrowLifecycle {
    Open,
    /// Phase-1 refund requested at `requested_at`; cannot finalize until `now_ts > challenge_deadline`.
    /// Any solver presenting a finalized Spine pre-expiry target fill before finalization cancels
    /// the refund request and settles to `SettledToSolver` (`W5_09 C2`).
    RefundRequested {
        requested_at: u64,
        challenge_deadline: u64,
    },
    SettledToSolver,
    /// The winning Solana account is chosen at fill, so it cannot be recovered
    /// from the original terms. Keep it with the successful local credit.
    SettledOpenSolana { payout_account: [u8; 32] },
    RefundedToMaker,
}

/// First actionable origin timestamp after an inclusive waiting period.
/// Both phases need this extra tick. See docs/notes/EscrowWindow.lean.
pub(crate) fn after_grace(start: u64, grace: u64) -> Result<u64, InterchainError> {
    start.checked_add(grace).and_then(|t| t.checked_add(1)).ok_or(InterchainError::Overflow)
}

/// Wallet projection. The actual credit always comes from the stored terms.
#[cfg(feature = "alloc")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecoveryStep {
    RequestFrom(u64),
    FinalizeFrom(u64),
    PaidSolver,
    RefundedMaker,
}

#[cfg(feature = "alloc")]
impl InterchainSettlementVerifier {
    pub fn new(spine_scope: [u8; 32], finality_grace_period: u64) -> Self {
        Self {
            spine_scope,
            finality_grace_period,
            finalized_outbox_roots: BTreeSet::new(),
            spent_outbox_nonces: BTreeSet::new(),
            escrows: BTreeMap::new(),
            filled_on_target: BTreeSet::new(),
        }
    }

    pub fn record_finalized_tip(&mut self, tip: &EvmSpineTipFields) -> Result<(), InterchainError> {
        if !tip.root_matches() {
            return Err(InterchainError::InvalidTipRoot);
        }
        self.finalized_outbox_roots.insert(tip.outbox_root);
        Ok(())
    }

    pub fn escrow_on_origin(
        &mut self,
        terms: CrossChainCoReceiptTerms,
        now_ts: u64,
    ) -> Result<[u8; 32], InterchainError> {
        terms.validate()?;
        if terms.expiry_timestamp <= now_ts {
            return Err(InterchainError::OrderExpired);
        }
        let first_request = after_grace(terms.expiry_timestamp, self.finality_grace_period)?;
        after_grace(first_request, self.finality_grace_period)?;
        let id = terms.intent_id();
        if self.escrows.contains_key(&id) {
            return Err(InterchainError::IntentAlreadyExists);
        }
        self.escrows.insert(id, (terms, EscrowLifecycle::Open));
        Ok(id)
    }

    pub fn escrow_solana_origin(
        &mut self,
        scope: SolanaToEvmScope,
        route: &SolanaEvmPayoutRoute,
        terms: CrossChainCoReceiptTerms,
        now_ts: u64,
    ) -> Result<[u8; 32], InterchainError> {
        route.check(scope, &terms)?;
        self.escrow_on_origin(terms, now_ts)
    }

    pub fn escrow_open_solana_origin(
        &mut self,
        scope: SolanaToEvmScope,
        order: &SolanaOpenOrder,
        terms: CrossChainCoReceiptTerms,
        now_ts: u64,
    ) -> Result<[u8; 32], InterchainError> {
        scope.check_terms(&terms, order.intent_nonce(scope)?)?;
        self.escrow_on_origin(terms, now_ts)
    }

    /// Apply a solver-selected payout under a finalized open-fill leaf.
    /// The same host staging requirement as [`Self::settle_solana_origin_and_apply`] applies.
    pub fn settle_open_solana_origin_and_apply(
        &mut self,
        scope: SolanaToEvmScope,
        order: &SolanaOpenOrder,
        terms: &CrossChainCoReceiptTerms,
        fill: &SolanaOpenFill,
        leaf_index: u64,
        merkle_proof: &[[u8; 32]],
        apply: impl FnOnce(SolanaOriginPayout) -> Result<(), InterchainError>,
    ) -> Result<SolanaOriginPayout, InterchainError> {
        let amount = scope.check_terms(terms, order.intent_nonce(scope)?)?;
        if is_zero_bytes(&fill.payout_account) {
            return Err(InterchainError::InvalidTerms);
        }
        // Match the native origin exactly. A path to a different kind of
        // Spine claim cannot authorize a second, independent SOL transfer.
        let mut expected = crate::solana_fill::origin::open_fill(
            terms, self.spine_scope, fill.payout_account, fill.claim.fill_timestamp,
        );
        expected.claim.outbox_root = fill.claim.outbox_root;
        if *fill != expected || merkle_proof.len() > 64
            || (merkle_proof.len() < 64 && leaf_index >> merkle_proof.len() != 0)
        {
            return Err(InterchainError::InvalidMerkleProof);
        }
        let payout = SolanaOriginPayout {
            account: fill.payout_account,
            asset: terms.sell_asset,
            amount,
        };
        self.settle_origin_with(
            terms, &fill.claim, || fill.leaf_hash(), leaf_index, merkle_proof, || {
                apply(payout)?;
                Ok(Some(payout.account))
            },
        )?;
        Ok(payout)
    }

    /// For callers already inside a transaction covering the verifier and
    /// balances. Otherwise use [`Self::settle_solana_origin_and_apply`].
    pub fn settle_solana_origin_via_spine(
        &mut self,
        scope: SolanaToEvmScope,
        route: &SolanaEvmPayoutRoute,
        terms: &CrossChainCoReceiptTerms,
        claim: &EvmOutboxPayoutClaim,
        leaf_index: u64,
        merkle_proof: &[[u8; 32]],
    ) -> Result<SolanaOriginPayout, InterchainError> {
        self.settle_solana_origin_and_apply(
            scope, route, terms, claim, leaf_index, merkle_proof, |_| Ok(()),
        )
    }

    /// Validate the entire claim before calling the host. A failed payout
    /// leaves the escrow, challenge window and replay markers untouched.
    /// The host must stage its own balance changes or roll them back on error.
    /// The payout comes from the funded intent even for zero-value claims.
    pub fn settle_solana_origin_and_apply(
        &mut self,
        scope: SolanaToEvmScope,
        route: &SolanaEvmPayoutRoute,
        terms: &CrossChainCoReceiptTerms,
        claim: &EvmOutboxPayoutClaim,
        leaf_index: u64,
        merkle_proof: &[[u8; 32]],
        apply: impl FnOnce(SolanaOriginPayout) -> Result<(), InterchainError>,
    ) -> Result<SolanaOriginPayout, InterchainError> {
        let amount = route.check(scope, terms)?;
        if claim.recipient != route.solver_alias {
            return Err(InterchainError::ScopeMismatch);
        }
        let payout = SolanaOriginPayout {
            account: route.payout_account,
            asset: terms.sell_asset,
            amount,
        };
        self.settle_origin_with(
            terms, claim, || claim.leaf_hash(), leaf_index, merkle_proof, || apply(payout).map(|()| None),
        )?;
        Ok(payout)
    }

    /// Settle an origin-chain escrow (Solana `DRGPOOL5` or EVM `DreggFiVault`) using a finalized
    /// Layerless Spine outbox Merkle proof of pre-expiry target fill (EVM, Solana, or `pqtlsn`).
    ///
    /// Accepts BOTH [`EscrowLifecycle::Open`] AND [`EscrowLifecycle::RefundRequested`] so an
    /// in-flight pre-expiry target fill arriving during the 2-phase refund challenge window
    /// unconditionally blocks the maker's refund and settles the solver (`W5_09 C2`).
    pub fn settle_origin_escrow_via_spine(
        &mut self,
        terms: &CrossChainCoReceiptTerms,
        claim: &EvmOutboxPayoutClaim,
        leaf_index: u64,
        merkle_proof: &[[u8; 32]],
    ) -> Result<(), InterchainError> {
        self.settle_origin_with(terms, claim, || claim.leaf_hash(), leaf_index, merkle_proof, || Ok(None))
    }

    fn settle_origin_with(
        &mut self,
        terms: &CrossChainCoReceiptTerms,
        claim: &EvmOutboxPayoutClaim,
        leaf_hash: impl FnOnce() -> [u8; 32],
        leaf_index: u64,
        merkle_proof: &[[u8; 32]],
        apply: impl FnOnce() -> Result<Option<[u8; 32]>, InterchainError>,
    ) -> Result<(), InterchainError> {
        let id = terms.intent_id();
        let Some((esc_terms, status)) = self.escrows.get(&id).copied() else {
            return Err(InterchainError::IntentNotOpen);
        };
        if !matches!(
            status,
            EscrowLifecycle::Open | EscrowLifecycle::RefundRequested { .. }
        ) {
            return Err(InterchainError::IntentNotOpen);
        }
        if !self.finalized_outbox_roots.contains(&claim.outbox_root) {
            return Err(InterchainError::UnknownOutboxRoot);
        }
        if !ct_eq_slice(&claim.spine_scope, &self.spine_scope) {
            return Err(InterchainError::ScopeMismatch);
        }
        if self.spent_outbox_nonces.contains(&claim.payout_nonce) {
            return Err(InterchainError::OutboxNonceAlreadySpent);
        }
        if !ct_eq_slice(&claim.intent_id, &id)
            || !ct_eq_slice(&claim.fill_key, &esc_terms.fill_key())
            || !ct_eq_slice(&claim.target_chain_scope, &esc_terms.target_chain_scope)
        {
            return Err(InterchainError::ScopeMismatch);
        }
        if claim.fill_timestamp > esc_terms.expiry_timestamp {
            return Err(InterchainError::FillAfterExpiry);
        }
        if !ct_eq_slice(&claim.drglink_bus_commit48, &esc_terms.drglink_bus_commit48) {
            return Err(InterchainError::BusCommitMismatch);
        }
        if !ct_eq_slice(&outbox_path_root(leaf_hash(), leaf_index, merkle_proof), &claim.outbox_root) {
            return Err(InterchainError::InvalidMerkleProof);
        }

        let settled = match apply()? {
            Some(payout_account) => EscrowLifecycle::SettledOpenSolana { payout_account },
            None => EscrowLifecycle::SettledToSolver,
        };
        self.spent_outbox_nonces.insert(claim.payout_nonce);
        self.filled_on_target.insert(id);
        self.escrows.insert(id, (esc_terms, settled));
        Ok(())
    }

    /// Reload from the authoritative origin ledger using just the intent ID.
    /// A deadline enables a call. It never establishes that the call succeeded.
    pub fn recovery_step(&self, id: &[u8; 32]) -> Result<RecoveryStep, InterchainError> {
        let (terms, status) = self.escrows.get(id).ok_or(InterchainError::IntentNotOpen)?;
        Ok(match status {
            EscrowLifecycle::Open => RecoveryStep::RequestFrom(
                after_grace(terms.expiry_timestamp, self.finality_grace_period)?,
            ),
            EscrowLifecycle::RefundRequested { challenge_deadline, .. } =>
                RecoveryStep::FinalizeFrom(challenge_deadline.checked_add(1).ok_or(InterchainError::Overflow)?),
            EscrowLifecycle::SettledToSolver | EscrowLifecycle::SettledOpenSolana { .. } =>
                RecoveryStep::PaidSolver,
            EscrowLifecycle::RefundedToMaker => RecoveryStep::RefundedMaker,
        })
    }

    /// **Phase 1 of 2-phase async-safe origin refund (`W5_09 C2`):**
    /// After `expiry + finality_grace_period`, opens a refund challenge window
    /// `[now_ts, now_ts + finality_grace_period]` without releasing funds yet. Any solver
    /// presenting a finalized pre-expiry target fill during this window cancels the refund via
    /// [`Self::settle_origin_escrow_via_spine`].
    pub fn request_origin_refund(
        &mut self,
        terms: &CrossChainCoReceiptTerms,
        now_ts: u64,
    ) -> Result<u64, InterchainError> {
        self.request_refund_by_id(&terms.intent_id(), now_ts)
    }

    pub fn request_refund_by_id(
        &mut self,
        id: &[u8; 32],
        now_ts: u64,
    ) -> Result<u64, InterchainError> {
        let (terms, status) = self.escrows.get_mut(id).ok_or(InterchainError::IntentNotOpen)?;
        if *status != EscrowLifecycle::Open {
            return Err(InterchainError::IntentNotOpen);
        }
        if now_ts < after_grace(terms.expiry_timestamp, self.finality_grace_period)? {
            return Err(InterchainError::NotYetExpired);
        }
        if self.filled_on_target.contains(id) {
            return Err(InterchainError::IntentAlreadySettled);
        }
        let challenge_deadline = after_grace(now_ts, self.finality_grace_period)? - 1;
        *status = EscrowLifecycle::RefundRequested { requested_at: now_ts, challenge_deadline };
        Ok(challenge_deadline)
    }

    /// **Phase 2 of 2-phase async-safe origin refund (`W5_09 C2`):**
    /// Finalizes a previously requested refund strictly after `now_ts > challenge_deadline`,
    /// provided no pre-expiry target fill arrived during the challenge window to preempt it.
    pub fn finalize_origin_refund(
        &mut self,
        terms: &CrossChainCoReceiptTerms,
        now_ts: u64,
    ) -> Result<(), InterchainError> {
        self.finalize_refund_and_apply(&terms.intent_id(), now_ts, |_, _, _| Ok(()))
    }

    /// The host must stage its credit to the stored owner root or roll it
    /// back on error. A failed credit leaves the existing request live.
    pub fn finalize_refund_and_apply(
        &mut self,
        id: &[u8; 32],
        now_ts: u64,
        credit: impl FnOnce([u8; 32], [u8; 32], u128) -> Result<(), InterchainError>,
    ) -> Result<(), InterchainError> {
        let (terms, status) = self.escrows.get_mut(id).ok_or(InterchainError::IntentNotOpen)?;
        let challenge_deadline = match *status {
            EscrowLifecycle::RefundRequested { challenge_deadline, .. } => challenge_deadline,
            EscrowLifecycle::Open => return Err(InterchainError::RefundNotRequested),
            EscrowLifecycle::SettledToSolver
            | EscrowLifecycle::SettledOpenSolana { .. }
            | EscrowLifecycle::RefundedToMaker => {
                return Err(InterchainError::IntentNotOpen);
            }
        };
        if now_ts <= challenge_deadline {
            return Err(InterchainError::RefundChallengeWindowOpen);
        }
        if self.filled_on_target.contains(id) {
            return Err(InterchainError::IntentAlreadySettled);
        }
        credit(terms.owner_root, terms.sell_asset, terms.sell_amount)?;
        *status = EscrowLifecycle::RefundedToMaker;
        Ok(())
    }

    /// Safe 2-phase-enforcing alias for [`Self::finalize_origin_refund`]: refuses direct 1-phase
    /// refund of an `Open` escrow with [`InterchainError::RefundNotRequested`] so an in-flight
    /// pre-expiry target fill can never be raced without a challenge window (`W5_09 C2`).
    pub fn reclaim_expired_origin_escrow(
        &mut self,
        terms: &CrossChainCoReceiptTerms,
        now_ts: u64,
    ) -> Result<(), InterchainError> {
        self.finalize_origin_refund(terms, now_ts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex32(b: &[u8; 32]) -> alloc::string::String {
        let mut s = alloc::string::String::with_capacity(66);
        s.push_str("0x");
        for &x in b {
            use core::fmt::Write as _;
            let _ = write!(&mut s, "{x:02x}");
        }
        s
    }

    fn hex24(b: &[u8; 24]) -> alloc::string::String {
        let mut s = alloc::string::String::with_capacity(50);
        s.push_str("0x");
        for &x in b {
            use core::fmt::Write as _;
            let _ = write!(&mut s, "{x:02x}");
        }
        s
    }

    #[test]
    fn evm_canonical_hash_parity_vectors() {
        let mut pool_id = [0u8; 32];
        pool_id[28..32].copy_from_slice(&0x0102_0304u32.to_be_bytes());
        let vault_addr = [0x11u8; 20];
        let scope = evm_pool_scope(8453, &vault_addr, &pool_id);

        let mut asset = [0u8; 32];
        asset[31] = 0xAA;
        let mut owner_root = [0u8; 32];
        owner_root[31] = 0xBB;
        let mut app_tag = [0u8; 32];
        app_tag[31] = 0xCC;
        let mut salt = [0u8; 24];
        salt[23] = 0xDD;

        let note = EvmDreggFiNote {
            asset,
            amount: 1_000_000,
            owner_root,
            app_tag,
            salt,
        };
        let cm = note.commitment();
        let qn = evm_quad_node_hash(&[cm, [0u8; 32], [0u8; 32], [0u8; 32]]);

        let mut sk = [0u8; 32];
        sk[31] = 0xEE;
        let nf = evm_note_nullifier(&sk, &cm, 42, &scope);

        let mut fill_tag = [0u8; 32];
        fill_tag[31] = 0x55;
        let p_salt = evm_derive_proceeds_salt(&fill_tag, &nf, &scope);
        let r_salt = evm_derive_remainder_salt(&nf, 500_000, &scope);

        // Bit-exact cross-language parity constants also asserted in dreggference/evm/test/DreggFiVault.t.sol!
        assert_eq!(hex32(&scope), "0xd8cd5fc91d394c15975661f0ef90187a4f60e1f8268e02c2a8ebccb93b38846b");
        assert_eq!(hex32(&cm), "0x5d98435e7f9e0a7daaefd610c4c72af2668e4c2d731202136934e96a5c70e5fe");
        assert_eq!(hex32(&qn), "0x958aedb28f1017f62e7cb50e3df80b1124d354f90660569e6eeca36b9c0d8b3e");
        assert_eq!(hex32(&nf), "0x085cb5302ebc5b13a2f0c03d37e5edae50c2e1aa72683cbddf79b1615dadd810");
        assert_eq!(hex24(&p_salt), "0x3cf6a5d7da07060eafc3c0717cfe2647967223a312fac8b2");
        assert_eq!(hex24(&r_salt), "0x4dae46d35d79e42ca1f7a6981ba8096b2db540b8c1d95044");

        // Zero hashes up to depth 16; the top one is `DreggFiVault`'s empty root (`zeroHashes(16)`).
        let zeros = evm_quad_zero_hashes();
        assert_eq!(zeros[0], [0u8; 32]);
        assert_eq!(zeros[1], evm_quad_node_hash(&[[0u8; 32]; 4]));
        assert_eq!(
            hex32(&zeros[EVM_QUAD_DEPTH]),
            "0xcaea503fe45810854b322bb1f1f1e94e102ea0e25864f290370f600cad5681a7"
        );
    }

    fn solana_fixture() -> (SolanaToEvmScope, SolanaEvmPayoutRoute, CrossChainCoReceiptTerms) {
        let scope = SolanaToEvmScope::new(
            &[1; 32], &[2; 32], &[3; 32], 8453, &[4; 20], &[5; 32],
        );
        let route = SolanaEvmPayoutRoute {
            payout_account: [6; 32],
            solver_alias: [7; 20],
            salt: [8; 32],
        };
        let terms = CrossChainCoReceiptTerms {
            origin_chain_scope: scope.origin,
            target_chain_scope: scope.target,
            origin_nullifier: [9; 32],
            sell_asset: [10; 32],
            sell_amount: 73,
            buy_asset: INTERCHAIN_NATIVE_ASSET,
            min_buy_amount: 19,
            receive_precommit: [11; 32],
            owner_root: [12; 32],
            target_proceeds_cm: [0; 32],
            expiry_timestamp: 100,
            drglink_bus_commit48: [13; 48],
            nonce: route.intent_nonce(scope).unwrap(),
        };
        (scope, route, terms)
    }

    #[test]
    fn recovery_after_departure_uses_stored_terms_and_real_request_time() {
        use RecoveryStep::*;
        let mut v = InterchainSettlementVerifier::new([42; 32], 10);
        let id = v.escrow_on_origin(solana_fixture().2, 1).unwrap();
        assert_eq!(v.recovery_step(&id), Ok(RequestFrom(111)));
        assert_eq!(v.request_refund_by_id(&id, 115), Ok(125));
        assert_eq!(v.recovery_step(&id), Ok(FinalizeFrom(126)));
        assert_eq!(v.finalize_refund_and_apply(&id, 125, |_, _, _| unreachable!()),
                   Err(InterchainError::RefundChallengeWindowOpen));
        assert_eq!(v.finalize_refund_and_apply(&id, 126, |_, _, _| Err(InterchainError::Overflow)),
                   Err(InterchainError::Overflow));
        assert_eq!(v.recovery_step(&id), Ok(FinalizeFrom(126)));
        v.finalize_refund_and_apply(&id, 127, |owner, asset, amount| {
            assert_eq!((owner, asset, amount), ([12; 32], [10; 32], 73));
            Ok(())
        }).unwrap();
        assert_eq!(v.recovery_step(&id), Ok(RefundedMaker));
        assert_eq!(v.finalize_refund_and_apply(&id, 128, |_, _, _| unreachable!()),
                   Err(InterchainError::IntentNotOpen));
    }

    #[test]
    fn lean_refund_schedule_vectors() {
        // Generated by docs/notes/EscrowVectors.lean, checked by check-recovery.sh.
        let vectors = include_str!("../tests/fixtures/escrow-window.csv");
        assert!(!vectors.is_empty());
        for line in vectors.lines() {
            let [expiry, grace, request, finish, expected]: [u64; 5] = line.split(',')
                .map(|n| n.parse().unwrap()).collect::<alloc::vec::Vec<_>>().try_into().unwrap();
            let mut v = InterchainSettlementVerifier::new([42; 32], grace);
            let terms = CrossChainCoReceiptTerms { expiry_timestamp: expiry, ..solana_fixture().2 };
            let result = match v.escrow_on_origin(terms, 0) {
                Err(_) => 0,
                Ok(id) => match v.request_refund_by_id(&id, request) {
                    Err(_) => 1,
                    Ok(_) => match v.finalize_origin_refund(&terms, finish) {
                        Err(_) => 2,
                        Ok(()) => 3,
                    },
                },
            };
            assert_eq!(result, expected, "{line}");
        }
    }

    #[test]
    fn representable_recovery_horizon() {
        for grace in [0, 10] {
            let mut v = InterchainSettlementVerifier::new([42; 32], grace);
            let mut terms = solana_fixture().2;
            terms.expiry_timestamp = u64::MAX - 2 * grace - 1;
            assert_eq!(v.escrow_on_origin(terms, 0), Err(InterchainError::Overflow));
            terms.expiry_timestamp -= 1;
            let id = v.escrow_on_origin(terms, 0).unwrap();
            let last = u64::MAX - grace - 1;
            let mut late = v.clone();
            assert_eq!(late.request_refund_by_id(&id, last + 1), Err(InterchainError::Overflow));
            assert_eq!(late.recovery_step(&id), Ok(RecoveryStep::RequestFrom(last)));
            assert_eq!(v.request_refund_by_id(&id, last), Ok(u64::MAX - 1));
            assert_eq!(v.finalize_origin_refund(&terms, u64::MAX), Ok(()));
        }
    }

    #[test]
    fn open_solver_payout_is_chosen_at_fill_and_authenticated_in_outbox() {
        let (scope, reserved, fixed_terms) = solana_fixture();
        let order = SolanaOpenOrder { salt: reserved.salt };
        let terms = CrossChainCoReceiptTerms {
            nonce: order.intent_nonce(scope).unwrap(),
            ..fixed_terms
        };
        let spine_scope = layerless_spine_scope(&[14; 32], &[15; 32]);
        let mut v = InterchainSettlementVerifier::new(spine_scope, 10);
        assert_eq!(
            v.escrow_open_solana_origin(scope, &order, fixed_terms, 1),
            Err(InterchainError::ScopeMismatch)
        );
        assert_eq!(
            v.escrow_solana_origin(scope, &reserved, terms, 1),
            Err(InterchainError::ScopeMismatch)
        );
        let id = v.escrow_open_solana_origin(scope, &order, terms, 1).unwrap();
        let mut fill = crate::solana_fill::origin::open_fill(&terms, spine_scope, [19; 32], 100);
        let path = [[23; 32]];
        let legacy = evm_merkle_node_hash(&path[0], &fill.claim.leaf_hash());
        let open = evm_merkle_node_hash(&path[0], &fill.leaf_hash());
        assert_ne!(legacy, open);
        // Model the host's authenticated roots, including a legacy tree.
        v.finalized_outbox_roots.extend([legacy, open]);
        assert_eq!(v.request_origin_refund(&terms, 111), Ok(121));
        fill.claim.outbox_root = legacy;
        let legacy_fill = fill;
        fill.claim.outbox_root = open;
        let mut altered = fill;
        altered.payout_account[31] ^= 1;
        let mut other = fill;
        other.claim.amount = 1;
        other.claim.outbox_root = evm_merkle_node_hash(&path[0], &other.leaf_hash());
        v.finalized_outbox_roots.insert(other.claim.outbox_root);
        for bad in [legacy_fill, altered, other] {
            assert_eq!(
                v.settle_open_solana_origin_and_apply(scope, &order, &terms, &bad, 1, &path, |_| {
                    panic!("unauthenticated payout")
                }),
                Err(InterchainError::InvalidMerkleProof)
            );
        }
        assert_eq!(
            v.settle_open_solana_origin_and_apply(scope, &order, &terms, &fill, 1, &path, |_| {
                Err(InterchainError::Overflow)
            }),
            Err(InterchainError::Overflow)
        );
        let mut paid = None;
        v.settle_open_solana_origin_and_apply(scope, &order, &terms, &fill, 1, &path, |p| {
            paid = Some(p);
            Ok(())
        }).unwrap();
        assert_eq!(v.recovery_step(&terms.intent_id()), Ok(RecoveryStep::PaidSolver));
        assert_eq!(paid, Some(SolanaOriginPayout { account: [19; 32], asset: [10; 32], amount: 73 }));
        assert_eq!(v.escrows[&id].1, EscrowLifecycle::SettledOpenSolana { payout_account: [19; 32] });
        assert_eq!(v.finalize_origin_refund(&terms, 122), Err(InterchainError::IntentNotOpen));
        assert_eq!(
            v.settle_open_solana_origin_and_apply(scope, &order, &terms, &fill, 1, &path, |_| {
                panic!("duplicate payout")
            }),
            Err(InterchainError::IntentNotOpen)
        );
    }

    #[test]
    fn solana_origin_binds_full_payout_and_keeps_refund_clocks_separate() {
        let (scope, route, terms) = solana_fixture();
        let (call, _) = route.evm_target_fill(scope, &terms, 19).unwrap();
        assert_eq!(&call[420..452], &terms.nonce);
        assert_eq!(&call[496..], &route.solver_alias);
        let other_cluster = SolanaToEvmScope::new(
            &[1; 32], &[22; 32], &[3; 32], 8453, &[4; 20], &[5; 32],
        );
        assert_eq!(
            route.evm_target_fill(other_cluster, &terms, 19),
            Err(InterchainError::ScopeMismatch)
        );
        let spine_scope = layerless_spine_scope(&[14; 32], &[15; 32]);
        let mut v = InterchainSettlementVerifier::new(spine_scope, 10);
        let large = CrossChainCoReceiptTerms { sell_amount: 1u128 << 64, ..terms };
        assert_eq!(v.escrow_solana_origin(scope, &route, large, 1), Err(InterchainError::Overflow));
        let id = v.escrow_solana_origin(scope, &route, terms, 1).unwrap();
        assert_eq!(v.request_origin_refund(&terms, 110), Err(InterchainError::NotYetExpired));
        assert_eq!(v.request_origin_refund(&terms, 111), Ok(121));
        assert_eq!(v.request_origin_refund(&terms, 120), Err(InterchainError::IntentNotOpen));
        assert_eq!(
            v.finalize_origin_refund(&terms, 121),
            Err(InterchainError::RefundChallengeWindowOpen)
        );
        assert_eq!(v.finalize_origin_refund(&terms, 122), Ok(()));

        // Independent delivery history. A timely fill arrives during the challenge window.
        let mut v = InterchainSettlementVerifier::new(spine_scope, 10);
        assert_eq!(v.escrow_solana_origin(scope, &route, terms, 1), Ok(id));
        assert_eq!(v.request_origin_refund(&terms, 111), Ok(121));
        let mut claim = EvmOutboxPayoutClaim {
            outbox_root: [0; 32],
            spine_scope,
            target_chain_scope: scope.target,
            intent_id: id,
            fill_key: terms.fill_key(),
            asset: INTERCHAIN_NATIVE_ASSET,
            recipient: route.solver_alias,
            amount: 0,
            payout_nonce: [16; 32],
            fill_timestamp: 99,
            drglink_bus_commit48: terms.drglink_bus_commit48,
        };
        // Model an already finalized single-leaf outbox.
        claim.outbox_root = claim.leaf_hash();
        v.finalized_outbox_roots.insert(claim.outbox_root);
        for index in [0, 31] {
            let mut other = route;
            other.payout_account[index] ^= 1;
            let changed = CrossChainCoReceiptTerms {
                nonce: other.intent_nonce(scope).unwrap(),
                ..terms
            };
            assert_ne!(changed.intent_id(), id);
            assert_ne!(changed.fill_key(), terms.fill_key());
            assert_eq!(
                v.settle_solana_origin_via_spine(scope, &other, &terms, &claim, 0, &[]),
                Err(InterchainError::ScopeMismatch)
            );
        }
        let wrong_alias = EvmOutboxPayoutClaim { recipient: [17; 20], ..claim };
        assert_eq!(
            v.settle_solana_origin_via_spine(scope, &route, &terms, &wrong_alias, 0, &[]),
            Err(InterchainError::ScopeMismatch)
        );
        // Model a local host transaction with a funded DRGDOM01 domain cap.
        // Stage only the touched balances. The cap can debit successfully
        // even if the later recipient credit fails.
        use crate::spine_vault::DomainBalanceSheet;
        let mut cap = DomainBalanceSheet::new([18; 32], 8453, terms.sell_asset, 1);
        cap.credit_inflow(73).unwrap();
        let before = cap;
        let mut credit = u64::MAX;
        let post = |p: SolanaOriginPayout, cap: &mut DomainBalanceSheet, credit: &mut u64| {
            assert_eq!(p.account, [6; 32]);
            assert_eq!(p.asset, cap.asset);
            let mut next_cap = *cap;
            next_cap.debit_outflow(p.amount).unwrap();
            let next_credit = credit.checked_add(p.amount).ok_or(InterchainError::Overflow)?;
            (*cap, *credit) = (next_cap, next_credit);
            Ok(())
        };
        assert_eq!(
            v.settle_solana_origin_and_apply(scope, &route, &terms, &claim, 0, &[[1; 32]], |_| {
                panic!("invalid proof reached host")
            }),
            Err(InterchainError::InvalidMerkleProof)
        );
        assert_eq!(
            v.settle_solana_origin_and_apply(scope, &route, &terms, &claim, 0, &[], |p| {
                post(p, &mut cap, &mut credit)
            }),
            Err(InterchainError::Overflow)
        );
        assert_eq!((cap, credit), (before, u64::MAX));
        assert_eq!(
            v.escrows[&id].1,
            EscrowLifecycle::RefundRequested { requested_at: 111, challenge_deadline: 121 }
        );
        assert!(!v.spent_outbox_nonces.contains(&claim.payout_nonce));
        assert!(!v.filled_on_target.contains(&id));

        // After an independent withdrawal frees capacity the same proof works once.
        credit = 9;
        assert_eq!(
            v.settle_solana_origin_and_apply(scope, &route, &terms, &claim, 0, &[], |p| {
                post(p, &mut cap, &mut credit)
            }),
            Ok(SolanaOriginPayout { account: [6; 32], asset: [10; 32], amount: 73 })
        );
        assert_eq!((cap.net_deposited, cap.cumulative_outflows, credit), (0, 73, 82));
        assert!(v.spent_outbox_nonces.contains(&claim.payout_nonce));
        assert!(v.filled_on_target.contains(&id));
        assert_eq!(
            v.settle_solana_origin_and_apply(scope, &route, &terms, &claim, 0, &[], |_| {
                panic!("replay reached host")
            }),
            Err(InterchainError::IntentNotOpen)
        );
        assert_eq!(v.finalize_origin_refund(&terms, 122), Err(InterchainError::IntentNotOpen));
    }

    #[test]
    fn solana_to_evm_and_pqtlsn_interchain_settlement_and_mutual_exclusion() {
        let sol_scope = solana_pool_scope(&[0x11; 32], &[0x22; 32], &[0x33; 32]);
        let evm_scope = evm_pool_scope(8453, &[0x44; 20], &[0x55; 32]);
        let spine_scope = layerless_spine_scope(&[0x66; 32], &[0x77; 32]);

        let bus_commit48 = drglink_bus_commit48(3, [10, 20, 30, 40], [1, 2, 3, 4]);
        let terms = CrossChainCoReceiptTerms {
            origin_chain_scope: sol_scope,
            target_chain_scope: evm_scope,
            origin_nullifier: [0x88; 32],
            sell_asset: INTERCHAIN_NATIVE_ASSET,
            sell_amount: 5_000_000_000, // 5 SOL
            buy_asset: evm_asset_from_token(&[0x99; 20]),
            min_buy_amount: 1_000_000_000, // 1,000 USDC
            receive_precommit: [0xAA; 32],
            owner_root: [0xBB; 32],
            target_proceeds_cm: [0u8; 32],
            expiry_timestamp: 1_700_003_600,
            drglink_bus_commit48: bus_commit48,
            nonce: [0xCC; 32],
        };
        let delivered = terms.min_buy_amount + 1;
        let solver = [0x12; 20];
        assert_eq!(
            terms.evm_target_fill(&sol_scope, delivered, &solver),
            Err(InterchainError::ScopeMismatch)
        );
        assert_eq!(
            terms.evm_target_fill(&evm_scope, delivered - 2, &solver),
            Err(InterchainError::ShortfallBuyDelivered)
        );
        let bad_asset = CrossChainCoReceiptTerms { buy_asset: [1; 32], ..terms };
        assert_eq!(
            bad_asset.evm_target_fill(&evm_scope, delivered, &solver),
            Err(InterchainError::InvalidTerms)
        );
        let (data, note) = terms.evm_target_fill(&evm_scope, delivered, &solver).unwrap();
        assert_eq!(note.amount, delivered);
        assert_eq!(note.owner_root, terms.receive_precommit);
        assert_eq!(&data[496..], &solver);
        assert_eq!(&data[356..404], &bus_commit48);
        assert_eq!(note.commitment(), terms.expected_evm_target_proceeds_cm(delivered));
        // A post-hoc pin changes the intent ID, fill key and note salt.
        // Keep the original terms for the simulated origin settlement.
        let bad = CrossChainCoReceiptTerms { target_proceeds_cm: note.commitment(), ..terms };
        assert_eq!(
            bad.evm_target_fill(&evm_scope, delivered, &solver),
            Err(InterchainError::ProceedsCommitmentMismatch)
        );
        // Wire round-trip parity (376 B exact).
        let enc = terms.encode();
        assert_eq!(CrossChainCoReceiptTerms::decode(&enc), Some(terms));

        let mut verifier = InterchainSettlementVerifier::new(spine_scope, 7_200);
        let id = verifier.escrow_on_origin(terms, 1_700_000_000).unwrap();

        let claim_base = EvmOutboxPayoutClaim {
            outbox_root: [0u8; 32],
            spine_scope,
            target_chain_scope: evm_scope,
            intent_id: id,
            fill_key: terms.fill_key(),
            asset: INTERCHAIN_NATIVE_ASSET,
            recipient: solver,
            amount: 0,
            payout_nonce: [0xD1; 32],
            fill_timestamp: 1_700_001_000, // strictly before expiry
            drglink_bus_commit48: bus_commit48,
        };
        let leaf = claim_base.leaf_hash();
        let sib = [0xEE; 32];
        let outbox_root = evm_merkle_node_hash(&leaf, &sib);
        let mut claim = claim_base;
        claim.outbox_root = outbox_root;

        let tip = EvmSpineTipFields {
            height: 1,
            prev_tip_root: [0x77; 32],
            tip_root: [0u8; 32],
            outbox_root,
            nft_root: [0x12; 32],
            receipts_commitment: [0x34; 32],
            lane_vk_commitment: [0x56; 32],
            prev_agent_state_root: [0x78; 32],
            agent_state_root: [0x9A; 32],
            payouts_total: 0,
            outbox_count: 1000,
            batch_count: 1000,
        }
        .with_computed_root();
        verifier.record_finalized_tip(&tip).unwrap();

        // Tooth: post-expiry fill timestamp rejected!
        let mut late_claim = claim;
        late_claim.fill_timestamp = terms.expiry_timestamp + 1;
        assert_eq!(
            verifier.settle_origin_escrow_via_spine(&terms, &late_claim, 0, &[sib]),
            Err(InterchainError::FillAfterExpiry)
        );

        // Valid settlement succeeds!
        verifier.settle_origin_escrow_via_spine(&terms, &claim, 0, &[sib]).unwrap();

        // Mutual exclusion tooth: maker CANNOT reclaim after solver settled!
        assert_eq!(
            verifier.reclaim_expired_origin_escrow(&terms, terms.expiry_timestamp + 10_000),
            Err(InterchainError::IntentNotOpen)
        );

        // Now test pqtlsn GramPredicateAttestation (Wise/SEPA fiat settlement)!
        let gram = GramPredicateAttestation {
            seat_pins_digest: [0xA1; 32],
            server_name_hash: pqtlsn_server_name_hash(b"api.wise.com"),
            template_hash: [0xA3; 32],
            predicate_id: 7,
            amount_minor_units: 250_00, // EUR 250.00
            currency_iso3: *b"EUR\0",
            payment_ref_hash: [0xA4; 32],
            attested_timestamp: 1_700_002_000,
            bus_schema: 3,
            bus_salt: [11, 22, 33, 44],
        };
        let fiat_terms = CrossChainCoReceiptTerms {
            origin_chain_scope: evm_scope,
            target_chain_scope: gram.rail_scope(),
            origin_nullifier: [0xF1; 32],
            sell_asset: INTERCHAIN_NATIVE_ASSET,
            sell_amount: 100_000_000_000_000_000, // 0.1 ETH
            buy_asset: [0xF2; 32],
            min_buy_amount: 250_00,
            receive_precommit: [0xF3; 32],
            owner_root: [0xF4; 32],
            target_proceeds_cm: [0u8; 32],
            expiry_timestamp: 1_700_003_600,
            drglink_bus_commit48: gram.drglink_bus_commit48(),
            nonce: [0xF5; 32],
        };
        gram.verify_against_terms(&fiat_terms).unwrap();

        // 1-bit tamper in drglink_bus_commit48 MUST fail!
        let mut tampered = fiat_terms;
        tampered.drglink_bus_commit48[47] ^= 1;
        assert_eq!(gram.verify_against_terms(&tampered), Err(InterchainError::BusCommitMismatch));

        // Expired attestation MUST fail!
        let mut late_gram = gram;
        late_gram.attested_timestamp = fiat_terms.expiry_timestamp + 1;
        assert_eq!(late_gram.verify_against_terms(&fiat_terms), Err(InterchainError::FillAfterExpiry));

        // C2 async race negative test:
        // 1. Direct 1-phase reclaim on an OPEN escrow is rejected (`RefundNotRequested`).
        // 2. Maker opens Phase-1 `request_origin_refund` after `expiry + grace`.
        // 3. Early Phase-2 `finalize_origin_refund` during challenge window is rejected.
        // 4. In-flight pre-expiry target fill arrives during challenge window and settles solver!
        // 5. Maker's subsequent `finalize_origin_refund` after challenge window fails (`IntentNotOpen`)!
        let mut race_terms = terms;
        race_terms.origin_nullifier = [0x99; 32];
        race_terms.nonce = [0x88; 32];
        let race_id = verifier.escrow_on_origin(race_terms, 1_700_000_000).unwrap();
        let req_ts = race_terms.expiry_timestamp + 7_201;
        assert_eq!(
            verifier.finalize_origin_refund(&race_terms, req_ts),
            Err(InterchainError::RefundNotRequested)
        );
        let challenge_dl = verifier.request_origin_refund(&race_terms, req_ts).unwrap();
        assert_eq!(challenge_dl, req_ts + 7_200);
        assert_eq!(
            verifier.finalize_origin_refund(&race_terms, challenge_dl),
            Err(InterchainError::RefundChallengeWindowOpen)
        );
        // Delayed target fill arrives during the challenge window and preempts the pending refund!
        let mut race_claim = EvmOutboxPayoutClaim {
            spine_scope,
            outbox_root: [0u8; 32],
            target_chain_scope: evm_scope,
            intent_id: race_id,
            fill_key: race_terms.fill_key(),
            asset: INTERCHAIN_NATIVE_ASSET,
            recipient: [0x50; 20],
            amount: 0,
            payout_nonce: [0xD2; 32],
            fill_timestamp: 1_700_001_500, // strictly <= expiry
            drglink_bus_commit48: bus_commit48,
        };
        let race_leaf = race_claim.leaf_hash();
        let race_outbox = evm_merkle_node_hash(&race_leaf, &sib);
        race_claim.outbox_root = race_outbox;
        let race_tip = EvmSpineTipFields {
            height: 2,
            prev_tip_root: tip.tip_root,
            tip_root: [0u8; 32],
            outbox_root: race_outbox,
            nft_root: [0x13; 32],
            receipts_commitment: [0x35; 32],
            lane_vk_commitment: [0x57; 32],
            prev_agent_state_root: [0x9A; 32],
            agent_state_root: [0x9B; 32],
            payouts_total: 0,
            outbox_count: 1001,
            batch_count: 1001,
        }
        .with_computed_root();
        verifier.record_finalized_tip(&race_tip).unwrap();
        verifier
            .settle_origin_escrow_via_spine(&race_terms, &race_claim, 0, &[sib])
            .expect("in-flight target fill during refund challenge window must settle solver");
        assert_eq!(
            verifier.finalize_origin_refund(&race_terms, challenge_dl + 1),
            Err(InterchainError::IntentNotOpen),
            "maker refund must remain permanently blocked after solver settlement"
        );
    }
}
