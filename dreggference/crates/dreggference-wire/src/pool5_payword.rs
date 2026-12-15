// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc `#![no_std]` `DRGPAYW/v1` Shielded PayWord Streaming Channel Sub-Protocol in
//! `DRGPOOL5`, matching `PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit` (`SlabM` / `WPRG` v1).
//!
//! Collapses streaming micropayment tabs (`DTIK0001` / `DVCH0001` `108 B` hash-chain frames for
//! inference tokens and onion relays) directly onto `DRGPOOL5`'s `135 B` `DrgPool5Note`:
//!
//! 1. **Acyclic `98 B` Channel Domain & `74 B` `DRGPAYW/v1` `app_tag`:**
//!    `chan_domain = TurboSHAKE256_0x1F("DRGPWDOM/1" || max_ticks || unit_price || expiry_slot || payee_owner_root || payer_refund_owner_root)[0..32]` (`98 B`),
//!    `pay_root = H_ts12^{max_ticks}(pay_seed)` where `H_ts12(x) = TurboSHAKE256_0x1F("DRGPW12\x01" || chan_domain || x)[0..32]` (`72 B`),
//!    `app_tag = TurboSHAKE256_0x1F("DRGPAYW/v1" || pay_root || chan_domain)[0..32]` (`74 B`).
//! 2. **1-Note-1-Nullifier Law:**
//!    `chan_key = TurboSHAKE256_0x1F("DRGPAYW/CKEY/1" || app_tag || chan_secret)[0..32]` (`78 B`),
//!    `note_owner_root = TurboSHAKE256_0x1F("DRGPWOWN/1" || chan_key || payer_refund_owner_root)[0..32]` (`74 B`),
//!    `cm_in = note5Commit(asset, deposit_amt, note_owner_root, app_tag, salt_in)` (`135 B`),
//!    `nf = note5Nullifier(chan_key, cm_in, leaf_idx, pool_scope)` (`111 B`).
//! 3. **Zero-Graph-Leak Dual-Note Settlement (`26` Public Words):**
//!    Proves `k <= max_ticks <= max_steps`, `H_ts12^k(tick_k) == pay_root`, overflow-free
//!    `paid = k * unit_price` and `paid + refund = deposit_amt`, and outputs two shielded `135 B`
//!    standard `DRGPOOL5` notes: `PayeeProceedsNote(asset, paid, payee_owner_root)` (or `[0; 32]`
//!    when `k == 0`) + `PayerRefundNote(asset, refund, payer_refund_owner_root)` (or `[0; 32]`
//!    when `refund == 0`).
//! 4. **Authenticated Settler & Public Settle Mode:**
//!    The prover opens `pool5_owner_root(pool5_pk_prf(auth_sk), auth_guardian_policy_root)`.
//!    A tick settlement (`k > 0`, public `settle_mode = 0`) requires it to equal
//!    `payee_owner_root`, so the payer, who knows every tick preimage and `chan_secret`, cannot
//!    settle a smaller `k` ahead of the recipient. A refund (`k = 0`, public `settle_mode = 1`)
//!    requires it to equal `payer_refund_owner_root` and returns the whole deposit; a verifier
//!    admits it only once `current_slot >= expiry_slot`
//!    ([`Pool5PayWordSettlePublic::check_slot_gate`]), so an abandoned channel never locks funds.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use dsig_field::keccak::turboshake256;
#[cfg(feature = "alloc")]
use dsig_field::keccak::{round, State, RC12};

use crate::anon_pool::keccak256_hash;
#[cfg(feature = "alloc")]
use crate::pool5::{
    absorb_one_block, pool5_nullifier, pool5_owner_root, pool5_pk_prf, POOL5_NOTE_TAG,
    POOL5_NULLIFIER_TAG, POOL5_OWNER_TAG, POOL5_PK_TAG, POOL5_QUAD_DEPTH,
};
use crate::pool5::{DrgPool5Note, Pool5Error, POOL5_PAYWORD_APP_DOMAIN};
#[cfg(feature = "alloc")]
use crate::pool_spend::{QuadStep, POOL_NODE_TAG};
use crate::pool_spend::POOL_HASH_DOMAIN;
use crate::tab_voucher::{TabTickFrame, TabTickVoucher, TabVoucherError};

/// Exact `10 B` domain tag of the acyclic channel parameter digest (`"DRGPWDOM/1"`).
pub const PAYWORD_DOMAIN_TAG: &[u8; 10] = b"DRGPWDOM/1";
/// Exact `14 B` domain tag of the channel settlement key (`"DRGPAYW/CKEY/1"`).
pub const PAYWORD_CHAN_KEY_TAG: &[u8; 14] = b"DRGPAYW/CKEY/1";
/// Exact `10 B` domain tag of the bound channel note owner root (`"DRGPWOWN/1"`).
pub const PAYWORD_NOTE_OWNER_TAG: &[u8; 10] = b"DRGPWOWN/1";
/// Exact `8 B` domain tag of one `Keccak-p[1600,12]` PayWord step (`"DRGPW12\x01"`).
pub const PAYWORD_STEP_TAG: &[u8; 8] = b"DRGPW12\x01";
/// Exact `17 B` domain tag of deterministic on-chain `SETTLE_OR_REFUND_POOL5_PAYWORD` binding.
pub const POOL5_PAYWORD_BIND_DOMAIN: &[u8; 17] = b"DRGPAYW/SETTLE/v1";

/// Number of public `u64` words in `PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit` (`26`).
pub const POOL5_PAYWORD_PUB_WORDS: usize = 26;
/// Public `settle_mode` of a recipient tick settlement (`k > 0`).
pub const PAYWORD_SETTLE_MODE_TICKS: u64 = 0;
/// Public `settle_mode` of a payer refund (`k = 0`), admissible only at `current_slot >= expiry_slot`.
pub const PAYWORD_SETTLE_MODE_REFUND: u64 = 1;
/// Canonical verifier public-I/O block length (`2 + 10 * 26 = 262 B`).
pub const POOL5_PAYWORD_PUB_IO_BYTES: usize = 2 + 10 * POOL5_PAYWORD_PUB_WORDS;
/// Default maximum PayWord ticks verified per settlement proof (`16` steps).
pub const POOL5_PAYWORD_DEFAULT_MAX_STEPS: usize = 16;

/// Exact witness trace length of `pool5PayWordSettleCircuit(depth, max_steps)`.
pub const fn pool5_payword_words(depth: usize, max_steps: usize) -> usize {
    3_346 + 345 * depth + 333 * max_steps
}

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

#[cfg(feature = "alloc")]
#[inline]
fn is_zero_32(a: &[u8; 32]) -> bool {
    ct_eq_32(a, &[0u8; 32])
}

#[inline]
fn tshake_one_block_32(tag: &[u8], body: &[u8]) -> [u8; 32] {
    debug_assert!(tag.len() + body.len() <= 135);
    let mut buf = [0u8; 135];
    buf[..tag.len()].copy_from_slice(tag);
    buf[tag.len()..tag.len() + body.len()].copy_from_slice(body);
    let mut out = [0u8; 32];
    turboshake256(&buf[..tag.len() + body.len()], POOL_HASH_DOMAIN, &mut out);
    out
}

/// Errors produced by `DRGPAYW/v1` shielded PayWord channel construction, streaming, and settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pool5PayWordError {
    InvalidTerms,
    /// The opened settler key is not the payee's (`k > 0`) or the payer's (`k = 0`).
    SettlerNotAuthorized,
    /// A `settle_mode = 1` refund was presented before `expiry_slot`.
    RefundBeforeExpiry,
    TickExceedsMax,
    InvalidTickPreimage,
    Overflow,
    UnderfundedDeposit,
    ZeroAppTag,
    Pool5(Pool5Error),
    Voucher(TabVoucherError),
    VerificationFailed,
}

impl From<Pool5Error> for Pool5PayWordError {
    #[inline]
    fn from(e: Pool5Error) -> Self {
        Self::Pool5(e)
    }
}

impl From<TabVoucherError> for Pool5PayWordError {
    #[inline]
    fn from(e: TabVoucherError) -> Self {
        Self::Voucher(e)
    }
}

/// Compute the acyclic `98 B` 1-block channel parameter domain digest matching
/// `PanZk.Authmesh.Pool5PayWord.payWordChanDomain`.
pub fn payword_chan_domain(
    max_ticks: u64,
    unit_price: u64,
    expiry_slot: u64,
    payee_owner_root: &[u8; 32],
    payer_refund_owner_root: &[u8; 32],
) -> [u8; 32] {
    let mut body = [0u8; 88];
    body[0..8].copy_from_slice(&max_ticks.to_le_bytes());
    body[8..16].copy_from_slice(&unit_price.to_le_bytes());
    body[16..24].copy_from_slice(&expiry_slot.to_le_bytes());
    body[24..56].copy_from_slice(payee_owner_root);
    body[56..88].copy_from_slice(payer_refund_owner_root);
    tshake_one_block_32(PAYWORD_DOMAIN_TAG, &body)
}

/// One `Keccak-p[1600,12]` (`TurboSHAKE256`) PayWord step domain-bound to `chan_domain` (`72 B`),
/// matching `PanZk.Authmesh.Pool5PayWord.payWordStep12` bit-for-bit.
pub fn payword_step_ts12(chan_domain: &[u8; 32], cur: &[u8; 32]) -> [u8; 32] {
    let mut body = [0u8; 64];
    body[0..32].copy_from_slice(chan_domain);
    body[32..64].copy_from_slice(cur);
    tshake_one_block_32(PAYWORD_STEP_TAG, &body)
}

/// Evaluate `H_ts12^{steps}(start)` domain-bound to `chan_domain`, matching `payWordChain` bit-for-bit.
pub fn payword_chain_ts12(chan_domain: &[u8; 32], start: &[u8; 32], steps: u32) -> [u8; 32] {
    let mut cur = *start;
    let mut i = 0u32;
    while i < steps {
        cur = payword_step_ts12(chan_domain, &cur);
        i += 1;
    }
    cur
}

/// Deterministic `32 B` `SETTLE_OR_REFUND_POOL5_PAYWORD` (opcode `102`) account & memo binding
/// recomputed identically on-chain in `dreggference-program` and committed in words `22..26` of
/// [`Pool5PayWordSettlePublic`], preventing any relayer or front-runner from substituting
/// `recipient`, `recipient_tok`, or `memo_hash`:
/// `keccak256("DRGPAYW/SETTLE/v1" || program_id || pool_id || pool_scope || expiry_slot_le8 || settle_mode_le8 || recipient || recipient_tok || memo_hash)`.
#[allow(clippy::too_many_arguments)]
pub fn pool5_payword_binding(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    expiry_slot: u64,
    settle_mode: u64,
    recipient: &[u8; 32],
    recipient_tok: &[u8; 32],
    memo_hash: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 17 + 32 * 6 + 8 * 2];
    let mut p = 0usize;
    buf[p..p + 17].copy_from_slice(POOL5_PAYWORD_BIND_DOMAIN);
    p += 17;
    buf[p..p + 32].copy_from_slice(program_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(pool_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(pool_scope);
    p += 32;
    buf[p..p + 8].copy_from_slice(&expiry_slot.to_le_bytes());
    p += 8;
    buf[p..p + 8].copy_from_slice(&settle_mode.to_le_bytes());
    p += 8;
    buf[p..p + 32].copy_from_slice(recipient);
    p += 32;
    buf[p..p + 32].copy_from_slice(recipient_tok);
    p += 32;
    buf[p..p + 32].copy_from_slice(memo_hash);
    keccak256_hash(&buf)
}

/// Channel terms bound into the `74 B` 1-block `DRGPAYW/v1` `app_tag` of a `DRGPOOL5` note.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5PayWordChannelTerms {
    pub pay_root: [u8; 32],
    pub max_ticks: u64,
    pub unit_price: u64,
    pub expiry_slot: u64,
    pub payee_owner_root: [u8; 32],
    pub payer_refund_owner_root: [u8; 32],
}

impl Pool5PayWordChannelTerms {
    /// Open under the registered D2/D12 settlement profile. Check the work
    /// bound before hashing any chain links. Broader off-chain schedules
    /// retain [`Self::open_from_seed`] and must arrange their own exit.
    pub fn open_registered(
        pay_seed: &[u8; 32],
        max_ticks: u64,
        unit_price: u64,
        expiry_slot: u64,
        payee_owner_root: [u8; 32],
        payer_refund_owner_root: [u8; 32],
    ) -> Result<Self, Pool5PayWordError> {
        if max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64 {
            return Err(Pool5PayWordError::TickExceedsMax);
        }
        Self::open_from_seed(
            pay_seed, max_ticks, unit_price, expiry_slot, payee_owner_root, payer_refund_owner_root,
        )
    }

    /// Check terms supplied by another party before reserving funds. The
    /// amount is the exact price of the entire lease. The contract may
    /// also hold surplus collateral, but cannot settle a longer schedule.
    pub fn registered_amount(&self) -> Result<u64, Pool5PayWordError> {
        if self.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64 {
            return Err(Pool5PayWordError::TickExceedsMax);
        }
        if self.max_ticks == 0 || self.unit_price == 0 {
            return Err(Pool5PayWordError::InvalidTerms);
        }
        self.max_ticks.checked_mul(self.unit_price).ok_or(Pool5PayWordError::Overflow)
    }

    /// Open a new channel acyclically from `pay_seed`, computing `chan_domain` and
    /// `pay_root = H_ts12^{max_ticks}(pay_seed)`.
    pub fn open_from_seed(
        pay_seed: &[u8; 32],
        max_ticks: u64,
        unit_price: u64,
        expiry_slot: u64,
        payee_owner_root: [u8; 32],
        payer_refund_owner_root: [u8; 32],
    ) -> Result<Self, Pool5PayWordError> {
        if max_ticks == 0 || max_ticks > u32::MAX as u64 || unit_price == 0 {
            return Err(Pool5PayWordError::InvalidTerms);
        }
        max_ticks
            .checked_mul(unit_price)
            .ok_or(Pool5PayWordError::Overflow)?;
        let dom = payword_chan_domain(
            max_ticks,
            unit_price,
            expiry_slot,
            &payee_owner_root,
            &payer_refund_owner_root,
        );
        let pay_root = payword_chain_ts12(&dom, pay_seed, max_ticks as u32);
        Ok(Self {
            pay_root,
            max_ticks,
            unit_price,
            expiry_slot,
            payee_owner_root,
            payer_refund_owner_root,
        })
    }

    /// Acyclic `98 B` channel parameter domain digest (`payWordChanDomain`).
    pub fn chan_domain(&self) -> [u8; 32] {
        payword_chan_domain(
            self.max_ticks,
            self.unit_price,
            self.expiry_slot,
            &self.payee_owner_root,
            &self.payer_refund_owner_root,
        )
    }

    /// Exact `74 B` 1-block `DRGPAYW/v1` `app_tag` (`payWordAppTag`).
    pub fn app_tag(&self) -> [u8; 32] {
        let dom = self.chan_domain();
        let mut body = [0u8; 64];
        body[0..32].copy_from_slice(&self.pay_root);
        body[32..64].copy_from_slice(&dom);
        tshake_one_block_32(POOL5_PAYWORD_APP_DOMAIN, &body)
    }

    /// Channel settlement key (`78 B`, 1 block) matching `payWordChanKey`.
    pub fn channel_key(&self, chan_secret: &[u8; 32]) -> [u8; 32] {
        let app_tag = self.app_tag();
        let mut body = [0u8; 64];
        body[0..32].copy_from_slice(&app_tag);
        body[32..64].copy_from_slice(chan_secret);
        tshake_one_block_32(PAYWORD_CHAN_KEY_TAG, &body)
    }

    /// Canonical channel note `owner_root` (`74 B`, 1 block) matching `payWordNoteOwnerRoot`.
    pub fn note_owner_root(&self, chan_secret: &[u8; 32]) -> [u8; 32] {
        let ck = self.channel_key(chan_secret);
        let mut body = [0u8; 64];
        body[0..32].copy_from_slice(&ck);
        body[32..64].copy_from_slice(&self.payer_refund_owner_root);
        tshake_one_block_32(PAYWORD_NOTE_OWNER_TAG, &body)
    }

    /// Construct the active `135 B` `DRGPOOL5` channel note committed into the pool tree.
    pub fn channel_note(
        &self,
        asset_id: [u8; 32],
        deposit_amt: u64,
        chan_secret: &[u8; 32],
        salt_in: [u8; 24],
    ) -> DrgPool5Note {
        DrgPool5Note {
            asset_id,
            amount: deposit_amt,
            owner_root: self.note_owner_root(chan_secret),
            app_tag: self.app_tag(),
            salt: salt_in,
        }
    }

    /// Construct the shielded standard `PayeeProceedsNote(asset, paid, payee_owner_root)`.
    pub fn payee_proceeds_note(
        &self,
        asset_id: [u8; 32],
        paid: u64,
        payee_salt: [u8; 24],
    ) -> DrgPool5Note {
        DrgPool5Note::standard(asset_id, paid, self.payee_owner_root, payee_salt)
    }

    /// Recover a positive refund from an authenticated output commitment and
    /// the original channel note. Includes timeout and partial settlements.
    /// No envelope or voucher is needed. Use a fresh private salt per lease.
    /// Check the settlement nullifier and leaf inclusion against the ledger
    /// before treating the result as a credit.
    pub fn recover_refund(
        &self,
        channel: &DrgPool5Note,
        commitment: &[u8; 32],
    ) -> Option<(u64, DrgPool5Note)> {
        if self.max_ticks == 0 || self.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
            || self.unit_price == 0 || channel.app_tag != self.app_tag()
            || *commitment == [0; 32]
        {
            return None;
        }
        for k in 0..=self.max_ticks {
            let amount = channel.amount.checked_sub(k.checked_mul(self.unit_price)?)?;
            if amount == 0 {
                break;
            }
            let note = self.payer_refund_note(channel.asset_id, amount, channel.salt);
            if ct_eq_32(&note.commitment(), commitment) {
                return Some((k, note));
            }
        }
        None
    }

    /// The circuit takes the salt directly from the funded input.
    pub fn payer_refund_note(
        &self,
        asset_id: [u8; 32],
        refund: u64,
        channel_salt: [u8; 24],
    ) -> DrgPool5Note {
        DrgPool5Note::standard(asset_id, refund, self.payer_refund_owner_root, channel_salt)
    }
}

/// Zero-alloc `#![no_std]` streaming `DTIK0001` (`108 B`) payer over a `DRGPAYW/v1` channel.
pub struct ShieldedPayWordPayer {
    terms: Pool5PayWordChannelTerms,
    chan_domain: [u8; 32],
    app_tag: [u8; 32],
    pool_scope: [u8; 32],
    pay_seed: [u8; 32],
    next_tick: u32,
}

impl ShieldedPayWordPayer {
    pub fn new(
        pay_seed: [u8; 32],
        pool_scope: [u8; 32],
        max_ticks: u64,
        unit_price: u64,
        expiry_slot: u64,
        payee_owner_root: [u8; 32],
        payer_refund_owner_root: [u8; 32],
    ) -> Result<Self, Pool5PayWordError> {
        let terms = Pool5PayWordChannelTerms::open_from_seed(
            &pay_seed,
            max_ticks,
            unit_price,
            expiry_slot,
            payee_owner_root,
            payer_refund_owner_root,
        )?;
        let chan_domain = terms.chan_domain();
        let app_tag = terms.app_tag();
        Ok(Self {
            terms,
            chan_domain,
            app_tag,
            pool_scope,
            pay_seed,
            next_tick: 1,
        })
    }

    pub fn terms(&self) -> &Pool5PayWordChannelTerms {
        &self.terms
    }

    /// Emit tick `tick` (`next_tick <= tick <= max_ticks`) as a canonical `108 B` `DTIK0001` frame.
    pub fn issue_tick(&mut self, tick: u32) -> Result<TabTickFrame, Pool5PayWordError> {
        if tick == 0 || u64::from(tick) > self.terms.max_ticks {
            return Err(Pool5PayWordError::TickExceedsMax);
        }
        if tick < self.next_tick {
            return Err(TabVoucherError::StaleOrReplayTick.into());
        }
        let steps_from_seed = (self.terms.max_ticks as u32) - tick;
        let preimage = payword_chain_ts12(&self.chan_domain, &self.pay_seed, steps_from_seed);
        self.next_tick = tick.saturating_add(1);
        Ok(TabTickFrame {
            tab_id: self.app_tag,
            allowance_id: self.pool_scope,
            tick,
            preimage,
        })
    }
}

/// Zero-alloc `#![no_std]` streaming `DTIK0001` verifier for relays & inference workers settling
/// into `DRGPOOL5` via `DVCH0001`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedPayWordVerifier {
    terms: Pool5PayWordChannelTerms,
    chan_domain: [u8; 32],
    app_tag: [u8; 32],
    pool_scope: [u8; 32],
    max_step_ticks: u32,
    highest_tick: u32,
    highest_preimage: [u8; 32],
}

impl ShieldedPayWordVerifier {
    pub fn new(
        terms: Pool5PayWordChannelTerms,
        pool_scope: [u8; 32],
        max_step_ticks: u32,
    ) -> Result<Self, Pool5PayWordError> {
        if terms.max_ticks == 0 || terms.unit_price == 0 || max_step_ticks == 0 {
            return Err(Pool5PayWordError::InvalidTerms);
        }
        let chan_domain = terms.chan_domain();
        let app_tag = terms.app_tag();
        Ok(Self {
            terms,
            chan_domain,
            app_tag,
            pool_scope,
            max_step_ticks,
            highest_tick: 0,
            highest_preimage: terms.pay_root,
        })
    }

    /// Verify one `108 B` `DTIK0001` wire frame in `O(delta)` `TurboSHAKE256` permutations.
    pub fn verify_wire_tick(&mut self, wire: &[u8]) -> Result<u32, Pool5PayWordError> {
        let frame = TabTickFrame::from_wire_bytes(wire)?;
        if !ct_eq_32(&frame.tab_id, &self.app_tag) {
            return Err(TabVoucherError::TabIdMismatch.into());
        }
        if !ct_eq_32(&frame.allowance_id, &self.pool_scope) {
            return Err(TabVoucherError::AllowanceIdMismatch.into());
        }
        if frame.tick == 0 || u64::from(frame.tick) > self.terms.max_ticks {
            return Err(Pool5PayWordError::TickExceedsMax);
        }
        if frame.tick <= self.highest_tick {
            return Err(TabVoucherError::StaleOrReplayTick.into());
        }
        let delta = frame.tick - self.highest_tick;
        if delta > self.max_step_ticks {
            return Err(TabVoucherError::TickStepTooLarge.into());
        }
        let reached = payword_chain_ts12(&self.chan_domain, &frame.preimage, delta);
        if !ct_eq_32(&reached, &self.highest_preimage) {
            return Err(Pool5PayWordError::InvalidTickPreimage);
        }
        self.highest_tick = frame.tick;
        self.highest_preimage = frame.preimage;
        Ok(delta)
    }

    /// Snapshot the highest verified `108 B` `DVCH0001` voucher for `DRGPOOL5` ZK settlement.
    pub fn current_voucher(&self) -> TabTickVoucher {
        TabTickVoucher {
            tab_id: self.app_tag,
            allowance_id: self.pool_scope,
            tick: self.highest_tick,
            preimage: self.highest_preimage,
        }
    }
}

/// Public statement (`26` `u64` words) of `PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit`.
/// Leaks ZERO payer↔payee identities, asset IDs, tick counts, or amounts on-chain!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5PayWordSettlePublic {
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub nf: [u8; 32],
    pub payee_proceeds_cm: [u8; 32],
    pub payer_refund_cm: [u8; 32],
    pub expiry_slot: u64,
    /// [`PAYWORD_SETTLE_MODE_TICKS`] or [`PAYWORD_SETTLE_MODE_REFUND`], fixed by the circuit to
    /// `k == 0`.
    pub settle_mode: u64,
    pub binding: [u8; 32],
}

impl Pool5PayWordSettlePublic {
    /// The slot rule a verifier applies on top of the proof: a tick settlement is admissible at
    /// any slot while the channel note is unspent; a refund only at `current_slot >= expiry_slot`.
    pub fn check_slot_gate(&self, current_slot: u64) -> Result<(), Pool5PayWordError> {
        match self.settle_mode {
            PAYWORD_SETTLE_MODE_TICKS => Ok(()),
            PAYWORD_SETTLE_MODE_REFUND if current_slot >= self.expiry_slot => Ok(()),
            PAYWORD_SETTLE_MODE_REFUND => Err(Pool5PayWordError::RefundBeforeExpiry),
            _ => Err(Pool5PayWordError::InvalidTerms),
        }
    }

    /// Enforce both the on-chain slot gate ([`Self::check_slot_gate`]) and the dual-note mode
    /// invariants of `PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit`:
    /// - non-zero nullifier `nf`;
    /// - tick settlement (`settle_mode == 0`): non-zero `payee_proceeds_cm` (`k > 0`, `unit_price > 0`);
    /// - post-expiry refund (`settle_mode == 1`): `current_slot >= expiry_slot`, zero
    ///   `payee_proceeds_cm`, and non-zero `payer_refund_cm`.
    pub fn check_onchain_invariants(&self, current_slot: u64) -> Result<(), Pool5PayWordError> {
        self.check_slot_gate(current_slot)?;
        if ct_eq_32(&self.nf, &[0u8; 32]) {
            return Err(Pool5Error::ZeroNullifier.into());
        }
        match self.settle_mode {
            PAYWORD_SETTLE_MODE_TICKS => {
                if ct_eq_32(&self.payee_proceeds_cm, &[0u8; 32]) {
                    return Err(Pool5PayWordError::InvalidTerms);
                }
                Ok(())
            }
            PAYWORD_SETTLE_MODE_REFUND => {
                if !ct_eq_32(&self.payee_proceeds_cm, &[0u8; 32])
                    || ct_eq_32(&self.payer_refund_cm, &[0u8; 32])
                {
                    return Err(Pool5PayWordError::InvalidTerms);
                }
                Ok(())
            }
            _ => Err(Pool5PayWordError::InvalidTerms),
        }
    }

    /// Canonical `26` public `u64` words in the exact order of `PayWordSettlePubWires.toPubIo`.
    pub fn public_words(&self) -> [u64; POOL5_PAYWORD_PUB_WORDS] {
        fn push32(out: &mut [u64; POOL5_PAYWORD_PUB_WORDS], cur: &mut usize, src: &[u8; 32]) {
            for i in 0..4 {
                out[*cur] = u64::from_le_bytes(src[8 * i..8 * i + 8].try_into().unwrap());
                *cur += 1;
            }
        }
        let mut out = [0u64; POOL5_PAYWORD_PUB_WORDS];
        let mut cur = 0usize;
        push32(&mut out, &mut cur, &self.pool_root);
        push32(&mut out, &mut cur, &self.pool_scope);
        push32(&mut out, &mut cur, &self.nf);
        push32(&mut out, &mut cur, &self.payee_proceeds_cm);
        push32(&mut out, &mut cur, &self.payer_refund_cm);
        out[cur] = self.expiry_slot;
        cur += 1;
        out[cur] = self.settle_mode;
        cur += 1;
        push32(&mut out, &mut cur, &self.binding);
        debug_assert_eq!(cur, POOL5_PAYWORD_PUB_WORDS);
        out
    }

    /// Canonical verifier public-I/O encoding: `count_le16 || (idx_le16 || val_le64) * 26`.
    pub fn public_io(&self) -> [u8; POOL5_PAYWORD_PUB_IO_BYTES] {
        let words = self.public_words();
        let mut out = [0u8; POOL5_PAYWORD_PUB_IO_BYTES];
        out[0..2].copy_from_slice(&(POOL5_PAYWORD_PUB_WORDS as u16).to_le_bytes());
        for (i, w) in words.iter().enumerate() {
            let at = 2 + 10 * i;
            out[at..at + 2].copy_from_slice(&(i as u16).to_le_bytes());
            out[at + 2..at + 10].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Verifier `PQVERF02` statements root (`keccak256(1_le16 || keccak256(public_io))`).
    pub fn statements_root(&self) -> [u8; 32] {
        let mut buf = [0u8; 2 + 32];
        buf[0..2].copy_from_slice(&1u16.to_le_bytes());
        buf[2..34].copy_from_slice(&keccak256_hash(&self.public_io()));
        keccak256_hash(&buf)
    }
}

/// Complete witness of a `DRGPAYW/v1` shielded PayWord channel settlement matching
/// `PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5PayWordSettleWitness {
    pub depth: usize,
    pub max_steps: usize,
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub asset_id: [u8; 32],
    pub deposit_amt: u64,
    pub salt_in: [u8; 24],
    pub leaf_idx: u64,
    pub chan_secret: [u8; 32],
    pub terms: Pool5PayWordChannelTerms,
    pub path: Vec<QuadStep>,
    /// Ticks settled. `0` is a payer refund: `tick_preimage` must then be `terms.pay_root`.
    pub k: u64,
    pub tick_preimage: [u8; 32],
    pub payee_salt: [u8; 24],
    /// Spend key of the settler: the payee's when `k > 0`, the payer's when `k == 0`.
    pub auth_sk: [u8; 32],
    /// Guardian policy root completing the settler's `owner_root`.
    pub auth_guardian_policy_root: [u8; 32],
    pub binding: [u8; 32],
}

#[cfg(feature = "alloc")]
#[inline]
fn carry_add1(a: u64, b: u64) -> u64 {
    let s128 = (a as u128) + (b as u128) + 1u128;
    let s64 = s128 as u64;
    let c_in = a ^ b ^ s64;
    (c_in >> 1) | (((s128 >> 64) as u64) << 63)
}

#[cfg(feature = "alloc")]
#[inline]
fn nz_carry(x: u64) -> u64 {
    if x == 0 {
        0
    } else {
        u64::MAX << x.trailing_zeros()
    }
}

#[cfg(feature = "alloc")]
impl Pool5PayWordSettleWitness {
    /// Validate channel terms, settler authorization, tick preimage, overflow-free
    /// `paid = k * unit_price`, `paid + refund = deposit_amt`, and Merkle membership,
    /// materializing the exact `SlabM` sequential witness trace with zero hardcoded word offsets.
    pub fn build_statement_and_trace(
        &self,
    ) -> Result<(Pool5PayWordSettlePublic, Vec<u64>), Pool5PayWordError> {
        if self.depth == 0 || self.depth > POOL5_QUAD_DEPTH {
            return Err(Pool5Error::InvalidDepth.into());
        }
        if self.path.len() != self.depth {
            return Err(Pool5Error::MerklePathMismatch.into());
        }
        let max_idx = 1u64 << (2 * self.depth);
        if self.leaf_idx >= max_idx {
            return Err(Pool5Error::LeafIndexOutOfRange.into());
        }
        let is_refund = self.k == 0;
        let auth_pk = pool5_pk_prf(&self.auth_sk);
        let auth_owner = pool5_owner_root(&auth_pk, &self.auth_guardian_policy_root);
        let expected_owner = if is_refund {
            self.terms.payer_refund_owner_root
        } else {
            self.terms.payee_owner_root
        };
        if !ct_eq_32(&auth_owner, &expected_owner) {
            return Err(Pool5PayWordError::SettlerNotAuthorized);
        }
        if self.terms.unit_price == 0 || self.terms.max_ticks == 0 {
            return Err(Pool5PayWordError::InvalidTerms);
        }
        if self.k > self.terms.max_ticks || self.terms.max_ticks > self.max_steps as u64 {
            return Err(Pool5PayWordError::TickExceedsMax);
        }
        let paid = self
            .k
            .checked_mul(self.terms.unit_price)
            .ok_or(Pool5PayWordError::Overflow)?;
        let refund = self
            .deposit_amt
            .checked_sub(paid)
            .ok_or(Pool5PayWordError::UnderfundedDeposit)?;

        let chan_domain = self.terms.chan_domain();
        let app_tag = self.terms.app_tag();
        if is_zero_32(&app_tag) {
            return Err(Pool5PayWordError::ZeroAppTag);
        }
        let reached_root = payword_chain_ts12(&chan_domain, &self.tick_preimage, self.k as u32);
        if !ct_eq_32(&reached_root, &self.terms.pay_root) {
            return Err(Pool5PayWordError::InvalidTickPreimage);
        }

        let chan_key = self.terms.channel_key(&self.chan_secret);
        let note_in = self.terms.channel_note(
            self.asset_id,
            self.deposit_amt,
            &self.chan_secret,
            self.salt_in,
        );
        let cm_in = note_in.commitment();
        let nf = pool5_nullifier(&chan_key, &cm_in, self.leaf_idx, &self.pool_scope);

        let payee_note = self.terms.payee_proceeds_note(self.asset_id, paid, self.payee_salt);
        let payee_proceeds_cm = if is_refund {
            [0u8; 32]
        } else {
            payee_note.commitment()
        };
        let refund_note = self.terms.payer_refund_note(self.asset_id, refund, self.salt_in);
        let payer_refund_cm = if refund > 0 {
            refund_note.commitment()
        } else {
            [0u8; 32]
        };

        let stmt = Pool5PayWordSettlePublic {
            pool_root: self.pool_root,
            pool_scope: self.pool_scope,
            nf,
            payee_proceeds_cm,
            payer_refund_cm,
            expiry_slot: self.terms.expiry_slot,
            settle_mode: if is_refund {
                PAYWORD_SETTLE_MODE_REFUND
            } else {
                PAYWORD_SETTLE_MODE_TICKS
            },
            binding: self.binding,
        };

        // Sequential SlabM cursor matching `PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleM`:
        let mut w = Vec::with_capacity(pool5_payword_words(self.depth, self.max_steps));
        let push32 = |w: &mut Vec<u64>, v: &[u8; 32]| {
            for i in 0..4 {
                w.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
            }
        };
        let push24 = |w: &mut Vec<u64>, v: &[u8; 24]| {
            for i in 0..3 {
                w.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
            }
        };
        let push_hash = |w: &mut Vec<u64>, tag: &[u8], body: &[u8]| -> [u8; 32] {
            let mut st: State = absorb_one_block(tag, body);
            w.extend_from_slice(&st);
            for &rc in &RC12 {
                round(&mut st, rc);
                w.extend_from_slice(&st);
            }
            let mut out = [0u8; 32];
            for i in 0..4 {
                out[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
            }
            out
        };

        // 1. Public wires (26 words):
        w.extend_from_slice(&stmt.public_words());

        // 2. Private primary wires (49 words):
        push32(&mut w, &self.asset_id);
        w.push(self.deposit_amt);
        push24(&mut w, &self.salt_in);
        w.push(self.leaf_idx);
        push32(&mut w, &self.chan_secret);
        push32(&mut w, &self.terms.pay_root);
        w.push(self.terms.max_ticks);
        w.push(self.terms.unit_price);
        push32(&mut w, &self.terms.payee_owner_root);
        push32(&mut w, &self.terms.payer_refund_owner_root);
        w.push(self.k);
        push32(&mut w, &self.tick_preimage);
        w.push(refund);
        push24(&mut w, &self.payee_salt);
        push32(&mut w, &self.auth_sk);
        push32(&mut w, &self.auth_guardian_policy_root);
        push32(&mut w, &[0u8; 32]); // zeroAppTag
        w.push(0u64); // zeroPaid

        // 3. `chanDomain` (98 B) and `appTag` (74 B) sponges + `assertNonZeroVec4 appTag`:
        let mut dom_body = [0u8; 88];
        dom_body[0..8].copy_from_slice(&self.terms.max_ticks.to_le_bytes());
        dom_body[8..16].copy_from_slice(&self.terms.unit_price.to_le_bytes());
        dom_body[16..24].copy_from_slice(&self.terms.expiry_slot.to_le_bytes());
        dom_body[24..56].copy_from_slice(&self.terms.payee_owner_root);
        dom_body[56..88].copy_from_slice(&self.terms.payer_refund_owner_root);
        let dom_out = push_hash(&mut w, PAYWORD_DOMAIN_TAG, &dom_body);
        debug_assert_eq!(dom_out, chan_domain);

        let mut app_body = [0u8; 64];
        app_body[0..32].copy_from_slice(&self.terms.pay_root);
        app_body[32..64].copy_from_slice(&chan_domain);
        let app_out = push_hash(&mut w, POOL5_PAYWORD_APP_DOMAIN, &app_body);
        debug_assert_eq!(app_out, app_tag);

        let mut masks = [0u64; 4];
        for i in 0..4 {
            let aw = u64::from_le_bytes(app_tag[8 * i..8 * i + 8].try_into().unwrap());
            w.push(nz_carry(aw));
            let m = if aw == 0 { 0 } else { u64::MAX };
            masks[i] = m;
            w.push(m);
        }
        w.push((!masks[0]) & (!masks[1]));
        w.push((!masks[2]) & (!masks[3]));

        // 4. `chanKey`, `noteOwnerRoot`, `cmIn`, `nfCalc`:
        let mut ck_body = [0u8; 64];
        ck_body[0..32].copy_from_slice(&app_tag);
        ck_body[32..64].copy_from_slice(&self.chan_secret);
        let ck_out = push_hash(&mut w, PAYWORD_CHAN_KEY_TAG, &ck_body);
        debug_assert_eq!(ck_out, chan_key);

        let mut own_body = [0u8; 64];
        own_body[0..32].copy_from_slice(&chan_key);
        own_body[32..64].copy_from_slice(&self.terms.payer_refund_owner_root);
        let own_out = push_hash(&mut w, PAYWORD_NOTE_OWNER_TAG, &own_body);
        debug_assert_eq!(own_out, note_in.owner_root);

        let cm_out = push_hash(&mut w, POOL5_NOTE_TAG, &note_in.body_bytes());
        debug_assert_eq!(cm_out, cm_in);

        let mut nf_body = [0u8; 104];
        nf_body[0..32].copy_from_slice(&chan_key);
        nf_body[32..64].copy_from_slice(&cm_in);
        nf_body[64..72].copy_from_slice(&self.leaf_idx.to_le_bytes());
        nf_body[72..104].copy_from_slice(&self.pool_scope);
        let nf_out = push_hash(&mut w, POOL5_NULLIFIER_TAG, &nf_body);
        debug_assert_eq!(nf_out, nf);

        // 5. Depth-`d` 4-ary Merkle path climb:
        let mut cur = cm_in;
        for (t, step) in self.path.iter().enumerate() {
            let expected_pos = ((self.leaf_idx >> (2 * t)) & 3) as u8;
            if step.position != expected_pos {
                return Err(Pool5Error::MerklePathMismatch.into());
            }
            for p in 0..4u8 {
                w.push(if p == expected_pos { u64::MAX } else { 0 });
            }
            let children = step.children(&cur);
            let mut nd_body = [0u8; 128];
            for (p, child) in children.iter().enumerate() {
                push32(&mut w, child);
                nd_body[32 * p..32 * (p + 1)].copy_from_slice(child);
            }
            cur = push_hash(&mut w, POOL_NODE_TAG, &nd_body);
        }
        if !ct_eq_32(&cur, &self.pool_root) {
            return Err(Pool5Error::MerklePathMismatch.into());
        }

        // 6. Tick bounds and settle mode (`isNonZeroMaskW k`, `assertNonZeroW unitPrice`,
        //    `assertLeW k maxTicks`, `assertLeConstW maxTicks maxSteps`):
        let k_nz_mask = if is_refund { 0 } else { u64::MAX };
        w.push(nz_carry(self.k));
        w.push(k_nz_mask);
        w.push(nz_carry(self.terms.unit_price));
        w.push(carry_add1(self.terms.max_ticks, !self.k));
        w.push(carry_add1(self.max_steps as u64, !self.terms.max_ticks));

        // 6b. Settler authentication (`authPk`, `authOwner`, `selectMaskVec kNz payeeOwner payerRefundOwner`):
        let pk_out = push_hash(&mut w, POOL5_PK_TAG, &self.auth_sk);
        debug_assert_eq!(pk_out, auth_pk);
        let mut auth_body = [0u8; 64];
        auth_body[0..32].copy_from_slice(&auth_pk);
        auth_body[32..64].copy_from_slice(&self.auth_guardian_policy_root);
        let auth_out = push_hash(&mut w, POOL5_OWNER_TAG, &auth_body);
        debug_assert_eq!(auth_out, auth_owner);
        push32(&mut w, &expected_owner);

        // 7. Masked `max_steps`-step hash-chain + overflow-free `paid = k * unit_price`:
        let mut chain_cur = self.tick_preimage;
        let mut acc_paid = 0u64;
        for s in 0..self.max_steps {
            let s64 = s as u64;
            let c_word = carry_add1(s64, !self.k);
            let step_mask = if s64 < self.k { u64::MAX } else { 0 };
            w.push(c_word);
            w.push(step_mask);

            let mut st_body = [0u8; 64];
            st_body[0..32].copy_from_slice(&chan_domain);
            st_body[32..64].copy_from_slice(&chain_cur);
            let hashed = push_hash(&mut w, PAYWORD_STEP_TAG, &st_body);

            let next_cur = if step_mask != 0 { hashed } else { chain_cur };
            push32(&mut w, &next_cur);
            chain_cur = next_cur;

            let step_add = step_mask & self.terms.unit_price;
            w.push(step_add);
            acc_paid += step_add;
            w.push(acc_paid);
        }
        debug_assert_eq!(chain_cur, self.terms.pay_root);
        debug_assert_eq!(acc_paid, paid);

        // 8. `PayeeProceedsNote` (gated on `k > 0`) & gated `PayerRefundNote`:
        let payee_out = push_hash(&mut w, POOL5_NOTE_TAG, &payee_note.body_bytes());
        debug_assert!(is_refund || payee_out == payee_proceeds_cm);

        w.push(nz_carry(refund));
        w.push(if refund == 0 { 0 } else { u64::MAX });
        let _ = push_hash(&mut w, POOL5_NOTE_TAG, &refund_note.body_bytes());

        debug_assert_eq!(w.len(), pool5_payword_words(self.depth, self.max_steps));
        Ok((stmt, w))
    }
}

/// Synthesize the single-source `PanZk.Authmesh.Pool5PayWord.pool5PayWordSettleCircuit` public
/// statement and exact `SlabM` sequential witness trace.
#[cfg(feature = "alloc")]
pub fn synthesize_pool5_payword_witness(
    wit: &Pool5PayWordSettleWitness,
) -> Result<(Pool5PayWordSettlePublic, Vec<u64>), Pool5PayWordError> {
    wit.build_statement_and_trace()
}

/// Single-source Lean-emitted depth-2, 16-step `DRGPAYW/v1` `WPRG` v1 circuit.
#[cfg(feature = "std")]
pub static POOL5_PAYWORD_D2_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_payword_d2_s16.wprg.gz");

/// Single-source Lean-emitted depth-12, 16-step `DRGPAYW/v1` `WPRG` v1 circuit.
#[cfg(feature = "std")]
pub static POOL5_PAYWORD_D12_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/pool5_payword_d12_s16.wprg.gz");

#[cfg(feature = "std")]
static POOL5_PAYWORD_D2_VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> = std::sync::OnceLock::new();
#[cfg(feature = "std")]
static POOL5_PAYWORD_D12_VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> = std::sync::OnceLock::new();

#[cfg(feature = "std")]
fn inflate_payword_vk(gz: &[u8], cap: usize) -> (Vec<u8>, [u8; 32]) {
    use std::io::Read;
    let mut dec = flate2::read::GzDecoder::new(gz);
    let mut wprg = Vec::with_capacity(cap);
    dec.read_to_end(&mut wprg)
        .expect("embedded Lean pool5_payword WPRG gzip must decompress");
    dsig_solana_wire::prover::encode_vk_payload(&wprg, &[], &[])
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` of `pool5PayWordSettleCircuit 2 16`.
#[cfg(feature = "std")]
pub fn pool5_payword_d2_vk() -> &'static (Vec<u8>, [u8; 32]) {
    POOL5_PAYWORD_D2_VK.get_or_init(|| inflate_payword_vk(POOL5_PAYWORD_D2_WPRG_GZ, 2_100_000))
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` of `pool5PayWordSettleCircuit 12 16`.
#[cfg(feature = "std")]
pub fn pool5_payword_d12_vk() -> &'static (Vec<u8>, [u8; 32]) {
    POOL5_PAYWORD_D12_VK.get_or_init(|| inflate_payword_vk(POOL5_PAYWORD_D12_WPRG_GZ, 2_900_000))
}

/// Synthesize a `Pool5PayWordSettleWitness`, mix operating-system `/dev/urandom` CSPRNG entropy
/// into `entropy`, generate a `dsig-solana-wire` HVZK proof (`Everyday80` or `Standard128`)
/// against the pinned Lean-emitted `pool5PayWordWprg`, and self-verify it locally.
#[cfg(feature = "std")]
pub fn prove_pool5_payword_settle(
    wit: &Pool5PayWordSettleWitness,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<(Pool5PayWordSettlePublic, dsig_solana_wire::prover::ProvedSlab), Pool5PayWordError> {
    if is_zero_32(entropy) || wit.max_steps != POOL5_PAYWORD_DEFAULT_MAX_STEPS {
        return Err(Pool5PayWordError::InvalidTerms);
    }
    let mut os_entropy = [0u8; 32];
    dsig_field::rng::XofRng::from_os()
        .map_err(|_| Pool5PayWordError::VerificationFailed)?
        .fill(&mut os_entropy);
    let mut mixed_seed = [0u8; 32];
    dsig_field::rng::XofRng::bound(
        os_entropy,
        b"dreggference-wire/pool5-payword/fresh-seed/v1",
        &[entropy],
        &[],
    )
    .fill(&mut mixed_seed);
    let (vk_payload, vk_digest) = match wit.depth {
        2 => pool5_payword_d2_vk(),
        POOL5_QUAD_DEPTH => pool5_payword_d12_vk(),
        _ => return Err(Pool5Error::InvalidDepth.into()),
    };
    let (stmt, trace) = synthesize_pool5_payword_witness(wit)?;
    let pub_raw = stmt.public_words();
    let mut pub_words = [(0u16, 0u64); POOL5_PAYWORD_PUB_WORDS];
    for (i, &word) in pub_raw.iter().enumerate() {
        pub_words[i] = (i as u16, word);
    }
    let proved = dsig_solana_wire::prover::prove_solana_slab_with_tier(
        vk_payload,
        &trace,
        &pub_words,
        tier,
        &mixed_seed,
    );
    if proved.vk_digest != *vk_digest || proved.statements_root != stmt.statements_root() {
        return Err(Pool5PayWordError::VerificationFailed);
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk_payload, &proved, tier)
        .map_err(|_| Pool5PayWordError::VerificationFailed)?;
    Ok((stmt, proved))
}

/// Prove a `Pool5PayWordSettleWitness` drawing 100% fresh operating-system `/dev/urandom` CSPRNG entropy.
#[cfg(feature = "std")]
pub fn prove_pool5_payword_settle_os(
    wit: &Pool5PayWordSettleWitness,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
) -> Result<(Pool5PayWordSettlePublic, dsig_solana_wire::prover::ProvedSlab), Pool5PayWordError> {
    let mut caller = [0u8; 32];
    dsig_field::rng::XofRng::from_os()
        .map_err(|_| Pool5PayWordError::VerificationFailed)?
        .fill(&mut caller);
    if is_zero_32(&caller) {
        caller[0] = 1;
    }
    prove_pool5_payword_settle(wit, tier, &caller)
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::pool5::POOL5_QUAD_ZERO_HASHES;

    const PAYEE_SK: [u8; 32] = [0x51u8; 32];
    const PAYEE_GUARD: [u8; 32] = [0x52u8; 32];
    const PAYER_SK: [u8; 32] = [0x61u8; 32];
    const PAYER_GUARD: [u8; 32] = [0x62u8; 32];
    use crate::pool_spend::quad_node_hash;
    use dsig_solana_wire::pcs::SolanaSecurityTier;

    fn make_single_leaf_tree(depth: usize, leaf_idx: u64, leaf: [u8; 32]) -> ([u8; 32], Vec<QuadStep>) {
        let mut cur = leaf;
        let mut path = Vec::with_capacity(depth);
        for t in 0..depth {
            let pos = ((leaf_idx >> (2 * t)) & 3) as u8;
            let z = POOL5_QUAD_ZERO_HASHES[t];
            let step = QuadStep {
                position: pos,
                siblings: [z, z, z],
            };
            let children = step.children(&cur);
            cur = quad_node_hash(&children);
            path.push(step);
        }
        (cur, path)
    }

    fn build_fixture(depth: usize, max_ticks: u64, k: u32, unit_price: u64, deposit_amt: u64) -> Pool5PayWordSettleWitness {
        let pool_scope = [0x11u8; 32];
        let asset_id = [0x22u8; 32];
        let pay_seed = [0x33u8; 32];
        let chan_secret = [0x44u8; 32];
        let payee_owner = pool5_owner_root(&pool5_pk_prf(&PAYEE_SK), &PAYEE_GUARD);
        let payer_refund_owner = pool5_owner_root(&pool5_pk_prf(&PAYER_SK), &PAYER_GUARD);
        let salt_in = [0x77u8; 24];
        let payee_salt = [0x88u8; 24];
        let binding = [0xAAu8; 32];
        let expiry_slot = 500_000u64;
        let leaf_idx = if depth == 2 { 11u64 } else { 4_201u64 };

        let mut payer = ShieldedPayWordPayer::new(
            pay_seed,
            pool_scope,
            max_ticks,
            unit_price,
            expiry_slot,
            payee_owner,
            payer_refund_owner,
        )
        .expect("payer open");
        let terms = *payer.terms();
        let mut verifier = ShieldedPayWordVerifier::new(terms, pool_scope, 16).expect("verifier");

        // Stream 108 B DTIK0001 wire frames sequentially up to tick k:
        for tick in 1..=k {
            let frame = payer.issue_tick(tick).expect("issue tick");
            let wire = frame.to_wire_bytes();
            assert_eq!(wire.len(), 108);
            assert_eq!(&wire[0..8], b"DTIK0001");
            let delta = verifier.verify_wire_tick(&wire).expect("verify tick");
            assert_eq!(delta, 1);
        }
        let voucher = verifier.current_voucher();
        let v_wire = voucher.to_wire_bytes();
        assert_eq!(&v_wire[0..8], b"DVCH0001");
        let decoded_v = TabTickVoucher::from_wire_bytes(&v_wire).expect("decode voucher");
        assert_eq!(decoded_v.tick, k);

        let note_in = terms.channel_note(asset_id, deposit_amt, &chan_secret, salt_in);
        let cm_in = note_in.commitment();
        let (pool_root, path) = make_single_leaf_tree(depth, leaf_idx, cm_in);

        Pool5PayWordSettleWitness {
            depth,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root,
            pool_scope,
            asset_id,
            deposit_amt,
            salt_in,
            leaf_idx,
            chan_secret,
            terms,
            path,
            k: u64::from(decoded_v.tick),
            tick_preimage: decoded_v.preimage,
            payee_salt,
            auth_sk: PAYEE_SK,
            auth_guardian_policy_root: PAYEE_GUARD,
            binding,
        }
    }

    /// The payer's refund witness for the channel of `wit`: `k = 0` at `pay_root`.
    fn refund_of(wit: &Pool5PayWordSettleWitness) -> Pool5PayWordSettleWitness {
        Pool5PayWordSettleWitness {
            k: 0,
            tick_preimage: wit.terms.pay_root,
            auth_sk: PAYER_SK,
            auth_guardian_policy_root: PAYER_GUARD,
            ..wit.clone()
        }
    }

    #[test]
    fn market_pool_registered_caps_have_collection_and_timeout_witnesses() {
        let payee = pool5_owner_root(&pool5_pk_prf(&PAYEE_SK), &PAYEE_GUARD);
        let payer = pool5_owner_root(&pool5_pk_prf(&PAYER_SK), &PAYER_GUARD);
        let open = |cap| Pool5PayWordChannelTerms::open_registered(
            &[0x33; 32], cap, 5, 500_000, payee, payer,
        );
        for cap in [17, u64::from(u32::MAX), u64::MAX] {
            assert_eq!(open(cap), Err(Pool5PayWordError::TickExceedsMax));
        }
        assert_eq!(open(0), Err(Pool5PayWordError::InvalidTerms));
        for cap in 1..=POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64 {
            let terms = open(cap).unwrap();
            let amount = terms.registered_amount().unwrap();
            let w = build_fixture(POOL5_QUAD_DEPTH, cap, cap as u32, 5, amount);
            assert_eq!(terms, w.terms);
            let (claim, _) = w.build_statement_and_trace().unwrap();
            let (refund, _) = refund_of(&w).build_statement_and_trace().unwrap();
            assert_eq!(claim.nf, refund.nf);
            assert_eq!(claim.payer_refund_cm, [0; 32]);
            assert_eq!(refund.payee_proceeds_cm, [0; 32]);
        }
        let mut w = build_fixture(2, 2, 1, 5, 10);
        w.path[0].position |= 4;
        assert!(w.build_statement_and_trace().is_err());
    }

    #[test]
    fn pool5_payword_d2_streaming_and_zk_roundtrip_ev80_and_s128() {
        // Partial settlement: k = 5 of 12 ticks at 1_000/tick out of 12_000 deposit => paid = 5_000, refund = 7_000
        let wit = build_fixture(2, 12, 5, 1_000, 12_000);
        let entropy = [0x42u8; 32];

        // Everyday80 roundtrip
        let t0 = std::time::Instant::now();
        let (stmt_ev80, proof_ev80) =
            prove_pool5_payword_settle(&wit, SolanaSecurityTier::Everyday80, &entropy)
                .expect("Everyday80 payword settle must prove & verify");
        let ev80_ms = t0.elapsed().as_secs_f64() * 1e3;
        assert!(!is_zero_32(&stmt_ev80.payee_proceeds_cm));
        assert!(!is_zero_32(&stmt_ev80.payer_refund_cm));
        assert_eq!(stmt_ev80.settle_mode, PAYWORD_SETTLE_MODE_TICKS);
        assert_eq!(stmt_ev80.check_slot_gate(0), Ok(()));
        assert_eq!(stmt_ev80.check_slot_gate(u64::MAX), Ok(()));

        // Verify output notes match expected shielded standard notes (zero payer<->payee graph on-chain!)
        let expected_payee = wit.terms.payee_proceeds_note(wit.asset_id, 5_000, wit.payee_salt);
        let expected_refund = wit.terms.payer_refund_note(wit.asset_id, 7_000, wit.salt_in);
        assert_eq!(stmt_ev80.payee_proceeds_cm, expected_payee.commitment());
        assert_eq!(stmt_ev80.payer_refund_cm, expected_refund.commitment());
        assert!(expected_payee.is_standard());
        assert!(expected_refund.is_standard());

        // Standard128 roundtrip
        let t1 = std::time::Instant::now();
        let (stmt_s128, proof_s128) =
            prove_pool5_payword_settle(&wit, SolanaSecurityTier::Standard128, &entropy)
                .expect("Standard128 payword settle must prove & verify");
        let s128_ms = t1.elapsed().as_secs_f64() * 1e3;
        assert_eq!(stmt_s128, stmt_ev80);
        println!(
            "pool5_payword d=2 s=16: Ev80 prove+verify={ev80_ms:.1}ms proof_bytes={} | S128 prove+verify={s128_ms:.1}ms proof_bytes={}",
            proof_ev80.proof_bytes.len(),
            proof_s128.proof_bytes.len(),
        );

        // Tampering with public statement must fail verifier:
        let (vk_payload, _) = pool5_payword_d2_vk();
        let mut tampered = proof_ev80.clone();
        tampered.statements_root[0] ^= 0x01;
        assert!(
            dsig_solana_wire::prover::verify_solana_slab_host_min_tier(
                vk_payload,
                &tampered,
                SolanaSecurityTier::Everyday80,
            )
            .is_err(),
            "tampered statement root must be rejected"
        );
        // Downgrade check: Everyday80 proof must fail Standard128 min_tier!
        assert!(
            dsig_solana_wire::prover::verify_solana_slab_host_min_tier(
                vk_payload,
                &proof_ev80,
                SolanaSecurityTier::Standard128,
            )
            .is_err(),
            "Ev80 proof must not satisfy S128 tier requirement"
        );
        // S128 proof satisfies both Ev80 and S128 min_tier!
        dsig_solana_wire::prover::verify_solana_slab_host_min_tier(
            vk_payload,
            &proof_s128,
            SolanaSecurityTier::Everyday80,
        )
        .expect("S128 proof must satisfy Ev80 min_tier");
    }

    #[test]
    fn recover_every_refund_without_tick_or_memo() {
        let w = build_fixture(2, 16, 3, 500, 8_100);
        let channel = w.terms.channel_note(w.asset_id, w.deposit_amt, &w.chan_secret, w.salt_in);
        let recover = |cm| w.terms.recover_refund(&channel, &cm);
        for k in 0..=16 {
            let n = w.terms.payer_refund_note(w.asset_id, 8_100 - k * 500, w.salt_in);
            assert_eq!(recover(n.commitment()), Some((k, n)));
        }
        assert_eq!(recover([0; 32]), None);
        assert_eq!(recover(w.terms.payer_refund_note(w.asset_id, 600, [9; 24]).commitment()), None);
        assert_eq!(recover(w.terms.payer_refund_note(w.asset_id, 601, w.salt_in).commitment()), None);
    }

    #[test]
    fn pool5_payword_d2_full_exhaustion_zero_refund() {
        // Exact full channel exhaustion: k = 16 of 16 ticks, deposit = 16 * 500 = 8_000 => refund = 0
        let wit = build_fixture(2, 16, 16, 500, 8_000);
        let (stmt, _proof) =
            prove_pool5_payword_settle(&wit, SolanaSecurityTier::Everyday80, &[0x5Au8; 32])
                .expect("full exhaustion k==max_ticks must prove & verify");
        assert_eq!(
            stmt.payee_proceeds_cm,
            wit.terms.payee_proceeds_note(wit.asset_id, 8_000, wit.payee_salt).commitment()
        );
        assert_eq!(stmt.payer_refund_cm, [0u8; 32], "zero refund must emit zero refund commitment");
    }

    #[test]
    fn pool5_payword_d12_production_circuit_witness_and_vk_valid() {
        let wit = build_fixture(POOL5_QUAD_DEPTH, 12, 7, 250, 3_000);
        let (stmt, trace) = synthesize_pool5_payword_witness(&wit).expect("d=12 witness");
        assert_eq!(trace.len(), pool5_payword_words(POOL5_QUAD_DEPTH, POOL5_PAYWORD_DEFAULT_MAX_STEPS));
        let (vk_payload, vk_digest) = pool5_payword_d12_vk();
        assert!(!is_zero_32(vk_digest));
        // Prove & verify on production depth-12 circuit!
        let t0 = std::time::Instant::now();
        let (stmt_p, proof_d12) =
            prove_pool5_payword_settle(&wit, SolanaSecurityTier::Everyday80, &[0x91u8; 32])
                .expect("d=12 Everyday80 payword settle must prove & verify");
        let d12_ev80_ms = t0.elapsed().as_secs_f64() * 1e3;
        assert_eq!(stmt_p, stmt);
        let t1 = std::time::Instant::now();
        let (stmt_p128, proof_d12_s128) =
            prove_pool5_payword_settle(&wit, SolanaSecurityTier::Standard128, &[0x92u8; 32])
                .expect("d=12 Standard128 payword settle must prove & verify");
        let d12_s128_ms = t1.elapsed().as_secs_f64() * 1e3;
        assert_eq!(stmt_p128, stmt);
        assert!(vk_payload.len() > 1000);
        println!(
            "pool5_payword d=12 s=16 (12,814 words, vk={} B): Ev80 prove+verify={d12_ev80_ms:.1}ms proof_bytes={} | S128 prove+verify={d12_s128_ms:.1}ms proof_bytes={}",
            vk_payload.len(),
            proof_d12.proof_bytes.len(),
            proof_d12_s128.proof_bytes.len(),
        );
    }

    #[test]
    fn pool5_payword_negative_forged_tick_and_over_max_ticks_refused() {
        let wit = build_fixture(2, 8, 4, 1_000, 8_000);

        // 1. Forged tick preimage rejected:
        let mut forged_tick = wit.clone();
        forged_tick.tick_preimage[0] ^= 0xFF;
        assert_eq!(
            synthesize_pool5_payword_witness(&forged_tick),
            Err(Pool5PayWordError::InvalidTickPreimage)
        );

        // 2. Over-max-ticks rejected (k = 9 > max_ticks = 8):
        let mut over_max = wit.clone();
        over_max.k = 9;
        assert_eq!(
            synthesize_pool5_payword_witness(&over_max),
            Err(Pool5PayWordError::TickExceedsMax)
        );

        // 3. Zero ticks under the payee's key is not a settlement, and the payee cannot refund:
        let mut zero_k = wit.clone();
        zero_k.k = 0;
        zero_k.tick_preimage = wit.terms.pay_root;
        assert_eq!(
            synthesize_pool5_payword_witness(&zero_k),
            Err(Pool5PayWordError::SettlerNotAuthorized)
        );

        // 3b. The payer knows every tick preimage and `chan_secret`, and still cannot settle
        //     ticks (`k > 0`) ahead of the payee:
        let mut payer_frontrun = wit.clone();
        payer_frontrun.auth_sk = PAYER_SK;
        payer_frontrun.auth_guardian_policy_root = PAYER_GUARD;
        assert_eq!(
            synthesize_pool5_payword_witness(&payer_frontrun),
            Err(Pool5PayWordError::SettlerNotAuthorized)
        );

        // 4. Underfunded deposit (paid > deposit_amt) rejected:
        let mut underfunded = wit.clone();
        underfunded.deposit_amt = 3_999;
        assert_eq!(
            synthesize_pool5_payword_witness(&underfunded),
            Err(Pool5PayWordError::UnderfundedDeposit)
        );

        // 5. Adversarially tampering the raw witness trace (e.g., inflating private `k` word)
        //    MUST violate the Lean-emitted WPRG AND rows and be rejected by the prover!
        let (stmt, mut tampered_trace) = synthesize_pool5_payword_witness(&wit).expect("honest trace");
        // Flip private `k` word (offset 26 + 4 + 1 + 3 + 1 + 4 + 4 + 1 + 1 + 4 + 4 = 53):
        assert_eq!(tampered_trace[53], wit.k);
        tampered_trace[53] = 5;
        let pub_raw = stmt.public_words();
        let mut pub_words = [(0u16, 0u64); POOL5_PAYWORD_PUB_WORDS];
        for (i, &word) in pub_raw.iter().enumerate() {
            pub_words[i] = (i as u16, word);
        }
        let (vk_payload, _) = pool5_payword_d2_vk();
        let tampered_prove = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            dsig_solana_wire::prover::prove_solana_slab_with_tier(
                vk_payload,
                &tampered_trace,
                &pub_words,
                SolanaSecurityTier::Everyday80,
                &[0x7Au8; 32],
            )
        }));
        assert!(
            tampered_prove.is_err(),
            "tampered k trace must violate Lean-emitted WPRG AND rows!"
        );
    }

    #[test]
    fn pool5_payword_d2_payer_refund_after_expiry_proves_and_is_slot_gated() {
        let wit = build_fixture(2, 12, 5, 1_000, 12_000);
        let refund = refund_of(&wit);
        let (stmt, _proof) =
            prove_pool5_payword_settle(&refund, SolanaSecurityTier::Everyday80, &[0x3Cu8; 32])
                .expect("payer refund (k = 0) must prove & verify");
        assert_eq!(stmt.settle_mode, PAYWORD_SETTLE_MODE_REFUND);
        assert_eq!(stmt.payee_proceeds_cm, [0u8; 32], "a refund emits no payee note");
        assert_eq!(
            stmt.payer_refund_cm,
            wit.terms
                .payer_refund_note(wit.asset_id, 12_000, wit.salt_in)
                .commitment(),
            "a refund returns the whole deposit to the payer"
        );
        // Same channel note, same nullifier as the payee's tick settlement: one of the two lands.
        let (stmt_ticks, _) = synthesize_pool5_payword_witness(&wit).expect("tick settlement");
        assert_eq!(stmt.nf, stmt_ticks.nf);
        // Verifier slot rule: refund only from `expiry_slot` on.
        let expiry = wit.terms.expiry_slot;
        assert_eq!(
            stmt.check_slot_gate(expiry - 1),
            Err(Pool5PayWordError::RefundBeforeExpiry)
        );
        assert_eq!(stmt.check_slot_gate(expiry), Ok(()));
        let mut bad_mode = stmt;
        bad_mode.settle_mode = 2;
        assert_eq!(bad_mode.check_slot_gate(expiry), Err(Pool5PayWordError::InvalidTerms));
    }

    #[test]
    fn pool5_payword_settle_mode_and_settler_key_are_enforced_by_the_circuit() {
        let wit = build_fixture(2, 8, 4, 1_000, 8_000);
        let (vk_payload, _) = pool5_payword_d2_vk();
        let prove_raw = |stmt: &Pool5PayWordSettlePublic, trace: &[u64]| {
            let pub_raw = stmt.public_words();
            let mut pub_words = [(0u16, 0u64); POOL5_PAYWORD_PUB_WORDS];
            for (i, &word) in pub_raw.iter().enumerate() {
                pub_words[i] = (i as u16, word);
            }
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                dsig_solana_wire::prover::prove_solana_slab_with_tier(
                    vk_payload,
                    trace,
                    &pub_words,
                    SolanaSecurityTier::Everyday80,
                    &[0x7Bu8; 32],
                )
            }))
        };

        // 1. A refund trace relabelled as a tick settlement (public word 21: settle_mode 1 -> 0)
        //    violates the circuit: a payer cannot dodge the expiry gate.
        let (mut refund_stmt, mut refund_trace) =
            synthesize_pool5_payword_witness(&refund_of(&wit)).expect("refund trace");
        assert_eq!(refund_trace[21], PAYWORD_SETTLE_MODE_REFUND);
        refund_stmt.settle_mode = PAYWORD_SETTLE_MODE_TICKS;
        refund_trace[21] = PAYWORD_SETTLE_MODE_TICKS;
        assert!(
            prove_raw(&refund_stmt, &refund_trace).is_err(),
            "k = 0 with settle_mode = 0 must violate the Lean-emitted rows"
        );

        // Recompute the entire final sponge and public commitment for a
        // different salt. Only the link to the funded salt should fail.
        let (mut changed, mut trace) = synthesize_pool5_payword_witness(&wit).unwrap();
        let wrong = wit.terms.payer_refund_note(wit.asset_id, 4_000, [9; 24]);
        changed.payer_refund_cm = wrong.commitment();
        trace[..POOL5_PAYWORD_PUB_WORDS].copy_from_slice(&changed.public_words());
        let mut state = absorb_one_block(POOL5_NOTE_TAG, &wrong.body_bytes());
        let mut pos = trace.len() - (1 + RC12.len()) * state.len();
        for rc in core::iter::once(None).chain(RC12.iter().copied().map(Some)) {
            if let Some(rc) = rc {
                round(&mut state, rc);
            }
            trace[pos..pos + state.len()].copy_from_slice(&state);
            pos += state.len();
        }
        assert!(prove_raw(&changed, &trace).is_err(), "refund opening must be payer-recoverable");

        // 2. A tick-settlement trace whose settler key words are replaced by the payer's key
        //    (private words 26 + 36 .. 26 + 44) violates the circuit.
        let (stmt, mut trace) = synthesize_pool5_payword_witness(&wit).expect("honest trace");
        for i in 0..4 {
            assert_eq!(
                trace[26 + 36 + i],
                u64::from_le_bytes(PAYEE_SK[8 * i..8 * i + 8].try_into().unwrap())
            );
            trace[26 + 36 + i] = u64::from_le_bytes(PAYER_SK[8 * i..8 * i + 8].try_into().unwrap());
            trace[26 + 40 + i] =
                u64::from_le_bytes(PAYER_GUARD[8 * i..8 * i + 8].try_into().unwrap());
        }
        assert!(
            prove_raw(&stmt, &trace).is_err(),
            "ticks settled under a key that is not the payee's must violate the Lean-emitted rows"
        );
    }
}
