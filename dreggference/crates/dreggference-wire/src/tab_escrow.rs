// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGTAB01` on-chain post-quantum `Tab` escrow: the settlement side of the
//! [`crate::tab_voucher`] `PayWord` stream for one worker fixed at open.
//!
//! A payer funds one escrow PDA `[SEED_PQ_TAB, payer, nonce]` with `max_ticks * unit_price` atomic
//! units of `payment_mint` (SOL lamports held by the escrow account itself, or Token-2022 `$DREGG`
//! / any SPL mint held by the escrow-owned token vault `[SEED_PQ_TAB_VAULT, tab]`) and commits
//! `(allowance_id, pay_root, max_ticks, unit_price, expiry_slot, claim_grace_slots, payer_pq_root,
//! worker, worker_ed448_id, model_id)`. The `PayWord` `tab_id` is the escrow's `payword_id`: its
//! own address, except for an escrow funded from an anonymous pool (below). The `PayWord` domain
//! is
//!
//! ```text
//! chain_id = SHA256("DRGTAB/CHAIN/v1" || payword_id || allowance_id || payer_pq_root || worker || worker_ed448_id)
//! ```
//!
//! so a chain generated for one escrow, worker, or payer authority cannot be replayed against
//! another. `pay_root` is not part of `chain_id` because the payer derives it from `chain_id`.
//!
//! Lifecycle (no Ed25519 voucher signatures anywhere):
//! - `OPEN_PQ_TAB` — payer signs and funds; the worker must hold an active `OperatorBond` and a
//!   proof-of-possession-verified `OperatorNodeIdentity` whose `operator_id` is `worker_ed448_id`,
//!   and `model_id` must name a registered, court-admissible model.
//! - `OPEN_ANON_POOL_TAB` — the same escrow funded from a `DRGPOOL4` anonymous pool vault. Nobody
//!   signs for the payer there, so the escrow `nonce` is [`pool_tab_nonce`] of the terms
//!   ([`PoolTabTerms::expand`]): the pool's zero-knowledge open claim binds the escrow address,
//!   the address binds the nonce, and the nonce binds every term and the worker, so a relayer
//!   cannot substitute its own `pay_root` or route the escrow to another worker. Because that
//!   address commits to `pay_root`, the chain cannot be bound to the address: its `payword_id`
//!   is [`pool_payword_id`] of the pool and the spend nullifier, which the payer knows before
//!   the address exists and which no second escrow can share.
//! - `CLAIM_PQ_TAB_TICKS` — permissionless: anyone holding a tick preimage may submit it. The
//!   program checks `H^{delta}(preimage) == last_preimage` with
//!   `delta = tick - settled_tick <= MAX_CLAIM_STEP_TICKS` (one `sol_keccak256` per step), so each
//!   checkpoint costs `O(delta)` and never re-walks from `pay_root`, then splits the payout with
//!   [`crate::protocol::compute_payment_split`]: the model creator's royalty, the protocol
//!   treasury fee (`0%` when `payment_mint` is `$DREGG`), and the rest to the committed `worker`.
//!   Claims are accepted until the escrow is finalized, including while expiring.
//! - `INITIATE_TAB_EXPIRY` — permissionless, only once `slot > expiry_slot + claim_grace_slots`;
//!   records the initiation slot publicly.
//! - `FINALIZE_TAB_EXPIRY` — permissionless, only once `slot >= initiated + MIN_CLAIM_GRACE_SLOTS`;
//!   refunds the unclaimed deposit and rent to the committed payer and closes the account.
//!
//! The payer has no instruction that moves funds before both windows elapse, so an unpaid worker
//! holding a valid tick always has `claim_grace_slots + MIN_CLAIM_GRACE_SLOTS` slots after
//! `expiry_slot` to land it. A worker that answers falsely is slashed from its bond through
//! [`crate::receipt`] (`Dispute58`) or [`crate::ed448_slash`], independently of the escrow.

use crate::protocol::NATIVE_SOL_MINT;
use crate::receipt::Hashv;
use crate::tab_voucher::{
    ct_eq_32, payword_input, Digest32, DEFAULT_MAX_STEP_TICKS, MAX_ALLOWANCE_TICKS,
    PAYWORD_INPUT_BYTES,
};

/// PDA seed prefix: `[SEED_PQ_TAB, payer, nonce]`.
pub const SEED_PQ_TAB: &[u8] = b"pqtab";
/// PDA seed prefix of the escrow-owned token vault of an SPL / Token-2022 escrow:
/// `[SEED_PQ_TAB_VAULT, tab]`.
pub const SEED_PQ_TAB_VAULT: &[u8] = b"pqtab_vault";
/// Account discriminator.
pub const PQ_TAB_DISC: [u8; 8] = *b"DRGTAB01";
/// Domain of the on-chain-derived `PayWord` `chain_id`.
pub const CHAIN_ID_DOMAIN: &[u8] = b"DRGTAB/CHAIN/v1";
/// Domain of the term-committing `nonce` of an escrow opened from an anonymous pool.
pub const POOL_NONCE_DOMAIN: &[u8] = b"DRGTAB/POOLNONCE/v1";
/// Domain of the `payword_id` of an escrow opened from an anonymous pool.
pub const POOL_PAYWORD_ID_DOMAIN: &[u8] = b"DRGTAB/POOLID/v1";
/// Most `PayWord` steps one claim may verify (`~137 CU` each with `sol_keccak256`).
pub const MAX_CLAIM_STEP_TICKS: u32 = DEFAULT_MAX_STEP_TICKS;
/// Minimum `claim_grace_slots` at open, and the minimum public window between
/// `INITIATE_TAB_EXPIRY` and `FINALIZE_TAB_EXPIRY`.
pub const MIN_CLAIM_GRACE_SLOTS: u64 = 150;
/// Minimum open-term lifetime at the current chain slot, for direct and pool-funded escrows.
pub const MIN_TAB_TERM_SLOTS: u64 = 8;
/// Longest span from the open to the escrow's last claim slot ([`OpenPqTabArgs::last_claim_slot`],
/// `1,512,000` slots: 7 days at 0.4 s a slot, 4.2 days at the 0.24 s of Devnet). Opening an escrow locks the worker's unbonding stake until that
/// slot plus the receipt dispute horizon, and anyone may open one to any worker, so the span is
/// bounded to bound how long a stranger can hold a worker's stake.
pub const MAX_TAB_HORIZON_SLOTS: u64 = 1_512_000;

/// Instruction opcodes (first byte of instruction data).
pub mod ix {
    pub const OPEN_PQ_TAB: u8 = 26;
    pub const CLAIM_PQ_TAB_TICKS: u8 = 27;
    pub const INITIATE_TAB_EXPIRY: u8 = 28;
    pub const FINALIZE_TAB_EXPIRY: u8 = 29;
}

/// Account layouts. Every instruction has a SOL form and a longer SPL / Token-2022 form, told
/// apart by the account count.
pub mod accounts {
    /// `OPEN_PQ_TAB` (SOL):
    /// `[payer (signer, w), tab (w), config, model, worker_bond (w), worker_node_id, system]`.
    /// The open raises the worker bond's `withdraw_locked_until_slot` through the escrow's
    /// dispute horizon ([`crate::protocol::ProtocolConfig::tab_withdraw_lock_slot`]).
    pub const OPEN_SOL_LEN: usize = 7;
    /// `OPEN_PQ_TAB` (SPL) appends `[mint, payer_token (w), vault (w), token_program]`.
    pub const OPEN_SPL_LEN: usize = 11;
    pub const OPEN_PAYER: usize = 0;
    pub const OPEN_TAB: usize = 1;
    pub const OPEN_CONFIG: usize = 2;
    pub const OPEN_MODEL: usize = 3;
    pub const OPEN_WORKER_BOND: usize = 4;
    pub const OPEN_WORKER_NODE_ID: usize = 5;
    pub const OPEN_SYSTEM: usize = 6;
    pub const OPEN_MINT: usize = 7;
    pub const OPEN_PAYER_TOKEN: usize = 8;
    pub const OPEN_VAULT: usize = 9;
    pub const OPEN_TOKEN_PROGRAM: usize = 10;

    /// `CLAIM_PQ_TAB_TICKS` (SOL): `[tab (w), config, model, worker (w), treasury (w), royalty (w)]`.
    pub const CLAIM_SOL_LEN: usize = 6;
    /// `CLAIM_PQ_TAB_TICKS` (SPL): the three payees are token accounts (the worker payee is the
    /// operator's bond vault when a `$DREGG` payout auto-compounds), followed by
    /// `[worker_bond (w), vault (w), mint, token_program]`.
    pub const CLAIM_SPL_LEN: usize = 10;
    pub const CLAIM_TAB: usize = 0;
    pub const CLAIM_CONFIG: usize = 1;
    pub const CLAIM_MODEL: usize = 2;
    pub const CLAIM_WORKER_PAY: usize = 3;
    pub const CLAIM_TREASURY_PAY: usize = 4;
    pub const CLAIM_ROYALTY_PAY: usize = 5;
    pub const CLAIM_WORKER_BOND: usize = 6;
    pub const CLAIM_VAULT: usize = 7;
    pub const CLAIM_MINT: usize = 8;
    pub const CLAIM_TOKEN_PROGRAM: usize = 9;

    /// `INITIATE_TAB_EXPIRY`: `[tab (w)]`.
    pub const INITIATE_LEN: usize = 1;

    /// `FINALIZE_TAB_EXPIRY` (SOL): `[tab (w), payer (w)]`.
    pub const FINALIZE_SOL_LEN: usize = 2;
    /// `FINALIZE_TAB_EXPIRY` (SPL) appends `[vault (w), mint, payer_token (w), token_program]`.
    pub const FINALIZE_SPL_LEN: usize = 6;
    pub const FINALIZE_TAB: usize = 0;
    pub const FINALIZE_PAYER: usize = 1;
    pub const FINALIZE_VAULT: usize = 2;
    pub const FINALIZE_MINT: usize = 3;
    pub const FINALIZE_PAYER_TOKEN: usize = 4;
    pub const FINALIZE_TOKEN_PROGRAM: usize = 5;

    /// `OPEN_ANON_POOL_TAB` (SOL only):
    /// `[fee_payer (signer, w), zk_stage (w), anon_pool, pool_vault (w), pool_nullifier (w),
    ///   tab (w), config, model, worker_bond (w), worker_node_id, zk_verifier_program, system]`.
    /// `fee_payer` is the writer of the verified proof stage `zk_stage`, which the open closes
    /// back to it.
    pub const POOL_OPEN_LEN: usize = 12;
}

/// Escrow lifecycle status.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TabEscrowStatus {
    Open = 0,
    Expiring = 1,
}

/// Rejections of the pure escrow state machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabEscrowError {
    /// malformed open terms (zero ids/roots, `max_ticks` out of range, zero price, deposit overflow,
    /// `claim_grace_slots < MIN_CLAIM_GRACE_SLOTS`, an expiry less than `MIN_TAB_TERM_SLOTS` in the
    /// future, a last claim slot more than `MAX_TAB_HORIZON_SLOTS` away, or decimals that do not
    /// fit the mint kind).
    InvalidTerms,
    /// Claimed tick `<= settled_tick` or `> max_ticks`.
    StaleOrOutOfRange,
    /// `tick - settled_tick > MAX_CLAIM_STEP_TICKS` (rejected before hashing).
    StepTooLarge,
    /// `H^{delta}(preimage) != last_preimage`.
    InvalidPreimage,
    /// Expiry initiated before `expiry_slot + claim_grace_slots`, initiated twice, or finalized
    /// before `initiated + MIN_CLAIM_GRACE_SLOTS`.
    ExpiryWindow,
    /// Arithmetic overflow.
    Overflow,
}

/// The `PayWord` `tab_id` of an escrow funded from pool `pool_id` by the spend with `nullifier`.
/// A nullifier is spent once per pool, so no two escrows share it.
pub fn pool_payword_id(h: Hashv, pool_id: &[u8; 32], nullifier: &Digest32) -> Digest32 {
    h(&[POOL_PAYWORD_ID_DOMAIN, pool_id, nullifier])
}

/// `chain_id` binding the `PayWord` chain to this escrow (by its `payword_id`), allowance, payer
/// authority, and worker.
pub fn tab_chain_id(
    h: Hashv,
    tab_id: &Digest32,
    allowance_id: &Digest32,
    payer_pq_root: &Digest32,
    worker: &[u8; 32],
    worker_ed448_id: &Digest32,
) -> Digest32 {
    h(&[CHAIN_ID_DOMAIN, tab_id, allowance_id, payer_pq_root, worker, worker_ed448_id])
}

/// The `nonce` an anonymous-pool-funded escrow must carry: a commitment to every other term and to
/// the refund recipient, so the escrow address (which the pool's open claim binds) fixes them all.
pub fn pool_tab_nonce(h: Hashv, args: &OpenPqTabArgs, refund_owner: &[u8; 32]) -> [u8; 32] {
    h(&[POOL_NONCE_DOMAIN, &args.encode()[32..], refund_owner])
}

/// The `92 B` terms an `OPEN_ANON_POOL_TAB` instruction carries. Everything else is implied: the
/// deposit is the
/// pool denomination (so `unit_price = amount / max_ticks`, exactly), the allowance is named by
/// the claim's spend `nullifier` (unlike its `chan_nym`, the nullifier does not depend on the
/// escrow address, which itself commits to the allowance), the worker identity is read from its on-chain `OperatorNodeIdentity`,
/// lamports have nine decimals, and the nonce is [`pool_tab_nonce`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolTabTerms {
    pub pay_root: Digest32,
    pub payer_pq_root: Digest32,
    pub max_ticks: u32,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    pub model_id: u64,
}

impl PoolTabTerms {
    pub const LEN: usize = 32 + 32 + 4 + 8 + 8 + 8;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.pay_root);
        out[32..64].copy_from_slice(&self.payer_pq_root);
        out[64..68].copy_from_slice(&self.max_ticks.to_le_bytes());
        out[68..76].copy_from_slice(&self.expiry_slot.to_le_bytes());
        out[76..84].copy_from_slice(&self.claim_grace_slots.to_le_bytes());
        out[84..92].copy_from_slice(&self.model_id.to_le_bytes());
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            pay_root: array(src, 0),
            payer_pq_root: array(src, 32),
            max_ticks: half(src, 64),
            expiry_slot: word(src, 68),
            claim_grace_slots: word(src, 76),
            model_id: word(src, 84),
        })
    }

    /// The full escrow terms of a pool open spending `amount` lamports with spend nullifier
    /// `nullifier` to the worker identified by `worker_ed448_id`, refundable to `refund_owner`.
    /// `None` unless `max_ticks` divides `amount` into a positive `unit_price`.
    pub fn expand(
        &self,
        h: Hashv,
        amount: u64,
        nullifier: &Digest32,
        worker_ed448_id: &Digest32,
        refund_owner: &[u8; 32],
    ) -> Option<OpenPqTabArgs> {
        if self.max_ticks == 0 || amount % u64::from(self.max_ticks) != 0 {
            return None;
        }
        let mut args = OpenPqTabArgs {
            nonce: [0; 32],
            allowance_id: *nullifier,
            pay_root: self.pay_root,
            max_ticks: self.max_ticks,
            unit_price: amount / u64::from(self.max_ticks),
            expiry_slot: self.expiry_slot,
            claim_grace_slots: self.claim_grace_slots,
            payer_pq_root: self.payer_pq_root,
            worker_ed448_id: *worker_ed448_id,
            model_id: self.model_id,
            payment_decimals: 9,
        };
        args.nonce = pool_tab_nonce(h, &args, refund_owner);
        Some(args)
    }
}

/// `OPEN_PQ_TAB` body (`197 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenPqTabArgs {
    pub nonce: [u8; 32],
    pub allowance_id: Digest32,
    pub pay_root: Digest32,
    pub max_ticks: u32,
    pub unit_price: u64,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    pub payer_pq_root: Digest32,
    pub worker_ed448_id: Digest32,
    /// Registered model the escrow pays for; its creator royalty is taken from every claim.
    pub model_id: u64,
    /// Decimals of the payment mint (`9` for SOL), checked by the token program on every transfer.
    pub payment_decimals: u8,
}

impl OpenPqTabArgs {
    pub const LEN: usize = 32 + 32 + 32 + 4 + 8 + 8 + 8 + 32 + 32 + 8 + 1;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.nonce);
        out[32..64].copy_from_slice(&self.allowance_id);
        out[64..96].copy_from_slice(&self.pay_root);
        out[96..100].copy_from_slice(&self.max_ticks.to_le_bytes());
        out[100..108].copy_from_slice(&self.unit_price.to_le_bytes());
        out[108..116].copy_from_slice(&self.expiry_slot.to_le_bytes());
        out[116..124].copy_from_slice(&self.claim_grace_slots.to_le_bytes());
        out[124..156].copy_from_slice(&self.payer_pq_root);
        out[156..188].copy_from_slice(&self.worker_ed448_id);
        out[188..196].copy_from_slice(&self.model_id.to_le_bytes());
        out[196] = self.payment_decimals;
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            nonce: array(src, 0),
            allowance_id: array(src, 32),
            pay_root: array(src, 64),
            max_ticks: half(src, 96),
            unit_price: word(src, 100),
            expiry_slot: word(src, 108),
            claim_grace_slots: word(src, 116),
            payer_pq_root: array(src, 124),
            worker_ed448_id: array(src, 156),
            model_id: word(src, 188),
            payment_decimals: src[196],
        })
    }

    /// The earliest slot `FINALIZE_TAB_EXPIRY` can close the escrow, `expiry_slot +
    /// claim_grace_slots + MIN_CLAIM_GRACE_SLOTS`: a worker may serve and claim until then.
    pub fn last_claim_slot(&self) -> Option<u64> {
        self.expiry_slot
            .checked_add(self.claim_grace_slots)?
            .checked_add(MIN_CLAIM_GRACE_SLOTS)
    }

    /// Validate the terms at `now_slot` for an escrow funded in `payment_mint`; returns the
    /// deposit `max_ticks * unit_price` in atomic units of that mint.
    pub fn validate(&self, now_slot: u64, payment_mint: &[u8; 32]) -> Result<u64, TabEscrowError> {
        if payment_mint == &NATIVE_SOL_MINT && self.payment_decimals != 9 {
            return Err(TabEscrowError::InvalidTerms);
        }
        if self.allowance_id == [0; 32]
            || self.pay_root == [0; 32]
            || self.payer_pq_root == [0; 32]
            || self.worker_ed448_id == [0; 32]
            || self.max_ticks == 0
            || self.max_ticks > MAX_ALLOWANCE_TICKS
            || self.unit_price == 0
            || self.claim_grace_slots < MIN_CLAIM_GRACE_SLOTS
            || self.expiry_slot < now_slot.saturating_add(MIN_TAB_TERM_SLOTS)
        {
            return Err(TabEscrowError::InvalidTerms);
        }
        let last_claim = self.last_claim_slot().ok_or(TabEscrowError::InvalidTerms)?;
        if last_claim > now_slot.saturating_add(MAX_TAB_HORIZON_SLOTS) {
            return Err(TabEscrowError::InvalidTerms);
        }
        u64::from(self.max_ticks)
            .checked_mul(self.unit_price)
            .ok_or(TabEscrowError::InvalidTerms)
    }
}

/// `CLAIM_PQ_TAB_TICKS` body (`36 B`): the highest tick the worker holds and its preimage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimPqTabArgs {
    pub tick: u32,
    pub preimage: Digest32,
}

impl ClaimPqTabArgs {
    pub const LEN: usize = 4 + 32;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..4].copy_from_slice(&self.tick.to_le_bytes());
        out[4..36].copy_from_slice(&self.preimage);
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            tick: half(src, 0),
            preimage: array(src, 4),
        })
    }
}

/// The `DRGTAB01` account (`416 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabEscrow {
    pub payer: [u8; 32],
    pub nonce: [u8; 32],
    /// `OperatorBond` owner; receives every claim payout.
    pub worker: [u8; 32],
    /// `OperatorNodeIdentity::operator_id` of the worker (Ed448 + PQ root, slashable identity).
    pub worker_ed448_id: Digest32,
    pub payer_pq_root: Digest32,
    pub allowance_id: Digest32,
    pub chain_id: Digest32,
    pub pay_root: Digest32,
    /// Preimage at `settled_tick` (`pay_root` while `settled_tick == 0`).
    pub last_preimage: Digest32,
    pub settled_tick: u32,
    pub max_ticks: u32,
    pub unit_price: u64,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    /// Slot of `INITIATE_TAB_EXPIRY` (`0` while open).
    pub expiry_initiated_slot: u64,
    /// `NATIVE_SOL_MINT` for a lamport escrow, otherwise the SPL / Token-2022 mint of the vault.
    pub payment_mint: [u8; 32],
    pub model_id: u64,
    pub status: u8,
    pub bump: u8,
    pub payment_decimals: u8,
    /// Bump of the token vault `[SEED_PQ_TAB_VAULT, tab]` (`0` for a lamport escrow).
    pub vault_bump: u8,
    /// The `tab_id` every `PayWord` hash and tick frame of this escrow carries: the escrow's own
    /// address, or [`pool_payword_id`] for an escrow funded from an anonymous pool.
    pub payword_id: Digest32,
}

impl TabEscrow {
    pub const LEN: usize = 416;

    /// A freshly opened escrow for validated `args` whose `PayWord` chain is bound to
    /// `payword_id`.
    pub fn opened(
        h: Hashv,
        payword_id: &Digest32,
        payer: [u8; 32],
        worker: [u8; 32],
        args: &OpenPqTabArgs,
        payment_mint: [u8; 32],
        bump: u8,
        vault_bump: u8,
    ) -> Self {
        Self {
            payer,
            nonce: args.nonce,
            worker,
            worker_ed448_id: args.worker_ed448_id,
            payer_pq_root: args.payer_pq_root,
            allowance_id: args.allowance_id,
            chain_id: tab_chain_id(
                h,
                payword_id,
                &args.allowance_id,
                &args.payer_pq_root,
                &worker,
                &args.worker_ed448_id,
            ),
            pay_root: args.pay_root,
            last_preimage: args.pay_root,
            settled_tick: 0,
            max_ticks: args.max_ticks,
            unit_price: args.unit_price,
            expiry_slot: args.expiry_slot,
            claim_grace_slots: args.claim_grace_slots,
            expiry_initiated_slot: 0,
            payment_mint,
            model_id: args.model_id,
            status: TabEscrowStatus::Open as u8,
            bump,
            payment_decimals: args.payment_decimals,
            vault_bump,
            payword_id: *payword_id,
        }
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&PQ_TAB_DISC);
        dst[8..40].copy_from_slice(&self.payer);
        dst[40..72].copy_from_slice(&self.nonce);
        dst[72..104].copy_from_slice(&self.worker);
        dst[104..136].copy_from_slice(&self.worker_ed448_id);
        dst[136..168].copy_from_slice(&self.payer_pq_root);
        dst[168..200].copy_from_slice(&self.allowance_id);
        dst[200..232].copy_from_slice(&self.chain_id);
        dst[232..264].copy_from_slice(&self.pay_root);
        dst[264..296].copy_from_slice(&self.last_preimage);
        dst[296..300].copy_from_slice(&self.settled_tick.to_le_bytes());
        dst[300..304].copy_from_slice(&self.max_ticks.to_le_bytes());
        dst[304..312].copy_from_slice(&self.unit_price.to_le_bytes());
        dst[312..320].copy_from_slice(&self.expiry_slot.to_le_bytes());
        dst[320..328].copy_from_slice(&self.claim_grace_slots.to_le_bytes());
        dst[328..336].copy_from_slice(&self.expiry_initiated_slot.to_le_bytes());
        dst[336..368].copy_from_slice(&self.payment_mint);
        dst[368..376].copy_from_slice(&self.model_id.to_le_bytes());
        dst[376] = self.status;
        dst[377] = self.bump;
        dst[378] = self.payment_decimals;
        dst[379] = self.vault_bump;
        dst[380..384].fill(0);
        dst[384..416].copy_from_slice(&self.payword_id);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != PQ_TAB_DISC || src[376] > 1 {
            return None;
        }
        Some(Self {
            payer: array(src, 8),
            nonce: array(src, 40),
            worker: array(src, 72),
            worker_ed448_id: array(src, 104),
            payer_pq_root: array(src, 136),
            allowance_id: array(src, 168),
            chain_id: array(src, 200),
            pay_root: array(src, 232),
            last_preimage: array(src, 264),
            settled_tick: half(src, 296),
            max_ticks: half(src, 300),
            unit_price: word(src, 304),
            expiry_slot: word(src, 312),
            claim_grace_slots: word(src, 320),
            expiry_initiated_slot: word(src, 328),
            payment_mint: array(src, 336),
            model_id: word(src, 368),
            status: src[376],
            bump: src[377],
            payment_decimals: src[378],
            vault_bump: src[379],
            payword_id: array(src, 384),
        })
    }

    /// Whether the deposit is lamports held by the escrow account (no token vault).
    #[inline]
    pub fn is_native_sol(&self) -> bool {
        self.payment_mint == NATIVE_SOL_MINT
    }

    /// Atomic units of `payment_mint` still escrowed for unclaimed ticks.
    pub fn remaining_deposit(&self) -> Result<u64, TabEscrowError> {
        u64::from(self.max_ticks.saturating_sub(self.settled_tick))
            .checked_mul(self.unit_price)
            .ok_or(TabEscrowError::Overflow)
    }

    /// Verify a claim of `args.tick` and advance the checkpoint. `keccak` hashes one contiguous
    /// `104 B` [`payword_input`] (the SBF program passes `sol_keccak256`, host code passes
    /// [`crate::tab_voucher::keccak256_single_block`]). Returns the gross payout in atomic units of
    /// `payment_mint`, before the royalty / treasury split.
    pub fn claim(
        &mut self,
        args: &ClaimPqTabArgs,
        keccak: impl FnMut(&[u8; PAYWORD_INPUT_BYTES]) -> Digest32,
    ) -> Result<u64, TabEscrowError> {
        let delta = verify_claim_step(
            &self.payword_id,
            &self.chain_id,
            self.settled_tick,
            self.max_ticks,
            &self.last_preimage,
            args,
            keccak,
        )?;
        let payout = u64::from(delta)
            .checked_mul(self.unit_price)
            .ok_or(TabEscrowError::Overflow)?;
        self.settled_tick = args.tick;
        self.last_preimage = args.preimage;
        Ok(payout)
    }

    /// Phase one of the neutral expiry: only strictly after `expiry_slot + claim_grace_slots`.
    pub fn initiate_expiry(&mut self, now_slot: u64) -> Result<(), TabEscrowError> {
        let deadline = self
            .expiry_slot
            .checked_add(self.claim_grace_slots)
            .ok_or(TabEscrowError::Overflow)?;
        if self.status != TabEscrowStatus::Open as u8 || now_slot <= deadline {
            return Err(TabEscrowError::ExpiryWindow);
        }
        self.status = TabEscrowStatus::Expiring as u8;
        self.expiry_initiated_slot = now_slot;
        Ok(())
    }

    /// Phase two: only `MIN_CLAIM_GRACE_SLOTS` after the public initiation. Returns the refund of
    /// unclaimed deposit owed to `payer` (the caller also returns the account rent and closes it).
    pub fn finalize_expiry(&self, now_slot: u64) -> Result<u64, TabEscrowError> {
        let earliest = self
            .expiry_initiated_slot
            .checked_add(MIN_CLAIM_GRACE_SLOTS)
            .ok_or(TabEscrowError::Overflow)?;
        if self.status != TabEscrowStatus::Expiring as u8 || now_slot < earliest {
            return Err(TabEscrowError::ExpiryWindow);
        }
        self.remaining_deposit()
    }
}

/// The checkpoint rule a `PayWord` settlement applies: a
/// claim of `args.tick` past `settled_tick` is valid when
/// `delta = args.tick - settled_tick <= MAX_CLAIM_STEP_TICKS` (checked before any hashing) and
/// `H^{delta}(args.preimage) == last_preimage` on the chain of `(payword_id, chain_id)`. Returns
/// `delta`; the caller advances its checkpoint to `(args.tick, args.preimage)`.
pub fn verify_claim_step(
    payword_id: &Digest32,
    chain_id: &Digest32,
    settled_tick: u32,
    max_ticks: u32,
    last_preimage: &Digest32,
    args: &ClaimPqTabArgs,
    mut keccak: impl FnMut(&[u8; PAYWORD_INPUT_BYTES]) -> Digest32,
) -> Result<u32, TabEscrowError> {
    if args.tick <= settled_tick || args.tick > max_ticks {
        return Err(TabEscrowError::StaleOrOutOfRange);
    }
    let delta = args.tick - settled_tick;
    if delta > MAX_CLAIM_STEP_TICKS {
        return Err(TabEscrowError::StepTooLarge);
    }
    let mut cur = args.preimage;
    let mut step = 0u32;
    while step < delta {
        cur = keccak(&payword_input(payword_id, chain_id, &cur));
        step += 1;
    }
    if !ct_eq_32(&cur, last_preimage) {
        return Err(TabEscrowError::InvalidPreimage);
    }
    Ok(delta)
}

fn array(src: &[u8], at: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&src[at..at + 32]);
    out
}

fn word(src: &[u8], at: usize) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&src[at..at + 8]);
    u64::from_le_bytes(b)
}

fn half(src: &[u8], at: usize) -> u32 {
    let mut b = [0u8; 4];
    b.copy_from_slice(&src[at..at + 4]);
    u32::from_le_bytes(b)
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::receipt::sha256;
    use crate::tab_voucher::{
        keccak256_single_block, CheckpointedTabPayer, StackTabPayer, TabTickVerifier,
    };

    fn host_keccak(input: &[u8; PAYWORD_INPUT_BYTES]) -> Digest32 {
        keccak256_single_block(input).expect("104 B fits one block")
    }

    fn terms(worker_ed448_id: Digest32) -> OpenPqTabArgs {
        OpenPqTabArgs {
            nonce: [7; 32],
            allowance_id: [0xA1; 32],
            pay_root: [0; 32],
            max_ticks: 10_000,
            unit_price: 1_000,
            expiry_slot: 5_000,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            payer_pq_root: [0xB2; 32],
            worker_ed448_id,
            model_id: 7,
            payment_decimals: 9,
        }
    }

    #[test]
    fn worker_verified_stream_settles_on_chain_in_bounded_checkpoints() {
        let tab_id = [0x55; 32];
        let payer = [0x01; 32];
        let worker = [0x02; 32];
        let mut args = terms([0xC3; 32]);
        let chain_id = tab_chain_id(
            sha256,
            &tab_id,
            &args.allowance_id,
            &args.payer_pq_root,
            &worker,
            &args.worker_ed448_id,
        );
        let (mut payer_stream, pay_root) =
            CheckpointedTabPayer::new(tab_id, args.allowance_id, chain_id, args.max_ticks, [0x99; 32])
                .unwrap();
        args.pay_root = pay_root;
        assert_eq!(args.validate(100, &NATIVE_SOL_MINT), Ok(10_000 * 1_000));
        assert_eq!(OpenPqTabArgs::decode(&args.encode()), Some(args));

        let mut escrow = TabEscrow::opened(sha256, &tab_id, payer, worker, &args, NATIVE_SOL_MINT, 254, 0);
        assert!(escrow.is_native_sol());
        assert_eq!(escrow.model_id, 7);
        assert_eq!(escrow.chain_id, chain_id);
        let mut packed = [0u8; TabEscrow::LEN];
        escrow.pack(&mut packed).unwrap();
        assert_eq!(TabEscrow::unpack(&packed), Some(escrow));

        let mut verifier = TabTickVerifier::new(
            tab_id,
            args.allowance_id,
            chain_id,
            pay_root,
            args.max_ticks,
            args.unit_price,
            MAX_CLAIM_STEP_TICKS,
        )
        .unwrap();
        for _ in 0..5_000 {
            verifier.verify_tick(&payer_stream.next_tick().unwrap()).unwrap();
        }
        let voucher = verifier.current_voucher();
        assert_eq!(voucher.tick, 5_000);

        // A single jump past the step cap is refused before any hashing.
        let jump = ClaimPqTabArgs { tick: voucher.tick, preimage: voucher.preimage };
        assert_eq!(escrow.claim(&jump, host_keccak), Err(TabEscrowError::StepTooLarge));

        // The worker derives the earlier checkpoint preimage forward from its highest tick.
        let back = voucher.tick - MAX_CLAIM_STEP_TICKS;
        let mut cp = voucher.preimage;
        for _ in 0..(voucher.tick - back) {
            cp = host_keccak(&payword_input(&tab_id, &chain_id, &cp));
        }
        let first = ClaimPqTabArgs { tick: back, preimage: cp };
        assert_eq!(escrow.claim(&first, host_keccak), Ok(u64::from(back) * 1_000));
        assert_eq!(escrow.claim(&first, host_keccak), Err(TabEscrowError::StaleOrOutOfRange));
        assert_eq!(
            escrow.claim(&jump, host_keccak),
            Ok(u64::from(MAX_CLAIM_STEP_TICKS) * 1_000)
        );
        assert_eq!(escrow.settled_tick, 5_000);
        assert_eq!(escrow.remaining_deposit(), Ok(5_000 * 1_000));

        // A forged preimage, or one replayed under another escrow, does not verify.
        let next = payer_stream.next_tick().unwrap();
        let mut forged = ClaimPqTabArgs { tick: next.tick, preimage: next.preimage };
        forged.preimage[3] ^= 1;
        assert_eq!(escrow.claim(&forged, host_keccak), Err(TabEscrowError::InvalidPreimage));
        let honest = ClaimPqTabArgs { tick: next.tick, preimage: next.preimage };
        let mut other = TabEscrow { payword_id: [0x56; 32], ..escrow };
        assert_eq!(other.claim(&honest, host_keccak), Err(TabEscrowError::InvalidPreimage));
        assert_eq!(escrow.claim(&honest, host_keccak), Ok(1_000));
    }

    #[test]
    fn two_phase_expiry_never_cuts_the_claim_window() {
        let tab_id = [0x77; 32];
        let worker = [0x02; 32];
        let mut args = terms([0xC4; 32]);
        let chain_id = tab_chain_id(
            sha256,
            &tab_id,
            &args.allowance_id,
            &args.payer_pq_root,
            &worker,
            &args.worker_ed448_id,
        );
        let (mut stream, pay_root) =
            StackTabPayer::new(tab_id, args.allowance_id, chain_id, args.max_ticks, [3; 32]).unwrap();
        args.pay_root = pay_root;
        let mut escrow = TabEscrow::opened(sha256, &tab_id, [1; 32], worker, &args, NATIVE_SOL_MINT, 1, 0);

        let deadline = args.expiry_slot + args.claim_grace_slots;
        assert_eq!(escrow.initiate_expiry(args.expiry_slot), Err(TabEscrowError::ExpiryWindow));
        assert_eq!(escrow.initiate_expiry(deadline), Err(TabEscrowError::ExpiryWindow));
        assert_eq!(escrow.finalize_expiry(u64::MAX), Err(TabEscrowError::ExpiryWindow));
        escrow.initiate_expiry(deadline + 1).unwrap();
        assert_eq!(escrow.initiate_expiry(deadline + 2), Err(TabEscrowError::ExpiryWindow));
        assert_eq!(
            escrow.finalize_expiry(deadline + MIN_CLAIM_GRACE_SLOTS),
            Err(TabEscrowError::ExpiryWindow)
        );

        // While expiring, the worker still lands its voucher.
        let t = stream.issue_tick(40).unwrap();
        let claim = ClaimPqTabArgs { tick: t.tick, preimage: t.preimage };
        assert_eq!(escrow.claim(&claim, host_keccak), Ok(40 * 1_000));
        assert_eq!(
            escrow.finalize_expiry(deadline + 1 + MIN_CLAIM_GRACE_SLOTS),
            Ok((10_000 - 40) * 1_000)
        );
    }

    #[test]
    fn open_terms_reject_degenerate_allowances() {
        let ok = OpenPqTabArgs { pay_root: [9; 32], ..terms([1; 32]) };
        assert!(ok.validate(0, &NATIVE_SOL_MINT).is_ok());
        for bad in [
            OpenPqTabArgs { pay_root: [0; 32], ..ok },
            OpenPqTabArgs { worker_ed448_id: [0; 32], ..ok },
            OpenPqTabArgs { max_ticks: 0, ..ok },
            OpenPqTabArgs { max_ticks: MAX_ALLOWANCE_TICKS + 1, ..ok },
            OpenPqTabArgs { unit_price: 0, ..ok },
            OpenPqTabArgs { unit_price: u64::MAX, ..ok },
            OpenPqTabArgs { claim_grace_slots: MIN_CLAIM_GRACE_SLOTS - 1, ..ok },
            OpenPqTabArgs { expiry_slot: u64::MAX, ..ok },
        ] {
            assert_eq!(bad.validate(0, &NATIVE_SOL_MINT), Err(TabEscrowError::InvalidTerms));
        }
        assert_eq!(
            ok.validate(ok.expiry_slot, &NATIVE_SOL_MINT),
            Err(TabEscrowError::InvalidTerms)
        );
        let now = 4_000;
        assert_eq!(
            OpenPqTabArgs { expiry_slot: now + MIN_TAB_TERM_SLOTS - 1, ..ok }
                .validate(now, &NATIVE_SOL_MINT),
            Err(TabEscrowError::InvalidTerms)
        );
        assert!(
            OpenPqTabArgs { expiry_slot: now + MIN_TAB_TERM_SLOTS, ..ok }
                .validate(now, &NATIVE_SOL_MINT)
                .is_ok()
        );
        // The escrow's whole claimable horizon is bounded from the open slot.
        let horizon = MAX_TAB_HORIZON_SLOTS - ok.claim_grace_slots - MIN_CLAIM_GRACE_SLOTS;
        let at_cap = OpenPqTabArgs { expiry_slot: now + horizon, ..ok };
        assert_eq!(at_cap.last_claim_slot(), Some(now + MAX_TAB_HORIZON_SLOTS));
        assert!(at_cap.validate(now, &NATIVE_SOL_MINT).is_ok());
        assert_eq!(
            OpenPqTabArgs { expiry_slot: now + horizon + 1, ..ok }.validate(now, &NATIVE_SOL_MINT),
            Err(TabEscrowError::InvalidTerms)
        );
        assert_eq!(
            OpenPqTabArgs { claim_grace_slots: MAX_TAB_HORIZON_SLOTS, ..ok }
                .validate(now, &NATIVE_SOL_MINT),
            Err(TabEscrowError::InvalidTerms)
        );
        // Lamports always have nine decimals; a token mint carries its own.
        let six = OpenPqTabArgs { payment_decimals: 6, ..ok };
        assert_eq!(six.validate(0, &NATIVE_SOL_MINT), Err(TabEscrowError::InvalidTerms));
        assert_eq!(six.validate(0, &[0xD0; 32]), Ok(10_000 * 1_000));
    }

    #[test]
    fn token_escrow_roundtrips_mint_model_and_vault() {
        let mint = [0xD0; 32];
        let args = OpenPqTabArgs { pay_root: [9; 32], payment_decimals: 6, model_id: 42, ..terms([1; 32]) };
        assert_eq!(OpenPqTabArgs::decode(&args.encode()), Some(args));
        assert_eq!(args.encode().len(), 197);
        let escrow = TabEscrow::opened(sha256, &[0x33; 32], [1; 32], [2; 32], &args, mint, 250, 249);
        assert!(!escrow.is_native_sol());
        let mut packed = [0u8; TabEscrow::LEN];
        escrow.pack(&mut packed).unwrap();
        let back = TabEscrow::unpack(&packed).unwrap();
        assert_eq!(back, escrow);
        assert_eq!(
            (back.payment_mint, back.model_id, back.payment_decimals, back.vault_bump),
            (mint, 42, 6, 249)
        );
        assert_eq!(back.payword_id, [0x33; 32]);
        // A pool-funded escrow is bound to its pool and nullifier instead of its address.
        let pool_id = pool_payword_id(sha256, &[0x10; 32], &[0x20; 32]);
        assert_ne!(pool_id, pool_payword_id(sha256, &[0x10; 32], &[0x21; 32]));
        assert_ne!(pool_id, pool_payword_id(sha256, &[0x11; 32], &[0x20; 32]));
        let pooled = TabEscrow::opened(sha256, &pool_id, [1; 32], [2; 32], &args, NATIVE_SOL_MINT, 250, 0);
        assert_eq!(
            pooled.chain_id,
            tab_chain_id(sha256, &pool_id, &args.allowance_id, &args.payer_pq_root, &[2; 32], &args.worker_ed448_id)
        );
        assert_ne!(pooled.chain_id, escrow.chain_id);
        // The mint is not part of the PayWord domain: the escrow address already is.
        assert_eq!(
            escrow.chain_id,
            TabEscrow::opened(sha256, &[0x33; 32], [1; 32], [2; 32], &args, NATIVE_SOL_MINT, 250, 0)
                .chain_id
        );
    }

    #[test]
    fn pool_nonce_commits_to_every_term_and_the_refund_owner() {
        let base = OpenPqTabArgs { pay_root: [9; 32], ..terms([1; 32]) };
        let owner = [0x77; 32];
        let nonce = pool_tab_nonce(sha256, &base, &owner);
        // The nonce field itself is not an input.
        assert_eq!(pool_tab_nonce(sha256, &OpenPqTabArgs { nonce: [0xEE; 32], ..base }, &owner), nonce);
        for other in [
            OpenPqTabArgs { allowance_id: [0xA2; 32], ..base },
            OpenPqTabArgs { pay_root: [8; 32], ..base },
            OpenPqTabArgs { max_ticks: base.max_ticks - 1, ..base },
            OpenPqTabArgs { unit_price: base.unit_price + 1, ..base },
            OpenPqTabArgs { expiry_slot: base.expiry_slot + 1, ..base },
            OpenPqTabArgs { claim_grace_slots: base.claim_grace_slots + 1, ..base },
            OpenPqTabArgs { payer_pq_root: [0xB3; 32], ..base },
            OpenPqTabArgs { worker_ed448_id: [2; 32], ..base },
            OpenPqTabArgs { model_id: base.model_id + 1, ..base },
            OpenPqTabArgs { payment_decimals: 6, ..base },
        ] {
            assert_ne!(pool_tab_nonce(sha256, &other, &owner), nonce);
        }
        assert_ne!(pool_tab_nonce(sha256, &base, &[0x78; 32]), nonce);

        // The compact pool terms expand to exactly such a commitment.
        let compact = PoolTabTerms {
            pay_root: base.pay_root,
            payer_pq_root: base.payer_pq_root,
            max_ticks: base.max_ticks,
            expiry_slot: base.expiry_slot,
            claim_grace_slots: base.claim_grace_slots,
            model_id: base.model_id,
        };
        assert_eq!(PoolTabTerms::decode(&compact.encode()), Some(compact));
        assert_eq!(compact.encode().len(), 92);
        let amount = u64::from(base.max_ticks) * base.unit_price;
        let full = compact
            .expand(sha256, amount, &base.allowance_id, &base.worker_ed448_id, &owner)
            .unwrap();
        assert_eq!(full, OpenPqTabArgs { nonce, ..base });
        assert_eq!(full.validate(0, &NATIVE_SOL_MINT), Ok(amount));
        // A denomination the tick count does not divide has no exact unit price.
        assert_eq!(compact.expand(sha256, amount + 1, &[1; 32], &[2; 32], &owner), None);
        assert_eq!(
            PoolTabTerms { max_ticks: 0, ..compact }.expand(sha256, amount, &[1; 32], &[2; 32], &owner),
            None
        );
    }
}
