// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGTAB01` on-chain post-quantum `Tab` escrow: the settlement side of the
//! [`crate::tab_voucher`] `PayWord` stream.
//!
//! A payer funds one escrow PDA `[SEED_PQ_TAB, payer, nonce]` with `max_ticks * unit_price`
//! lamports and commits `(allowance_id, pay_root, max_ticks, unit_price, expiry_slot,
//! claim_grace_slots, payer_pq_root, worker, worker_ed448_id)`. The escrow address is the `tab_id`
//! and the `PayWord` domain is
//!
//! ```text
//! chain_id = SHA256("DRGTAB/CHAIN/v1" || tab_id || allowance_id || payer_pq_root || worker || worker_ed448_id)
//! ```
//!
//! so a chain generated for one escrow, worker, or payer authority cannot be replayed against
//! another. `pay_root` is not part of `chain_id` because the payer derives it from `chain_id`.
//!
//! Lifecycle (no Ed25519 voucher signatures anywhere):
//! - `OPEN_PQ_TAB` — payer signs and funds; the worker must hold an active `OperatorBond` and a
//!   proof-of-possession-verified `OperatorNodeIdentity` whose `operator_id` is `worker_ed448_id`.
//! - `CLAIM_PQ_TAB_TICKS` — permissionless: anyone holding a tick preimage may submit it, and the
//!   payout always goes to the committed `worker`. The program checks
//!   `H^{delta}(preimage) == last_preimage` with `delta = tick - settled_tick <= MAX_CLAIM_STEP_TICKS`
//!   (one `sol_keccak256` per step), so each checkpoint costs `O(delta)` and never re-walks from
//!   `pay_root`. Claims are accepted until the escrow is finalized, including while expiring.
//! - `INITIATE_TAB_EXPIRY` — permissionless, only once `slot > expiry_slot + claim_grace_slots`;
//!   records the initiation slot publicly.
//! - `FINALIZE_TAB_EXPIRY` — permissionless, only once `slot >= initiated + MIN_CLAIM_GRACE_SLOTS`;
//!   refunds the unclaimed deposit and rent to the committed payer and closes the account.
//!
//! The payer has no instruction that moves funds before both windows elapse, so an unpaid worker
//! holding a valid tick always has `claim_grace_slots + MIN_CLAIM_GRACE_SLOTS` slots after
//! `expiry_slot` to land it.

use crate::channel::Hashv;
use crate::tab_voucher::{
    ct_eq_32, payword_input, Digest32, DEFAULT_MAX_STEP_TICKS, MAX_ALLOWANCE_TICKS,
    PAYWORD_INPUT_BYTES,
};

/// PDA seed prefix: `[SEED_PQ_TAB, payer, nonce]`.
pub const SEED_PQ_TAB: &[u8] = b"pqtab";
/// Account discriminator.
pub const PQ_TAB_DISC: [u8; 8] = *b"DRGTAB01";
/// Domain of the on-chain-derived `PayWord` `chain_id`.
pub const CHAIN_ID_DOMAIN: &[u8] = b"DRGTAB/CHAIN/v1";
/// Most `PayWord` steps one claim may verify (`~137 CU` each with `sol_keccak256`).
pub const MAX_CLAIM_STEP_TICKS: u32 = DEFAULT_MAX_STEP_TICKS;
/// Minimum `claim_grace_slots` at open, and the minimum public window between
/// `INITIATE_TAB_EXPIRY` and `FINALIZE_TAB_EXPIRY`.
pub const MIN_CLAIM_GRACE_SLOTS: u64 = 150;

/// Instruction opcodes (first byte of instruction data).
pub mod ix {
    pub const OPEN_PQ_TAB: u8 = 26;
    pub const CLAIM_PQ_TAB_TICKS: u8 = 27;
    pub const INITIATE_TAB_EXPIRY: u8 = 28;
    pub const FINALIZE_TAB_EXPIRY: u8 = 29;
}

/// Account indices for each instruction.
pub mod accounts {
    /// `OPEN_PQ_TAB`: `[payer (signer, w), tab (w), config, worker_bond, worker_node_id, system]`.
    pub const OPEN_LEN: usize = 6;
    pub const OPEN_SYSTEM: usize = 5;
    /// `CLAIM_PQ_TAB_TICKS`: `[tab (w), worker (w)]`.
    pub const CLAIM_LEN: usize = 2;
    /// `INITIATE_TAB_EXPIRY`: `[tab (w)]`.
    pub const INITIATE_LEN: usize = 1;
    /// `FINALIZE_TAB_EXPIRY`: `[tab (w), payer (w)]`.
    pub const FINALIZE_LEN: usize = 2;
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
    /// Malformed open terms (zero ids/roots, `max_ticks` out of range, zero price, deposit overflow,
    /// `claim_grace_slots < MIN_CLAIM_GRACE_SLOTS`, or an expiry not in the future).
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

/// `chain_id` binding the `PayWord` chain to this escrow, allowance, payer authority, and worker.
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

/// `OPEN_PQ_TAB` body (`188 B`).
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
}

impl OpenPqTabArgs {
    pub const LEN: usize = 32 + 32 + 32 + 4 + 8 + 8 + 8 + 32 + 32;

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
        })
    }

    /// Validate the terms at `now_slot`; returns the lamport deposit `max_ticks * unit_price`.
    pub fn validate(&self, now_slot: u64) -> Result<u64, TabEscrowError> {
        if self.allowance_id == [0; 32]
            || self.pay_root == [0; 32]
            || self.payer_pq_root == [0; 32]
            || self.worker_ed448_id == [0; 32]
            || self.max_ticks == 0
            || self.max_ticks > MAX_ALLOWANCE_TICKS
            || self.unit_price == 0
            || self.claim_grace_slots < MIN_CLAIM_GRACE_SLOTS
            || self.expiry_slot <= now_slot
        {
            return Err(TabEscrowError::InvalidTerms);
        }
        self.expiry_slot
            .checked_add(self.claim_grace_slots)
            .and_then(|s| s.checked_add(MIN_CLAIM_GRACE_SLOTS))
            .ok_or(TabEscrowError::InvalidTerms)?;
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

/// The `DRGTAB01` account (`344 B`).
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
    pub status: u8,
    pub bump: u8,
}

impl TabEscrow {
    pub const LEN: usize = 344;

    /// A freshly opened escrow for validated `args`.
    pub fn opened(
        h: Hashv,
        tab_id: &Digest32,
        payer: [u8; 32],
        worker: [u8; 32],
        args: &OpenPqTabArgs,
        bump: u8,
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
                tab_id,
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
            status: TabEscrowStatus::Open as u8,
            bump,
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
        dst[336] = self.status;
        dst[337] = self.bump;
        dst[338..344].fill(0);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[0..8] != PQ_TAB_DISC || src[336] > 1 {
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
            status: src[336],
            bump: src[337],
        })
    }

    /// Lamports still escrowed for unclaimed ticks.
    pub fn remaining_deposit(&self) -> Result<u64, TabEscrowError> {
        u64::from(self.max_ticks.saturating_sub(self.settled_tick))
            .checked_mul(self.unit_price)
            .ok_or(TabEscrowError::Overflow)
    }

    /// Verify a claim of `args.tick` against the escrow at address `tab_id` and advance the
    /// checkpoint. `keccak` hashes one contiguous
    /// `104 B` [`payword_input`] (the SBF program passes `sol_keccak256`, host code passes
    /// [`crate::tab_voucher::keccak256_single_block`]). Returns the payout in lamports.
    pub fn claim(
        &mut self,
        tab_id: &Digest32,
        args: &ClaimPqTabArgs,
        mut keccak: impl FnMut(&[u8; PAYWORD_INPUT_BYTES]) -> Digest32,
    ) -> Result<u64, TabEscrowError> {
        if args.tick <= self.settled_tick || args.tick > self.max_ticks {
            return Err(TabEscrowError::StaleOrOutOfRange);
        }
        let delta = args.tick - self.settled_tick;
        if delta > MAX_CLAIM_STEP_TICKS {
            return Err(TabEscrowError::StepTooLarge);
        }
        let mut cur = args.preimage;
        let mut step = 0u32;
        while step < delta {
            cur = keccak(&payword_input(tab_id, &self.chain_id, &cur));
            step += 1;
        }
        if !ct_eq_32(&cur, &self.last_preimage) {
            return Err(TabEscrowError::InvalidPreimage);
        }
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
    use crate::channel::sha256;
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
        assert_eq!(args.validate(100), Ok(10_000 * 1_000));
        assert_eq!(OpenPqTabArgs::decode(&args.encode()), Some(args));

        let mut escrow = TabEscrow::opened(sha256, &tab_id, payer, worker, &args, 254);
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
        assert_eq!(escrow.claim(&tab_id, &jump, host_keccak), Err(TabEscrowError::StepTooLarge));

        // The worker derives the earlier checkpoint preimage forward from its highest tick.
        let back = voucher.tick - MAX_CLAIM_STEP_TICKS;
        let mut cp = voucher.preimage;
        for _ in 0..(voucher.tick - back) {
            cp = host_keccak(&payword_input(&tab_id, &chain_id, &cp));
        }
        let first = ClaimPqTabArgs { tick: back, preimage: cp };
        assert_eq!(escrow.claim(&tab_id, &first, host_keccak), Ok(u64::from(back) * 1_000));
        assert_eq!(escrow.claim(&tab_id, &first, host_keccak), Err(TabEscrowError::StaleOrOutOfRange));
        assert_eq!(
            escrow.claim(&tab_id, &jump, host_keccak),
            Ok(u64::from(MAX_CLAIM_STEP_TICKS) * 1_000)
        );
        assert_eq!(escrow.settled_tick, 5_000);
        assert_eq!(escrow.remaining_deposit(), Ok(5_000 * 1_000));

        // A forged preimage, or one replayed under another escrow, does not verify.
        let next = payer_stream.next_tick().unwrap();
        let mut forged = ClaimPqTabArgs { tick: next.tick, preimage: next.preimage };
        forged.preimage[3] ^= 1;
        assert_eq!(escrow.claim(&tab_id, &forged, host_keccak), Err(TabEscrowError::InvalidPreimage));
        let honest = ClaimPqTabArgs { tick: next.tick, preimage: next.preimage };
        assert_eq!(
            escrow.claim(&[0x56; 32], &honest, host_keccak),
            Err(TabEscrowError::InvalidPreimage)
        );
        assert_eq!(escrow.claim(&tab_id, &honest, host_keccak), Ok(1_000));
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
        let mut escrow = TabEscrow::opened(sha256, &tab_id, [1; 32], worker, &args, 1);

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
        assert_eq!(escrow.claim(&tab_id, &claim, host_keccak), Ok(40 * 1_000));
        assert_eq!(
            escrow.finalize_expiry(deadline + 1 + MIN_CLAIM_GRACE_SLOTS),
            Ok((10_000 - 40) * 1_000)
        );
    }

    #[test]
    fn open_terms_reject_degenerate_allowances() {
        let ok = OpenPqTabArgs { pay_root: [9; 32], ..terms([1; 32]) };
        assert!(ok.validate(0).is_ok());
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
            assert_eq!(bad.validate(0), Err(TabEscrowError::InvalidTerms));
        }
        assert_eq!(ok.validate(ok.expiry_slot), Err(TabEscrowError::InvalidTerms));
    }
}
