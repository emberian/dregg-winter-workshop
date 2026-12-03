// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Post-Committee Shielded Dark FBA (`DRGFBA02` + `FBA2` + `FBVK`) wire layouts, committee
//! selection (`N_c = 7` `Everyday80` default / `N_c = 11` `Standard128` reference), fee splits,
//! and Ferreira identifiable-abort codecs.

use alloc::vec::Vec;

use crate::keccak::TurboShake256;
use crate::protocol::BPS_DENOM;

pub const SHIELDED_FBA_MAGIC: [u8; 4] = *b"FBA2";
pub const SHIELDED_FBA_VK_MAGIC: [u8; 4] = *b"FBVK";
pub const SHIELDED_FBA_RECORD_DISC: [u8; 8] = *b"DRGFBA02";
pub const SEED_SHIELDED_FBA: &[u8] = b"shielded_fba";

/// Unbonded shielded `FBA2` batch state size (`133 B`, `0 B` plaintext orders on Solana).
pub const SHIELDED_FBA_STATE_SIZE: usize = 133;
/// `$DREGG`-bonded shielded `FBA2` batch state size (`198 B`).
pub const SHIELDED_FBA_BONDED_STATE_SIZE: usize = 198;
/// On-chain `FBVK` BLS12-381 `LegoGroth16` verification key account size (`1,832 B`).
pub const SHIELDED_FBA_VK_SIZE: usize = 1832;
pub const SHIELDED_FBA_PROOF_LEN: usize = 48 + 96 + 48;

// Exact byte offsets inside `FBA2` (`dreggference-darkfba/src/lib.rs`).
pub const SFBA_OFF_MAGIC: usize = 0;
pub const SFBA_OFF_NUM_ORDERS: usize = 4;
pub const SFBA_OFF_C_BOOK: usize = 6;
pub const SFBA_OFF_ADMISSION_ROOT: usize = 54;
pub const SFBA_OFF_VK: usize = 86;
pub const SFBA_OFF_SETTLED: usize = 118;
pub const SFBA_OFF_PRICE: usize = 119;
pub const SFBA_OFF_DUAL: usize = 120;
pub const SFBA_OFF_VOLUME: usize = 121;
pub const SFBA_OFF_B_AT_DUAL: usize = 125;
pub const SFBA_OFF_A_AT_DUAL: usize = 129;
pub const SFBA_OFF_REQUIRE_BONDED: usize = 133;
pub const SFBA_OFF_BOND_PROGRAM: usize = 134;
pub const SFBA_OFF_SOURCE_RECORD: usize = 166;

pub const MIN_SHIELDED_COMMITTEE: usize = 3;
pub const MAX_SHIELDED_COMMITTEE: usize = 11;
/// Default shipping tier (`Everyday80`): `7`-of-`7` dishonest-majority SPDZ (`1`-of-`7` privacy).
pub const EVERYDAY80_COMMITTEE: usize = 7;
/// Reference 128-bit tier (`Standard128`): `11`-of-`11` dishonest-majority SPDZ (`1`-of-`11` privacy).
pub const STANDARD128_COMMITTEE: usize = 11;

pub mod ix {
    /// Open & freeze a `$DREGG`-bonded `N_c`-custodian shielded `FBA2` batch (`DRGFBA02`).
    pub const FREEZE_SHIELDED_FBA_BATCH: u8 = 38;
    /// Custodian(s) sign to consent & lock their `$DREGG` `OperatorBond` (`PendingConsent -> Frozen`).
    pub const CONSENT_SHIELDED_FBA_BATCH: u8 = 39;
    /// Settle a `DRGFBA02` batch once `FBA2.settled == 1` (verified by `darkfba` opcode 7),
    /// releasing all `N_c` bond locks and distributing clearing fees (`85% / N_c` + `15%` treasury).
    pub const SETTLE_SHIELDED_FBA_BATCH: u8 = 40;
    /// Ferreira identifiable abort: honest custodian posts pre-deadline liveness commit hash.
    pub const POST_SHIELDED_ABORT_COMMIT: u8 = 41;
    /// Ferreira identifiable abort: after `deadline_slot` with `FBA2.settled == 0`, release
    /// committing honest custodians unslashed and individually slash non-broadcasters `50%`.
    pub const SLASH_SHIELDED_FBA_ABORT: u8 = 42;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ShieldedFbaTier {
    Everyday80 = 0,
    Standard128 = 1,
}

impl ShieldedFbaTier {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Everyday80),
            1 => Some(Self::Standard128),
            _ => None,
        }
    }

    pub const fn expected_committee_size(self) -> usize {
        match self {
            Self::Everyday80 => EVERYDAY80_COMMITTEE,
            Self::Standard128 => STANDARD128_COMMITTEE,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ShieldedFbaStatus {
    PendingConsent = 0,
    Frozen = 1,
    Settled = 2,
    Slashed = 3,
    Cancelled = 4,
}

/// On-chain `$DREGG`-bonded Post-Committee Shielded Dark FBA anchor (`DRGFBA02`, `LEN = 938 B`).
///
/// Exact status byte offset `OFF_STATUS = 188` is checked directly by `dreggference-darkfba`'s
/// `verify_bonded_batch_closable` to prevent premature batch closure while `status <= 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShieldedFbaBatchRecord {
    pub batch: [u8; 32],
    pub creator: [u8; 32],
    pub vk_account: [u8; 32],
    pub c_book: [u8; 48],
    pub admission_root: [u8; 32],
    pub num_orders: u16,
    pub tier: u8,
    pub committee_size: u8,
    pub status: u8,
    pub bump: u8,
    pub consent_mask: u16,
    pub abort_commit_mask: u16,
    pub slashed_mask: u16,
    pub clearing_fee: u64,
    pub freeze_slot: u64,
    pub deadline_slot: u64,
    pub price: u8,
    pub dual: u8,
    pub volume: u32,
    pub b_at_dual: u32,
    pub a_at_dual: u32,
    pub committee: [[u8; 32]; MAX_SHIELDED_COMMITTEE],
    pub abort_commits: [[u8; 32]; MAX_SHIELDED_COMMITTEE],
}

impl ShieldedFbaBatchRecord {
    pub const OFF_STATUS: usize = 8 + 32 * 3 + 48 + 32 + 2 + 1 + 1; // 188
    pub const LEN: usize =
        8 + 32 * 3 + 48 + 32 + 2 + 4 + 2 * 3 + 8 * 3 + 2 + 4 * 3 + 32 * MAX_SHIELDED_COMMITTEE * 2; // 938

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN {
            return None;
        }
        let mut o = 0usize;
        let put = |buf: &mut [u8], pos: &mut usize, src: &[u8]| {
            buf[*pos..*pos + src.len()].copy_from_slice(src);
            *pos += src.len();
        };
        put(dst, &mut o, &SHIELDED_FBA_RECORD_DISC);
        put(dst, &mut o, &self.batch);
        put(dst, &mut o, &self.creator);
        put(dst, &mut o, &self.vk_account);
        put(dst, &mut o, &self.c_book);
        put(dst, &mut o, &self.admission_root);
        put(dst, &mut o, &self.num_orders.to_le_bytes());
        put(dst, &mut o, &[self.tier, self.committee_size, self.status, self.bump]);
        put(dst, &mut o, &self.consent_mask.to_le_bytes());
        put(dst, &mut o, &self.abort_commit_mask.to_le_bytes());
        put(dst, &mut o, &self.slashed_mask.to_le_bytes());
        put(dst, &mut o, &self.clearing_fee.to_le_bytes());
        put(dst, &mut o, &self.freeze_slot.to_le_bytes());
        put(dst, &mut o, &self.deadline_slot.to_le_bytes());
        put(dst, &mut o, &[self.price, self.dual]);
        put(dst, &mut o, &self.volume.to_le_bytes());
        put(dst, &mut o, &self.b_at_dual.to_le_bytes());
        put(dst, &mut o, &self.a_at_dual.to_le_bytes());
        for pk in &self.committee {
            put(dst, &mut o, pk);
        }
        for cm in &self.abort_commits {
            put(dst, &mut o, cm);
        }
        debug_assert_eq!(o, Self::LEN);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN || src[..8] != SHIELDED_FBA_RECORD_DISC {
            return None;
        }
        let mut o = 8usize;
        let take32 = |pos: &mut usize| -> [u8; 32] {
            let v: [u8; 32] = src[*pos..*pos + 32].try_into().unwrap();
            *pos += 32;
            v
        };
        let take48 = |pos: &mut usize| -> [u8; 48] {
            let v: [u8; 48] = src[*pos..*pos + 48].try_into().unwrap();
            *pos += 48;
            v
        };
        let take_u16 = |pos: &mut usize| -> u16 {
            let v = u16::from_le_bytes(src[*pos..*pos + 2].try_into().unwrap());
            *pos += 2;
            v
        };
        let take_u32 = |pos: &mut usize| -> u32 {
            let v = u32::from_le_bytes(src[*pos..*pos + 4].try_into().unwrap());
            *pos += 4;
            v
        };
        let take_u64 = |pos: &mut usize| -> u64 {
            let v = u64::from_le_bytes(src[*pos..*pos + 8].try_into().unwrap());
            *pos += 8;
            v
        };
        let batch = take32(&mut o);
        let creator = take32(&mut o);
        let vk_account = take32(&mut o);
        let c_book = take48(&mut o);
        let admission_root = take32(&mut o);
        let num_orders = take_u16(&mut o);
        let tier = src[o];
        let committee_size = src[o + 1];
        let status = src[o + 2];
        let bump = src[o + 3];
        o += 4;
        let consent_mask = take_u16(&mut o);
        let abort_commit_mask = take_u16(&mut o);
        let slashed_mask = take_u16(&mut o);
        let clearing_fee = take_u64(&mut o);
        let freeze_slot = take_u64(&mut o);
        let deadline_slot = take_u64(&mut o);
        let price = src[o];
        let dual = src[o + 1];
        o += 2;
        let volume = take_u32(&mut o);
        let b_at_dual = take_u32(&mut o);
        let a_at_dual = take_u32(&mut o);
        let committee = core::array::from_fn(|_| take32(&mut o));
        let abort_commits = core::array::from_fn(|_| take32(&mut o));
        debug_assert_eq!(o, Self::LEN);
        Some(Self {
            batch,
            creator,
            vk_account,
            c_book,
            admission_root,
            num_orders,
            tier,
            committee_size,
            status,
            bump,
            consent_mask,
            abort_commit_mask,
            slashed_mask,
            clearing_fee,
            freeze_slot,
            deadline_slot,
            price,
            dual,
            volume,
            b_at_dual,
            a_at_dual,
            committee,
            abort_commits,
        })
    }

    pub fn full_quorum_mask(&self) -> u16 {
        (1u16 << self.committee_size) - 1
    }
}

/// Wire arguments for `FREEZE_SHIELDED_FBA_BATCH` (`op = 38`, `108 B` body).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FreezeShieldedFbaArgs {
    pub num_orders: u16,
    pub tier: u8,
    pub committee_size: u8,
    pub c_book: [u8; 48],
    pub admission_root: [u8; 32],
    pub clearing_fee: u64,
    pub beacon_slot: u64,
    pub deadline_slot: u64,
}

impl FreezeShieldedFbaArgs {
    pub const BODY_LEN: usize = 2 + 1 + 1 + 48 + 32 + 8 + 8 + 8; // 108

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + Self::BODY_LEN);
        out.push(ix::FREEZE_SHIELDED_FBA_BATCH);
        out.extend_from_slice(&self.num_orders.to_le_bytes());
        out.push(self.tier);
        out.push(self.committee_size);
        out.extend_from_slice(&self.c_book);
        out.extend_from_slice(&self.admission_root);
        out.extend_from_slice(&self.clearing_fee.to_le_bytes());
        out.extend_from_slice(&self.beacon_slot.to_le_bytes());
        out.extend_from_slice(&self.deadline_slot.to_le_bytes());
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            num_orders: u16::from_le_bytes(body[0..2].try_into().ok()?),
            tier: body[2],
            committee_size: body[3],
            c_book: body[4..52].try_into().ok()?,
            admission_root: body[52..84].try_into().ok()?,
            clearing_fee: u64::from_le_bytes(body[84..92].try_into().ok()?),
            beacon_slot: u64::from_le_bytes(body[92..100].try_into().ok()?),
            deadline_slot: u64::from_le_bytes(body[100..108].try_into().ok()?),
        })
    }
}

/// Deterministic weighted committee sampling without replacement for `n_c in 3..=11`
/// (`Everyday80`: `n_c = 7`; `Standard128`: `n_c = 11`).
pub fn select_committee_n(
    program_id: &[u8; 32],
    operators: &[[u8; 32]],
    weights: &[u128],
    beacon: &[u8; 32],
    batch_seed: u64,
    n_c: usize,
) -> Option<[[u8; 32]; MAX_SHIELDED_COMMITTEE]> {
    if !(MIN_SHIELDED_COMMITTEE..=MAX_SHIELDED_COMMITTEE).contains(&n_c)
        || operators.len() != weights.len()
        || operators.len() < n_c
    {
        return None;
    }
    let mut h = TurboShake256::new(0x31);
    h.absorb(b"dreggference/shielded-fba/committee/v1")
        .absorb(program_id)
        .absorb(beacon)
        .absorb_u64(batch_seed)
        .absorb_u64(n_c as u64);
    let mut rng = h.reader();
    let mut chosen = [[0u8; 32]; MAX_SHIELDED_COMMITTEE];
    for i in 0..n_c {
        let eligible = || {
            operators
                .iter()
                .zip(weights)
                .filter(|(pk, w)| **w > 0 && **pk != [0; 32] && !chosen[..i].contains(pk))
        };
        let total = eligible().try_fold(0u128, |sum, (_, w)| sum.checked_add(*w))?;
        if total == 0 {
            return None;
        }
        let threshold = total.wrapping_neg() % total;
        let mut ticket = loop {
            let draw = u128::from_le_bytes(core::array::from_fn(|_| rng.next_byte()));
            if draw >= threshold {
                break draw % total;
            }
        };
        let selected = eligible().find_map(|(pk, w)| {
            if ticket < *w {
                Some(*pk)
            } else {
                ticket -= *w;
                None
            }
        })?;
        chosen[i] = selected;
    }
    Some(chosen)
}

/// Exact clearing fee split (`treasury_bps` to treasury, remainder evenly across `n_c` custodians).
pub fn compute_shielded_fba_fee_split(
    clearing_fee: u64,
    treasury_bps: u16,
    n_c: usize,
) -> Option<([u64; MAX_SHIELDED_COMMITTEE], u64)> {
    if !(MIN_SHIELDED_COMMITTEE..=MAX_SHIELDED_COMMITTEE).contains(&n_c)
        || treasury_bps > BPS_DENOM as u16
    {
        return None;
    }
    let treasury = ((clearing_fee as u128) * (treasury_bps as u128) / (BPS_DENOM as u128)) as u64;
    let pool = clearing_fee.checked_sub(treasury)?;
    let each = pool / (n_c as u64);
    let rem = pool % (n_c as u64);
    let mut payouts = [0u64; MAX_SHIELDED_COMMITTEE];
    for i in 0..n_c {
        payouts[i] = each + if i == 0 { rem } else { 0 };
    }
    Some((payouts, treasury))
}
