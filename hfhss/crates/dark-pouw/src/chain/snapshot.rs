//! Canonical snapshots of DPWT chain and bonded-worker state for the spine daemon.
//!
//! These encodings contain public consensus state only. Decoding checks key and parameter
//! invariants and never calls a panicking constructor on unchecked values.

use std::collections::HashMap;

use super::{
    AsertParams, BondedWorkerEntry, BondedWorkerSet, BurnGovernor, ChainState, MAX_BURN_SAFETY_BPS,
};
use crate::xof::Digest;
use dregg_id::ed448::PUBLIC_KEY_LEN;

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n)?;
        self.0 = tail;
        Some(head)
    }

    fn arr<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N)?.try_into().ok()
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.arr()?))
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.arr()?))
    }

    fn u128(&mut self) -> Option<u128> {
        Some(u128::from_le_bytes(self.arr()?))
    }

    fn end(self) -> Option<()> {
        self.0.is_empty().then_some(())
    }
}

fn put_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_u128(out: &mut Vec<u8>, value: u128) {
    out.extend_from_slice(&value.to_le_bytes());
}

impl ChainState {
    /// Exact public state needed to resume ASERT, cumulative-work and burn-governor transitions.
    #[doc(hidden)]
    pub fn snapshot_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.tip_hash);
        out.push(u8::from(self.tip_height.is_some()));
        put_u64(&mut out, self.tip_height.unwrap_or(0));
        put_u64(&mut out, self.tip_time_ms);
        put_u128(&mut out, self.cum_work);
        put_u64(&mut out, self.idle_gamma_num);
        put_u64(&mut out, self.idle_gamma_den);
        put_u64(&mut out, self.burn_governor.ema_window);
        put_u64(&mut out, self.burn_governor.min_burn_ref);
        out.extend_from_slice(&self.burn_governor.safety_bps.to_le_bytes());
        put_u128(&mut out, self.burn_ema_fp);
        for time in self.recent_times {
            put_u64(&mut out, time);
        }
        out.push(self.time_count as u8);
        put_u64(&mut out, self.anchor_target);
        put_u64(&mut out, self.anchor_height);
        put_u64(&mut out, self.anchor_time_ms);
        put_u64(&mut out, self.asert.target_spacing_ms);
        put_u64(&mut out, self.asert.halflife_ms);
        put_u64(&mut out, self.asert.min_target);
        put_u64(&mut out, self.asert.max_target);
        out
    }

    /// Strict inverse of [`Self::snapshot_bytes`].
    #[doc(hidden)]
    pub fn from_snapshot_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let tip_hash: Digest = r.arr()?;
        let height_tag = r.u8()?;
        let height_or_placeholder = r.u64()?;
        let tip_height = match height_tag {
            0 if height_or_placeholder == 0 => None,
            1 => Some(height_or_placeholder),
            _ => return None,
        };
        let tip_time_ms = r.u64()?;
        let cum_work = r.u128()?;
        let idle_gamma_num = r.u64()?;
        let idle_gamma_den = r.u64()?;
        let burn_governor = BurnGovernor {
            ema_window: r.u64()?,
            min_burn_ref: r.u64()?,
            safety_bps: r.u16()?,
        };
        let burn_ema_fp = r.u128()?;
        let mut recent_times = [0u64; 11];
        for time in &mut recent_times {
            *time = r.u64()?;
        }
        let time_count = r.u8()? as usize;
        let state = Self {
            tip_hash,
            tip_height,
            tip_time_ms,
            cum_work,
            idle_gamma_num,
            idle_gamma_den,
            burn_governor,
            burn_ema_fp,
            recent_times,
            time_count,
            anchor_target: r.u64()?,
            anchor_height: r.u64()?,
            anchor_time_ms: r.u64()?,
            asert: AsertParams {
                target_spacing_ms: r.u64()?,
                halflife_ms: r.u64()?,
                min_target: r.u64()?,
                max_target: r.u64()?,
            },
        };
        if idle_gamma_num == 0
            || idle_gamma_num >= idle_gamma_den
            || burn_governor.ema_window == 0
            || burn_governor.min_burn_ref == 0
            || !(1..=MAX_BURN_SAFETY_BPS).contains(&burn_governor.safety_bps)
            || time_count > recent_times.len()
            || state.asert.target_spacing_ms == 0
            || state.asert.halflife_ms == 0
            || state.asert.min_target == 0
            || state.asert.min_target > state.asert.max_target
        {
            return None;
        }
        r.end()?;
        Some(state)
    }
}

impl BondedWorkerSet {
    /// Canonically ordered worker entries and the era/bond parameters.
    #[doc(hidden)]
    pub fn snapshot_bytes(&self) -> Vec<u8> {
        let mut entries: Vec<&BondedWorkerEntry> = self.workers.values().collect();
        entries.sort_unstable_by_key(|entry| entry.miner_id);
        let mut out = Vec::new();
        put_u64(&mut out, self.era_length_blocks);
        put_u64(&mut out, self.genesis_era);
        put_u64(&mut out, self.min_bond);
        put_u64(&mut out, entries.len() as u64);
        for entry in entries {
            out.extend_from_slice(&entry.miner_pk);
            out.extend_from_slice(&entry.miner_id);
            out.extend_from_slice(&entry.mldsa44_pk_hash);
            put_u64(&mut out, entry.active_since_era);
            put_u64(&mut out, entry.bond);
        }
        out
    }

    /// Validate and restore [`Self::snapshot_bytes`].
    #[doc(hidden)]
    pub fn from_snapshot_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let era_length_blocks = r.u64()?;
        let genesis_era = r.u64()?;
        let min_bond = r.u64()?;
        if era_length_blocks == 0 || genesis_era != 1 {
            return None;
        }
        let count = usize::try_from(r.u64()?).ok()?;
        if count > r.0.len() / (PUBLIC_KEY_LEN + 32 + 32 + 8 + 8) {
            return None;
        }
        let mut workers = HashMap::with_capacity(count);
        for _ in 0..count {
            let miner_pk: [u8; PUBLIC_KEY_LEN] = r.arr()?;
            let miner_id: Digest = r.arr()?;
            let mldsa44_pk_hash: Digest = r.arr()?;
            let active_since_era = r.u64()?;
            let bond = r.u64()?;
            if super::validate_miner_pk(&miner_pk).is_err()
                || miner_id != super::miner_pk_digest(&miner_pk)
                || mldsa44_pk_hash == [0; 32]
            {
                return None;
            }
            let entry = BondedWorkerEntry {
                miner_pk,
                miner_id,
                mldsa44_pk_hash,
                active_since_era,
                bond,
            };
            if workers.insert(miner_id, entry).is_some() {
                return None;
            }
        }
        r.end()?;
        Some(Self {
            era_length_blocks,
            genesis_era,
            min_bond,
            workers,
        })
    }
}
