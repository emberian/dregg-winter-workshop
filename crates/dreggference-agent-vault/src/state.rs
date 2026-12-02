// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Fixed-layout on-chain PDA state (`AgentVaultConfig`) for `dreggference-agent-vault`.

use alloc::vec::Vec;

/// Account discriminator magic bytes (`AGTVLT01`).
pub const VAULT_MAGIC: [u8; 8] = *b"AGTVLT01";
/// Account schema version.
pub const VAULT_VERSION: u8 = 1;
/// Canonical PDA seed prefix: `[VAULT_SEED_PREFIX, owner, vault_seed.to_le_bytes()]`.
pub const VAULT_SEED_PREFIX: &[u8] = b"agent-vault";

/// Maximum distinct portfolio assets tracked by a vault.
pub const MAX_ASSETS: usize = 8;
/// Maximum owner-pinned liquidity pools per vault.
pub const MAX_PINNED_POOLS: usize = 16;
/// Maximum linear risk polytope rows (`A_i · x' <= b_i`) per vault.
pub const MAX_POLYTOPE_ROWS: usize = 16;
/// Basis-point denominator (`10_000 = 100%`).
pub const BPS_DENOM: u64 = 10_000;
/// Fixed-point oracle reference price scale (`1_000_000` atomic units per 1.0 unit).
pub const PRICE_SCALE: u128 = 1_000_000;

/// Single pinned pool entry: `32 + 1 + 1 + 2 = 36` bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PinnedPoolEntry {
    pub pool_id: [u8; 32],
    pub in_asset: u8,
    pub out_asset: u8,
    pub max_slippage_bps: u16,
}

impl PinnedPoolEntry {
    pub const LEN: usize = 36;

    pub fn write_to(&self, dst: &mut [u8]) {
        dst[0..32].copy_from_slice(&self.pool_id);
        dst[32] = self.in_asset;
        dst[33] = self.out_asset;
        dst[34..36].copy_from_slice(&self.max_slippage_bps.to_le_bytes());
    }

    pub fn read_from(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN {
            return None;
        }
        let mut pool_id = [0u8; 32];
        pool_id.copy_from_slice(&src[0..32]);
        Some(Self {
            pool_id,
            in_asset: src[32],
            out_asset: src[33],
            max_slippage_bps: u16::from_le_bytes([src[34], src[35]]),
        })
    }
}

/// Single linear risk polytope constraint row: `sum_j coeffs[j] * x'[j] <= rhs`.
/// Encoded size: `8 * 8 + 16 = 80` bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PolytopeRowEntry {
    pub coeffs: [i64; MAX_ASSETS],
    pub rhs: i128,
}

impl PolytopeRowEntry {
    pub const LEN: usize = MAX_ASSETS * 8 + 16;

    pub const fn new(coeffs: [i64; MAX_ASSETS], rhs: i128) -> Self {
        Self { coeffs, rhs }
    }

    pub fn write_to(&self, dst: &mut [u8]) {
        for (j, c) in self.coeffs.iter().enumerate() {
            dst[j * 8..(j + 1) * 8].copy_from_slice(&c.to_le_bytes());
        }
        dst[64..80].copy_from_slice(&self.rhs.to_le_bytes());
    }

    pub fn read_from(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN {
            return None;
        }
        let mut coeffs = [0i64; MAX_ASSETS];
        for (j, slot) in coeffs.iter_mut().enumerate() {
            let mut b = [0u8; 8];
            b.copy_from_slice(&src[j * 8..(j + 1) * 8]);
            *slot = i64::from_le_bytes(b);
        }
        let mut rb = [0u8; 16];
        rb.copy_from_slice(&src[64..80]);
        Some(Self {
            coeffs,
            rhs: i128::from_le_bytes(rb),
        })
    }
}

/// On-chain PDA configuration and risk state for an AI agent vault.
///
/// The in-memory `Vec`s keep SBF stack frames tiny (`< 512` bytes, well below
/// the 4096-byte Solana SBF stack frame limit), while the serialized account
/// layout is strictly fixed at [`Self::LEN`] (`2064`) bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentVaultConfig {
    pub version: u8,
    pub bump: u8,
    pub paused: u8,
    pub num_assets: u8,
    pub num_pools: u8,
    pub num_polytope_rows: u8,
    pub max_drawdown_bps: u16,
    pub vault_seed: u64,
    pub owner: [u8; 32],
    pub broker_signer: [u8; 32],
    pub high_water_mark_usd: u64,
    pub epoch_spend_cap: u64,
    pub epoch_spent: u64,
    pub last_epoch: u64,
    pub nonce: u64,
    pub policy_version: u64,
    pub last_slot: u64,
    pub pinned_pools: Vec<PinnedPoolEntry>,
    pub risk_polytope: Vec<PolytopeRowEntry>,
    pub tracked_balances: [u64; MAX_ASSETS],
}

impl AgentVaultConfig {
    /// Exact fixed on-chain account byte size (`2064` bytes).
    pub const LEN: usize = 8  // magic
        + 1  // version
        + 1  // bump
        + 1  // paused
        + 1  // num_assets
        + 1  // num_pools
        + 1  // num_polytope_rows
        + 2  // max_drawdown_bps
        + 8  // vault_seed
        + 32 // owner
        + 32 // broker_signer
        + 8  // high_water_mark_usd
        + 8  // epoch_spend_cap
        + 8  // epoch_spent
        + 8  // last_epoch
        + 8  // nonce
        + 8  // policy_version
        + 8  // last_slot
        + MAX_PINNED_POOLS * PinnedPoolEntry::LEN
        + MAX_POLYTOPE_ROWS * PolytopeRowEntry::LEN
        + MAX_ASSETS * 8;

    pub fn encode(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() < Self::LEN
            || self.pinned_pools.len() > MAX_PINNED_POOLS
            || self.risk_polytope.len() > MAX_POLYTOPE_ROWS
        {
            return None;
        }
        let mut o = 0usize;
        dst[o..o + 8].copy_from_slice(&VAULT_MAGIC);
        o += 8;
        dst[o] = self.version;
        o += 1;
        dst[o] = self.bump;
        o += 1;
        dst[o] = self.paused;
        o += 1;
        dst[o] = self.num_assets;
        o += 1;
        dst[o] = self.pinned_pools.len() as u8;
        o += 1;
        dst[o] = self.risk_polytope.len() as u8;
        o += 1;
        dst[o..o + 2].copy_from_slice(&self.max_drawdown_bps.to_le_bytes());
        o += 2;
        dst[o..o + 8].copy_from_slice(&self.vault_seed.to_le_bytes());
        o += 8;
        dst[o..o + 32].copy_from_slice(&self.owner);
        o += 32;
        dst[o..o + 32].copy_from_slice(&self.broker_signer);
        o += 32;
        dst[o..o + 8].copy_from_slice(&self.high_water_mark_usd.to_le_bytes());
        o += 8;
        dst[o..o + 8].copy_from_slice(&self.epoch_spend_cap.to_le_bytes());
        o += 8;
        dst[o..o + 8].copy_from_slice(&self.epoch_spent.to_le_bytes());
        o += 8;
        dst[o..o + 8].copy_from_slice(&self.last_epoch.to_le_bytes());
        o += 8;
        dst[o..o + 8].copy_from_slice(&self.nonce.to_le_bytes());
        o += 8;
        dst[o..o + 8].copy_from_slice(&self.policy_version.to_le_bytes());
        o += 8;
        dst[o..o + 8].copy_from_slice(&self.last_slot.to_le_bytes());
        o += 8;

        for i in 0..MAX_PINNED_POOLS {
            let slot = &mut dst[o..o + PinnedPoolEntry::LEN];
            if let Some(pool) = self.pinned_pools.get(i) {
                pool.write_to(slot);
            } else {
                slot.fill(0);
            }
            o += PinnedPoolEntry::LEN;
        }
        for i in 0..MAX_POLYTOPE_ROWS {
            let slot = &mut dst[o..o + PolytopeRowEntry::LEN];
            if let Some(row) = self.risk_polytope.get(i) {
                row.write_to(slot);
            } else {
                slot.fill(0);
            }
            o += PolytopeRowEntry::LEN;
        }
        for bal in &self.tracked_balances {
            dst[o..o + 8].copy_from_slice(&bal.to_le_bytes());
            o += 8;
        }
        debug_assert_eq!(o, Self::LEN);
        Some(())
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() < Self::LEN {
            return None;
        }
        if src[0..8] != VAULT_MAGIC {
            return None;
        }
        let mut o = 8usize;
        let version = src[o];
        o += 1;
        if version != VAULT_VERSION {
            return None;
        }
        let bump = src[o];
        o += 1;
        let paused = src[o];
        o += 1;
        let num_assets = src[o];
        o += 1;
        let num_pools = src[o];
        o += 1;
        let num_polytope_rows = src[o];
        o += 1;
        if paused > 1 || !(1..=MAX_ASSETS).contains(&(num_assets as usize))
            || (num_pools as usize) > MAX_PINNED_POOLS
            || (num_polytope_rows as usize) > MAX_POLYTOPE_ROWS
        {
            return None;
        }
        let max_drawdown_bps = u16::from_le_bytes([src[o], src[o + 1]]);
        o += 2;

        let read_u64 = |src: &[u8], o: &mut usize| -> u64 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&src[*o..*o + 8]);
            *o += 8;
            u64::from_le_bytes(b)
        };
        let read_32 = |src: &[u8], o: &mut usize| -> [u8; 32] {
            let mut b = [0u8; 32];
            b.copy_from_slice(&src[*o..*o + 32]);
            *o += 32;
            b
        };

        let vault_seed = read_u64(src, &mut o);
        let owner = read_32(src, &mut o);
        let broker_signer = read_32(src, &mut o);
        let high_water_mark_usd = read_u64(src, &mut o);
        let epoch_spend_cap = read_u64(src, &mut o);
        let epoch_spent = read_u64(src, &mut o);
        let last_epoch = read_u64(src, &mut o);
        let nonce = read_u64(src, &mut o);
        let policy_version = read_u64(src, &mut o);
        let last_slot = read_u64(src, &mut o);

        let pools_base = o;
        let mut pinned_pools = Vec::with_capacity(num_pools as usize);
        for i in 0..(num_pools as usize) {
            let start = pools_base + i * PinnedPoolEntry::LEN;
            pinned_pools.push(PinnedPoolEntry::read_from(
                &src[start..start + PinnedPoolEntry::LEN],
            )?);
        }
        o += MAX_PINNED_POOLS * PinnedPoolEntry::LEN;

        let rows_base = o;
        let mut risk_polytope = Vec::with_capacity(num_polytope_rows as usize);
        for i in 0..(num_polytope_rows as usize) {
            let start = rows_base + i * PolytopeRowEntry::LEN;
            risk_polytope.push(PolytopeRowEntry::read_from(
                &src[start..start + PolytopeRowEntry::LEN],
            )?);
        }
        o += MAX_POLYTOPE_ROWS * PolytopeRowEntry::LEN;

        let mut tracked_balances = [0u64; MAX_ASSETS];
        for slot in &mut tracked_balances {
            *slot = read_u64(src, &mut o);
        }
        debug_assert_eq!(o, Self::LEN);

        Some(Self {
            version,
            bump,
            paused,
            num_assets,
            num_pools,
            num_polytope_rows,
            max_drawdown_bps,
            vault_seed,
            owner,
            broker_signer,
            high_water_mark_usd,
            epoch_spend_cap,
            epoch_spent,
            last_epoch,
            nonce,
            policy_version,
            last_slot,
            pinned_pools,
            risk_polytope,
            tracked_balances,
        })
    }
}
