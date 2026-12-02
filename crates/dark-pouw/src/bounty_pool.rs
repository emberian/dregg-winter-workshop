// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Encrypted Inference Bounty Escrow Pool (`BountyPool`) coupled to live Dark-PoUW chain consensus.
//!
//! Clients/custodians post encrypted `PTQ1_0` inference jobs (either 5-plane Matrix-LWE `Q5` or
//! 1-plane exact `M31` `LPN-PoUW`) with escrowed bounty rewards and expiry heights.
//!
//! Miners post a slashable bond, pick the highest `reward / mining_macs` open job, mine a block
//! whose `BlockTemplate::tx_root` commits `(job_id, payload_digest, timestamp_ms)` under the chain's
//! ASERT-required difficulty target, and submit the block together with the pre-decrypt settlement
//! artifact. Escrow pays out **only** when **both**:
//! 1. `verify_ptq1_block` / `verify_lpn_block` passes (parent hash, height, ASERT `required_target`,
//!    `PTQ1_0` Merkle root, full block rank >= 127, 12 off-diagonal `32 x 32` ranks >= 24, and
//!    `16 x 16` Kronecker unfolding rank >= 12), AND
//! 2. Pre-decrypt settlement (`settle_q5_lift -> Settled<Vec<i64>>` or `LpnSettleKey::settle -> SettledLpn`)
//!    passes across all probes.
//!
//! Any invalid block proof or forged GEMM output is rejected before decryption, slashes the
//! submitting miner's bond, leaves escrow unspent, and leaves the chain tip untouched.

use crate::bonsai_ternary_pouw::{settle_q5_lift, IntWeight};
use crate::chain::{
    lpn_block_hash, ptq1_block_hash, verify_lpn_block, verify_ptq1_block, BlockTemplate, ChainState, LpnBlock,
    Ptq1Block,
};
use crate::field::Prime;
use crate::lpn_mask::{LpnReject, LpnSettleKey, ProbePartial, SettledLpn};
use crate::pouw::{DigestMode, Dims};
use crate::proof_freivalds::Settled;
use crate::weight_binding::RegisteredPtq1Weight;
use crate::xof::{ds, Digest, Ts};
use std::collections::HashMap;

/// Cryptographic scheme and shape of a posted encrypted inference bounty job.
#[derive(Clone, Debug)]
pub enum BountyKind {
    /// Multi-plane (typically 5-plane `Q5`) Matrix-LWE over a registered `PTQ1_0` weight.
    Mlwe5Ptq1 {
        weight: RegisteredPtq1Weight,
        dims: Dims,
        t_tok: usize,
        primes: Vec<Prime>,
        dm: DigestMode,
    },
    /// Single-plane exact `M31` `LPN-PoUW` over a registered `PTQ1_0` weight.
    LpnM31Ptq1 {
        weight: RegisteredPtq1Weight,
        dims: Dims,
        t_tok: usize,
        dm: DigestMode,
    },
}

impl BountyKind {
    /// Total padded mining MACs across all planes (`planes * M * K * N`), used to rank jobs by `reward / macs`.
    pub fn mining_macs(&self) -> u64 {
        match self {
            BountyKind::Mlwe5Ptq1 { dims, primes, .. } => {
                (primes.len() as u64)
                    .saturating_mul(dims.m as u64)
                    .saturating_mul(dims.k as u64)
                    .saturating_mul(dims.n as u64)
            }
            BountyKind::LpnM31Ptq1 { dims, .. } => (dims.m as u64)
                .saturating_mul(dims.k as u64)
                .saturating_mul(dims.n as u64),
        }
    }

    pub fn useful_macs(&self) -> u64 {
        match self {
            BountyKind::Mlwe5Ptq1 { dims, t_tok, .. } | BountyKind::LpnM31Ptq1 { dims, t_tok, .. } => {
                (*t_tok as u64).saturating_mul(dims.k as u64).saturating_mul(dims.n as u64)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JobStatus {
    Open,
    Settled {
        miner: Digest,
        block_hash: Digest,
        settled_height: u64,
    },
    Expired,
}

#[derive(Clone, Debug)]
pub struct BountyJob {
    pub job_id: u64,
    pub client: Digest,
    pub kind: BountyKind,
    pub reward: u64,
    pub posted_height: u64,
    pub expiry_height: u64,
    pub mining_macs: u64,
    /// Digest binding the job to the encrypted activation payload (`B_c` or `MaskedMsg` batch).
    pub payload_digest: Digest,
    pub status: JobStatus,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PoolError {
    InsufficientBalance { account: Digest, need: u64, have: u64 },
    InsufficientBond { miner: Digest, need: u64, have: u64 },
    InvalidExpiry { expiry: u64, current_height: u64 },
    ZeroReward,
    JobNotFound(u64),
    JobNotOpen(u64),
    JobExpired { job_id: u64, height: u64, expiry: u64 },
    KindMismatch,
    TxRootMismatch,
    TimestampRegression { prev: u64, got: u64 },
    InvalidBlock { slashed: u64 },
    SettlementRejected { slashed: u64, detail: String },
}

/// Deterministic `tx_root` committing a settled bounty job batch and block timestamp into `BlockTemplate::sigma`.
pub fn commit_job_tx_root(job_id: u64, payload_digest: &Digest, timestamp_ms: u64) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/bounty-tx-root/v1")
        .absorb_u64(job_id)
        .absorb(payload_digest)
        .absorb_u64(timestamp_ms);
    h.digest()
}

/// Digest of a centered `Q5` ciphertext payload `B_c` for binding a `Mlwe5Ptq1` bounty job.
pub fn payload_digest_mlwe5(b_c: &[i64], t_tok: usize, k: usize) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/payload-mlwe5/v1")
        .absorb_u64(t_tok as u64)
        .absorb_u64(k as u64);
    for &v in b_c {
        h.absorb(&v.to_le_bytes());
    }
    h.digest()
}

/// Digest of a 3-custodian `LPN-PoUW` masked call for binding an `LpnM31Ptq1` bounty job.
pub fn payload_digest_lpn(call: &Digest, batches: [u64; 3], t_tok: usize, k: usize) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/payload-lpn/v1")
        .absorb(call)
        .absorb_u64(batches[0])
        .absorb_u64(batches[1])
        .absorb_u64(batches[2])
        .absorb_u64(t_tok as u64)
        .absorb_u64(k as u64);
    h.digest()
}

/// Receipt emitted on a valid block + pre-decrypt settlement payout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PayoutReceipt {
    pub job_id: u64,
    pub height: u64,
    pub block_hash: Digest,
    pub miner: Digest,
    pub bounty_paid: u64,
    pub block_subsidy_paid: u64,
    pub next_target: u64,
}

/// Bounty escrow pool + live ASERT chain state + bond slashing ledger.
pub struct BountyPool {
    pub chain: ChainState,
    pub block_subsidy: u64,
    pub min_miner_bond: u64,
    pub slash_amount: u64,
    next_job_id: u64,
    jobs: Vec<BountyJob>,
    balances: HashMap<Digest, u64>,
    bonds: HashMap<Digest, u64>,
    escrowed: u64,
    slashed_burn: u64,
    minted_subsidy: u64,
    initial_supply: u64,
    pub slash_events: u64,
    pub settled_count: u64,
}

impl BountyPool {
    pub fn new(chain: ChainState, block_subsidy: u64, min_miner_bond: u64, slash_amount: u64) -> Self {
        assert!(slash_amount <= min_miner_bond, "slash_amount must not exceed min_miner_bond");
        Self {
            chain,
            block_subsidy,
            min_miner_bond,
            slash_amount,
            next_job_id: 1,
            jobs: Vec::new(),
            balances: HashMap::new(),
            bonds: HashMap::new(),
            escrowed: 0,
            slashed_burn: 0,
            minted_subsidy: 0,
            initial_supply: 0,
            slash_events: 0,
            settled_count: 0,
        }
    }

    /// Mint genesis balance to an account (client or miner).
    pub fn credit(&mut self, account: Digest, amount: u64) {
        *self.balances.entry(account).or_insert(0) += amount;
        self.initial_supply += amount;
    }

    /// Lock `amount` from `miner`'s spendable balance into their slashable bond.
    pub fn deposit_bond(&mut self, miner: Digest, amount: u64) -> Result<(), PoolError> {
        let bal = self.balances.get(&miner).copied().unwrap_or(0);
        if bal < amount {
            return Err(PoolError::InsufficientBalance { account: miner, need: amount, have: bal });
        }
        *self.balances.entry(miner).or_insert(0) -= amount;
        *self.bonds.entry(miner).or_insert(0) += amount;
        Ok(())
    }

    pub fn balance(&self, account: &Digest) -> u64 {
        self.balances.get(account).copied().unwrap_or(0)
    }

    pub fn bond(&self, miner: &Digest) -> u64 {
        self.bonds.get(miner).copied().unwrap_or(0)
    }

    pub fn escrowed_total(&self) -> u64 {
        self.escrowed
    }

    pub fn slashed_total(&self) -> u64 {
        self.slashed_burn
    }

    /// Exact token conservation check: `sum(balances) + sum(bonds) + escrowed + slashed_burn == initial_supply + minted_subsidy`.
    pub fn conservation_holds(&self) -> bool {
        let sum_bal: u128 = self.balances.values().map(|&v| v as u128).sum();
        let sum_bond: u128 = self.bonds.values().map(|&v| v as u128).sum();
        sum_bal + sum_bond + self.escrowed as u128 + self.slashed_burn as u128
            == self.initial_supply as u128 + self.minted_subsidy as u128
    }

    /// Post an encrypted `PTQ1_0` inference job, debiting `reward` from `client` into escrow.
    pub fn post_job(
        &mut self,
        client: Digest,
        kind: BountyKind,
        reward: u64,
        expiry_height: u64,
        payload_digest: Digest,
    ) -> Result<u64, PoolError> {
        if reward == 0 {
            return Err(PoolError::ZeroReward);
        }
        let current_height = self.chain.next_height();
        if expiry_height <= current_height {
            return Err(PoolError::InvalidExpiry { expiry: expiry_height, current_height });
        }
        let bal = self.balance(&client);
        if bal < reward {
            return Err(PoolError::InsufficientBalance { account: client, need: reward, have: bal });
        }
        *self.balances.entry(client).or_insert(0) -= reward;
        self.escrowed += reward;
        let mining_macs = kind.mining_macs().max(1);
        let job_id = self.next_job_id;
        self.next_job_id += 1;
        self.jobs.push(BountyJob {
            job_id,
            client,
            kind,
            reward,
            posted_height: current_height,
            expiry_height,
            mining_macs,
            payload_digest,
            status: JobStatus::Open,
        });
        Ok(job_id)
    }

    pub fn job(&self, job_id: u64) -> Option<&BountyJob> {
        self.jobs.iter().find(|j| j.job_id == job_id)
    }

    /// Expire all `Open` jobs with `expiry_height <= current_height` and refund their escrowed rewards to clients.
    pub fn expire_jobs(&mut self) -> usize {
        let h = self.chain.next_height();
        let mut count = 0usize;
        for job in &mut self.jobs {
            if job.status == JobStatus::Open && job.expiry_height <= h {
                job.status = JobStatus::Expired;
                self.escrowed -= job.reward;
                *self.balances.entry(job.client).or_insert(0) += job.reward;
                count += 1;
            }
        }
        count
    }

    /// Select the `Open`, non-expired job with the highest `reward / mining_macs` ratio
    /// (exact cross-multiplied integer comparison, deterministic tie-break by smallest `job_id`).
    pub fn select_best_job(&self) -> Option<&BountyJob> {
        let h = self.chain.next_height();
        self.jobs
            .iter()
            .filter(|j| j.status == JobStatus::Open && j.expiry_height > h)
            .max_by(|a, b| {
                let lhs = (a.reward as u128) * (b.mining_macs as u128);
                let rhs = (b.reward as u128) * (a.mining_macs as u128);
                lhs.cmp(&rhs).then_with(|| b.job_id.cmp(&a.job_id))
            })
    }

    /// Build the canonical `BlockTemplate` for mining `job_id` at `timestamp_ms`.
    pub fn template_for_job(&self, job_id: u64, miner: Digest, timestamp_ms: u64) -> Result<BlockTemplate, PoolError> {
        let job = self.job(job_id).ok_or(PoolError::JobNotFound(job_id))?;
        let tx_root = commit_job_tx_root(job.job_id, &job.payload_digest, timestamp_ms);
        Ok(self.chain.next_template(miner, tx_root))
    }

    fn check_bond(&self, miner: Digest) -> Result<(), PoolError> {
        let have = self.bond(&miner);
        if have < self.min_miner_bond {
            return Err(PoolError::InsufficientBond { miner, need: self.min_miner_bond, have });
        }
        Ok(())
    }

    fn slash_miner(&mut self, miner: Digest) -> u64 {
        let bond = self.bonds.entry(miner).or_insert(0);
        let penalty = (*bond).min(self.slash_amount);
        *bond -= penalty;
        self.slashed_burn += penalty;
        self.slash_events += 1;
        penalty
    }

    /// Submit a mined 5-plane MLWE `PTQ1_0` block together with the pre-decrypt quotient lift `(y5, z)`.
    /// Pays out bounty + subsidy and returns `Settled<Vec<i64>>` ONLY when BOTH `verify_ptq1_block` AND
    /// `settle_q5_lift` pass; otherwise slashes the miner's bond and blocks decryption!
    #[allow(clippy::too_many_arguments)]
    pub fn submit_and_settle_mlwe5(
        &mut self,
        job_id: u64,
        block: &Ptq1Block,
        b_c: &[i64],
        w: &IntWeight,
        y5: &[i64],
        z: &[i32],
    ) -> Result<(PayoutReceipt, Settled<Vec<i64>>), PoolError> {
        let miner = block.template.coinbase;
        self.check_bond(miner)?;
        if self.chain.tip_height.is_some() && block.timestamp_ms < self.chain.tip_time_ms {
            return Err(PoolError::TimestampRegression { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let next_h = self.chain.next_height();
        let req_target = self.chain.required_target();
        let idx = self.jobs.iter().position(|j| j.job_id == job_id).ok_or(PoolError::JobNotFound(job_id))?;
        if self.jobs[idx].status != JobStatus::Open {
            return Err(PoolError::JobNotOpen(job_id));
        }
        if self.jobs[idx].expiry_height <= next_h {
            return Err(PoolError::JobExpired { job_id, height: next_h, expiry: self.jobs[idx].expiry_height });
        }
        let expected_tx_root = commit_job_tx_root(job_id, &self.jobs[idx].payload_digest, block.timestamp_ms);
        if block.template.tx_root != expected_tx_root {
            return Err(PoolError::TxRootMismatch);
        }
        let (weight_rec, dims, t_tok, primes, dm) = match &self.jobs[idx].kind {
            BountyKind::Mlwe5Ptq1 { weight, dims, t_tok, primes, dm } => {
                (weight.clone(), *dims, *t_tok, primes.clone(), *dm)
            }
            _ => return Err(PoolError::KindMismatch),
        };
        // Gate 1: Full PTQ1_0 block consensus verification (parent, height, ASERT target, root, full/off-diag/Kronecker rank).
        if !verify_ptq1_block(
            &self.chain.tip_hash,
            self.chain.tip_height,
            req_target,
            block,
            &dims,
            &primes,
            dm,
            &weight_rec,
        ) {
            let slashed = self.slash_miner(miner);
            return Err(PoolError::InvalidBlock { slashed });
        }
        // Gate 2: Pre-decrypt integer GEMM lift settlement (`B_c * W = Y5 + Q5 * Z` over p61 and M61).
        let Some(settled) = settle_q5_lift(b_c, w, y5, z, t_tok, &block.root) else {
            let slashed = self.slash_miner(miner);
            return Err(PoolError::SettlementRejected {
                slashed,
                detail: "Q5 lift Freivalds settlement rejected forged output before decryption".into(),
            });
        };
        // Both gates passed: release escrow + block subsidy and advance ASERT chain tip!
        let bhash = ptq1_block_hash(block);
        let reward = self.jobs[idx].reward;
        self.jobs[idx].status = JobStatus::Settled { miner, block_hash: bhash, settled_height: next_h };
        self.escrowed -= reward;
        self.minted_subsidy += self.block_subsidy;
        *self.balances.entry(miner).or_insert(0) += reward + self.block_subsidy;
        self.chain.advance(bhash, next_h, block.timestamp_ms);
        self.settled_count += 1;
        Ok((
            PayoutReceipt {
                job_id,
                height: next_h,
                block_hash: bhash,
                miner,
                bounty_paid: reward,
                block_subsidy_paid: self.block_subsidy,
                next_target: self.chain.required_target(),
            },
            settled,
        ))
    }

    /// Submit a mined single-plane exact `LPN-PoUW` block together with the denoised `Y` and the three
    /// custodians' pair-coheld probe partials. Pays out bounty + subsidy and returns `SettledLpn` ONLY when
    /// BOTH `verify_lpn_block` AND `settle_key.settle` pass; otherwise slashes the miner's bond!
    pub fn submit_and_settle_lpn(
        &mut self,
        job_id: u64,
        block: &LpnBlock,
        settle_key: &LpnSettleKey,
        partials: [&ProbePartial; 3],
        y: Vec<u32>,
    ) -> Result<(PayoutReceipt, SettledLpn), PoolError> {
        let miner = block.template.coinbase;
        self.check_bond(miner)?;
        if self.chain.tip_height.is_some() && block.timestamp_ms < self.chain.tip_time_ms {
            return Err(PoolError::TimestampRegression { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let next_h = self.chain.next_height();
        let req_target = self.chain.required_target();
        let idx = self.jobs.iter().position(|j| j.job_id == job_id).ok_or(PoolError::JobNotFound(job_id))?;
        if self.jobs[idx].status != JobStatus::Open {
            return Err(PoolError::JobNotOpen(job_id));
        }
        if self.jobs[idx].expiry_height <= next_h {
            return Err(PoolError::JobExpired { job_id, height: next_h, expiry: self.jobs[idx].expiry_height });
        }
        let expected_tx_root = commit_job_tx_root(job_id, &self.jobs[idx].payload_digest, block.timestamp_ms);
        if block.template.tx_root != expected_tx_root {
            return Err(PoolError::TxRootMismatch);
        }
        let (weight_rec, dims, t_tok, dm) = match &self.jobs[idx].kind {
            BountyKind::LpnM31Ptq1 { weight, dims, t_tok, dm } => (weight.clone(), *dims, *t_tok, *dm),
            _ => return Err(PoolError::KindMismatch),
        };
        // Gate 1: Full LPN-PoUW block consensus verification (parent, height, ASERT target, a_root, PTQ1_0 root, GF(M31) admissibility).
        if !verify_lpn_block(
            &self.chain.tip_hash,
            self.chain.tip_height,
            req_target,
            block,
            &dims,
            dm,
            &weight_rec,
        ) {
            let slashed = self.slash_miner(miner);
            return Err(PoolError::InvalidBlock { slashed });
        }
        // Gate 2: Pair-coheld 3-custodian LPN settlement BEFORE Custodian 0 sees masked Y.
        let settled = match settle_key.settle(partials, y, t_tok) {
            Ok(s) => s,
            Err(e) => {
                let slashed = self.slash_miner(miner);
                return Err(PoolError::SettlementRejected {
                    slashed,
                    detail: format!("pair-coheld LPN settlement rejected: {:?}", e as LpnReject),
                });
            }
        };
        // Both gates passed: release escrow + block subsidy and advance ASERT chain tip!
        let bhash = lpn_block_hash(block);
        let reward = self.jobs[idx].reward;
        self.jobs[idx].status = JobStatus::Settled { miner, block_hash: bhash, settled_height: next_h };
        self.escrowed -= reward;
        self.minted_subsidy += self.block_subsidy;
        *self.balances.entry(miner).or_insert(0) += reward + self.block_subsidy;
        self.chain.advance(bhash, next_h, block.timestamp_ms);
        self.settled_count += 1;
        Ok((
            PayoutReceipt {
                job_id,
                height: next_h,
                block_hash: bhash,
                miner,
                bounty_paid: reward,
                block_subsidy_paid: self.block_subsidy,
                next_target: self.chain.required_target(),
            },
            settled,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_ternary_pouw::IntWeight;
    use crate::chain::{mine_block_lpn_cpu, AsertParams};
    use crate::lpn_mask::{
        reconstruct, share_input, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint,
    };
    use crate::lpn_pouw::{add31, LpnJob};
    use crate::vulkan_miner::{Ptq1Weight, TILE};
    use crate::weight_binding::Ptq1WeightTree;
    use crate::xof::SeedSource;
    use std::sync::Arc;

    fn test_weight(k: usize, n: usize, seed: u64) -> (Arc<IntWeight>, Ptq1Weight, Ptq1WeightTree) {
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales = vec![0.01f32; n * k / TILE];
        let iw = Arc::new(IntWeight::from_ternary("pool_test", &codes, &scales, n, k, 10));
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        let wtree = Ptq1WeightTree::commit(&ptq);
        (iw, ptq, wtree)
    }

    #[test]
    fn bounty_pool_selection_settlement_slashing_expiry_and_conservation() {
        let (k, n) = (256usize, 128usize);
        let (iw, ptq, wtree) = test_weight(k, n, 0xabcd_ef01);
        let seeds = SeedSource::FixedForBenchmark(b"bounty-pool-test");
        let params = LpnParams { k, n1: 32, t: 24 };
        let pubm = LpnPublic::generate(params, &seeds.draw(b"L"));
        let hint = LpnWeightHint::precompute(&pubm, iw.clone()).unwrap();
        let custs: [LpnCustodian; 3] = std::array::from_fn(|p| LpnCustodian::new(p, &seeds));

        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 4, 0, asert);
        let mut pool = BountyPool::new(chain, 50, 100, 40);

        let client = [0xC1; 32];
        let honest_miner = [0xA1; 32];
        let bad_miner = [0xBA; 32];
        pool.credit(client, 1_000);
        pool.credit(honest_miner, 200);
        pool.credit(bad_miner, 200);
        pool.deposit_bond(honest_miner, 150).unwrap();
        pool.deposit_bond(bad_miner, 150).unwrap();
        assert!(pool.conservation_holds());

        // Post two jobs: job 1 has lower reward/MAC, job 2 has higher reward/MAC, job 3 expires at height 1.
        let t_tok = 16usize;
        let d = Dims { m: 16, k, n, r: 128 };
        let x: Vec<i8> = (0..t_tok * k).map(|idx| (((idx * 17 + 3) % 201) as i32 - 100) as i8).collect();
        let shared = share_input(&x, &seeds);
        let mut msgs = Vec::new();
        let mut corrs = Vec::new();
        for c in 0..3 {
            let off = custs[c].offline(&pubm, &hint, t_tok).unwrap();
            let (m, corr) = off.mask(&shared.call, &shared.shares[c]);
            msgs.push(m);
            corrs.push(corr);
        }
        let batches = [msgs[0].batch, msgs[1].batch, msgs[2].batch];
        let p_dig = payload_digest_lpn(&shared.call, batches, t_tok, k);

        let j_low = pool
            .post_job(
                client,
                BountyKind::LpnM31Ptq1 { weight: wtree.record.clone(), dims: d, t_tok, dm: DigestMode::TurboShake256 },
                100,
                10,
                p_dig,
            )
            .unwrap();
        let j_high = pool
            .post_job(
                client,
                BountyKind::LpnM31Ptq1 { weight: wtree.record.clone(), dims: d, t_tok, dm: DigestMode::TurboShake256 },
                250,
                10,
                p_dig,
            )
            .unwrap();
        let j_exp = pool
            .post_job(
                client,
                BountyKind::LpnM31Ptq1 { weight: wtree.record.clone(), dims: d, t_tok, dm: DigestMode::TurboShake256 },
                50,
                1,
                p_dig,
            )
            .unwrap();
        assert_eq!(pool.select_best_job().unwrap().job_id, j_high);
        assert!(j_low != j_high && j_exp != j_high);

        // #tooth 1: Adversarial miner submits a valid block with FORGED Y (1 entry +1) -> rejected before decrypt & slashed!
        let lpn_job = LpnJob::commit_from_msgs([&msgs[0], &msgs[1], &msgs[2]], t_tok, &wtree.record).unwrap();
        let bad_tmpl = pool.template_for_job(j_high, bad_miner, 1_000).unwrap();
        let bad_mined = mine_block_lpn_cpu(&bad_tmpl, 1_000, &lpn_job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256);
        let settle_key_bad = LpnSettleKey::generate(&hint, &seeds);
        let partials_bad: [_; 3] = std::array::from_fn(|c| settle_key_bad.partial(&msgs[c]).unwrap());
        let mut forged_y = bad_mined.y_denoised.clone();
        forged_y[0] = add31(forged_y[0], 1);
        let err = pool.submit_and_settle_lpn(
            j_high,
            &bad_mined.block,
            &settle_key_bad,
            [&partials_bad[0], &partials_bad[1], &partials_bad[2]],
            forged_y,
        );
        assert!(matches!(err, Err(PoolError::SettlementRejected { slashed: 40, .. })));
        assert_eq!(pool.bond(&bad_miner), 110);
        assert_eq!(pool.slashed_total(), 40);
        assert_eq!(pool.job(j_high).unwrap().status, JobStatus::Open, "escrow must NOT pay out on forged Y");
        assert!(settle_key_bad.is_retired(), "rejected settle key must retire");
        assert!(pool.conservation_holds());

        // #tooth 2: Adversarial miner tampers with the block's winning tile -> rejected & slashed before settlement!
        let mut bad_block = bad_mined.block.clone();
        bad_block.proof.m_sub[0] = add31(bad_block.proof.m_sub[0], 1);
        let settle_key_ok = LpnSettleKey::generate(&hint, &seeds);
        let partials_ok: [_; 3] = std::array::from_fn(|c| settle_key_ok.partial(&msgs[c]).unwrap());
        let err2 = pool.submit_and_settle_lpn(
            j_high,
            &bad_block,
            &settle_key_ok,
            [&partials_ok[0], &partials_ok[1], &partials_ok[2]],
            bad_mined.y_denoised.clone(),
        );
        assert!(matches!(err2, Err(PoolError::InvalidBlock { slashed: 40 })));
        assert_eq!(pool.bond(&bad_miner), 70);
        assert_eq!(pool.slashed_total(), 80);
        assert!(pool.conservation_holds());

        // Honest miner mines & settles j_high cleanly -> escrow pays out + exact reconstruction!
        let hon_tmpl = pool.template_for_job(j_high, honest_miner, 1_000).unwrap();
        let hon_mined = mine_block_lpn_cpu(&hon_tmpl, 1_000, &lpn_job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256);
        let (receipt, settled) = pool
            .submit_and_settle_lpn(
                j_high,
                &hon_mined.block,
                &settle_key_ok,
                [&partials_ok[0], &partials_ok[1], &partials_ok[2]],
                hon_mined.y_denoised,
            )
            .unwrap();
        assert_eq!(receipt.bounty_paid, 250);
        assert_eq!(receipt.block_subsidy_paid, 50);
        assert_eq!(pool.balance(&honest_miner), 50 + 250 + 50); // 50 unbonded + 250 bounty + 50 subsidy
        assert!(pool.conservation_holds());

        // Unmask & verify exact integer output X * W!
        let [c0, c1, c2] = corrs.try_into().ok().unwrap();
        let got = reconstruct([&c0.unmask(&settled).unwrap(), &c1.unmask(&settled).unwrap(), &c2.unmask(&settled).unwrap()]);
        for row in 0..t_tok {
            for col in 0..n {
                let mut want = 0i64;
                for kk in 0..k {
                    want += x[row * k + kk] as i64 * iw.w[kk * n + col] as i64;
                }
                assert_eq!(got[row * n + col], want);
            }
        }

        // Expire j_exp at height 1 and confirm refund + conservation!
        assert_eq!(pool.expire_jobs(), 1);
        assert_eq!(pool.job(j_exp).unwrap().status, JobStatus::Expired);
        assert_eq!(pool.balance(&client), 1_000 - 100 - 250);
        assert!(pool.conservation_holds());
    }
}
