// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Post-commit probabilistic audit of batched steps.
//!
//! On the fast path a worker signs one [`BatchAttest`] per batch: two 32-byte roots and no
//! opened rows. After `batches_per_round` batches are committed, an external beacon value (a
//! VRF output or a finalized block hash that did not exist at commit time) seeds the audit:
//! step `i` of batch `b` is opened iff `H(seed, channel, b, matrix_idx, i) mod 10000 <
//! audit_rate_bps`. At `100 bps` one step in a hundred is opened, so verification traffic drops
//! about `100x` against checking every row. An opened row that disagrees with the committed
//! roots yields a [`Conviction`], the arguments of `DISPUTE_CHANNEL_PROJECTION`, which slashes
//! the worker's `$DREGG` bond. `lean/Dreggference/AuditIncentives.lean` proves the exact
//! sampling rate, the `>= audit_rate_bps / 10000` detection bound for any `k >= 1` falsified
//! steps, and the deterrence inequality.

use dreggference_wire::channel::{sha256, Projection};
use thiserror::Error;

use crate::channel::{BatchAttest, ChannelSessionError, ColumnWatcher, Conviction, Evidence};

pub const AUDIT_BPS_DENOM: u64 = 10_000;
pub const AUDIT_DOMAIN: &[u8] = b"DRGCHN/AUDIT/v1";
pub const AUDIT_SEED_DOMAIN: &[u8] = b"DRGCHN/AUDITSEED/v1";

#[derive(Debug, Error)]
pub enum AuditError {
    #[error("audit_rate_bps must be in 1..=10000 and batches_per_round at least 1")]
    BadPolicy,
    #[error("batch attestation is for another channel")]
    WrongChannel,
    #[error("batch_seq must increase strictly")]
    OutOfOrder,
    #[error("batch attestation: {0}")]
    Attestation(ChannelSessionError),
    #[error("opened row does not match the committed batch: {0}")]
    Unbound(&'static str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuditPolicy {
    /// Fraction of steps opened, in basis points (`100` is `1%`).
    pub audit_rate_bps: u16,
    /// Committed batches (`K`) collected before a beacon is requested.
    pub batches_per_round: u32,
}

impl AuditPolicy {
    pub fn new(audit_rate_bps: u16, batches_per_round: u32) -> Result<Self, AuditError> {
        if audit_rate_bps == 0 || u64::from(audit_rate_bps) > AUDIT_BPS_DENOM || batches_per_round == 0 {
            return Err(AuditError::BadPolicy);
        }
        Ok(Self { audit_rate_bps, batches_per_round })
    }
}

/// Is step `step` of batch `(channel, batch_seq, matrix_idx)` opened under `seed`?
///
/// The residue is the first eight hash bytes modulo `10000`; the modulo bias is below `10^-15`.
pub fn step_audited(
    seed: &[u8; 32],
    channel: &[u8; 32],
    batch_seq: u64,
    matrix_idx: u32,
    step: u32,
    audit_rate_bps: u16,
) -> bool {
    let h = sha256(&[
        AUDIT_DOMAIN,
        seed,
        channel,
        &batch_seq.to_le_bytes(),
        &matrix_idx.to_le_bytes(),
        &step.to_le_bytes(),
    ]);
    let residue = u64::from_le_bytes(h[..8].try_into().expect("8")) % AUDIT_BPS_DENOM;
    residue < u64::from(audit_rate_bps)
}

/// The steps of `batch` (of `steps` rows) that `seed` selects.
pub fn sampled_steps(seed: &[u8; 32], batch: &BatchAttest, steps: u32, audit_rate_bps: u16) -> Vec<u32> {
    (0..steps)
        .filter(|&i| step_audited(seed, &batch.channel, batch.batch_seq, batch.matrix_idx, i, audit_rate_bps))
        .collect()
}

/// Binds the beacon to exactly the commitments it audits, so a worker cannot be audited under a
/// seed chosen for a different set of batches.
pub fn audit_seed(beacon: &[u8; 32], channel: &[u8; 32], commits: &[BatchAttest]) -> [u8; 32] {
    let mut digest = Vec::with_capacity(commits.len() * (super::channel::BATCH_ATTEST_MESSAGE_LEN + 64));
    for c in commits {
        digest.extend_from_slice(&c.message());
        digest.extend_from_slice(&c.signature);
    }
    sha256(&[AUDIT_SEED_DOMAIN, beacon, channel, &digest])
}

/// Probability that at least one of `k` falsified steps is opened, at `audit_rate_bps`.
pub fn detection_probability(audit_rate_bps: u16, k: u32) -> f64 {
    1.0 - (1.0 - f64::from(audit_rate_bps) / AUDIT_BPS_DENOM as f64).powi(k as i32)
}

/// One batch selected for audit and the rows to open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditRequest {
    pub attest: BatchAttest,
    pub rows: Vec<u32>,
}

#[derive(Clone, Debug)]
pub struct AuditPlan {
    pub seed: [u8; 32],
    pub requests: Vec<AuditRequest>,
}

impl AuditPlan {
    pub fn rows_requested(&self) -> usize {
        self.requests.iter().map(|r| r.rows.len()).sum()
    }
}

/// Client-side ledger of batches committed since the last audit round.
pub struct AuditLedger {
    policy: AuditPolicy,
    worker: [u8; 32],
    channel: [u8; 32],
    pending: Vec<BatchAttest>,
    last_seq: Option<u64>,
}

impl AuditLedger {
    pub fn new(policy: AuditPolicy, worker: [u8; 32], channel: [u8; 32]) -> Self {
        Self { policy, worker, channel, pending: Vec::new(), last_seq: None }
    }

    pub fn pending(&self) -> &[BatchAttest] {
        &self.pending
    }

    /// Accept a fast-path commitment after checking its signature and ordering.
    pub fn commit(&mut self, attest: BatchAttest) -> Result<(), AuditError> {
        if attest.channel != self.channel {
            return Err(AuditError::WrongChannel);
        }
        if self.last_seq.is_some_and(|s| attest.batch_seq <= s) {
            return Err(AuditError::OutOfOrder);
        }
        attest.verify(&self.worker).map_err(AuditError::Attestation)?;
        self.last_seq = Some(attest.batch_seq);
        self.pending.push(attest);
        Ok(())
    }

    pub fn round_ready(&self) -> bool {
        self.pending.len() >= self.policy.batches_per_round as usize
    }

    /// Close the round: derive the seed from `beacon` and the committed batches, and list the
    /// sampled rows. `steps_of` gives the row count of a batch (`m` of its projection).
    pub fn close_round(&mut self, beacon: &[u8; 32], steps_of: impl Fn(&BatchAttest) -> u32) -> AuditPlan {
        let commits = std::mem::take(&mut self.pending);
        let seed = audit_seed(beacon, &self.channel, &commits);
        let requests = commits
            .into_iter()
            .map(|attest| {
                let rows = sampled_steps(&seed, &attest, steps_of(&attest), self.policy.audit_rate_bps);
                AuditRequest { attest, rows }
            })
            .filter(|r| !r.rows.is_empty())
            .collect();
        AuditPlan { seed, requests }
    }
}

#[derive(Debug)]
pub enum AuditVerdict {
    /// The opened row is consistent with the committed roots and the public weights.
    Clean,
    /// A falsified cell: the arguments of `DISPUTE_CHANNEL_PROJECTION`.
    Convicted(Box<Conviction>),
}

/// Judge one opened row against its batch commitment.
///
/// The opening is `Evidence` carrying the worker's per-receipt attestation, which the worker
/// must supply for any sampled batch. An opening that does not sit under the committed roots, or
/// is for another row, is an error: a worker that signed the roots and cannot open them has
/// defaulted.
pub fn check_opening(
    watcher: &ColumnWatcher,
    worker: &[u8; 32],
    request: &AuditRequest,
    evidence: &Evidence,
) -> Result<AuditVerdict, AuditError> {
    let p: &Projection = evidence.receipt.projection();
    if evidence.channel != request.attest.channel {
        return Err(AuditError::Unbound("channel"));
    }
    if !request.attest.binds(p) {
        return Err(AuditError::Unbound("roots differ from the BatchAttest"));
    }
    if !request.rows.contains(&evidence.row) {
        return Err(AuditError::Unbound("row was not sampled"));
    }
    match watcher.convict(worker, evidence) {
        Ok(conviction) => Ok(AuditVerdict::Convicted(Box::new(conviction))),
        Err(ChannelSessionError::NoFalseCell) => Ok(AuditVerdict::Clean),
        Err(e) => Err(AuditError::Attestation(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::channel::WorkerChannel;
    use dreggference_wire::channel::DisputedReceipt;
    use crate::inference::{bonsai_column, ptj1_dot_q5, PTJ1_Q5};
    use ed25519_dalek::SigningKey;

    const K: usize = 5120;
    const N: usize = 128;

    fn rows(m: usize) -> Vec<u8> {
        let mut out = vec![0u8; m * 5 * K];
        for (i, e) in out.chunks_exact_mut(5).enumerate() {
            let h = sha256(&[b"row", &(i as u64).to_le_bytes()]);
            e[0] = h[0];
            e[1] = h[1] % 8;
        }
        out
    }

    fn honest_y(watcher: &ColumnWatcher, b: &[u8], m: usize) -> Vec<u64> {
        let cols: Vec<_> = (0..N).map(|c| watcher.column(c)).collect();
        (0..m)
            .flat_map(|t| {
                let row = &b[t * 5 * K..(t + 1) * 5 * K];
                cols.iter().map(|col| ptj1_dot_q5(row, col)).collect::<Vec<_>>()
            })
            .collect()
    }

    struct Fixture {
        watcher: ColumnWatcher,
        worker_pk: [u8; 32],
        channel: [u8; 32],
        b: Vec<u8>,
        y: Vec<u64>,
        m: usize,
    }

    fn fixture(m: usize, cheat: Option<(usize, usize)>) -> (Fixture, WorkerChannel) {
        let watcher = ColumnWatcher::new(K as u32, N as u32, bonsai_column::packed_weights()).unwrap();
        let b = rows(m);
        let mut y = honest_y(&watcher, &b, m);
        if let Some((t, c)) = cheat {
            y[t * N + c] = (y[t * N + c] + 1) % PTJ1_Q5 as u64;
        }
        let sk = SigningKey::from_bytes(&[9; 32]);
        let channel = [0xC1; 32];
        let wc = WorkerChannel::new(channel, [7; 32], 1, 1 << 40, sk.clone());
        (
            Fixture { watcher, worker_pk: sk.verifying_key().to_bytes(), channel, b, y, m },
            wc,
        )
    }

    fn evidence(f: &Fixture, wc: &mut WorkerChannel, seq: u64, row: u32) -> Evidence {
        let att = wc.attest(seq, &f.b, f.y.clone(), vec![0; f.y.len()], N, 1_000).unwrap();
        let receipt = DisputedReceipt::Flat { projection: att.projection, fee: att.fee, aux_tag: att.aux_tag };
        Evidence::for_row(f.channel, seq, receipt, att.attestation, &f.b, &f.y, row as usize).unwrap()
    }

    #[test]
    fn sampling_rate_matches_audit_rate_bps() {
        let channel = [3u8; 32];
        for bps in [100u16, 500, 5_000] {
            let total = 200_000u32;
            let hits = (0..total)
                .filter(|&i| step_audited(&[i as u8; 32], &channel, u64::from(i / 7), 0, i, bps))
                .count() as f64;
            let rate = hits / f64::from(total);
            let want = f64::from(bps) / 10_000.0;
            assert!((rate - want).abs() < want * 0.12, "bps {bps}: rate {rate}");
        }
        assert!(!step_audited(&[0; 32], &channel, 0, 0, 0, 0));
        assert!(step_audited(&[0; 32], &channel, 0, 0, 0, 10_000));
    }

    #[test]
    fn selection_is_deterministic_and_tracks_the_beacon() {
        let (f, wc) = fixture(4, None);
        let a = wc.batch_attest(1, 0, &f.b, &f.y, N).unwrap();
        let s1 = audit_seed(&[1; 32], &f.channel, &[a]);
        assert_eq!(s1, audit_seed(&[1; 32], &f.channel, &[a]));
        assert_ne!(s1, audit_seed(&[2; 32], &f.channel, &[a]));
        assert_eq!(sampled_steps(&s1, &a, 4096, 100), sampled_steps(&s1, &a, 4096, 100));
    }

    #[test]
    fn ledger_checks_signatures_order_and_channel() {
        let (f, wc) = fixture(2, None);
        let policy = AuditPolicy::new(100, 2).unwrap();
        let mut ledger = AuditLedger::new(policy, f.worker_pk, f.channel);
        let a1 = wc.batch_attest(1, 0, &f.b, &f.y, N).unwrap();
        let a2 = wc.batch_attest(2, 0, &f.b, &f.y, N).unwrap();
        ledger.commit(a1).unwrap();
        assert!(matches!(ledger.commit(a1), Err(AuditError::OutOfOrder)));
        let mut forged = a2;
        forged.cohort_y_root[0] ^= 1;
        assert!(matches!(ledger.commit(forged), Err(AuditError::Attestation(_))));
        let mut other = a2;
        other.channel = [0; 32];
        assert!(matches!(ledger.commit(other), Err(AuditError::WrongChannel)));
        assert!(!ledger.round_ready());
        ledger.commit(a2).unwrap();
        assert!(ledger.round_ready());
        assert!(AuditPolicy::new(0, 1).is_err() && AuditPolicy::new(10_001, 1).is_err());
    }

    #[test]
    fn fast_path_commits_two_roots_and_audit_convicts_a_falsified_step() {
        let m = 16;
        let cheat_row = 5;
        let (f, mut wc) = fixture(m, Some((cheat_row, 17)));
        let batch = wc.batch_attest(1, 0, &f.b, &f.y, N).unwrap();
        // The fast-path message carries only roots, not rows.
        assert_eq!(batch.message().len(), 125);

        // At 100% every step is opened, so the falsified row is caught and the conviction is
        // the exact cell.
        let mut ledger = AuditLedger::new(AuditPolicy::new(10_000, 1).unwrap(), f.worker_pk, f.channel);
        ledger.commit(batch).unwrap();
        let plan = ledger.close_round(&[0xBE; 32], |_| f.m as u32);
        assert_eq!(plan.rows_requested(), m);
        let mut convicted = 0;
        for req in &plan.requests {
            for &row in &req.rows {
                match check_opening(&f.watcher, &f.worker_pk, req, &evidence(&f, &mut wc_fresh(&f), 1, row)).unwrap() {
                    AuditVerdict::Convicted(c) => {
                        assert_eq!((c.row, c.col), (cheat_row as u32, 17));
                        convicted += 1;
                    }
                    AuditVerdict::Clean => assert_ne!(row as usize, cheat_row),
                }
            }
        }
        assert_eq!(convicted, 1);
        let _ = &mut wc;
    }

    fn wc_fresh(f: &Fixture) -> WorkerChannel {
        WorkerChannel::new(f.channel, [7; 32], 1, 1 << 40, SigningKey::from_bytes(&[9; 32]))
    }

    #[test]
    fn one_percent_audit_opens_about_one_step_in_a_hundred_and_honest_batches_stay_clean() {
        let m = 8;
        let (f, wc) = fixture(m, None);
        let policy = AuditPolicy::new(100, 4).unwrap();
        let mut ledger = AuditLedger::new(policy, f.worker_pk, f.channel);
        for seq in 1..=4 {
            ledger.commit(wc.batch_attest(seq, 0, &f.b, &f.y, N).unwrap()).unwrap();
        }
        // 4 committed batches of 8 rows, audited as if each had 10_000 rows.
        let plan = ledger.close_round(&[7; 32], |_| 10_000);
        let opened = plan.rows_requested();
        assert!((200..=700).contains(&(opened / 1)), "40_000 steps at 1% is about 400, got {opened}");
        // Honest rows pass.
        let mut wc2 = wc_fresh(&f);
        let req = AuditRequest { attest: wc.batch_attest(1, 0, &f.b, &f.y, N).unwrap(), rows: vec![3] };
        let ev = evidence(&f, &mut wc2, 1, 3);
        assert!(matches!(check_opening(&f.watcher, &f.worker_pk, &req, &ev).unwrap(), AuditVerdict::Clean));
    }

    #[test]
    fn an_opening_under_other_roots_or_an_unsampled_row_is_refused() {
        let (f, mut wc) = fixture(4, None);
        let ev = evidence(&f, &mut wc, 1, 2);
        let mut batch = wc.batch_attest(1, 0, &f.b, &f.y, N).unwrap();
        let req = AuditRequest { attest: batch, rows: vec![2] };
        assert!(check_opening(&f.watcher, &f.worker_pk, &req, &ev).is_ok());
        let wrong_row = AuditRequest { attest: batch, rows: vec![1] };
        assert!(matches!(check_opening(&f.watcher, &f.worker_pk, &wrong_row, &ev), Err(AuditError::Unbound(_))));
        batch.cohort_b_root[0] ^= 1;
        let other = AuditRequest { attest: batch, rows: vec![2] };
        assert!(matches!(check_opening(&f.watcher, &f.worker_pk, &other, &ev), Err(AuditError::Unbound(_))));
    }

    #[test]
    fn detection_probability_matches_the_lean_bound() {
        for k in 1..=64u32 {
            assert!(detection_probability(100, k) >= 0.01 - 1e-12);
        }
        assert!((detection_probability(100, 1) - 0.01).abs() < 1e-12);
        assert!(detection_probability(10_000, 3) == 1.0);
    }
}
