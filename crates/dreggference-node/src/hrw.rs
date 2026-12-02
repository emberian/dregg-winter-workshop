// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Highest Random Weight (HRW) rendezvous sharding for permissionless GPU/CPU pool workers.
//!
//! Workers compute `rank(job_id, worker_pk)` locally over the known worker set with zero central
//! scheduler: rank `0` owns the job immediately, while rank `k > 0` takes over automatically if
//! the job remains `Open` after `k * failover_slots` slots.

use dreggference_wire::keccak::TurboShake256;

const DS_HRW: u8 = 0x33;

/// Deterministic 256-bit HRW score `TurboShake256("dreggference/hrw/v1" || job_id || worker_pk)`.
pub fn hrw_score(job_id: u64, worker_pk: &[u8; 32]) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_HRW);
    h.absorb(b"dreggference/hrw/v1")
        .absorb_u64(job_id)
        .absorb(worker_pk);
    h.digest32()
}

/// Rank a slice of worker public keys for `job_id` in descending HRW weight order (ties broken by pubkey).
pub fn rank_workers(job_id: u64, workers: &[[u8; 32]]) -> Vec<([u8; 32], [u8; 32])> {
    let mut scored: Vec<([u8; 32], [u8; 32])> = workers
        .iter()
        .copied()
        .map(|pk| (pk, hrw_score(job_id, &pk)))
        .collect();
    scored.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| b.0.cmp(&a.0)));
    scored.dedup_by(|a, b| a.0 == b.0);
    scored
}

/// Return the 0-based rendezvous rank of `worker_pk` for `job_id` among `known_workers`.
/// If `worker_pk` is not present in `known_workers`, it is included in the candidate set.
pub fn worker_rank(job_id: u64, worker_pk: &[u8; 32], known_workers: &[[u8; 32]]) -> usize {
    let mut pool: Vec<[u8; 32]> = known_workers.to_vec();
    if !pool.contains(worker_pk) {
        pool.push(*worker_pk);
    }
    let ranked = rank_workers(job_id, &pool);
    ranked
        .iter()
        .position(|(pk, _)| pk == worker_pk)
        .expect("worker_pk inserted into pool")
}

/// Decide whether `worker_pk` should claim and execute `job_id` at `current_slot`.
/// Returns `Some(rank)` if `slots_elapsed >= rank * failover_slots`, else `None`.
pub fn should_claim_job(
    job_id: u64,
    worker_pk: &[u8; 32],
    known_workers: &[[u8; 32]],
    submit_slot: u64,
    current_slot: u64,
    failover_slots: u64,
) -> Option<usize> {
    let rank = worker_rank(job_id, worker_pk, known_workers);
    let elapsed = current_slot.saturating_sub(submit_slot);
    let required = (rank as u64).saturating_mul(failover_slots);
    if elapsed >= required {
        Some(rank)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hrw_is_deterministic_balanced_and_handles_failover() {
        let workers = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
        let mut counts = [0usize; 4];
        for job_id in 0..400u64 {
            let ranked = rank_workers(job_id, &workers);
            assert_eq!(ranked.len(), 4);
            let winner = ranked[0].0;
            let idx = workers.iter().position(|w| *w == winner).unwrap();
            counts[idx] += 1;
            assert_eq!(worker_rank(job_id, &winner, &workers), 0);
            assert_eq!(should_claim_job(job_id, &winner, &workers, 100, 100, 10), Some(0));
            let runner_up = ranked[1].0;
            assert_eq!(should_claim_job(job_id, &runner_up, &workers, 100, 105, 10), None);
            assert_eq!(should_claim_job(job_id, &runner_up, &workers, 100, 110, 10), Some(1));
        }
        // Each of 4 workers should win roughly ~100 of 400 jobs.
        for c in counts {
            assert!(c > 60 && c < 140, "unbalanced HRW counts: {:?}", counts);
        }
    }
}
