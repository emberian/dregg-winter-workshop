// SPDX-License-Identifier: AGPL-3.0-or-later
//! One private Flow file per physical operator. The ceremony gives every
//! seat of the same deal the same encoded size. Keep one seat unframed.
use panzk_zkvm::solana_squared::{flow_curve::{FlowEpochKey, FlowSeatSecret}, flow_handover::ceremony::MAX_SEATS};
use zeroize::Zeroizing;

const BUNDLE: &[u8; 8] = b"FLOWSET1";

fn consecutive(shares: &[FlowSeatSecret]) -> Result<(), String> {
    let first = shares.first().ok_or("empty Flow share file")?;
    if shares.len() > MAX_SEATS || shares.iter().enumerate().any(|(i, s)| {
        usize::from(first.seat) + i != usize::from(s.seat)
            || s.num_seats != first.num_seats || s.threshold != first.threshold || s.seat >= s.num_seats
    }) {
        return Err("expected consecutive Flow seats of one roster".into());
    }
    Ok(())
}

/// Keep the allocation exact so growing the buffer never discards a copy of a secret.
pub(crate) fn encode(shares: &[FlowSeatSecret]) -> Result<Vec<u8>, String> {
    consecutive(shares)?;
    let bytes = |s: &FlowSeatSecret| s.to_bytes().ok_or("a Flow seat without its pads");
    let mut first = bytes(&shares[0])?;
    if shares.len() == 1 {
        return Ok(std::mem::take(&mut *first));
    }
    let size = first.len();
    let len = size.checked_mul(shares.len()).and_then(|n| n.checked_add(10)).ok_or("Flow bundle too large")?;
    let mut out = Zeroizing::new(Vec::with_capacity(len));
    out.extend_from_slice(BUNDLE);
    out.extend_from_slice(&(shares.len() as u16).to_le_bytes());
    if !first.starts_with(b"FLOWSEC3") {
        return Err("expected a ceremony share in the Flow bundle".into());
    }
    out.extend_from_slice(&first);
    for share in &shares[1..] {
        let row = bytes(share)?;
        if row.len() != size || !row.starts_with(b"FLOWSEC3") {
            return Err("incompatible Flow seat encodings".into());
        }
        out.extend_from_slice(&row);
    }
    Ok(std::mem::take(&mut *out))
}

/// The caller checks the range against its own identity and verifies the
/// secret for each public key and prover root before using any of them.
pub fn decode(bytes: &[u8]) -> Result<Vec<FlowSeatSecret>, String> {
    let read = |b: &[u8]| FlowSeatSecret::from_bytes(b).map_err(|e| format!("Flow seat: {e:?}"));
    let Some(rest) = bytes.strip_prefix(BUNDLE) else {
        return Ok(vec![read(bytes)?]);
    };
    let (count, rows) = rest.split_first_chunk::<2>().ok_or("short Flow file")?;
    let n = usize::from(u16::from_le_bytes(*count));
    if !(2..=MAX_SEATS).contains(&n) || rows.is_empty() || rows.len() % n != 0 {
        return Err("invalid Flow bundle size".into());
    }
    let mut shares = Vec::with_capacity(n);
    for row in rows.chunks_exact(rows.len() / n) {
        if !row.starts_with(b"FLOWSEC3") {
            return Err("expected a ceremony share in the Flow bundle".into());
        }
        shares.push(read(row)?);
    }
    consecutive(&shares)?;
    Ok(shares)
}

/// Genesis and rotation validate the actual decryption key against the
/// same allocation used by the ceremony. A public weight on a single
/// Shamir evaluation cannot stand in for multiple distinct evaluations.
pub(crate) fn checked_seating(key: &FlowEpochKey, members: usize, stakes: &[u64], passive: u64) -> Result<crate::slots::Seating, String> {
    let seating = crate::l1::clean::stake_epoch::seating_for(members, stakes)
        .ok_or("no exact Flow seating for the committee")?;
    let total = stakes.iter().try_fold(passive, |a, b| a.checked_add(*b)).ok_or("total stake overflow")?;
    if key.num_seats() != seating.seats.iter().sum::<u32>() as usize
        || key.threshold_weight != u64::from(seating.threshold)
        || key.seat_weights.iter().any(|&w| w != 1)
        || (passive != 0 && !seating.strict_quorum(stakes, total))
    {
        return Err("Flow key does not match the opening quorum of the committee".into());
    }
    Ok(seating)
}

pub(crate) struct CheckedDeal {
    pub seating: crate::slots::Seating,
    pub epoch_ref: [u8; 32],
}

/// Check a candidate against the caller's logical schedule and voting
/// table. This does not authorize installation. The caller must also match
/// the vault, epoch, ordered identities and authenticated key commitment.
pub(crate) fn checked_deal(
    schedule: crate::terms::Shares, epoch: u64, members: usize, stakes: &[u64], passive: u64,
    key: &FlowEpochKey, checks: &panzk_zkvm::solana_squared::flow_share_proof::FlowShareKeys,
) -> Result<CheckedDeal, String> {
    let (first, count) = if epoch == 0 {
        (0, schedule.first)
    } else {
        let first = (epoch - 1).checked_mul(schedule.each).and_then(|n| n.checked_add(schedule.first))
            .ok_or("Flow epoch start overflow")?;
        (first, schedule.each)
    };
    if schedule.first == 0 || count == 0 || first.checked_add(count).is_none()
        || checks.first != first || u64::from(checks.slots) != count
        || checks.slots > panzk_zkvm::solana_squared::flow_share_proof::MOST_SLOTS
        || checks.keys.len() != key.num_seats() || checks.keys.contains(&[0; 32])
    {
        return Err("Flow checks must cover every seat and exactly the logical batch interval".into());
    }
    key.check_shape().map_err(crate::book::why)?;
    let seating = checked_seating(key, members, stakes, passive)?;
    let epoch_ref = checks.epoch_ref(epoch, key);
    if epoch_ref == [0; 32] {
        return Err("empty Flow epoch reference".into());
    }
    Ok(CheckedDeal { seating, epoch_ref })
}

#[cfg(test)]
mod tests {
    use crate::l1::clean::stake_epoch::seating_for;

    #[test]
    fn all_small_weighted_rosters_open_exactly_at_the_vote() {
        // Each total fits the allocation even without reducing by a gcd.
        for n in 2..=5 {
            for mut id in 0..4usize.pow(n as u32) {
                let weights: Vec<_> = (0..n).map(|_| {
                    let w = 1 + (id % 4) as u64;
                    id /= 4;
                    w
                }).collect();
                let total: u64 = weights.iter().sum();
                let deal = seating_for(n, &weights).unwrap();
                let scaled = weights.iter().map(|&w| w * 1000).collect::<Vec<_>>();
                assert_eq!(seating_for(n, &scaled).unwrap(), deal);
                for mask in 0..1usize << n {
                    let included = (0..n).filter(|i| mask & (1 << i) != 0);
                    let stake = included.clone().map(|i| weights[i]).sum::<u64>();
                    let held = included.map(|i| deal.of(i as u32).len()).sum::<usize>();
                    assert_eq!(held >= deal.threshold as usize, 3 * stake > 2 * total,
                        "{weights:?}, operators {mask:b}, allocation {deal:?}");
                }
            }
        }
    }

    #[test]
    fn a_new_stake_denominator_can_change_which_groups_are_quorums() {
        let weights = [30, 25, 20, 15, 10];
        let deal = seating_for(5, &weights).unwrap();
        assert!(deal.strict_quorum(&weights, 100));
        // Operators 0, 1, 3 have 70. They lose their quorum at exactly 105.
        assert!(deal.strict_quorum(&weights, 104));
        assert!(!deal.strict_quorum(&weights, 105));
        assert!(!deal.strict_quorum(&weights, 99));
    }
}
