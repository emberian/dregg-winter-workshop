// SPDX-License-Identifier: AGPL-3.0-or-later
//! A physical member releases all its Flow seats together. The owner's
//! range determines both row counts, never a count supplied by a peer.
//! Only the individual signed shares enter the public receipt.

use std::ops::Range;
use std::path::Path;

use panzk_zkvm::solana_squared::flow_curve::{
    FlowBatchAggregate, FlowBatchShare, FlowEpochKey, FlowSeatSecret, flow_share_signing_message,
};
use panzk_zkvm::solana_squared::flow_handover::ceremony::MAX_SEATS;
use panzk_zkvm::solana_squared::flow_share_proof::{FlowShareKeys, FlowShareProof, FlowShareProver, verify_flow_share};
use zeroize::Zeroizing;

use super::{Common, ReplayState, Wal, signed_by};
use crate::book::PoolEnv;
use crate::slots::Seating;

pub(super) struct Deal<'a> {
    pub key: &'a FlowEpochKey,
    seating: &'a Seating,
    checks: Option<&'a FlowShareKeys>,
    price_only: bool,
}

/// New orders and uncertified proposals need the live table. After
/// certification the same table's earlier views remain available, just
/// as for ticket plans. This never grants stake to a contributor. The
/// sequencer still requires a seal, a quorum of actual responders at
/// current weights, and enough distinct verified rows of the pinned key.
fn compatible(seating: &Seating, w: &panzk_zkvm::solana_squared::blind_seq::Weights, allow_before: bool) -> bool {
    let matches = |of: &[u64], total| match (&seating.seats[..], of) {
        ([1], [only]) => seating.threshold == 1 && *only <= total && 3 * u128::from(*only) > 2 * u128::from(total),
        _ => seating.strict_quorum(of, total),
    };
    matches(&w.of, w.total) || (allow_before && w.before.iter().any(|(total, of)| matches(of, *total)))
}

impl Common {
    /// The key files provisioned at startup belong to the manifest roster.
    /// Never interpret a successor's member number as its predecessor's.
    /// The live voting table may change while these same members remain.
    pub(super) fn flow_at(&self, seq: u64, allow_before: bool) -> Result<Deal<'_>, String> {
        let deal = Deal::of(self.env.pool.as_ref().ok_or("no Flow pool")?)?;
        if !crate::inputs::opens_sums_at(&self.env, seq) {
            return Err(crate::inputs::NO_PAD.into());
        }
        // A certified predecessor can still need its original opening.
        // A fresh lock can only use the committee of the live head.
        let epoch = self.env.shares.epoch_of(seq);
        let live = epoch == self.com.roster.epoch;
        let com = self.committee_of(epoch).ok_or("missing committee for this Flow batch")?;
        let right_owners = match self.env.custody_epoch() {
            Some(active) => {
                self.env.custody_flow_at(seq)?;
                self.roster == active.keys().members
            }
            // The independent path has one manifest holding and uses
            // active sealers. Never map a prior seal onto a new identity.
            None => self.roster == self.env.members && com.roster.members_root == self.env.roster.members_root,
        };
        if (!live && !allow_before) || !right_owners || deal.seating.seats.len() != self.roster.len() {
            return Err("Flow keys belong to another committee".into());
        }
        if self.chain.is_some() {
            let w = self.weighed_then(seq).ok_or("no voting weights for this Flow batch")?;
            if !compatible(deal.seating, &w, allow_before) {
                return Err("Flow seats do not match the voting quorums of this batch".into());
            }
        } else if self.seats.1.stakes_of(&self.env, epoch).1 != 0 {
            return Err("Flow keys do not cover passive stake after handover".into());
        }
        Ok(deal)
    }

    /// Report the logical proposal number. A proof window is finite even
    /// when the legacy single-seat key also supports unproved shares.
    pub(super) fn flow_window(&self, seq: u64) -> Option<serde_json::Value> {
        let pool = self.env.pool.as_ref()?;
        pool.flow_key.as_ref()?;
        let interval = pool.flow_checks.as_ref();
        let refused = self.flow_at(seq, false).err();
        Some(serde_json::json!({
            "first": interval.map(|k| k.first.to_string()),
            "end_exclusive": interval.and_then(|k| k.first.checked_add(k.slots.into())).map(|n| n.to_string()),
            "next_seq": seq.to_string(),
            "covered": interval.is_some_and(|k| k.covers(seq)),
            "refused": refused,
        }))
    }
}

impl<'a> Deal<'a> {
    pub(super) fn of(pool: &'a PoolEnv) -> Result<Self, String> {
        let key = pool.flow_key.as_ref().ok_or("no Flow key")?;
        let seating = pool.flow_seating.as_ref().ok_or("no Flow seat assignment")?;
        let checks = pool.flow_checks.as_ref();
        let n = key.num_seats();
        if !(1..=MAX_SEATS).contains(&n) || seating.seats.contains(&0)
            || seating.seats.iter().try_fold(0u32, |a, b| a.checked_add(*b)) != Some(n as u32)
            || u64::from(seating.threshold) != key.threshold_weight
            || checks.is_some_and(|k| k.keys.len() != n)
        {
            return Err("Flow key and seat assignment disagree".into());
        }
        if n != seating.seats.len() {
            if pool.zero_leak_clearing {
                return Err("multi-seat Flow does not support price-only clearing".into());
            }
            if checks.is_none() {
                return Err("multi-seat Flow requires share proof keys".into());
            }
        }
        Ok(Self { key, seating, checks, price_only: pool.zero_leak_clearing })
    }

    fn range(&self, member: u32) -> Result<Range<u32>, String> {
        let range = self.seating.of(member);
        if range.is_empty() {
            return Err("no Flow seats for this member".into());
        }
        Ok(range)
    }

    pub(super) fn proofs(&self, seq: u64) -> Result<Option<&FlowShareKeys>, String> {
        if self.price_only {
            return Err("no raw shares in price-only mode".into());
        }
        let keys = self.checks.filter(|k| k.covers(seq));
        if keys.is_none() && self.key.num_seats() != self.seating.seats.len() {
            return Err(crate::inputs::NO_PAD.into());
        }
        Ok(keys)
    }

    /// Check the exact range even on WAL replay. A prefix, an extra row
    /// or another member's valid signature cannot complete this answer.
    fn rows(&self, member: u32, seq: u64, sum: &FlowBatchAggregate, raw: &[u8]) -> Result<Vec<FlowBatchShare>, String> {
        let range = self.range(member)?;
        if raw.len() != range.len() * FlowBatchShare::WIRE_BYTES {
            return Err("wrong number of Flow share bytes".into());
        }
        range.zip(raw.chunks_exact(FlowBatchShare::WIRE_BYTES)).map(|(seat, row)| {
            let x = FlowBatchShare::from_bytes(row).map_err(|e| format!("Flow share: {e:?}"))?;
            if u32::from(x.seat) != seat || x.log_seq != seq || x.venue_id != sum.venue_id {
                return Err("Flow share for another seat, batch or venue".into());
            }
            let key = self.key.seat_pubkeys.get(seat as usize).ok_or("missing Flow seat key")?;
            if !signed_by(key, &flow_share_signing_message(&x.venue_id, seq, x.seat, &x.d_share), &x.signature) {
                return Err("invalid Flow seat signature".into());
            }
            Ok(x)
        }).collect()
    }

    pub(super) fn verify(&self, member: u32, seq: u64, sum: &FlowBatchAggregate, raw: &[u8], proof: Option<&[u8]>) -> Result<Vec<FlowBatchShare>, String> {
        let keys = self.proofs(seq)?;
        let rows = self.rows(member, seq, sum, raw)?;
        match (keys, proof) {
            (Some(keys), Some(bytes)) if !bytes.is_empty() && bytes.len() % rows.len() == 0 => {
                // All proofs use the same tree depth. The strict row parser
                // and verifier check that depth and consume the entire row.
                for (x, p) in rows.iter().zip(bytes.chunks_exact(bytes.len() / rows.len())) {
                    let proof = FlowShareProof::from_bytes(p).map_err(|e| format!("Flow proof: {e:?}"))?;
                    if !verify_flow_share(keys, sum, x, &proof) {
                        return Err(format!("invalid Flow share proof for seat {}", x.seat));
                    }
                }
            }
            (None, None) => {}
            _ => return Err("missing, incomplete or unexpected Flow share proofs".into()),
        }
        Ok(rows)
    }
}

struct Seat {
    secret: FlowSeatSecret,
    prover: Option<FlowShareProver>,
}

pub(super) struct Holding {
    member: u32,
    seats: Vec<Seat>,
}

pub(super) fn read_flow(path: &Path, member: u32, deal: &Deal<'_>) -> Result<Holding, String> {
    let bytes = Zeroizing::new(std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?);
    let secrets = crate::flow_member::decode(&bytes)?;
    drop(bytes);
    if !deal.range(member)?.eq(secrets.iter().map(|s| u32::from(s.seat))) {
        return Err(format!("{}: not this member's complete Flow seat range", path.display()));
    }
    let mut seats = Vec::with_capacity(secrets.len());
    for secret in secrets {
        if !secret.is_of(deal.key) {
            return Err(format!("{}: wrong Flow key for seat {}", path.display(), secret.seat));
        }
        let prover = deal.checks.map(|k| secret.share_prover(k.first, k.slots)).transpose()
            .map_err(|e| format!("{}: Flow share prover: {e:?}", path.display()))?;
        seats.push(Seat { secret, prover });
    }
    let holding = Holding { member, seats };
    holding.check(deal)?;
    Ok(holding)
}

impl Holding {
    /// Also recheck the live key and proof window after an epoch change.
    pub(super) fn check(&self, deal: &Deal<'_>) -> Result<(), String> {
        let range = deal.range(self.member)?;
        if range.len() != self.seats.len() || range.zip(&self.seats).any(|(i, s)| {
            u32::from(s.secret.seat) != i || !s.secret.is_of(deal.key) || match (&s.prover, deal.checks) {
                (Some(p), Some(k)) => !p.is_of(k),
                (None, None) => false,
                _ => true,
            }
        }) {
            return Err("Flow seats, keys or proof roots changed".into());
        }
        Ok(())
    }

    pub(super) fn price_secret(&self, deal: &Deal<'_>) -> Result<&FlowSeatSecret, String> {
        self.check(deal)?;
        let [one] = self.seats.as_slice() else { return Err("price-only clearing requires one Flow seat".into()) };
        Ok(&one.secret)
    }

    /// Reserve the notes once and fsync one complete share vector. Rebuild
    /// the deterministic proofs from those exact rows, including on retry.
    pub(super) fn give_share(
        &self, deal: &Deal<'_>, wal: &mut Wal, said: &mut ReplayState, seq: u64,
        digest: [u8; 32], sum: &FlowBatchAggregate, once: &[[u8; 32]],
    ) -> Result<(Vec<u8>, Option<Vec<u8>>), String> {
        self.check(deal)?;
        let proved = deal.proofs(seq)?.is_some();
        let raw = wal.record_flow_share_once(said, seq, sum.venue_id, digest, once, || {
            let mut out = Vec::with_capacity(self.seats.len() * FlowBatchShare::WIRE_BYTES);
            for s in &self.seats {
                let x = if proved {
                    s.secret.partial_decrypt_in_slot(s.prover.as_ref().ok_or("missing Flow prover")?, sum, seq)
                } else {
                    s.secret.partial_decrypt(sum, seq)
                }.map_err(|e| format!("Flow share: {e:?}"))?;
                out.extend(x.to_bytes());
            }
            Ok(out)
        })?;
        let rows = deal.rows(self.member, seq, sum, &raw)?;
        let mut proofs = None;
        if proved {
            let mut out = Vec::new();
            for (s, x) in self.seats.iter().zip(rows) {
                let prover = s.prover.as_ref().ok_or("missing Flow prover")?;
                let p = s.secret.prove_share(prover, sum, &x).map_err(|e| format!("Flow proof: {e:?}"))?;
                out.extend(p.to_bytes());
            }
            proofs = Some(out);
        }
        Ok((raw, proofs))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::blind_seq::Weights;

    #[test]
    fn flow_recovery_refuses_shifted_genesis_or_another_owner() {
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        let tmp = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            producers: vec![30, 25, 20, 15, 10], seats: 20, tickets: 256,
            max_seqs: 2, first_epoch: Some(2), max_rounds: 1, ticket_bits: 1,
            ..KeygenOptions::new(tmp.path().join("weighted"))
        }).unwrap();
        let mut m = made.manifest;
        let pool = PoolEnv::of(&m).unwrap().unwrap();
        let deal = Deal::of(&pool).unwrap();
        assert!(deal.range(0).unwrap().len() > 1);
        assert!(deal.proofs(1).unwrap().is_some());
        assert!(deal.proofs(2).is_err());
        let path = made.keys_dir.join("committee-0.flow.key");
        read_flow(&path, 0, &deal).unwrap();
        assert!(read_flow(&path, 1, &deal).is_err());
        let advertised = m.as_named().unwrap();
        assert_eq!(advertised["flow"]["proofWindow"]["endExclusive"], "2");
        assert_eq!(advertised["flow"]["proofWindow"]["required"], true);
        let mut shifted = pool.flow_checks.unwrap();
        shifted.first = 2;
        m.genesis_pool.as_mut().unwrap().flow_share_keys_hex = Some(hex::encode(shifted.to_bytes()));
        assert!(PoolEnv::of(&m).is_err());
        assert!(m.as_named().is_err());
        m.genesis_pool.as_mut().unwrap().flow_share_keys_hex = None;
        assert!(PoolEnv::of(&m).is_err());
    }

    #[test]
    fn conviction_after_a_lock_preserves_only_the_certified_view() {
        let original = vec![30, 25, 20, 15, 10];
        let seats = crate::l1::clean::stake_epoch::seating_for(5, &original).unwrap();
        let mut w = Weights { total: 100, of: original.clone(), before: vec![] };
        assert!(compatible(&seats, &w, false));
        w.total = 90;
        w.of[4] = 0;
        assert!(!compatible(&seats, &w, true));
        w.before.push((100, original));
        assert!(!compatible(&seats, &w, false));
        assert!(compatible(&seats, &w, true));
        let enough_rows = |owners: &[u32]| owners.iter().map(|&i| seats.of(i).len()).sum::<usize>() >= seats.threshold as usize;
        assert!(w.reached(&[0, 1, 3].into_iter().collect()) && enough_rows(&[0, 1, 3]));
        assert!(w.reached(&[0, 2, 3].into_iter().collect()) && !enough_rows(&[0, 2, 3]));
    }
}

#[cfg(test)]
#[path = "flow_successor.rs"]
mod successor;
#[cfg(test)]
pub(super) use successor::{Pending, SuccessorStatus};

#[cfg(test)]
#[path = "flow_register.rs"]
mod register;
