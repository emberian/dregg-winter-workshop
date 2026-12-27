// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local audit of a sealed flow sum left unopened. Only shares with proofs
//! count in the configured window. This is a node's account of the outcome,
//! with no transfer or debit on L1.

use std::collections::{BTreeMap, VecDeque};
use panzk_zkvm::solana_squared::accountable_liveness::{Answered, Audited, BatchId, Bonds, Record, Refused, Rule};
use panzk_zkvm::solana_squared::flow_curve::{FlowBatchAggregate, FlowBatchShare, FlowEpochKey};
use panzk_zkvm::solana_squared::flow_share_proof::{FlowShareKeys, FlowShareProof};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use crate::config::NetworkManifest;

/// Audits whose outcome a node keeps to show.
const KEPT: usize = 16;

/// The rule of the audits, as the manifest has it (Lean `Rule`). The slots are L1's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct RuleConfig {
    /// Slots that the seats have to open an entry.
    pub keys: u64,
    /// A seat whose streak squared is this has nothing left.
    pub quotient: u64,
    /// What a streak grows by at an audit at which the seat is silent.
    pub rise: u64,
    /// With less stake a seat has no vote.
    pub least: u64,
    /// The most that a sender is paid for one wait.
    pub comp: u64,
    /// Slots of an epoch, in which there is one audit at most.
    pub epoch: u64,
    /// What each seat has at stake when the vault is opened.
    pub stake: u64,
}

impl Default for RuleConfig {
    fn default() -> Self {
        RuleConfig { keys: 150, quotient: 64, rise: 2, least: 500_000_000, comp: 30_000_000, epoch: 1_800, stake: 1_000_000_000 }
    }
}

/// A sum of orders that a quorum sealed and that the seats' shares did not open.
struct Shut {
    /// The slot that the seats' time is counted from, and the orders that waited.
    posted: u64,
    senders: Vec<[u8; 32]>,
    sum: FlowBatchAggregate,
    /// The shares that came with a proof.
    shares: Vec<(FlowBatchShare, FlowShareProof)>,
}

/// What the audit of a sum came to, in words.
pub fn said_of_sum(seq: u64, r: &Result<Audited, Refused>) -> String {
    match r {
        Ok(a) => format!("the sum of the orders of batch {seq} was not opened in the seats' slots: the seats pay {:?}, each order's sender has {} and {} is burnt", a.debits, a.rebate, a.burnt),
        Err(e) => format!("the sum of the orders of batch {seq} was not opened in the seats' slots, and nothing is taken for it: {e:?}"),
    }
}

/// Recent unopenable sums and the local record of their seats' responses.
pub struct Audits {
    rule: RuleConfig,
    bonds: Bonds,
    flow: (FlowEpochKey, FlowShareKeys),
    sums: BTreeMap<u64, Shut>,
    last_sums: VecDeque<(u64, u64, Result<Audited, Refused>)>,
}

impl Audits {
    fn new(key: FlowEpochKey, checks: FlowShareKeys, rule: RuleConfig) -> Result<Self, String> {
        let of = Rule { t: key.threshold_weight as usize, keys: rule.keys, quotient: rule.quotient, rise: rule.rise, least: rule.least, comp: rule.comp, epoch: rule.epoch };
        let bonds = Bonds::open(of, &vec![rule.stake; key.num_seats()]).map_err(|e| format!("the rule of the seats' audits: {e:?}"))?;
        Ok(Self { rule, bonds, flow: (key, checks), sums: BTreeMap::new(), last_sums: VecDeque::new() })
    }

    pub fn of(m: &NetworkManifest) -> Result<Option<Self>, String> {
        let Some(g) = &m.genesis_pool else { return Ok(None) };
        g.flow_key()?.zip(g.flow_share_keys()?).map(|(k, c)| Self::new(k, c, RuleConfig::default())).transpose()
    }

    /// A quorum sealed the orders of batch `seq`, and by the slot `posted` the seats' shares had not opened their sum. `senders` are the orders that waited, and `shares` what the seats
    /// gave with a proof. When the seats' slots are over, those shares are audited ([`Self::sums_due`]). Of a batch that the seats have no keys for nothing is kept.
    pub fn sum_shut(&mut self, seq: u64, posted: u64, senders: Vec<[u8; 32]>, sum: FlowBatchAggregate, shares: Vec<(FlowBatchShare, FlowShareProof)>) {
        if self.flow.1.covers(seq) {
            self.sums.entry(seq).or_insert(Shut { posted, senders, sum, shares });
        }
    }

    /// The audits of the sums left shut whose slots are over by the slot `now`, in the batches' order. `Err`: nothing was taken, and why: the shares on record open the sum after all, or
    /// the epoch had its audit.
    pub fn sums_due(&mut self, now: u64) -> Vec<(u64, Result<Audited, Refused>)> {
        let keys = self.rule.keys;
        let due: Vec<u64> = self.sums.iter().filter(|s| s.1.posted.checked_add(keys).is_none_or(|until| now > until)).map(|s| *s.0).collect();
        let mut out = vec![];
        for seq in due {
            let s = self.sums.remove(&seq).expect("a sum");
            let r = Answered::flow(&self.flow.0, &self.flow.1, &s.sum, seq, &s.shares).and_then(|a| {
                    let record = Record { batch: BatchId::Flow { venue: s.sum.venue_id, log_seq: seq }, posted: s.posted, now, senders: &s.senders };
                    self.bonds.audit(&record, &a)
            });
            if self.last_sums.len() == KEPT {
                drop(self.last_sums.pop_front());
            }
            self.last_sums.push_back((seq, now, r.clone()));
            out.push((seq, r));
        }
        out
    }

    pub fn status(&self) -> Value {
        json!({
            "stakes": self.bonds.seats().iter().map(|s| s.stake).collect::<Vec<_>>(),
            "streaks": self.bonds.seats().iter().map(|s| s.streak).collect::<Vec<_>>(),
            "rebated": self.bonds.rebated(),
            "burnt": self.bonds.burnt(),
            "slots_to_open": self.rule.keys,
            "sums_left_shut": self.sums.iter().map(|(seq, s)| json!({ "batch": seq, "since": s.posted, "seats_with_a_proof": s.shares.iter().map(|x| x.0.seat).collect::<Vec<_>>() })).collect::<Vec<_>>(),
            "sum_audits": self.last_sums.iter().map(|(seq, slot, r)| match r {
                Ok(a) => json!({ "batch": seq, "slot": slot, "debits": a.debits, "rebate": a.rebate, "burnt": a.burnt, "ejected": a.ejected }),
                Err(e) => json!({ "batch": seq, "slot": slot, "nothing_taken": format!("{e:?}") }),
            }).collect::<Vec<_>>(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const RULE: RuleConfig = RuleConfig { keys: 10, quotient: 64, rise: 2, least: 500, comp: 30, epoch: 100, stake: 1000 };
    #[test]
    fn default_audit_epoch_is_1800_slots() {
        assert_eq!(RuleConfig::default().epoch, 1_800);
    }

    fn stakes(a: &Audits) -> Vec<u64> {
        a.bonds.seats().iter().map(|s| s.stake).collect()
    }

    /// Two of four give their shares of a sum with their proofs, a third gives its share with one number changed and the proof of the true one, and the fourth nothing. The sum stays shut,
    /// and the two whose shares are proved pay nothing. The other two pay alike: numbers that no key proves are no answer.
    #[test]
    fn who_gives_no_proved_share_of_a_sum_pays() {
        use panzk_zkvm::solana_squared::flow_curve::{FLOW_DEGREE, FLOW_RANK, FlowKeyDeal};
        let deal = FlowKeyDeal::deal_seeded([7; 32], 4, 3, 0, 0).unwrap();
        let checks = FlowShareKeys::deal(&deal, 4, 1).unwrap();
        let sum = FlowBatchAggregate { venue_id: [6; 32], order_count: 2, u_sum: [[[5, 9]; FLOW_DEGREE]; FLOW_RANK], w_sum: [[0; 2]; FLOW_DEGREE] };
        let mut given: Vec<_> = (0..3)
            .map(|i| {
                let (seat, prover) = (&deal.seat_secrets[i], deal.seat_secrets[i].share_prover(4, 1).unwrap());
                let share = seat.partial_decrypt_in_slot(&prover, &sum, 4).unwrap();
                let proof = seat.prove_share(&prover, &sum, &share).unwrap();
                (share, proof)
            })
            .collect();
        given[2].0.d_share[9][0] ^= 1;
        let senders = vec![[1; 32], [2; 32]];
        let mut a = Audits::new(deal.epoch_key.clone(), checks.clone(), RULE).unwrap();
        // A batch that the seats have no keys for is in no audit.
        a.sum_shut(5, 0, senders.clone(), sum.clone(), given.clone());
        assert!(a.sums_due(1_000).is_empty());
        a.sum_shut(4, 0, senders.clone(), sum.clone(), given.clone());
        assert!(a.sums_due(10).is_empty());
        // Half of what the seats pay is the two orders', no more than 30 each, and the rest is burnt.
        assert_eq!(a.sums_due(11), [(4, Ok(Audited { debits: vec![0, 0, 63, 63], rebate: 30, burnt: 66, ejected: vec![] }))]);
        assert_eq!((stakes(&a), a.bonds.total()), (vec![1000, 1000, 937, 937], 4000));
        assert_eq!(a.status()["sum_audits"][0]["debits"], json!([0, 0, 63, 63]));
        // With three proved shares on record the sum opens, and nothing is taken.
        let mut b = Audits::new(deal.epoch_key.clone(), checks, RULE).unwrap();
        given[2].0.d_share[9][0] ^= 1;
        b.sum_shut(4, 0, senders, sum, given);
        assert_eq!(b.sums_due(11), [(4, Err(Refused::Enough { got: 3, need: 3 }))]);
    }

}
