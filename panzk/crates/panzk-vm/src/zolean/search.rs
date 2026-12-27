//! Local search over closed, padded, zero-knowledge theorem certificates.
//! Fix the claim before any trial. Keep each non-dominated receipt and
//! price it later for its audience. Durations are local observations.
//! Publishing a selected shape or timing can disclose the choice of witness.
//! Multiple trials require fresh randomness and count towards any grinding bound.
use super::*;
use std::time::{Duration, Instant};

/// The verifier supplies the theory and goal independently of the producer.
/// Public fixtures can opt into several budgets. For a private workload pin
/// a single envelope unless the disclosure policy explicitly permits more.
#[derive(Clone, Debug)]
pub struct Claim {
    pub domain: ZoleanDomain,
    pub root: BinDigest,
    pub goal: BinDigest,
    pub profile: BinZkProfile,
    pub budgets: Vec<ZoleanSmoothBucket>,
}

impl Claim {
    pub fn verify(&self, bytes: &[u8]) -> Result<(), ZoleanError> {
        let cert = ZoleanCert::from_bytes(bytes).ok_or(ZoleanError::Codec)?;
        if cert.domain != self.domain
            || cert.entry_mode != ZoleanEntryMode::Theorem
            || !cert.bus_port_commits.is_empty()
            || !matches!(cert.proof, ZoleanProof::Zk(_))
            || !cert.smooth_bucket.as_ref().is_some_and(|b| self.budgets.contains(b))
        {
            return Err(ZoleanError::StatementMismatch("theorem search policy"));
        }
        cert.verify_closed(&self.root, &self.goal, self.profile, BinTarget::Qrom128)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cost {
    pub produce: Duration,
    pub verify: Duration,
    pub bytes: usize,
}

impl Cost {
    fn no_worse(self, other: Self) -> bool {
        self.produce <= other.produce && self.verify <= other.verify && self.bytes <= other.bytes
    }

    /// Aggregate serial time for producing once and checking N times. The
    /// transport rate is nanoseconds per byte delivered to each verifier.
    pub fn total_ns(self, checks: u64, ns_per_byte: u64) -> u128 {
        let transfer = (self.bytes as u128).saturating_mul(ns_per_byte.into());
        let per_check = self.verify.as_nanos().saturating_add(transfer);
        self.produce
            .as_nanos()
            .saturating_add(per_check.saturating_mul(checks.into()))
    }
}

pub struct Candidate {
    pub label: String,
    pub cost: Cost,
    pub receipt: Vec<u8>,
}

pub struct Search {
    claim: Claim,
    frontier: Vec<Candidate>,
    attempts: usize,
    elapsed: Duration,
}

impl Search {
    pub fn new(claim: Claim) -> Self {
        Self {
            claim,
            frontier: Vec::new(),
            attempts: 0,
            elapsed: Duration::ZERO,
        }
    }
    pub fn claim(&self) -> &Claim {
        &self.claim
    }
    pub fn frontier(&self) -> &[Candidate] {
        &self.frontier
    }
    pub fn attempts(&self) -> usize {
        self.attempts
    }
    /// Includes failed trials and all local verifier samples.
    pub fn elapsed(&self) -> Duration {
        self.elapsed
    }

    /// Measure creation through serialization, then median decode and
    /// verification of the exact receipt. Only verified trials can rank.
    pub fn consider(
        &mut self,
        label: impl Into<String>,
        produce: impl FnOnce() -> Result<ZoleanCert, ZoleanError>,
    ) -> Result<Cost, ZoleanError> {
        let start = Instant::now();
        self.attempts += 1;
        let result = (|| {
            let receipt = produce()?.to_bytes();
            let produce = start.elapsed();
            let mut samples = [Duration::ZERO; 5];
            for t in &mut samples {
                let now = Instant::now();
                self.claim.verify(&receipt)?;
                *t = now.elapsed();
            }
            samples.sort_unstable();
            let cost = Cost {
                produce,
                verify: samples[2],
                bytes: receipt.len(),
            };
            self.insert(Candidate {
                label: label.into(),
                cost,
                receipt,
            });
            Ok(cost)
        })();
        self.elapsed += start.elapsed();
        result
    }

    fn insert(&mut self, c: Candidate) {
        if self.frontier.iter().any(|prior| prior.cost.no_worse(c.cost)) {
            return;
        }
        self.frontier.retain(|prior| !c.cost.no_worse(prior.cost));
        self.frontier.push(c);
    }

    /// For future production under the observed workload.
    pub fn best_plan(&self, checks: u64, ns_per_byte: u64) -> Option<&Candidate> {
        self.frontier
            .iter()
            .min_by_key(|c| (c.cost.total_ns(checks, ns_per_byte), c.cost.bytes, c.cost.verify))
    }

    /// When the receipts already exist, production is a sunk cost.
    pub fn best_receipt(&self, ns_per_byte: u64) -> Option<&Candidate> {
        self.frontier.iter().min_by_key(|c| {
            let delivery = Cost {
                produce: Duration::ZERO,
                ..c.cost
            };
            (delivery.total_ns(1, ns_per_byte), c.cost.bytes)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn audience_and_sunk_cost_change_the_answer() {
        let mut s = Search::new(Claim {
            domain: ZoleanDomain::ZkLean,
            root: [0; 48],
            goal: [0; 48],
            profile: BinZkProfile::Everyday80,
            budgets: vec![],
        });
        let trial = |name: &str, p, v, n| Candidate {
            label: name.into(),
            cost: Cost {
                produce: Duration::from_nanos(p),
                verify: Duration::from_nanos(v),
                bytes: n,
            },
            receipt: vec![0; n],
        };
        s.insert(trial("worse", 99, 99, 99));
        s.insert(trial("quick", 10, 8, 10));
        s.insert(trial("cheap to verify", 100, 1, 15));
        s.insert(trial("larger", 10, 8, 11));
        assert_eq!(s.frontier().len(), 2);
        assert_eq!(s.best_plan(1, 0).unwrap().label, "quick");
        assert_eq!(s.best_plan(1000, 0).unwrap().label, "cheap to verify");
        assert_eq!(s.best_receipt(0).unwrap().label, "cheap to verify");
        assert_eq!(s.best_receipt(2).unwrap().label, "quick");
        assert!(s.consider("failed", || Err(ZoleanError::Codec)).is_err());
        assert_eq!((s.attempts(), s.frontier().len()), (1, 2));
    }
}
