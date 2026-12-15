//! Verifier-owned plan for the prime library. The index of a row is its
//! rank. Public assumptions are rebuilt before any receipt is opened.
use super::{identity, prime};
use dsig_binfield::{BinDigest, BinZkProfile};
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::{
    zkhol::{Dag, check_dag},
    zolean::{HolTheory, ZoleanDomain, ZoleanSmoothBucket, expr_hash_to_digest48, search::Claim},
};
use std::collections::BTreeSet;

#[derive(Clone)]
pub struct Row {
    claim: Claim,
    sources: Vec<usize>,
    premises: Vec<BinDigest>,
}

impl Row {
    pub fn library(goal: BinDigest, budget: ZoleanSmoothBucket) -> Self {
        Self {
            claim: prime::prime_claim(goal, &[("library", budget)]),
            sources: vec![],
            premises: vec![],
        }
    }

    /// Each axiom of this local theory is an obligation. Never accept a
    /// supplied theory digest alongside a detached list of obligations.
    pub fn link(
        interface: Dag,
        goal: BinDigest,
        budget: ZoleanSmoothBucket,
        sources: Vec<usize>,
    ) -> Result<Self, String> {
        check_dag(&interface)?;
        let theory = HolTheory::from_dag(&interface);
        if theory.tables != prime::library_builder().finish().w.tb {
            return Err("incompatible HOL signature".into());
        }
        prime::check_signature(&theory.tables);
        let premises = theory
            .axiom_seq_hashes
            .into_iter()
            .map(expr_hash_to_digest48)
            .collect();
        Ok(Self {
            claim: Claim {
                domain: ZoleanDomain::ZkHol,
                root: theory.theory_root,
                goal,
                profile: BinZkProfile::Everyday80,
                budgets: vec![budget],
            },
            sources,
            premises,
        })
    }

    pub fn claim(&self) -> &Claim {
        &self.claim
    }

    pub fn sources(&self) -> &[usize] {
        &self.sources
    }

    pub fn permit(&self) -> identity::Key {
        identity::permit(&self.claim, &self.claim.budgets[0])
    }

    /// Rebase a conclusion into the pinned library only for naming the
    /// *requested* result. This ID alone carries no evidence.
    pub fn export_id(&self) -> identity::Key {
        identity::theorem(&Claim {
            root: prime::PRIME_ROOT,
            ..self.claim.clone()
        })
    }
}

pub struct Plan(Vec<Row>);

/// A process-local result. The underlying conditional receipts still
/// require replay of the entire plan by an independent verifier.
pub struct Checked {
    theorem: identity::Key,
    bytes: usize,
}

impl Checked {
    pub fn theorem(&self) -> identity::Key {
        self.theorem
    }

    pub fn bytes(&self) -> usize {
        self.bytes
    }
}

impl Plan {
    pub fn new(rows: Vec<Row>, requested: BinDigest) -> Result<Self, String> {
        if rows.last().map(|r| r.claim.goal) != Some(requested) {
            return Err("wrong requested theorem".into());
        }
        let mut used = vec![false; rows.len()];
        let mut seen = BTreeSet::new();
        for (rank, row) in rows.iter().enumerate() {
            if !seen.insert(row.export_id()) {
                return Err("duplicate theorem, reuse its rank".into());
            }
            if row.sources.is_empty() && row.claim.root != prime::PRIME_ROOT {
                return Err("unapproved base library".into());
            }
            if row.sources.len() != row.premises.len() {
                return Err("incomplete discharge".into());
            }
            for (&src, &required) in row.sources.iter().zip(&row.premises) {
                if src >= rank {
                    return Err("non-decreasing dependency rank".into());
                }
                if rows[src].claim.goal != required {
                    return Err("wrong imported sequent".into());
                }
                used[src] = true;
            }
        }
        if used[..rows.len() - 1].contains(&false) {
            return Err("disconnected theorem".into());
        }
        Ok(Self(rows))
    }

    pub fn rows(&self) -> &[Row] {
        &self.0
    }

    /// Compact commitment to the fixed verifier schedule, independent
    /// of the realization chosen for each exact admission permit.
    pub fn digest(&self) -> identity::Key {
        let mut data = b"PanZK/HOL-discharge/v1".to_vec();
        data.extend((self.0.len() as u64).to_be_bytes());
        for row in &self.0 {
            data.extend(row.permit());
            data.extend(row.export_id());
            data.extend((row.sources.len() as u64).to_be_bytes());
            for &src in &row.sources {
                data.extend((src as u64).to_be_bytes());
            }
        }
        sha256(&data)
    }

    pub fn verify(
        &self,
        mut read: impl FnMut(usize) -> Result<Vec<u8>, String>,
    ) -> Result<Checked, String> {
        let mut bytes = 0;
        // Invariant: every earlier rank has a verified receipt and all
        // its premises have been discharged into PRIME_ROOT. Plan::new
        // established the ordered type and strict rank of each edge.
        for (rank, row) in self.0.iter().enumerate() {
            let receipt = read(rank)?;
            row.claim
                .verify(&receipt)
                .map_err(|e| format!("rank {rank}: {e:?}"))?;
            bytes += receipt.len();
        }
        Ok(Checked {
            theorem: self.0.last().unwrap().export_id(),
            bytes,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Diamond;

    #[test]
    fn reject_bad_dependencies_and_wrong_targets() {
        let plan = Diamond::new([0, 7]).unwrap().plan().unwrap();
        let goal = plan.rows()[3].claim.goal;
        assert_eq!(plan.rows()[1].sources(), &[0]);
        assert_eq!(plan.rows()[2].sources(), &[0]);
        assert_eq!(plan.rows()[3].sources(), &[1, 2]);

        let reject = |alter: fn(&mut [Row]), reason: &str| {
            let mut rows = plan.rows().to_vec();
            alter(&mut rows);
            assert_eq!(Plan::new(rows, goal).err().as_deref(), Some(reason));
        };
        reject(|r| r[1].sources[0] = 3, "non-decreasing dependency rank");
        reject(|r| r[3].sources[0] = 3, "non-decreasing dependency rank");
        reject(|r| r[3].sources.reverse(), "wrong imported sequent");
        reject(|r| r[3].sources.truncate(1), "incomplete discharge");
        reject(|r| r[0].claim.root[0] ^= 1, "unapproved base library");
        reject(|r| r[3].claim.goal[0] ^= 1, "wrong requested theorem");
        reject(|r| r[2] = r[1].clone(), "duplicate theorem, reuse its rank");
    }

    #[test]
    fn bind_local_theory_and_capacity_separately_from_export() {
        let plan = Diamond::new([0, 7]).unwrap().plan().unwrap();
        for change_root in [true, false] {
            let mut rows = plan.rows().to_vec();
            if change_root {
                rows[1].claim.root[0] ^= 1;
            } else {
                rows[1].claim.budgets[0].arena_log_k += 1;
            }
            assert_eq!(rows[1].export_id(), plan.rows()[1].export_id());
            assert_ne!(Plan(rows).digest(), plan.digest());
        }
    }
}
