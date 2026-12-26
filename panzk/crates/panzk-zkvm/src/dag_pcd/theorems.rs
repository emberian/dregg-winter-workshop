//! Incremental discharge of zkLean proposition ports. Unlike resource
//! allocations, a proved proposition may be imported by any number of children.

use super::{DagPcdError, DagPcdSecurityBudget};
use crate::zolean::{
    BusPortDir, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusPort, ZoleanCert, ZoleanDomain, ZoleanEntryMode,
    ZoleanError, ZoleanProof,
};
use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use std::collections::{BTreeMap, BTreeSet};

/// A receiver's checked exports under one environment and verification policy.
///
/// Submit parents before consumers. Each certificate supplies its own ordered
/// import list, authenticated by its proof. Only earlier checked exports may
/// discharge those imports. Verification retains goals and commitments, so
/// callers may drop the parent bytes before submitting either branch of a DAG.
/// No digest here has the semantics of a payment or other state transition.
pub struct TheoremDag {
    env: BinDigest,
    profile: BinZkProfile,
    transparent: Option<BinTarget>,
    padded: bool,
    exports: BTreeMap<BinDigest, BinDigest>,
    checked: u64,
    limit: u64,
}

impl TheoremDag {
    /// Require hiding proofs at the selected profile. This sets per-node
    /// parameters only. Use [Self::with_budget] to budget the whole DAG.
    pub fn hiding(env: BinDigest, profile: BinZkProfile) -> Self {
        Self {
            env,
            profile,
            transparent: None,
            padded: false,
            exports: BTreeMap::new(),
            checked: 0,
            limit: u64::MAX,
        }
    }

    /// Require every verified node in this DAG to carry a smooth-bucket pad.
    pub fn require_padded(mut self) -> Self {
        self.padded = true;
        self
    }

    /// Also permit transparent proofs at a receiver-selected target.
    /// Used by the linker which accepts either backend.
    pub(crate) fn linker(env: BinDigest, profile: BinZkProfile, target: BinTarget) -> Self {
        Self {
            transparent: Some(target),
            ..Self::hiding(env, profile)
        }
    }

    /// Charge one node per successful verification, including terminal goals.
    /// Reusing an already checked export as an import costs no additional node.
    pub fn with_budget(env: BinDigest, budget: DagPcdSecurityBudget) -> Result<Self, DagPcdError> {
        let limit = budget
            .max_cone_nodes()
            .ok_or(DagPcdError::SecurityBudgetUnsupported {
                required_qrom_bits: budget.required_node_qrom_bits(),
            })?;
        Ok(Self {
            limit,
            ..Self::hiding(env, budget.node_zk_profile()?)
        })
    }

    pub fn checked_nodes(&self) -> u64 {
        self.checked
    }

    /// Return the proved goal for a previously checked proposition commitment.
    pub fn exported_goal(&self, commitment: &BinDigest) -> Option<&BinDigest> {
        self.exports.get(commitment)
    }

    /// Verify a requested theorem. A sink needs no export. A node with both
    /// imports and exports can in turn be used as a parent.
    pub fn verify(
        &mut self,
        expected_goal: &BinDigest,
        cert: &ZoleanCert,
    ) -> Result<(), ZoleanError> {
        self.verify_with(expected_goal, cert, |c, profile, target| {
            c.verify_with_open_imports(profile, target)
        })
    }

    /// One shard of a closed certificate. Only the terminal shard is given
    /// the requested goal. Every earlier shard must export a proposition.
    pub(crate) fn verify_shard_with(
        &mut self,
        cert: &ZoleanCert,
        terminal_goal: Option<&BinDigest>,
        verify_node: impl FnOnce(&ZoleanCert, BinZkProfile, BinTarget) -> Result<(), ZoleanError>,
    ) -> Result<(), ZoleanError> {
        if let Some(goal) = terminal_goal {
            return self.verify_with(goal, cert, verify_node);
        }
        if !cert.bus_port_commits.iter().any(|p| p.direction == BusPortDir::Export) {
            return Err(ZoleanError::LinkMismatch("non-final certificate DAG shard has no export port"));
        }
        self.discharge_with(cert, verify_node)
    }

    /// Verify a requested theorem using a caller-supplied node verifier (for example,
    /// a process-wide verified-shard cache that still delegates full DAG port & policy
    /// validation to [`TheoremDag`]).
    pub(crate) fn verify_with<F>(
        &mut self,
        expected_goal: &BinDigest,
        cert: &ZoleanCert,
        verify_node: F,
    ) -> Result<(), ZoleanError>
    where
        F: FnOnce(&ZoleanCert, BinZkProfile, BinTarget) -> Result<(), ZoleanError>,
    {
        if cert.goal_expr_hash != *expected_goal {
            return Err(ZoleanError::StatementMismatch(
                "linked goal certificate does not prove the expected goal",
            ));
        }
        self.discharge_with(cert, verify_node)
    }

    // The three-certificate linker's private intermediate proposition need
    // not be requested as a separate theorem. Its receiver pins the final
    // goal and requires this exact export in the corresponding import slot.
    pub(crate) fn closed_parent(
        &mut self,
        import: &ZoleanBusPort,
        parent: &ZoleanCert,
    ) -> Result<(), ZoleanError> {
        if import.direction != BusPortDir::ImportHyp
            || import.schema != ZOLEAN_PROP_BUS_SCHEMA
            || !parent.bus_port_commits.iter().any(|p| {
                p.direction == BusPortDir::Export
                    && p.schema == import.schema
                    && p.commit == import.commit
            })
            || parent
                .bus_port_commits
                .iter()
                .any(|p| p.direction == BusPortDir::ImportHyp)
        {
            return Err(ZoleanError::LinkMismatch(
                "expected a matching closed proposition export",
            ));
        }
        self.discharge(parent)
    }

    /// Verify and register an intermediate shard certificate whose imports are
    /// already satisfied by earlier verified exports in this DAG.
    fn discharge(&mut self, cert: &ZoleanCert) -> Result<(), ZoleanError> {
        self.discharge_with(cert, |c, profile, target| {
            c.verify_with_open_imports(profile, target)
        })
    }

    /// Verify and register an intermediate shard certificate using a caller-supplied
    /// node verifier while enforcing all environment, policy, padding, budget, and
    /// `DRGLINK/BUS/v1` proposition-port invariants.
    pub(crate) fn discharge_with<F>(
        &mut self,
        cert: &ZoleanCert,
        verify_node: F,
    ) -> Result<(), ZoleanError>
    where
        F: FnOnce(&ZoleanCert, BinZkProfile, BinTarget) -> Result<(), ZoleanError>,
    {
        if self.checked == self.limit {
            return Err(ZoleanError::LinkMismatch(
                "theorem DAG exceeds verification budget",
            ));
        }
        if cert.env_root != self.env {
            return Err(ZoleanError::StatementMismatch(
                "linked goal certificate is not in the expected environment",
            ));
        }
        if cert.domain != ZoleanDomain::ZkLean || cert.entry_mode != ZoleanEntryMode::Theorem {
            return Err(ZoleanError::LinkMismatch("expected a zkLean theorem"));
        }
        if self.padded && cert.smooth_bucket.is_none() {
            return Err(ZoleanError::LinkMismatch(
                "theorem DAG requires smooth-bucket padded proofs",
            ));
        }
        let target = match cert.proof {
            ZoleanProof::Zk(_) => dsig_slab::zk::uniform_target(self.profile),
            ZoleanProof::BinPcs(_) => self.transparent.ok_or(ZoleanError::LinkMismatch(
                "theorem DAG requires a hiding proof",
            ))?,
        };
        let mut new_exports = BTreeSet::new();
        for port in &cert.bus_port_commits {
            if port.schema != ZOLEAN_PROP_BUS_SCHEMA {
                return Err(ZoleanError::LinkMismatch("expected a proposition port"));
            }
            match port.direction {
                BusPortDir::ImportHyp if !self.exports.contains_key(&port.commit) => {
                    return Err(ZoleanError::LinkMismatch("unresolved theorem import"));
                }
                BusPortDir::Export
                    if self.exports.contains_key(&port.commit)
                        || !new_exports.insert(port.commit) =>
                {
                    return Err(ZoleanError::LinkMismatch("duplicate theorem export"));
                }
                _ => {}
            }
        }
        verify_node(cert, self.profile, target)?;
        self.exports
            .extend(new_exports.into_iter().map(|k| (k, cert.goal_expr_hash)));
        self.checked += 1;
        Ok(())
    }
}
