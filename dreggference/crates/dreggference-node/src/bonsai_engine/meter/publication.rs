//! All controllers must publish each step under one kernel and trusted
//! durable directory. One slot orders continuation against transfer.
//! A lease-wide index permits retirement checks without scanning steps.
use super::{engine_err, handoff_predecessor, sha256, HandoffWinner, InferenceError};
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms as Terms;
use panzk_zkvm::anchor_powercall::{AnchorPortalHost, PublicationError};
use std::path::Path;

type Digest = [u8; 32];
#[derive(Clone, Copy)]
struct Boundary {
    lease: Digest,
    paid: u32,
    response: Digest,
}

// Keep competing responses on the same key. The high bit distinguishes
// incomplete transfers from continuations even before indexing.
fn slot(lease: Digest, paid: u32) -> Digest {
    sha256(&[b"DRGHNDO1/boundary/v1", &lease, &paid.to_le_bytes()])
}

fn continuation(response: Digest) -> Digest {
    let mut value = sha256(&[b"DRGHNDO1/continue/v1", &response]);
    value[0] &= 0x7f;
    value
}

fn transfer(response: Digest, candidate: Digest) -> Digest {
    let mut value = sha256(&[b"DRGHNDO1/transfer/v1", &response, &candidate]);
    value[0] |= 0x80;
    value
}

fn consumed() -> InferenceError {
    engine_err("paid boundary already consumed")
}

pub struct PortalHandoff<'a> {
    portal: &'a AnchorPortalHost,
    directory: &'a Path,
    boundary: Option<Boundary>,
}

impl<'a> PortalHandoff<'a> {
    pub fn new(portal: &'a AnchorPortalHost, directory: &'a Path) -> Self {
        Self {
            portal,
            directory,
            boundary: None,
        }
    }

    pub fn at_boundary(
        portal: &'a AnchorPortalHost,
        directory: &'a Path,
        scope: Digest,
        terms: &Terms,
        paid: u32,
        response: Digest,
    ) -> Result<Self, InferenceError> {
        if paid == 0 || u64::from(paid) > terms.max_ticks {
            return Err(engine_err("invalid handoff tick"));
        }
        let mut this = Self::new(portal, directory);
        let lease = handoff_predecessor(scope, terms);
        this.check_prior(lease, paid, response)?;
        this.boundary = Some(Boundary {
            lease,
            paid,
            response,
        });
        Ok(this)
    }

    fn read(&self, key: Digest) -> Result<Option<Digest>, InferenceError> {
        self.portal
            .published_successor(self.directory, key)
            .map_err(|e| engine_err(format!("read boundary decision: {e}")))
    }

    fn write(&self, key: Digest, value: Digest) -> Result<(), InferenceError> {
        match self.portal.publish_successor(self.directory, key, value) {
            Ok(_) => Ok(()),
            Err(PublicationError::Conflict { .. }) => Err(consumed()),
            Err(e) => Err(engine_err(format!("publish boundary decision: {e}"))),
        }
    }

    fn check_prior(
        &self,
        lease: Digest,
        paid: u32,
        response: Digest,
    ) -> Result<(), InferenceError> {
        let valid = if paid == 0 {
            response == [0; 32]
        } else {
            self.read(slot(lease, paid - 1))? == Some(continuation(response))
        };
        if !valid {
            return Err(engine_err("unconfirmed previous continuation"));
        }
        Ok(())
    }

    /// Reserve a verified result before resolving its Powercall.
    pub(super) fn continue_step(
        &self,
        scope: Digest,
        terms: &Terms,
        paid: u32,
        response: Digest,
        next: Digest,
    ) -> Result<(), InferenceError> {
        if u64::from(paid) >= terms.max_ticks {
            return Err(engine_err("exhausted continuation"));
        }
        let lease = handoff_predecessor(scope, terms);
        self.check_prior(lease, paid, response)?;
        let key = slot(lease, paid);
        let value = continuation(next);
        if self.read(lease)?.is_some() && self.read(key)? != Some(value) {
            return Err(consumed());
        }
        self.write(key, value)
    }

    /// After checking every paid step, verify that the next boundary
    /// was vacant when observed. This includes a lease with zero steps.
    /// A transfer may already hold the slot before its index is visible.
    /// No lock is held against subsequent publications.
    pub fn confirm_tip(&self, lease: Digest, paid: u32) -> Result<(), InferenceError> {
        if self.read(lease)?.is_some() || self.read(slot(lease, paid))?.is_some() {
            return Err(engine_err("published decision beyond audited prefix"));
        }
        Ok(())
    }

    /// Read-only receipt check for a continuation at a lease's
    /// handoff_predecessor key. Both tick and response refer to the
    /// preceding paid checkpoint, starting from (0, [0; 32]).
    pub fn confirm_step(
        &self,
        lease: Digest,
        paid: u32,
        response: Digest,
        next: Digest,
    ) -> Result<(), InferenceError> {
        self.check_prior(lease, paid, response)?;
        if self.read(slot(lease, paid))? != Some(continuation(next)) {
            return Err(engine_err(
                "missing or conflicting continuation for resolved call",
            ));
        }
        Ok(())
    }
}

impl HandoffWinner for PortalHandoff<'_> {
    fn validate_publication(&self, directory: Option<&Path>) -> Result<(), InferenceError> {
        if directory != Some(self.directory) {
            return Err(engine_err(
                "handoff authority belongs to another publication directory",
            ));
        }
        Ok(())
    }

    fn validate_kernel(&self, kernel: Digest) -> Result<(), InferenceError> {
        if self.portal.vk_kernel() != kernel {
            return Err(engine_err("handoff authority belongs to another kernel"));
        }
        Ok(())
    }

    fn validate_boundary(
        &self,
        predecessor: Digest,
        paid: u32,
        response: Digest,
    ) -> Result<(), InferenceError> {
        if !matches!(self.boundary, Some(b) if (b.lease,b.paid,b.response) == (predecessor,paid,response))
        {
            return Err(engine_err("wrong handoff publication boundary"));
        }
        Ok(())
    }

    fn lookup(&self, predecessor: Digest) -> Result<Option<Digest>, InferenceError> {
        let Some(b) = self.boundary else {
            return self.read(predecessor);
        };
        self.validate_boundary(predecessor, b.paid, b.response)?;
        self.check_prior(predecessor, b.paid, b.response)?;
        let index = self.read(predecessor)?;
        let choice = self.read(slot(predecessor, b.paid))?;
        // Only unbound lookup reports the winner across all boundaries.
        // A bound handle must never accept a grant at a later checkpoint.
        if choice.is_some_and(|d| d[0] & 0x80 == 0) {
            return Err(engine_err(
                "stale handoff checkpoint: paid boundary already consumed",
            ));
        }
        if index.is_some_and(|d| choice != Some(transfer(b.response, d))) {
            return Err(engine_err("handoff index disagrees with paid boundary"));
        }
        // An unindexed transfer can only be completed by the same candidate.
        Ok(index)
    }

    fn choose(&mut self, predecessor: Digest, candidate: Digest) -> Result<Digest, InferenceError> {
        let b = self
            .boundary
            .ok_or_else(|| engine_err("missing handoff boundary"))?;
        if self.lookup(predecessor)?.is_some_and(|d| d != candidate) {
            return Err(consumed());
        }
        self.write(slot(predecessor, b.paid), transfer(b.response, candidate))?;
        self.write(predecessor, candidate)?;
        Ok(candidate)
    }
}

#[cfg(test)]
mod tests;
