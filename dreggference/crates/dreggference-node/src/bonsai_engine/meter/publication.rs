//! Bind one policy-approved handoff to a shared AnchorPortalHost decision.
//! Controllers must share the same trusted, durable directory and kernel.
//! This orders choices for one donor. It cannot adjudicate independent mirrors.
use super::{engine_err, HandoffWinner, InferenceError};
use panzk_zkvm::anchor_powercall::{AnchorPortalHost, PublicationError};
use std::path::Path;

type Digest = [u8; 32];

pub struct PortalHandoff<'a> {
    portal: &'a AnchorPortalHost,
    directory: &'a Path,
}

impl<'a> PortalHandoff<'a> {
    pub fn new(portal: &'a AnchorPortalHost, directory: &'a Path) -> Self {
        Self { portal, directory }
    }
}

impl HandoffWinner for PortalHandoff<'_> {
    fn lookup(&self, predecessor: Digest) -> Result<Option<Digest>, InferenceError> {
        self.portal
            .published_successor(self.directory, predecessor)
            .map_err(|e| engine_err(format!("read handoff decision: {e}")))
    }

    fn choose(&mut self, predecessor: Digest, candidate: Digest) -> Result<Digest, InferenceError> {
        match self
            .portal
            .publish_successor(self.directory, predecessor, candidate)
        {
            Ok(_) => Ok(candidate),
            Err(PublicationError::Conflict { winner }) => Ok(winner),
            Err(e) => Err(engine_err(format!("publish handoff decision: {e}"))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_kernel_recovers_one_winner_after_restart() {
        let directory = tempfile::tempdir().unwrap();
        let open = |kernel| AnchorPortalHost::new([kernel; 32], 400, 6, false).unwrap();
        let key = [1; 32];
        let chosen = [2; 32];
        {
            let host = open(7);
            let mut publisher = PortalHandoff::new(&host, directory.path());
            assert_eq!(publisher.lookup(key).unwrap(), None);
            assert_eq!(publisher.choose(key, chosen).unwrap(), chosen);
        }
        let host = open(7);
        let mut retry = PortalHandoff::new(&host, directory.path());
        assert_eq!(retry.lookup(key).unwrap(), Some(chosen));
        assert_eq!(retry.choose(key, [3; 32]).unwrap(), chosen);
        assert_eq!(retry.choose(key, chosen).unwrap(), chosen);
        assert_eq!(
            PortalHandoff::new(&open(8), directory.path())
                .lookup(key)
                .unwrap(),
            None
        );
    }
}
