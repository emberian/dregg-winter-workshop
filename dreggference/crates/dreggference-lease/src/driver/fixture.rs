//! Disposable local test processes, directories and durable records used by
//! both the native buyer driver and the ETH supervisor integration tests.
use anyhow::Result;
use dreggference_lease::eth;
use serde::Serialize;
use std::{
    fs,
    os::unix::fs::DirBuilderExt,
    path::Path,
    process::Child,
    time::{SystemTime, UNIX_EPOCH},
};

pub(super) struct ChildGuard(pub(super) Child);
impl Drop for ChildGuard {
    fn drop(&mut self) {
        if !matches!(self.0.try_wait(), Ok(Some(_))) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}
pub(super) fn now() -> Result<u64> {
    Ok(SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs())
}
pub(super) fn directory(path: &Path) -> Result<()> {
    fs::DirBuilder::new().mode(0o700).create(path)?;
    Ok(())
}
pub(super) fn put_json(path: &Path, obj: &impl Serialize) -> Result<()> {
    eth::atomic_write(path, &serde_json::to_vec(obj)?)
}
