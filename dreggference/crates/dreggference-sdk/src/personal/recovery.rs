//! Recover selected private bodies from two of three stores. DRGAOPN2
//! authenticates and encrypts. Systematic Reed–Solomon supplies availability
//! only. Retain the key, current digest and publication records separately.
//! The shards cannot replace a missing guard or authorize signatures.
pub use crate::recovery_shards::MAX_SHARD;
use crate::recovery_shards::{open, seal, MAX_PLAIN};
use dreggference_wire::receipt::sha256;
use panzk_zkvm::lair::continuation::{Pin, Policy};
use std::path::Path;
use zeroize::Zeroizing;

type Word = [u8; 32];
type Result<T> = std::result::Result<T, String>;
fn context(p: &Policy, pin: Pin, ids: &[Word]) -> Word {
    sha256(&[
        b"DRG/personal/archive/v1",
        &p.kernel,
        &p.lair_id.to_le_bytes(),
        &pin.funding,
        &pin.admission,
        ids.as_flattened(),
    ])
}

/// A private controller snapshot. The caller pins the application layout
/// and current service and grant heads in `binding`. No paths or signer
/// secrets are inferred from recovered bytes.
pub struct MachineImage<'a> {
    pub policy: &'a Policy,
    pub dir: &'a Path,
    pub payment: Pin,
    pub binding: Word,
}

impl MachineImage<'_> {
    fn scope(&self, ids: &[Word]) -> Word {
        sha256(&[
            b"DRG/personal/image/v1",
            &context(self.policy, self.payment, ids),
            &self.binding,
        ])
    }

    /// Distribute all pieces before advancing the independently protected
    /// digest. Use a high entropy key separate from signing and approval.
    pub fn backup(&self, key: &Word, controller: &[u8]) -> Result<(Word, [Vec<u8>; 3])> {
        let ids = self
            .policy
            .archive_ids(self.dir, self.payment)
            .map_err(|e| e.to_string())?;
        let archive = Zeroizing::new(
            self.policy
                .export_archive(self.dir, self.payment, &ids)
                .map_err(|e| e.to_string())?,
        );
        if 4usize
            .checked_add(archive.len())
            .and_then(|n| n.checked_add(controller.len()))
            .is_none_or(|n| n > MAX_PLAIN)
        {
            return Err("controller image too large".into());
        }
        let mut bytes = Zeroizing::new(Vec::with_capacity(4 + archive.len() + controller.len()));
        bytes.extend((archive.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&archive);
        bytes.extend_from_slice(controller);
        seal(key, &self.scope(&ids), &bytes)
    }

    /// Restore only bodies selected by surviving publication records.
    /// Validate the returned controller against its own current heads
    /// before use. Recovery never advances a head or grants a capability.
    pub fn restore(
        &self,
        key: &Word,
        expected: Word,
        shards: &[&[u8]],
    ) -> Result<Zeroizing<Vec<u8>>> {
        let ids = self
            .policy
            .archive_ids(self.dir, self.payment)
            .map_err(|e| e.to_string())?;
        let mut bytes = open(key, &self.scope(&ids), expected, shards)?;
        let n = u32::from_le_bytes(
            bytes
                .get(..4)
                .ok_or("missing archive length")?
                .try_into()
                .unwrap(),
        ) as usize;
        let end = 4usize.checked_add(n).ok_or("archive size")?;
        let archive = bytes.get(4..end).ok_or("truncated archive")?;
        self.policy
            .restore_archive(self.dir, self.payment, &ids, archive)
            .map_err(|e| e.to_string())?;
        Ok(Zeroizing::new(bytes.split_off(end)))
    }
}
