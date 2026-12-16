//! Recover selected private bodies from two of three stores. DRGAOPN2
//! authenticates and encrypts. Systematic Reed–Solomon supplies availability
//! only. Retain the key, current digest and publication records separately.
//! The shards cannot replace a missing guard or authorize signatures.
use dregg_onion::coded::{rs_encode, rs_reconstruct, CodeParams};
use dreggference_wire::receipt::sha256;
use panzk_passkey::prf_custody::{open_audit_note_opening, seal_audit_note_opening};
use panzk_zkvm::lair::continuation::{Pin, Policy};
use std::path::Path;
use zeroize::Zeroizing;

type Word = [u8; 32];
type Result<T> = std::result::Result<T, String>;
// Bounded controller bundle including service evidence. Larger independent
// ledgers require their own pinned archive.
const MAX_PLAIN: usize = 1 << 20;
const OVERHEAD: usize = 64;
const HEADER: usize = 1 + 4 + 3 * 32;

/// Bound each remote read before allocating the receive buffer.
pub const MAX_SHARD: usize = HEADER + (MAX_PLAIN + OVERHEAD).div_ceil(2);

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

fn digest(context: &Word, manifest: &[u8]) -> Word {
    sha256(&[b"DRG/personal/shards/v1", context, manifest])
}

fn seal(key: &Word, context: &Word, plain: &[u8]) -> Result<(Word, [Vec<u8>; 3])> {
    if *key == [0; 32] || plain.len() > MAX_PLAIN {
        return Err("invalid archive key or size".into());
    }
    let sealed =
        seal_audit_note_opening(key, context, plain).map_err(|_| "archive encryption failed")?;
    let code = CodeParams::new(2, 1).map_err(|e| e.to_string())?;
    let pieces = rs_encode(code, &sealed, sealed.len().div_ceil(2)).map_err(|e| e.to_string())?;
    // Repeat the short manifest so that a broken store can be discarded
    // before the decoder chooses its preferred two shards.
    let mut manifest = (sealed.len() as u32).to_le_bytes().to_vec();
    for piece in &pieces {
        manifest.extend(sha256(&[piece]));
    }
    let shards = std::array::from_fn(|i| [[i as u8].as_slice(), &manifest, &pieces[i]].concat());
    Ok((digest(context, &manifest), shards))
}

fn open(
    key: &Word,
    context: &Word,
    expected: Word,
    shards: &[&[u8]],
) -> Result<Zeroizing<Vec<u8>>> {
    if *key == [0; 32] || !(2..=3).contains(&shards.len()) {
        return Err("need a key and two or three shards".into());
    }
    let mut good = Vec::new();
    let mut len = 0;
    for &shard in shards {
        if !(HEADER..=MAX_SHARD).contains(&shard.len())
            || digest(context, &shard[1..HEADER]) != expected
        {
            continue;
        }
        let i = usize::from(shard[0]);
        let n = u32::from_le_bytes(shard[1..5].try_into().unwrap()) as usize;
        let piece = &shard[HEADER..];
        if i >= 3
            || !(OVERHEAD..=MAX_PLAIN + OVERHEAD).contains(&n)
            || piece.len() != n.div_ceil(2)
            || shard[5 + 32 * i..5 + 32 * (i + 1)] != sha256(&[piece])
        {
            continue;
        }
        len = n;
        good.push((i, piece));
    }
    if good.len() < 2 {
        return Err("missing current authenticated shards".into());
    }
    let code = CodeParams::new(2, 1).map_err(|e| e.to_string())?;
    let mut sealed = rs_reconstruct(code, &good, len.div_ceil(2)).map_err(|e| e.to_string())?;
    sealed.truncate(len);
    open_audit_note_opening(key, context, &sealed).map_err(|_| "archive decryption failed".into())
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
        if controller.len() > MAX_PLAIN - 4 - archive.len() {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_distinct_current_stores_and_separate_key() {
        let key = [9; 32];
        let scope = [7; 32];
        let data = vec![0x53; 24401];
        let (known, [a, b, c]) = seal(&key, &scope, &data).unwrap();
        for pair in [[&a[..], &b[..]], [&c, &a], [&b, &c]] {
            assert_eq!(open(&key, &scope, known, &pair).unwrap().as_slice(), data);
        }
        let mut broken = a.clone();
        broken[HEADER] ^= 1;
        let (_, old) = seal(&key, &scope, &data).unwrap();
        assert_eq!(
            open(&key, &scope, known, &[&broken, &b, &c])
                .unwrap()
                .as_slice(),
            data
        );
        assert!(open(&key, &scope, known, &[&a, &a]).is_err());
        assert!(open(&key, &scope, known, &[&a, &old[1]]).is_err());
        assert!(open(&key, &scope, known, &[&a, &broken]).is_err());
        assert!(open(&key, &scope, known, &[&a, &b[..HEADER - 1]]).is_err());
        assert!(open(&[8; 32], &scope, known, &[&a, &b]).is_err());
        assert!(open(&key, &[3; 32], known, &[&a, &b]).is_err());
        assert!(open(&key, &scope, [0; 32], &[&a, &b]).is_err());
        let mut relabelled = b.clone();
        relabelled[0] = 2;
        assert!(open(&key, &scope, known, &[&a, &relabelled]).is_err());
    }
}
