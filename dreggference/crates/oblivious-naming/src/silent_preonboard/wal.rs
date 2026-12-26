// SPDX-License-Identifier: AGPL-3.0-or-later
//! The belt WAL authenticates one variable-size snapshot by digest. First sync a
//! prepared snapshot, then commit its digest, then replace the old snapshot and
//! sync its directory before delivery. A restart resolves the commit by digest.
//! No previous master is retained after a successful delivery.
use super::*;
use std::io::{self, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};

type Error = SilentPreOnboardError;
type Cache = BTreeMap<Tag, ([u8; 32], ModeESealedShare)>;
const CORRUPT: &str = "seat snapshot does not match the authenticated checkpoint";

fn invalid() -> Error {
    Error::DurableWal(CORRUPT.into())
}

fn storage(e: impl std::fmt::Debug) -> Error {
    Error::DurableWal(format!("{e:?}"))
}

fn sync_parent(path: &Path) -> Result<(), Error> {
    fs::File::open(path.parent().ok_or_else(invalid)?)
        .and_then(|dir| dir.sync_all())
        .map_err(storage)
}

fn install(prepared: &Path, path: &Path) -> Result<(), Error> {
    fs::rename(prepared, path).map_err(storage)?;
    sync_parent(path)
}

fn take<const N: usize>(data: &mut &[u8]) -> Result<[u8; N], Error> {
    let (head, tail) = data.split_at_checked(N).ok_or_else(invalid)?;
    *data = tail;
    head.try_into().map_err(storage)
}

fn blob<'a>(data: &mut &'a [u8]) -> Result<&'a [u8], Error> {
    let size = usize::try_from(u64::from_le_bytes(take(data)?)).map_err(storage)?;
    let (head, tail) = data.split_at_checked(size).ok_or_else(invalid)?;
    *data = tail;
    Ok(head)
}

fn put_blob(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}

fn snapshot_digest(raw: &[u8]) -> [u8; 32] {
    tshake32(&[b"DRGPONB/SEAT-WAL/v2", raw])
}

impl SilentPreOnboardSeat {
    fn snapshot(&self, generation: u64) -> Zeroizing<Vec<u8>> {
        let mut raw = Zeroizing::new(Vec::new());
        raw.extend_from_slice(&generation.to_le_bytes());
        raw.extend_from_slice(&self.commitment_bytes_56());
        raw.extend_from_slice(&seat_pk_digest(&self.auth_pk));
        raw.extend_from_slice(&seat_pk_digest(&self.ledger_pk));
        put_blob(&mut raw, &self.master.export());
        for (tag, (id, share)) in &self.cache {
            raw.extend_from_slice(&tag.encode());
            raw.extend_from_slice(id);
            raw.extend_from_slice(&share.claim_policy_commit);
            raw.extend_from_slice(&share.claim_nullifier);
            raw.extend_from_slice(&share.ek_r);
            raw.extend_from_slice(&share.kem_ct);
            raw.extend_from_slice(&share.siv);
            put_blob(&mut raw, &share.body);
            put_blob(&mut raw, &share.signature);
        }
        raw
    }

    pub(super) fn persist(&mut self) -> Result<(), Error> {
        // Any I/O failure requires reopening, even when a complete packet is in memory.
        self.failed = true;
        let state = self.wal.load().map_err(storage)?;
        let generation = self.checkpoint().generation.checked_add(1).ok_or_else(invalid)?;
        let raw = self.snapshot(generation);
        let next = BeltLatchState::latched(BeltLatchRecord {
            epoch: state.next_epoch,
            msg_digest: snapshot_digest(&raw),
            retry_salt: [0; 32],
        })
        .ok_or_else(invalid)?;
        let prepared = self.master_store_path.with_extension("prepared");
        let mut f = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(&prepared)
            .map_err(storage)?;
        f.write_all(&raw).and_then(|_| f.sync_all()).map_err(storage)?;
        drop(f);
        sync_parent(&prepared)?;
        self.wal.sync_persist(&next).map_err(storage)?;
        install(&prepared, &self.master_store_path)?;
        self.failed = false;
        Ok(())
    }

    pub(super) fn recover(
        wal: &FsBeltWal,
        path: &Path,
        epoch: &Epoch,
        auth_pk: &[u8],
        ledger_pk: &[u8],
    ) -> Result<(Master, Cache), Error> {
        let state = wal.load().map_err(storage)?;
        if !state.has_in_flight {
            return Err(invalid());
        }
        let prepared = path.with_extension("prepared");
        let read = |file: &Path| -> Result<Option<Zeroizing<Vec<u8>>>, Error> {
            let meta = match fs::symlink_metadata(file) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
                other => other.map_err(storage)?,
            };
            if !meta.is_file() || meta.permissions().mode() & 0o777 != 0o600 {
                return Err(invalid());
            }
            let bytes = Zeroizing::new(fs::read(file).map_err(storage)?);
            Ok((snapshot_digest(&bytes) == state.record.msg_digest).then_some(bytes))
        };
        let raw = if let Some(raw) = read(path)? {
            // An uncommitted prepare never authorized a delivery.
            match fs::remove_file(&prepared) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                r => r.map_err(storage)?,
            }
            sync_parent(path)?;
            raw
        } else {
            let raw = read(&prepared)?.ok_or_else(invalid)?;
            install(&prepared, path)?;
            raw
        };
        let data = &mut raw.as_slice();
        let commitment = epoch.commitment();
        let commitment_56 = encode_schedule_commitment_56(&commitment);
        let seat_mldsa_pk_digest = seat_pk_digest(auth_pk);
        if u64::from_le_bytes(take(data)?) != wal.checkpoint().generation
            || take::<56>(data)? != commitment_56
            || take::<32>(data)? != seat_mldsa_pk_digest
            || take::<32>(data)? != seat_pk_digest(ledger_pk)
        {
            return Err(invalid());
        }
        let master = Master::import(blob(data)?)?;
        let mut cache = BTreeMap::new();
        while !data.is_empty() {
            let tag = Tag::decode(&take::<41>(data)?)?;
            let id = take(data)?;
            let share = ModeESealedShare {
                seat: commitment.member,
                slot_tag: tag,
                commitment_56,
                seat_mldsa_pk_digest,
                claim_policy_commit: take(data)?,
                claim_nullifier: take(data)?,
                ek_r: take(data)?,
                kem_ct: take(data)?,
                siv: take(data)?,
                body: blob(data)?.to_vec(),
                signature: blob(data)?.to_vec(),
            };
            if master.covers(tag) || cache.insert(tag, (id, share)).is_some() {
                return Err(invalid());
            }
        }
        Ok((master, cache))
    }
}
