//! A complete replay input is durable before its digest can win. A missing
//! winner blob is an availability error, never permission to start over.
use super::*;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::sync::atomic::{AtomicU64, Ordering};

pub(in crate::lair) fn head(portal: &AnchorPortalHost, dir: &Path, key: Id) -> Result<Option<Id>> {
    portal
        .published_successor(dir, key)
        .map_err(WireError::nested)
}

fn name(id: Id) -> String {
    id.iter().map(|v| format!("{v:02x}")).collect()
}
fn address(bytes: &[u8]) -> Id {
    hash(b"LSOLEVM1/blob", &[bytes])
}

// Avoid concurrent calls to an external signer for the same admission.
// The portal, not this advisory lock, enforces immutable decisions.
pub(in crate::lair) fn signing_lock(dir: &Path, id: Id) -> Result<File> {
    let f = File::open(dir.join(name(id))).map_err(WireError::nested)?;
    f.lock().map_err(WireError::nested)?;
    Ok(f)
}

pub(in crate::lair) fn read(dir: &Path, id: Id) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    File::open(dir.join(name(id)))
        .and_then(|f| f.take(65537).read_to_end(&mut bytes))
        .map_err(WireError::nested)?;
    require(
        bytes.len() <= 65536 && address(&bytes) == id,
        "archive digest",
    )?;
    Ok(bytes)
}

pub(in crate::lair) fn commit(
    portal: &AnchorPortalHost,
    dir: &Path,
    key: Id,
    bytes: &[u8],
) -> Result<Id> {
    let id = store(dir, bytes)?;
    portal
        .publish_successor(dir, key, id)
        .map_err(WireError::nested)?;
    Ok(id)
}

// Only commit publishes decisions. Recovery is allowed to fill an omission
// but never to create or replace a head, even on an empty volume.
fn store(dir: &Path, bytes: &[u8]) -> Result<Id> {
    require(bytes.len() <= 65536, "archive size")?;
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let id = address(bytes);
    let path = dir.join(name(id));
    let (tmp, mut file) = loop {
        let tmp = dir.join(format!(
            ".order-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        match OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(WireError::nested(e)),
        }
    };
    let staged = file
        .write_all(bytes)
        .and_then(|_| file.sync_all())
        .and_then(|_| fs::hard_link(&tmp, path));
    let _ = fs::remove_file(tmp);
    if let Err(e) = staged {
        if e.kind() != std::io::ErrorKind::AlreadyExists {
            return Err(WireError::nested(e));
        }
        require(read(dir, id)? == bytes, "conflicting archive object")?;
    }
    File::open(dir)
        .and_then(|d| d.sync_all())
        .map_err(WireError::nested)?;
    Ok(id)
}

impl Policy {
    /// Content addresses selected by the live publication service, in order:
    /// approval, funding, optional signing decision, optional terminal signatures.
    /// These reads work without the bodies. The guard must survive independently.
    pub fn archive_ids(&self, dir: &Path, pin: Pin) -> Result<Vec<Id>> {
        let (guard, slot) = self.latch_domain()?;
        let portal = self.portal()?;
        let owner = head(&guard, dir, hash(OWNER, &[&slot]))?
            .ok_or(WireError::Invalid("missing callback decision"))?;
        require(
            head(&portal, dir, pin.funding)? == Some(pin.admission),
            "missing funding decision",
        )?;
        let mut ids = vec![owner, pin.admission];
        // Decisions are immutable. Read in reverse publication order so
        // an observed terminal must have a preceding draft.
        let terminal = head(&portal, dir, pin.admission)?;
        if let Some(draft) = head(&guard, dir, slot)? {
            ids.push(draft);
        } else {
            require(terminal.is_none(), "missing signing decision")?;
        }
        ids.extend(terminal);
        Ok(ids)
    }

    /// Canonical length-prefixed private bodies only. No paths, locks or
    /// publication records are exported. Caller should seal the result.
    pub fn export_archive(&self, dir: &Path, pin: Pin, ids: &[Id]) -> Result<Vec<u8>> {
        require(
            self.archive_ids(dir, pin)? == ids,
            "stale archive selection",
        )?;
        let mut w = WireWriter::new();
        for (i, &id) in ids.iter().enumerate() {
            let body = read(dir, id)?;
            require(
                i == 0 || body.starts_with(&ids[i - 1]),
                "archive predecessor",
            )?;
            w.blob(&body);
        }
        require(
            self.archive_ids(dir, pin)? == ids,
            "archive advanced during export",
        )?;
        Ok(w.finish())
    }

    /// Verify all selected preimages before the first write. Interrupted
    /// installs may be retried. No existing file is overwritten. Call resume
    /// or recover_at afterwards for the normal application authorization.
    pub fn restore_archive(&self, dir: &Path, pin: Pin, ids: &[Id], bytes: &[u8]) -> Result<()> {
        require(
            self.archive_ids(dir, pin)? == ids,
            "stale archive selection",
        )?;
        let mut r = WireReader::new(bytes)?;
        let mut bodies = Vec::with_capacity(ids.len());
        for (i, &id) in ids.iter().enumerate() {
            let body = r.blob(65536)?;
            require(
                address(body) == id && (i == 0 || body.starts_with(&ids[i - 1])),
                "archive preimage",
            )?;
            bodies.push(body);
        }
        r.end()?;
        for body in bodies {
            store(dir, body)?;
        }
        require(
            self.archive_ids(dir, pin)? == ids,
            "archive advanced during restore",
        )
    }
}

impl Pending {
    pub(super) fn encode(&self) -> Vec<u8> {
        let mut w = WireWriter::new();
        w.raw(&self.terms.encode());
        w.u64(self.funded_at);
        let q = &self.request;
        for part in [
            q.caller,
            q.target_cell_or_class,
            q.method_tag,
            q.callback_target,
        ] {
            w.raw(&part);
        }
        w.blob(&q.payload);
        w.u64(q.attached_asset);
        w.u128(q.attached_amount);
        w.u64(q.return_asset);
        w.u128(q.min_return_floor);
        w.u64(q.expiry_era);
        for x in q.bus_salt {
            w.u64(x);
        }
        w.u64(self.handle.soon_id);
        w.raw(&self.handle.request_port_commit48);
        w.raw(&self.handle.wheel_commit.root);
        w.raw(&self.origin);
        w.finish()
    }
}

impl Confirmed {
    pub fn encode(&self) -> Result<Vec<u8>> {
        require(self.proof.witness.len() <= 50000, "execution evidence size")?;
        let mut w = WireWriter::new();
        w.flag(self.proof.absence);
        w.raw(&self.proof.checkpoint);
        w.raw(&self.proof.certificate);
        w.blob(&self.proof.witness);
        w.raw(&self.bank_receipt);
        Ok(w.finish())
    }
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        let mut r = WireReader::new(bytes)?;
        let out = Self {
            proof: Evidence {
                absence: r.flag()?,
                checkpoint: r.arr()?,
                certificate: r.arr()?,
                witness: r.blob(50000)?.to_vec(),
            },
            bank_receipt: r.arr()?,
        };
        r.end()?;
        Ok(out)
    }
}
