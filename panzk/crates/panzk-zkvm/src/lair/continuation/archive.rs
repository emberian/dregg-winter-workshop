//! A complete replay input is durable before its digest can win. A missing
//! winner blob is an availability error, never permission to start over.
use super::*;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::sync::atomic::{AtomicU64, Ordering};

pub(super) fn head(portal: &AnchorPortalHost, dir: &Path, key: Id) -> Result<Option<Id>> {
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
pub(super) fn signing_lock(dir: &Path, id: Id) -> Result<File> {
    let f = File::open(dir.join(name(id))).map_err(WireError::nested)?;
    f.lock().map_err(WireError::nested)?;
    Ok(f)
}

pub(super) fn read(dir: &Path, id: Id) -> Result<Vec<u8>> {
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

pub(super) fn commit(portal: &AnchorPortalHost, dir: &Path, key: Id, bytes: &[u8]) -> Result<Id> {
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
    portal
        .publish_successor(dir, key, id)
        .map_err(WireError::nested)?;
    Ok(id)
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
