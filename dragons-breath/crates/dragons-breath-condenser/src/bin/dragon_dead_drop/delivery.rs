//! The caller keeps an owner-controlled directory per ordered batch.
//! A pending record stores the exact ciphertext through an ambiguous send.
//! A completed record retains only its ticket and a keyed input binding.
use dragons_breath_condenser::{
    dead_drop::{
        content_address, os_rng, placement_slot, DeadDropError, Receipt, PLACEMENT_PROBES,
        SLOT_HEADER,
    },
    dead_drop_net::{
        epoch_meta, pickup_dpf_tcp, post_replicated_at, seal, unseal, DropError, Ticket,
        SEAL_OVERHEAD,
    },
    wire::os_random,
};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Write},
    net::SocketAddr,
    path::{Path, PathBuf},
};

fn parent(p: &Path) -> &Path {
    p.parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

pub(super) fn preflight(path: &Path, allow_existing: bool) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if allow_existing && meta.is_file() => {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if meta.permissions().mode() & 0o077 != 0 {
                    return Err("expected an owner-only file".into());
                }
            }
            Ok(())
        }
        Ok(_) => Err("destination already exists or is not a regular file".into()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e.to_string()),
    }
}

fn atomic(path: &Path, data: &[u8], replace: bool) -> io::Result<()> {
    let dir = parent(path);
    let staging = dir.join(format!(".drop-{}", blake3::hash(&os_random()).to_hex()));
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = options.open(&staging)?;
    let result = (|| {
        file.write_all(data)?;
        file.sync_all()?;
        drop(file);
        if replace {
            fs::rename(&staging, path)?;
        } else {
            fs::hard_link(&staging, path)?;
            fs::remove_file(&staging)?;
        }
        File::open(dir)?.sync_all()
    })();
    if result.is_err() {
        let _ = fs::remove_file(staging);
    }
    result
}

// Equal output is an idempotent local retry. Never overwrite a conflicting
// ticket, an input path, or an unrelated earlier result.
pub(super) fn publish(path: &Path, data: &[u8]) -> Result<(), String> {
    match atomic(path, data, false) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
            preflight(path, true)?;
            if fs::read(path).map_err(|e| e.to_string())? != data {
                return Err("different output already exists".into());
            }
            File::open(parent(path))
                .and_then(|dir| dir.sync_all())
                .map_err(|e| e.to_string())
        }
        Err(e) => Err(e.to_string()),
    }
}

fn binding(
    key: &[u8; 32],
    peers: [SocketAddr; 2],
    paid: bool,
    record: &[u8],
    plain: &[u8],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(key);
    h.update(b"DRGDROP/cli-outbox/v1")
        .update(format!("{}|{}|{}", peers[0], peers[1], paid).as_bytes());
    h.update(&(record.len() as u64).to_le_bytes())
        .update(record)
        .update(plain);
    *h.finalize().as_bytes()
}

fn pending(epoch: u64, peers: [SocketAddr; 2], paid: bool, plain: &[u8]) -> Vec<u8> {
    let key = os_random();
    let mut record = vec![0];
    record.extend(epoch.to_le_bytes());
    record.extend(key);
    record.extend(seal(&key, epoch, plain));
    record.extend(binding(&key, peers, paid, &record, plain));
    record
}

fn deliver(
    peers: [SocketAddr; 2],
    epoch: u64,
    sealed: &[u8],
    credential: Option<&[u8]>,
) -> Result<Receipt, String> {
    let info = epoch_meta(peers[0]).map_err(|e| e.to_string())?;
    let address = content_address(epoch, sealed);
    if info.epoch == epoch {
        let r = post_replicated_at(peers, credential, epoch, sealed).map_err(|e| e.to_string())?;
        if r.epoch != epoch || r.address != address || r.slot >= info.n_slots {
            return Err("wrong replicated receipt".into());
        }
        return Ok(r);
    }
    // Both legs may have landed immediately before rollover. Search only
    // the protocol's candidate slots, checking the original sealed bytes.
    let board = info
        .frozen_epochs
        .iter()
        .find(|b| b.epoch == epoch)
        .ok_or("saved epoch unavailable; cannot confirm prior post")?;
    if credential.is_some() {
        return Err(
            "paid post crossed rollover; preserve outbox for separate reconciliation".into(),
        );
    }
    let mut seen = std::collections::BTreeSet::new();
    for probe in 0..PLACEMENT_PROBES {
        let slot = placement_slot(epoch, &address, probe, board.n_slots);
        if !seen.insert(slot) {
            continue;
        }
        let receipt = Receipt {
            epoch,
            slot,
            address,
        };
        match pickup_dpf_tcp(peers, &receipt, &mut os_rng()) {
            Ok(bytes) if bytes == sealed => return Ok(receipt),
            Err(DropError::Board(DeadDropError::Integrity)) => continue,
            Err(e) => return Err(e.to_string()),
            _ => return Err("different recovered payload".into()),
        }
    }
    Err("post unresolved in frozen epoch; preserve outbox".into())
}

pub(super) fn submit_once(
    dir: &Path,
    i: usize,
    peers: [SocketAddr; 2],
    plain: &[u8],
    credential: Option<&[u8]>,
) -> Result<PathBuf, String> {
    let guard = File::open(dir).map_err(|e| e.to_string())?;
    guard
        .try_lock()
        .map_err(|_| "another submission is active in this directory")?;
    let out = dir.join(format!("ticket-{i}"));
    let journal = dir.join(format!(".ticket-{i}.outbox"));
    preflight(&journal, true)?;
    let paid = credential.is_some();
    let raw = match fs::read(&journal) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            preflight(&out, false)?;
            let info = epoch_meta(peers[0]).map_err(|e| e.to_string())?;
            if plain.len() > info.slot_bytes.saturating_sub(SLOT_HEADER + SEAL_OVERHEAD) {
                return Err("result exceeds board slot".into());
            }
            let bytes = pending(info.epoch, peers, paid, plain);
            publish(&journal, &bytes)?;
            bytes
        }
        Err(e) => return Err(e.to_string()),
    };
    let (record, tag) = raw.split_at(raw.len().checked_sub(32).ok_or("short outbox")?);
    let ticket = match record.first() {
        Some(1) => {
            let ticket = Ticket::from_bytes(&record[1..]).ok_or("invalid saved ticket")?;
            if tag != binding(&ticket.key, peers, paid, record, plain) {
                return Err("outbox or input changed".into());
            }
            ticket
        }
        Some(0) if record.len() >= 41 + SEAL_OVERHEAD => {
            preflight(&out, false)?;
            let epoch = u64::from_le_bytes(record[1..9].try_into().unwrap());
            let key = record[9..41].try_into().unwrap();
            if tag != binding(&key, peers, paid, record, plain) {
                return Err("outbox or input changed".into());
            }
            let sealed = &record[41..];
            if unseal(&key, epoch, sealed).map_err(|e| e.to_string())? != plain {
                return Err("different pending result".into());
            }
            let ticket = Ticket {
                receipt: deliver(peers, epoch, sealed, credential)?,
                key,
            };
            let mut done = vec![1];
            done.extend(ticket.to_bytes());
            done.extend(binding(&key, peers, paid, &done, plain));
            atomic(&journal, &done, true).map_err(|e| e.to_string())?;
            ticket
        }
        _ => return Err("unrecognized outbox".into()),
    };
    publish(&out, &ticket.to_bytes())?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dragons_breath_condenser::{
        dead_drop::Board,
        dead_drop_net::{rollover_replicated_with_admin_token, Replica, ReplicaTokens},
    };
    use std::{net::TcpListener, sync::Arc};

    struct Scratch(PathBuf);
    impl Scratch {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!(
                "db-courier-{}",
                blake3::hash(&os_random()).to_hex()
            ));
            fs::create_dir(&path).unwrap();
            Self(path)
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn spawn(t: ReplicaTokens) -> SocketAddr {
        let server = Replica::new(Board::new(12, 32, 256).unwrap(), None)
            .with_admin_tokens(t.admin, t.sync)
            .unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let a = listener.local_addr().unwrap();
        std::thread::spawn(move || Arc::new(server).serve(listener).unwrap());
        a
    }
    #[test]
    fn courier_publication_refuses_conflicting_or_linked_destinations() {
        let dir = Scratch::new();
        let file = dir.0.join("output");
        publish(&file, b"old").unwrap();
        publish(&file, b"old").unwrap();
        assert!(publish(&file, b"other").is_err());
        assert_eq!(fs::read(&file).unwrap(), b"old");
        #[cfg(unix)]
        {
            use std::os::unix::fs::{symlink, PermissionsExt};
            assert_eq!(
                fs::metadata(&file).unwrap().permissions().mode() & 0o777,
                0o600
            );
            let link = dir.0.join("link");
            symlink(&file, &link).unwrap();
            assert!(publish(&link, b"old").is_err());
        }
    }

    #[test]
    fn courier_restart_before_and_after_rollover_preserves_original_ticket() {
        let dir = Scratch::new();
        let tokens = [11u8, 22].map(|i| ReplicaTokens {
            admin: [i; 32],
            sync: [i + 1; 32],
        });
        let peers = tokens.map(spawn);
        let mut receipts = vec![];
        for i in 0..2 {
            let plain = [i as u8; 32];
            let raw = pending(12, peers, false, &plain);
            let sealed = &raw[41..raw.len() - 32];
            let pending_path = dir.0.join(format!(".ticket-{i}.outbox"));
            publish(&pending_path, &raw).unwrap();
            // Both replicas stored the sealed bytes before the sender died.
            let receipt = post_replicated_at(peers, None, 12, sealed).unwrap();
            receipts.push(receipt);
            if i == 1 {
                let meta = rollover_replicated_with_admin_token(peers, &tokens).unwrap();
                assert_eq!(meta.filled, 2);
                assert!(post_replicated_at(peers, None, 12, sealed).is_err());
            }
            assert!(submit_once(&dir.0, i, peers, b"changed", None).is_err());
            assert!(submit_once(&dir.0, i, [peers[1], peers[0]], &plain, None).is_err());
            assert_eq!(fs::read(&pending_path).unwrap(), raw);
            let path = submit_once(&dir.0, i, peers, &plain, None).unwrap();
            let bytes = fs::read(&path).unwrap();
            let ticket = Ticket::from_bytes(&bytes).unwrap();
            assert_eq!(ticket.receipt, receipt);
            assert_eq!(unseal(&ticket.key, 12, sealed).unwrap(), plain);
            // A second interruption left only the completed sender record.
            fs::remove_file(&path).unwrap();
            submit_once(&dir.0, i, peers, &plain, None).unwrap();
            assert_eq!(fs::read(&path).unwrap(), bytes);
            assert!(submit_once(&dir.0, i, peers, b"changed", None).is_err());
            let mut done = fs::read(&pending_path).unwrap();
            done[7] ^= 1;
            fs::write(&pending_path, done).unwrap();
            assert!(submit_once(&dir.0, i, peers, &plain, None).is_err());
        }
        assert_ne!(receipts[0], receipts[1]);
    }
}
