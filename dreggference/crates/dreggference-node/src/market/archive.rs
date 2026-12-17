//! An offline buyer can replace a lost private order directory from any two
//! stores. Keep the rescue key, current buyer head and job key independently.
//! Recovery always returns through the normal completed-result verifier.
use super::{close, Result};
use dreggference_sdk::{
    dreggfi_router::draw_os_bytes,
    recovery_shards::{open, seal, MAX_PLAIN, MAX_SHARD},
};
use dreggference_wire::receipt::sha256;
use std::{
    fs::File,
    io::Read,
    path::{Path, PathBuf},
};
use zeroize::Zeroizing;

const MAGIC: &[u8; 8] = b"DRGMKT02";
const FILES: [&str; 8] = [
    "order.json",
    "reserve.bin",
    "opening",
    "operator.pin",
    "funded.bin",
    "funded.pin",
    "checkpoints",
    "checkpoints.previous",
];

fn read(path: &Path, limit: usize) -> Result<Zeroizing<Vec<u8>>> {
    if !path.symlink_metadata()?.is_file() {
        return Err("expected a regular archive record".into());
    }
    let mut out = Zeroizing::new(Vec::new());
    File::open(path)?
        .take(limit as u64 + 1)
        .read_to_end(&mut out)?;
    if out.is_empty() || out.len() > limit {
        return Err("invalid archive size".into());
    }
    Ok(out)
}

pub(super) fn context() -> Result<[u8; 32]> {
    let path = std::env::var_os("DREGG_BUYER_HEAD")
        .ok_or("set DREGG_BUYER_HEAD to the protected checkpoint pin")?;
    let head = read(Path::new(&path), 32)?;
    if head.len() != 32 {
        return Err("wrong buyer head size".into());
    }
    Ok(sha256(&[b"dreggference/market/result-image/v1", &head]))
}
fn outbox(operator: &[u8]) -> Result<String> {
    if operator.len() != 32 {
        return Err("wrong archive operator".into());
    }
    Ok(format!("buyer-{}", bs58::encode(operator).into_string()))
}
fn publish(path: &Path, bytes: &[u8]) -> Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = path
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid output path")?;
    close::retain(parent, name, bytes)
}
pub(super) fn backup(args: &[String], scope: [u8; 32], operator: [u8; 32]) -> Result<()> {
    let [_, _, order, authority, a, b, c] = args else {
        return Err(
            "usage: --archive-result MODEL ORDER NEW_RESCUE_KEY SHARD_A SHARD_B SHARD_C".into(),
        );
    };
    let dir = Path::new(order);
    let journal = outbox(&operator)?;
    let paths = [authority, a, b, c].map(PathBuf::from);
    let mut private = paths[0].as_os_str().to_owned();
    private.push(".pending");
    let pending = PathBuf::from(private);
    for (i, path) in paths.iter().enumerate() {
        if paths[..i].contains(path) || path == &pending {
            return Err("archive destinations must differ".into());
        }
    }
    let mut plain = Zeroizing::new(MAGIC.to_vec());
    for name in FILES.into_iter().chain([journal.as_str()]) {
        let room = MAX_PLAIN
            .checked_sub(plain.len() + 4)
            .ok_or("order exceeds archive limit")?;
        let body = read(&dir.join(name), room)?;
        plain.extend_from_slice(&u32::try_from(body.len())?.to_le_bytes());
        plain.extend_from_slice(&body);
    }
    // Publication may have completed just before the caller lost its
    // acknowledgement. Reconfirm all three durable stores without rewriting
    // them, and refuse a different generation or even a misrouted piece.
    if !pending.try_exists()? && paths[0].try_exists()? {
        confirm_published(&paths, &scope, &plain)?;
        if context()? != scope {
            return Err("buyer head changed during reconfirmation".into());
        }
        return Ok(());
    }
    // Retain the randomized generation privately before touching any store.
    // Only reopened bytes need decryption. A fresh seal was constructed
    // directly from the exact controller snapshot above.
    let retry = pending.try_exists()?;
    let stage = if retry {
        private_file(&pending)?;
        read(&pending, 64 + 3 * MAX_SHARD)?
    } else {
        for path in &paths {
            if path.try_exists()? {
                return Err("archive destination already exists".into());
            }
        }
        let key = Zeroizing::new(draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?);
        let (digest, pieces) = seal(&key, &scope, &plain)?;
        let mut stage = Zeroizing::new(Vec::with_capacity(64 + 3 * pieces[0].len()));
        stage.extend_from_slice(&key[..]);
        stage.extend_from_slice(&digest);
        for piece in pieces {
            stage.extend(piece);
        }
        publish(&pending, &stage)?;
        stage
    };
    let (rescue, parts) = stage
        .split_at_checked(64)
        .ok_or("incomplete pending archive")?;
    if parts.is_empty() || parts.len() % 3 != 0 {
        return Err("invalid pending archive".into());
    }
    let piece_size = parts.len() / 3;
    let pieces: [&[u8]; 3] = std::array::from_fn(|i| &parts[i * piece_size..(i + 1) * piece_size]);
    if retry {
        verify_generation(rescue, &scope, &plain, pieces)?;
    }
    for (part, dest) in pieces.iter().zip(&paths[1..]) {
        if dest.try_exists()? {
            if read(dest, MAX_SHARD)?.as_slice() != *part {
                return Err("conflicting archived piece".into());
            }
        } else {
            publish(dest, part)?;
        }
    }
    if context()? != scope {
        return Err("checkpoint advanced during archive".into());
    }
    if paths[0].try_exists()? {
        private_file(&paths[0])?;
        if read(&paths[0], 64)?.as_slice() != rescue {
            return Err("conflicting rescue record".into());
        }
    } else {
        publish(&paths[0], rescue)?;
    }
    if context()? != scope {
        return Err("buyer head advanced; archive is stale".into());
    }
    std::fs::remove_file(&pending)?;
    File::open(
        pending
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
    )?
    .sync_all()?;
    eprintln!(
        "Archived {} private bytes into three {}-byte pieces",
        plain.len(),
        pieces[0].len()
    );
    Ok(())
}
fn confirm_published(paths: &[PathBuf; 4], scope: &[u8; 32], plain: &[u8]) -> Result<()> {
    private_file(&paths[0])?;
    let rescue = read(&paths[0], 64)?;
    let [a, b, c] = [
        read(&paths[1], MAX_SHARD)?,
        read(&paths[2], MAX_SHARD)?,
        read(&paths[3], MAX_SHARD)?,
    ];
    verify_generation(&rescue, scope, plain, [&a, &b, &c])
}

fn verify_generation(
    rescue: &[u8],
    scope: &[u8; 32],
    plain: &[u8],
    pieces: [&[u8]; 3],
) -> Result<()> {
    if rescue.len() != 64
        || pieces
            .iter()
            .enumerate()
            .any(|(i, p)| p.first() != Some(&(i as u8)))
    {
        return Err("invalid archive generation".into());
    }
    // A restore needs any two pieces. Confirming the backup promises
    // three usable stores, so authenticate both overlapping pairs.
    for pair in pieces.windows(2) {
        let recovered = open(
            rescue[..32].try_into()?,
            scope,
            rescue[32..].try_into()?,
            pair,
        )?;
        if recovered.as_slice() != plain {
            return Err("archive is for another snapshot".into());
        }
    }
    Ok(())
}

pub(super) fn restore(args: &[String]) -> Result<tempfile::TempDir> {
    let [_, _, key, a, b] = args else {
        return Err("usage: --recover-archive MODEL RESCUE_KEY SHARD_A SHARD_B".into());
    };
    let scope = context()?;
    private_file(Path::new(key))?;
    let rescue = read(Path::new(key), 64)?;
    if rescue.len() != 64 {
        return Err("invalid rescue key".into());
    }
    let a = read(Path::new(a), MAX_SHARD)?;
    let b = read(Path::new(b), MAX_SHARD)?;
    let plain = open(
        rescue[..32].try_into()?,
        &scope,
        rescue[32..].try_into()?,
        &[&a, &b],
    )?;
    let mut rest = plain
        .strip_prefix(MAGIC)
        .ok_or("wrong buyer archive format")?;
    let dir = tempfile::tempdir()?;
    let mut next = || -> Result<&[u8]> {
        let (len, tail) = rest.split_at_checked(4).ok_or("short record")?;
        let (record, tail) = tail
            .split_at_checked(u32::from_le_bytes(len.try_into()?) as usize)
            .ok_or("short archive")?;
        rest = tail;
        Ok(record)
    };
    for name in FILES {
        close::retain(dir.path(), name, next()?)?;
    }
    let journal = outbox(&read(&dir.path().join("operator.pin"), 32)?)?;
    close::retain(dir.path(), &journal, next()?)?;
    if !rest.is_empty() {
        return Err("trailing archive bytes".into());
    }
    Ok(dir)
}

fn private_file(path: &Path) -> Result<()> {
    use std::os::unix::fs::MetadataExt;
    let meta = path.symlink_metadata()?;
    if !meta.is_file() || meta.mode() & 0o077 != 0 || meta.nlink() != 1 {
        return Err("expected a private rescue key file".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completed_backup_retry_requires_every_original_piece() -> Result<()> {
        let d = tempfile::tempdir()?;
        let files = ["rescue", "a", "b", "c"].map(|name| d.path().join(name));
        let key = [5; 32];
        let scope = [2; 32];
        let plain = b"completed controller checkpoint";
        let (digest, pieces) = seal(&key, &scope, plain)?;
        publish(&files[0], &[key, digest].concat())?;
        for (p, bytes) in files[1..].iter().zip(&pieces) {
            publish(p, bytes)?;
        }
        confirm_published(&files, &scope, plain)?;
        assert!(confirm_published(&files, &scope, b"different snapshot").is_err());
        assert!(confirm_published(&files, &[7; 32], plain).is_err());
        std::fs::write(&files[3], &pieces[0])?;
        assert!(confirm_published(&files, &scope, plain).is_err());
        let (_, other) = seal(&key, &scope, plain)?;
        std::fs::write(&files[3], &other[2])?;
        assert!(confirm_published(&files, &scope, plain).is_err());
        assert_eq!(std::fs::read(&files[3])?, other[2]);
        Ok(())
    }
}
