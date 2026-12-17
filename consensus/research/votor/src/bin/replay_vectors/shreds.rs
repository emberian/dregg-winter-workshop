//! Read data_shred from a stopped local ledger. A private RocksDB secondary
//! keeps any recovered log state and metadata out of the original directory.
use std::{env, path::Path, process::Command};

pub fn shreds(db: &Path, slot: u64) -> Result<Vec<Vec<u8>>, Box<dyn std::error::Error>> {
    let secondary = tempfile::tempdir()?;
    let result = Command::new(env::var_os("LDB").unwrap_or_else(|| "ldb".into()))
        .arg(format!("--db={}", db.canonicalize()?.display()))
        .arg(format!("--secondary_path={}", secondary.path().display()))
        .args([
            "--column_family=data_shred",
            "--hex",
            "--ignore_unknown_options",
            "scan",
        ])
        .arg(format!("--from=0x{slot:016X}0000000000000000"))
        .arg(format!("--to=0x{slot:016X}0000000000008000"))
        .output()?;
    if !result.status.success() {
        return Err(format!(
            "ldb scan failed: {}",
            String::from_utf8_lossy(&result.stderr)
        )
        .into());
    }
    let mut rows = Vec::new();
    for line in std::str::from_utf8(&result.stdout)?.lines() {
        let (key, value) = line
            .strip_prefix("0x")
            .and_then(|s| s.split_once(" ==> 0x"))
            .ok_or("ldb scan format")?;
        let raw = hex::decode(value)?;
        if key != format!("{slot:016X}{:016X}", rows.len()) || raw.len() != 1203 {
            return Err("unexpected slot, missing index or incorrect shred length".into());
        }
        rows.push(raw);
    }
    if rows.len() < 96 || rows.len() % 32 != 0 || rows.last().unwrap()[85] & 0xc0 != 0xc0 {
        return Err("incomplete FEC groups".into());
    }
    Ok(rows)
}
