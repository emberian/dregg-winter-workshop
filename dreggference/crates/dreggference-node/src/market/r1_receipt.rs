// SPDX-License-Identifier: AGPL-3.0-or-later
//! `r1-receipt`: the signed public payment summary of one encrypted order.
use crate::market::r1_report;
use ed25519_dalek::{Signer, SigningKey};
use rand_core::{OsRng, RngCore};
use serde_json::{json, Value};
use std::{
    fs::{self, File},
    io::Write,
    os::unix::fs::MetadataExt,
    path::Path,
};
use tempfile::NamedTempFile;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|x| format!("{x:02x}")).collect()
}

fn private(path: &Path) -> Result<()> {
    let m = path.symlink_metadata()?;
    if !m.is_dir() || m.mode() & 0o077 != 0 || m.uid() != unsafe { libc::geteuid() } {
        return Err("use an owner-only private directory".into());
    }
    Ok(())
}

fn identity(path: &Path) -> Result<SigningKey> {
    let parent = path.parent().ok_or("missing key directory")?;
    private(parent)?;
    if !path.try_exists()? {
        let mut file = NamedTempFile::new_in(parent)?;
        let mut seed = zeroize::Zeroizing::new([0u8; 32]);
        OsRng
            .try_fill_bytes(&mut *seed)
            .map_err(|_| "no randomness")?;
        file.write_all(&*seed)?;
        file.as_file().sync_all()?;
        file.persist_noclobber(path)?;
        File::open(parent)?.sync_all()?;
    }
    let m = path.symlink_metadata()?;
    if !m.is_file()
        || m.mode() & 0o077 != 0
        || m.len() != 32
        || m.uid() != unsafe { libc::geteuid() }
    {
        return Err("invalid receipt key".into());
    }
    let bytes = zeroize::Zeroizing::new(fs::read(path)?);
    Ok(SigningKey::from_bytes(bytes.as_slice().try_into()?))
}

fn receipt(order: &Path, key: &SigningKey) -> Result<Value> {
    let mut report = r1_report::inspect(order)?;
    // A public hash of two tokens would permit dictionary guesses. Bind
    // delivery to this order with an opening that only the key's holder can make again.
    let blind = zeroize::Zeroizing::new(blake3::derive_key(
        "DreggFi/R1/order-opening/v1",
        key.as_bytes(),
    ));
    let opening = blake3::keyed_hash(&blind, &report.terminal);
    let commitment = dreggference_wire::receipt::sha256(&[
        b"DreggFi/R1/delivery/v1\0",
        opening.as_bytes(),
        &report.delivery,
    ]);
    report.summary["commitment"] = hex(&commitment).into();
    let payload = serde_json::to_string(&report.summary)?;
    let sig = key.sign(format!("DreggFi/R1/receipt/v1\0{payload}").as_bytes());
    Ok(json!({"public_key":hex(key.verifying_key().as_bytes()),"signature":hex(&sig.to_bytes()),"payload":payload}))
}

pub(super) fn run(args: &[String]) -> Result<()> {
    let [order, key] = args else {
        return Err("expected two arguments; see help".into());
    };
    let key = identity(&std::path::absolute(key)?)?;
    println!("{}", receipt(Path::new(order), &key)?);
    Ok(())
}
