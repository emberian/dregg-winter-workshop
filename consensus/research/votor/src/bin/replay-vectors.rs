//! Offline Votor vectors, a local epoch capture, and its public verification.
use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Value};
use std::{env, fs, path::Path, process::Command};

#[path = "../../../../src/footer.rs"]
#[allow(dead_code)]
mod footer;

#[path = "replay_vectors/archive.rs"]
mod archive;
#[path = "replay_vectors/boundary.rs"]
mod boundary;
#[path = "replay_vectors/capture.rs"]
mod capture;
#[path = "../../../../src/bin/lean_replay/log.rs"]
mod log;
#[path = "replay_vectors/observe.rs"]
mod observe;
#[path = "replay_vectors/shreds.rs"]
mod shreds;

fn fixed<const N: usize>(v: &Value) -> Result<[u8; N]> {
    let mut out = [0; N];
    hex::decode_to_slice(text(v)?, &mut out)?;
    Ok(out)
}
fn text(v: &Value) -> Result<&str> {
    v.as_str().context("expected string")
}
fn num(v: &Value) -> Result<u64> {
    v.as_u64().context("expected integer")
}
fn array(v: &Value) -> Result<&[Value]> {
    Ok(v.as_array().context("expected array")?)
}

fn read(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(
        &fs::read(path).with_context(|| path.display().to_string())?,
    )?)
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [op, doc, cert] if op == "boundary" => {
            boundary::check(&read(Path::new(doc))?, Path::new(cert))
        }
        [op, dir, cert] if op == "extract" => {
            let dir = Path::new(dir);
            let doc = capture::extract(dir)?;
            boundary::check(&doc, Path::new(cert))?;
            let temp = tempfile::NamedTempFile::new_in(dir)?;
            serde_json::to_writer(temp.as_file(), &doc)?;
            temp.as_file().sync_all()?;
            temp.persist_noclobber(dir.join("boundary.json"))?;
            Ok(())
        }
        [op, archive] if op == "archive" => archive::run(Path::new(archive)),
        [op, dir, shim] if op == "observe" => observe::collect(Path::new(dir), Path::new(shim)),
        _ => bail!("archive PATH.crate | boundary FILE FROZEN_CERT | observe NEW_DIRECTORY LOOPBACK_SO | extract DIRECTORY FROZEN_CERT"),
    }
}
