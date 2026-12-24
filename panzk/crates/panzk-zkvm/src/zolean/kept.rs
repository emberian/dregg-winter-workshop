// SPDX-License-Identifier: AGPL-3.0-or-later
//! Certificates kept in a directory once they are made.
//!
//! The proof of a kernel certificate takes minutes and some ten gigabytes, and tests, tools and nodes that are about something else need the
//! same few. Whoever is given a certificate checks it, so where it comes from does not matter. A file is named by all that it was
//! made from, and is taken only when its receiver accepts it: one of another prover, book or format is made again.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::keccak::digest50_framed;

use super::{HolographicEnv, ZoleanCert, ZoleanWitness, zklean_semvm_program};
use crate::zklean::ZkLeanTables;

/// The directory that `SSQ_ADMISSIONS` names.
pub fn dir() -> Option<PathBuf> {
    std::env::var_os("SSQ_ADMISSIONS").map(PathBuf::from)
}

/// What the file of `stem` made from `of` holds in `dir`, when `read` accepts it. Else what `make` makes, which is written there, and
/// how long that took. A directory that cannot be written to keeps nothing.
pub fn kept<T>(
    dir: Option<&Path>,
    (stem, kind): (&str, &str),
    of: &[&[u8]],
    read: impl Fn(&[u8]) -> Option<T>,
    make: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<(T, Option<Duration>), String> {
    let name: String = digest50_framed(b"panzk/kept/v1", of)[..8].iter().map(|b| format!("{b:02x}")).collect();
    let file = dir.map(|d| d.join(format!("{stem}-{name}.{kind}")));
    if let Some(t) = file.as_ref().and_then(|f| std::fs::read(f).ok()).and_then(|b| read(&b)) {
        return Ok((t, None));
    }
    let start = Instant::now();
    let bytes = make().map_err(|e| format!("{stem}: {e}"))?;
    let took = start.elapsed();
    let made = read(&bytes).ok_or_else(|| format!("{stem}: what was just made is refused"))?;
    if let Some(f) = file {
        // Complete or not there, whoever else makes the same one.
        let part = f.with_extension(format!("{kind}.{}", std::process::id()));
        let written = std::fs::create_dir_all(dir.expect("a directory")).and_then(|()| std::fs::write(&part, &bytes)).and_then(|()| std::fs::rename(&part, &f));
        if let Err(e) = written {
            eprintln!("{} is not kept: {e}", f.display());
        }
    }
    Ok((made, Some(took)))
}

/// A hiding certificate of the statement whose private Lean proof is `tables` (a `.zlwit` file), in the environment `env`.
pub fn certificate(
    dir: Option<&Path>,
    stem: &str,
    tables: &str,
    env: &HolographicEnv,
    profile: BinZkProfile,
    padded: bool,
    seed: [u8; 32],
) -> Result<(Vec<u8>, Option<Duration>), String> {
    let wit = ZkLeanTables::parse(tables).map_err(|e| format!("{stem}: {e:?}"))?;
    let wit = ZoleanWitness::from_zlwit_in_env(&wit, env, &Default::default()).map_err(|e| format!("{stem}: {e:?}"))?;
    let goal = wit.compute_goal_hash().map_err(|e| format!("{stem}: {e:?}"))?;
    let form = [profile.id(), u8::from(padded)];
    kept(
        dir,
        (stem, "zolean"),
        &[tables.as_bytes(), &env.env_root, zklean_semvm_program().book_digest(), &form],
        |b| {
            let cert = ZoleanCert::from_bytes(b)?;
            cert.verify_closed(&env.env_root, &goal, profile, BinTarget::Qrom128).ok()?;
            Some(b.to_vec())
        },
        || {
            let prove = if padded { ZoleanCert::prove_zklean_zk_padded } else { ZoleanCert::prove_zklean_zk };
            Ok(prove(env, &wit, profile, seed).map_err(|e| format!("{e:?}"))?.to_bytes())
        },
    )
}
