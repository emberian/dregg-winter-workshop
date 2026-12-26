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

use super::{HolographicEnv, ZoleanBusPort, ZoleanCert, ZoleanProof, ZoleanWitness, zklean_semvm_program};
use crate::proof_compiler::ProofCompiler;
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
    let (_, item, took) = kept_with_bytes(dir, (stem, kind), of, read, make)?;
    Ok((item, took))
}

// Keep ownership of the exact bytes that passed the receiver's check, on both cache paths.
fn kept_with_bytes<T>(
    dir: Option<&Path>,
    (stem, kind): (&str, &str),
    of: &[&[u8]],
    read: impl Fn(&[u8]) -> Option<T>,
    make: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<(Vec<u8>, T, Option<Duration>), String> {
    let name: String = digest50_framed(b"panzk/kept/v1", of)[..8].iter().map(|b| format!("{b:02x}")).collect();
    let file = dir.map(|d| d.join(format!("{stem}-{name}.{kind}")));
    if let Some(bytes) = file.as_ref().and_then(|f| std::fs::read(f).ok())
        && let Some(t) = read(&bytes)
    {
        return Ok((bytes, t, None));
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
    Ok((bytes, made, Some(took)))
}

// The proof takes ownership so the witness can be released as soon as the execution is ready.
fn prove_bytes(env: &HolographicEnv, wit: ZoleanWitness, profile: BinZkProfile, padded: bool, seed: [u8; 32]) -> Result<Vec<u8>, String> {
    if u16::try_from(wit.exprs.len()).is_err() {
        return Err(format!("{} expressions exceed the book's u16 limit of {}", wit.exprs.len(), u16::MAX));
    }
    let cert = ZoleanCert::prove_zklean_hiding(env, wit, profile, crate::sem_vm::SemRandomness::CallerEntropy(seed), |prog, exec| {
        padded.then(|| super::ZoleanSmoothBucket::for_execution(prog, exec))
    }).map_err(|e| format!("{e:?}"))?;
    Ok(cert.to_bytes())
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
    let input = {
        let raw = ZkLeanTables::parse(tables).map_err(|e| format!("{stem}: {e:?}"))?;
        ZoleanWitness::from_zlwit_in_env(&raw, env, &Default::default()).map_err(|e| format!("{stem}: {e:?}"))?
    };
    let (wit, _) = ProofCompiler::new().compile_owned(env, input).map_err(|e| format!("{stem}: {e:?}"))?;
    let goal = wit.compute_goal_hash().map_err(|e| format!("{stem}: {e:?}"))?;
    let form = [profile.id(), u8::from(padded)];
    let (bytes, (), took) = kept_with_bytes(
        dir,
        (stem, "zolean"),
        &[tables.as_bytes(), &env.env_root, zklean_semvm_program().book_digest(), &form],
        |b| {
            let cert = ZoleanCert::from_bytes(b)?;
            cert.verify_closed(&env.env_root, &goal, profile, BinTarget::Qrom128).ok()?;
            Some(())
        },
        move || prove_bytes(env, wit, profile, padded, seed),
    )?;
    Ok((bytes, took))
}

/// A single hiding `.zolean` shard certificate (which may carry `DRGLINK/BUS/v1` proposition
/// `ImportHyp` and/or `Export` ports), cached in `dir` keyed by `cache_key_parts`, `env.env_root`,
/// goal hash, bus port commitments, `book_digest`, `profile`, and `padded`.
#[allow(clippy::too_many_arguments)]
pub fn sharded_cert(
    dir: Option<&Path>,
    stem: &str,
    cache_key_parts: &[&[u8]],
    wit: ZoleanWitness,
    env: &HolographicEnv,
    profile: BinZkProfile,
    padded: bool,
    seed: [u8; 32],
) -> Result<(Vec<u8>, Option<Duration>), String> {
    let goal = wit.compute_goal_hash().map_err(|e| format!("{stem}: {e:?}"))?;
    let expected_ports: Vec<ZoleanBusPort> = wit.bus_ports.iter().map(|p| p.to_public()).collect();
    let mut port_key = Vec::with_capacity(expected_ports.len() * (1 + 8 + 48));
    for p in &expected_ports {
        port_key.push(p.direction as u8);
        port_key.extend_from_slice(&p.schema.to_le_bytes());
        port_key.extend_from_slice(&p.commit);
    }
    let form = [profile.id(), u8::from(padded)];
    let mut of: Vec<&[u8]> = Vec::with_capacity(cache_key_parts.len() + 5);
    of.extend_from_slice(cache_key_parts);
    of.push(&env.env_root);
    of.push(&goal);
    of.push(&port_key);
    of.push(zklean_semvm_program().book_digest());
    of.push(&form);
    let target = dsig_slab::zk::uniform_target(profile);
    let (bytes, (), took) = kept_with_bytes(
        dir,
        (stem, "zolean"),
        &of,
        |b| {
            let cert = ZoleanCert::from_bytes(b)?;
            if cert.env_root != env.env_root
                || cert.goal_expr_hash != goal
                || cert.bus_port_commits != expected_ports
                || !matches!(cert.proof, ZoleanProof::Zk(_))
                || (padded && cert.smooth_bucket.is_none())
            {
                return None;
            }
            cert.verify_with_open_imports(profile, target).ok()?;
            Some(())
        },
        move || prove_bytes(env, wit, profile, padded, seed),
    )?;
    Ok((bytes, took))
}
