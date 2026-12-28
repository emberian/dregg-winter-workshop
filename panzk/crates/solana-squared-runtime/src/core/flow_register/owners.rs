// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only enrollment at weighted genesis, before preparing any successor.
//! Five physical owners attest to one ordered map. The separate Step vote
//! still uses the original stake threshold. Neither statement grants a deal.
//! The fixture trusts genesis and retains the pin outside the public file.
//! A signature gives no timestamp and cannot exclude a second signed map.

use super::super::register::Installation;
use super::{History, NetworkManifest, Pin, Policy, PoolEnv, Public, RoleConfig, RoleKind,
    Weights, authorization, load_ed25519_signing_key, tests::pin};
use crate::book::why;
use crate::cli::{GeneratedCluster, fresh_secret};
use crate::wire::{BinReader, BinWriter, read_op_cert, write_op_cert};
use ed25519_dalek::Signer as _;
use panzk_zkvm::solana_squared::{operator::{Certificate, certified}, step::{Keys, Root}};
use std::{fs::File, io::{Read, Write}, path::Path};

#[path = "owners/tests.rs"]
mod tests;

const COUNT: usize = 5;
const TAG: &[u8; 8] = b"SSQFOM01";

/// Obtained in memory from local Step public keys before writing evidence.
/// No pin reader, fallback checksum, or successor input.
pub(super) struct OwnerPin([u8; 32]);

impl OwnerPin {
    fn message(&self) -> Vec<u8> {
        [TAG.as_slice(), &self.0].concat()
    }
}

fn map(p: &Policy, parent: Pin, roots: &[Root]) -> Result<(Installation, OwnerPin), String> {
    if roots.len() != COUNT || p.owners.len() != COUNT || p.stakes.len() != COUNT
        || p.roster.epoch != 0 || parent.generation != 0
    {
        return Err("expected the five genesis Flow owners".into());
    }
    let total = p.stakes.iter().try_fold(0u64, |a, b| a.checked_add(*b)).ok_or("stake overflow")?;
    let installed = Installation {
        step: p.step, vault: p.roster.instance, parent: parent.public, generation: parent.generation,
        owners: p.owners.iter().copied().zip(roots.iter().copied()).collect(),
        weights: Weights { total, of: p.stakes.clone(), before: vec![] },
    };
    let scope = installed.scope().ok_or("invalid Flow owner map")?;
    let mut h = authorization::parent_statement("solana-squared/independent-flow-owners/v1", p, &parent);
    // Commit to the exact roots in physical roster order as well as the
    // scope used for home_of. Neither the candidate nor its signers choose it.
    for root in roots.iter().chain([&scope]) {
        h.update(dsig_solana_wire::claim_run::bytes(root));
    }
    Ok((installed, OwnerPin(h.finalize().into())))
}

fn encode(roots: &[Root], cert: &Certificate) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.fixed(TAG);
    for root in roots { w.root(root); }
    write_op_cert(&mut w, cert);
    w.finish()
}

fn decode(raw: &[u8]) -> Option<(Vec<Root>, Certificate)> {
    let mut r = BinReader::new(raw.strip_prefix(TAG)?);
    let roots = (0..COUNT).map(|_| r.root()).collect::<Option<Vec<_>>>()?;
    let cert = read_op_cert(&mut r)?;
    r.is_empty().then_some((roots, cert))
}

fn check(p: &Policy, expected: &OwnerPin, cert: &Certificate) -> Result<(), String> {
    // A perfectly good weighted quorum could omit two owners. Consent
    // to bind each owner's account is a different question from a vote.
    if cert.members != p.owners || cert.stakes != p.stakes
        || cert.signatures.iter().map(|s| s.0).ne(0..COUNT as u32)
    {
        return Err("incomplete or misordered Flow owner consent".into());
    }
    if !certified(&p.roster, &expected.message(), cert) {
        return Err("invalid Flow owner signature".into());
    }
    Ok(())
}

/// A single fixture simulates the five operators. Each identity comes
/// from its installed committee role. Only public material goes to disk.
pub(super) fn enroll(
    made: &GeneratedCluster, m: &NetworkManifest, old: &Public, path: &Path,
) -> Result<(OwnerPin, Vec<Keys>), String> {
    // Genesis exchange fills exactly these two fields of the deferred
    // network. Check both against the installed parent via History below.
    let mut deferred = m.clone();
    let pool = deferred.genesis_pool.as_mut().ok_or("no genesis pool")?;
    pool.flow_epoch_key_hex = None;
    pool.flow_share_keys_hex = None;
    if deferred != made.manifest || made.committee.len() != COUNT {
        return Err("wrong installed Flow network".into());
    }
    let policy = Policy::of(m, &PoolEnv::of(m)?.ok_or("no pool")?)?;
    let history = History::genesis(m, policy, pin(old), old)?;
    let p = &history.policy;
    let keys = (0..COUNT).map(|_| fresh_secret().map(Keys::new)).collect::<Result<Vec<_>, _>>()?;
    let roots = keys.iter().map(Keys::vk).collect::<Vec<_>>();
    let (_, retained) = map(p, history.current.pin, &roots)?;
    let message = retained.message();
    let mut cert = Certificate { members: p.owners.clone(), stakes: p.stakes.clone(), signatures: vec![] };
    for (i, file) in made.committee.iter().enumerate() {
        let role = RoleConfig::load(file)?;
        if role.role != RoleKind::Committee || role.member_index != Some(i as u32)
            || role.network_manifest != made.network
        {
            return Err("wrong installed Flow role".into());
        }
        let identity = load_ed25519_signing_key(role.secret_key_file.ok_or("missing Flow identity")?)?;
        if identity.verifying_key().to_bytes() != p.owners[i] {
            return Err("wrong installed Flow identity".into());
        }
        cert.signatures.push((i as u32, identity.sign(&message).to_bytes()));
    }
    check(p, &retained, &cert)?;
    File::create_new(path).and_then(|mut f| f.write_all(&encode(&roots, &cert))).map_err(why)?;
    Ok((retained, keys))
}

/// Use the caller's independently checked policy and parent on every read.
/// No private keys, original Installation, or previous verification result.
pub(super) fn reopen(
    p: &Policy, parent: Pin, retained: Option<&OwnerPin>, path: &Path,
) -> Result<Installation, String> {
    let retained = retained.ok_or("missing pre-cut Flow owner pin")?;
    let mut raw = vec![];
    File::open(path).map_err(why)?.take(1025).read_to_end(&mut raw).map_err(why)?;
    if raw.len() > 1024 { return Err("oversized Flow owner file".into()); }
    let (roots, cert) = decode(&raw).ok_or("malformed Flow owner file")?;
    let (installation, actual) = map(p, parent, &roots)?;
    if actual.0 != retained.0 { return Err("different pre-cut Flow owner pin".into()); }
    check(p, &actual, &cert)?;
    Ok(installation)
}
