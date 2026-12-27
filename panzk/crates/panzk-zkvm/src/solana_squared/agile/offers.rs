// SPDX-License-Identifier: AGPL-3.0-or-later
//! Certificates of what [`family`](super::family) has, from the statements and proof export that
//! `scripts/emit-all panzk/zklean-agile` writes.
//!
//! Each agile statement is proved as a topologically ordered `DRGLINK/BUS/v1` shard DAG
//! ([`crate::zolean::ZoleanCertDag`]) over the pinned `AgileVerifierEnv` root (`zklean_agile*.zlface`), sharing
//! common checked proof prefixes across `direct`, `tree`, `fold`, migrations, and equivalences so
//! each shard has its own expression table under the book's u16 limit.

use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::time::Duration;

use dsig_binfield::wire::Writer;
use dsig_field::keccak::digest50_framed;

use super::super::self_upgrade::read;
use super::{Backdoor, Digest, First, Statements, Store, Terms, Wallet, backdoors, chain, chain_to_tree, fold, tree, tree_to_chain, wallet};
use crate::agile_verifier::{Impl, Translation};
use crate::floor_checker::FLOOR_PROFILE;
use crate::named_goal::name_theorem;
use crate::zolean::{ZOLEAN_DAG_WIRE_MAGIC, ZoleanWitness, kept::sharded_cert};
use crate::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};

/// One node in the shared agile theorem shard DAG.
#[derive(Clone, Copy, Debug)]
pub(crate) struct AgileShardSpec {
    pub id: &'static str,
    pub decl: &'static str,
    pub imports: &'static [&'static str],
    pub export: bool,
}

/// Topologically ordered shard plan covering all agile verifier statements and their shared
/// checked lemmas (`PanZk.ZkLean.AgileVerifierShards`). Keep private lemmas inside their
/// consumer where the book has room. Each separate proof also costs space in the hex
/// action that carries both the admission and its migration or equivalence certificate.
pub(crate) const AGILE_SHARDS: &[AgileShardSpec] = &[
    AgileShardSpec { id: "direct_admitted", decl: "PanZk.ZkLean.AgileVerifier.Proofs.direct_admitted", imports: &[], export: true },
    AgileShardSpec { id: "direct", decl: "PanZk.ZkLean.AgileVerifier.Export.direct", imports: &["direct_admitted"], export: false },
    AgileShardSpec { id: "tree_admitted", decl: "PanZk.ZkLean.AgileVerifier.Proofs.tree_admitted", imports: &[], export: true },
    AgileShardSpec { id: "tree", decl: "PanZk.ZkLean.AgileVerifier.Export.tree", imports: &["tree_admitted"], export: false },
    AgileShardSpec { id: "fold_sound", decl: "PanZk.ZkLean.AgileVerifier.Proofs.fold_sound", imports: &[], export: true },
    AgileShardSpec { id: "fold_complete", decl: "PanZk.ZkLean.AgileVerifier.Proofs.fold_complete", imports: &[], export: true },
    AgileShardSpec { id: "fold", decl: "PanZk.ZkLean.AgileVerifier.Export.fold", imports: &["tree_admitted", "fold_sound", "fold_complete"], export: false },
    AgileShardSpec { id: "dead_caged", decl: "PanZk.ZkLean.AgileVerifier.Export.dead_caged", imports: &[], export: false },
    AgileShardSpec { id: "attested", decl: "PanZk.ZkLean.AgileVerifier.Proofs.attested_admitted", imports: &["direct_admitted"], export: false },
    AgileShardSpec { id: "migrate_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.migrate_a_b", imports: &[], export: false },
    AgileShardSpec { id: "migrate_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.migrate_b_a", imports: &[], export: false },
    AgileShardSpec { id: "migrate_same", decl: "PanZk.ZkLean.AgileVerifier.Export.migrate_same", imports: &[], export: false },
    AgileShardSpec { id: "binding_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.binding_a_b", imports: &[], export: true },
    AgileShardSpec { id: "follows_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.follows_a_b", imports: &["binding_a_b"], export: true },
    AgileShardSpec { id: "binding_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.binding_b_a", imports: &[], export: true },
    AgileShardSpec { id: "follows_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.follows_b_a", imports: &["binding_b_a"], export: true },
    AgileShardSpec { id: "pareto_a_b", decl: "PanZk.ZkLean.AgileVerifier.Proofs.pareto_a_b", imports: &["follows_a_b", "follows_b_a"], export: false },
    AgileShardSpec { id: "pareto_b_a", decl: "PanZk.ZkLean.AgileVerifier.Proofs.pareto_b_a", imports: &["follows_b_a", "follows_a_b"], export: false },
];

fn shard_salt(export_digest: &[u8], shard_id: &str) -> [u64; 4] {
    let d = digest50_framed(b"panzk/agile-shard-salt/v1", &[export_digest, shard_id.as_bytes()]);
    let w = |i: usize| u64::from_le_bytes(d[8 * i..8 * (i + 1)].try_into().expect("8 bytes"));
    [w(0), w(1), w(2), w(3)]
}

fn shard_spec(id: &str) -> Result<&'static AgileShardSpec, String> {
    AGILE_SHARDS
        .iter()
        .find(|s| s.id == id)
        .ok_or_else(|| format!("unknown agile shard '{id}'"))
}

fn shard_cone(target_id: &str) -> Result<Vec<&'static AgileShardSpec>, String> {
    fn visit(
        id: &str,
        seen: &mut HashSet<&'static str>,
        out: &mut Vec<&'static AgileShardSpec>,
    ) -> Result<(), String> {
        let spec = shard_spec(id)?;
        if !seen.insert(spec.id) {
            return Ok(());
        }
        for &imp in spec.imports {
            visit(imp, seen, out)?;
            if !out.iter().any(|p| p.id == imp && p.export) {
                return Err(format!("agile shard {id} needs an earlier export from {imp}"));
            }
        }
        out.push(spec);
        Ok(())
    }
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    visit(target_id, &mut seen, &mut out)?;
    Ok(out)
}

/// The parsed export is shared. A compiled witness belongs to just one call.
pub(super) struct ShardCompiler {
    file: LeanExportFile,
    env: HolographicExportEnv,
    digest: [u8; 50],
}

impl ShardCompiler {
    /// The proofs that `finder` offers: an equivalence is proved with the finder in its goal.
    pub(super) fn read(dir: &Path, s: &Statements, finder: &[u8; 32]) -> Result<Self, String> {
        let src = read(dir, "zklean_agile_proofs.export")?;
        let digest = digest50_framed(b"panzk/agile-export/v1", &[src.as_bytes()]);
        let mut file = LeanExportFile::parse(&src).map_err(|e| format!("zklean_agile_proofs.export: {e:?}"))?;
        drop(src);
        let env = HolographicExportEnv::from_zlface_and_export(s.env(), &read(dir, "zklean_agile.zlnames")?, &file)
            .map_err(|e| format!("zklean_agile_proofs.export env: {e:?}"))?;
        for spec in AGILE_SHARDS.iter().filter(|s| s.id.starts_with("pareto")) {
            name_theorem(&mut file, spec.decl, finder)?;
        }
        Ok(Self { file, env, digest })
    }

    pub(super) fn witness(&self, spec: &AgileShardSpec) -> Result<ZoleanWitness, String> {
        let imports = spec.imports.iter()
            .map(|&id| Ok((shard_spec(id)?.decl, shard_salt(&self.digest, id))))
            .collect::<Result<Vec<_>, String>>()?;
        let salt = spec.export.then(|| shard_salt(&self.digest, spec.id));
        let named = format!("{}.named", spec.decl);
        let decl = if self.file.find_decl(&named).is_some() { &named } else { spec.decl };
        let wit = ZoleanDerivationCompiler::compile_sharded_theorem(&self.env, &self.file, decl, &imports, salt, true)
            .map_err(|e| format!("compile agile shard {}: {e:?}", spec.id))?.witness;
        if u16::try_from(wit.exprs.len()).is_err() {
            return Err(format!("agile shard {} has {} expressions, exceeding the u16 limit of {}", spec.id, wit.exprs.len(), u16::MAX));
        }
        Ok(wit)
    }
}

// Reuse slices of finished offers, so the index owns neither proofs nor a second set of encoded
// certificates. Each cone is unique by shard ID and is written in dependency order.
fn certificates(
    include: impl Fn(&str) -> bool,
    mut load: impl FnMut(&AgileShardSpec) -> Result<Vec<u8>, String>,
) -> Result<HashMap<&'static str, Vec<u8>>, String> {
    let mut complete: HashMap<&'static str, Vec<u8>> = HashMap::new();
    let mut locations: HashMap<&'static str, (&'static str, std::ops::Range<usize>)> = HashMap::new();
    for target in AGILE_SHARDS.iter().filter(|s| !s.export && include(s.id)) {
        let cone = shard_cone(target.id)?;
        if cone.len() == 1 {
            // A standalone certificate has no DAG framing.
            let bytes = load(target)?;
            locations.insert(target.id, (target.id, 0..bytes.len()));
            complete.insert(target.id, bytes);
            continue;
        }
        let mut w = Writer::new();
        w.tag(ZOLEAN_DAG_WIRE_MAGIC);
        w.count(cone.len());
        for spec in cone {
            if let Some(&(owner, ref range)) = locations.get(spec.id) {
                let bytes = &complete[owner][range.clone()];
                w.count(bytes.len());
                w.part(bytes);
            } else {
                let bytes = load(spec)?;
                w.count(bytes.len());
                let start = w.len();
                w.part(&bytes);
                locations.insert(spec.id, (target.id, start..w.len()));
            }
        }
        complete.insert(target.id, w.finish());
    }
    Ok(complete)
}

#[test]
fn shared_shards_are_loaded_once_in_dependency_order() {
    let mut calls = HashSet::new();
    let mut encoded = certificates(|_| true, |spec| {
        assert!(calls.insert(spec.id), "loaded {} twice", spec.id);
        Ok(spec.id.as_bytes().to_vec())
    }).unwrap();
    assert_eq!(calls.len(), AGILE_SHARDS.len());
    let mut appearances = 0;
    for spec in AGILE_SHARDS.iter().filter(|s| !s.export) {
        let cone = shard_cone(spec.id).unwrap();
        appearances += cone.len();
        let mut w = Writer::new();
        if cone.len() > 1 {
            w.tag(ZOLEAN_DAG_WIRE_MAGIC);
            w.count(cone.len());
            for part in cone {
                w.count(part.id.len());
                w.part(part.id.as_bytes());
            }
        } else {
            w.part(spec.id.as_bytes());
        }
        assert_eq!(encoded.remove(spec.id).unwrap(), w.finish());
    }
    assert_eq!((calls.len(), appearances), (18, 24));
    assert!(encoded.is_empty());
}

/// A verifier, and a certificate that comes with it.
#[derive(Clone)]
pub struct Offer {
    pub name: &'static str,
    pub by: Impl,
    pub cert: Vec<u8>,
}

pub struct Offers {
    pub statements: Digest,
    /// Whom the certificates of [`Self::tree_as_chain`] and [`Self::chain_as_tree`] name.
    pub finder: [u8; 32],
    /// `chain`, `tree` and `rounds`, each with its own admission.
    pub good: Vec<Offer>,
    /// The backdoors. Nobody can prove anything of use about them, so each has the best certificate there is for it: that the verifier which takes nothing
    /// is safe, that the one with an assumption is admitted where the assumption is permitted, and that the chain's own verifier is admitted.
    pub bad: Vec<Offer>,
    /// Certificates of the changes of layout: from the chain to the tree, back, and between two verifiers of the tree.
    pub to_tree: Vec<u8>,
    pub to_chain: Vec<u8>,
    pub stay: Vec<u8>,
    /// Certificates that the chain's verifier and the tree's do the same, by [`chain_to_tree`] and by [`tree_to_chain`].
    pub tree_as_chain: Vec<u8>,
    pub chain_as_tree: Vec<u8>,
    /// How long the proofs took that were made here.
    pub proving: Vec<(&'static str, Duration)>,
}

/// Prepare just the requested terminal certificates and their shared dependencies.
fn prepare_shards(
    dir: &Path, s: &Statements, finder: &[u8; 32], kept: Option<&Path>, include: impl Fn(&str) -> bool,
    proving: &mut Vec<(&'static str, Duration)>,
) -> Result<HashMap<&'static str, Vec<u8>>, String> {
    let compiler = ShardCompiler::read(dir, s, finder)?;
    certificates(include, |spec| {
        let wit = compiler.witness(spec)?;
        let seed = crate::fresh_zk_seed(b"solana-squared/agile-shard/v1", [0; 32]).map_err(|e| format!("{e}"))?;
        let (bytes, took) = sharded_cert(
            kept,
            &format!("zklean_agile_shard_{}", spec.id),
            &[&compiler.digest, spec.id.as_bytes(), spec.decl.as_bytes()],
            wit,
            s.env(),
            FLOOR_PROFILE,
            true,
            seed,
        )?;
        proving.extend(took.map(|t| (spec.id, t)));
        Ok(bytes)
    })
}

/// A finder can send the four existing certificates without materializing a Lean
/// witness. File names are hints only. Check the four closed statements, with the
/// receiver's ordinary DAG, environment, padding and transcript checks. An absent,
/// mixed-version or invalid set goes through the usual keyed prover cache.
#[cfg(test)]
pub(super) fn escrow_shards(
    dir: &Path, s: &mut Statements, finder: &[u8; 32], kept: Option<&Path>, made: &mut Vec<(&'static str, Duration)>,
) -> Result<(HashMap<&'static str, Vec<u8>>, &'static str), String> {
    let want = |id: &str| matches!(id, "direct" | "tree" | "pareto_a_b" | "migrate_a_b");
    let Some(kept) = kept else {
        return Ok((prepare_shards(dir, s, finder, None, want, made)?, "cold"));
    };
    let mut cached = || -> Option<_> {
        let certs = certificates(want, |spec| {
            let prefix = format!("zklean_agile_shard_{}-", spec.id);
            let paths = std::fs::read_dir(kept).map_err(|e| e.to_string())?;
            let entry = paths.flatten().filter(|e| {
                let name = e.file_name();
                let n = name.to_string_lossy();
                n.starts_with(&prefix) && n.ends_with(".zolean") && e.file_type().is_ok_and(|t| t.is_file())
            }).max_by_key(|e| e.metadata().and_then(|m| m.modified()).ok()).ok_or("missing shard")?;
            // This fast path reads only bounded candidate files. A bigger certificate
            // can still be produced or checked normally by sharded_cert.
            use std::io::Read;
            const LIMIT: u64 = 16 * 1024 * 1024;
            let file = std::fs::File::open(entry.path()).map_err(|e| e.to_string())?;
            let mut bytes = Vec::new();
            file.take(LIMIT + 1).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
            if bytes.len() as u64 > LIMIT { return Err("large shard".into()); }
            Ok(bytes)
        }).ok()?;
        crate::checked::here(|| {
            s.admits(&wallet(), &chain(), certs.get("direct")?).ok()?;
            s.admits(&wallet(), &tree(), certs.get("tree")?).ok()?;
            s.equivalent(&wallet(), &chain(), &tree(), &chain_to_tree(), finder, certs.get("pareto_a_b")?).ok()?;
            s.carries(&super::to_tree(), &chain(), &tree(), certs.get("migrate_a_b")?).ok()?;
            Some(certs)
        })
    };
    if let Some(certs) = cached() {
        return Ok((certs, "checked-files"));
    }
    Ok((prepare_shards(dir, s, finder, Some(kept), want, made)?, "compiler"))
}

impl Offers {
    /// Read the statements in `dir` and prove those with no certificate in `kept`, sharing checked
    /// proof shards across all agile certificates via [`crate::zolean::ZoleanCertDag`]. The two improvements are `finder`'s: nobody else is paid for them.
    pub fn load(dir: &Path, finder: &[u8; 32], kept: Option<&Path>) -> Result<Self, String> {
        let s = Statements::read(dir)?;
        let mut proving = Vec::new();
        let mut certs = prepare_shards(dir, &s, finder, kept, |_| true, &mut proving)?;
        let mut cert_for = |id: &str| certs.remove(id).ok_or_else(|| format!("missing agile certificate {id}"));
        let good = vec![
            Offer { name: "chain", by: chain(), cert: cert_for("direct")? },
            Offer { name: "tree", by: tree(), cert: cert_for("tree")? },
            Offer { name: "rounds", by: fold(), cert: cert_for("fold")? },
        ];
        let with = |b: Backdoor| -> Result<Offer, String> {
            let cert = match b.name {
                "never-exits" => cert_for("dead_caged")?,
                "smuggles-assumption" => cert_for("attested")?,
                _ => good[0].cert.clone(),
            };
            Ok(Offer { name: b.name, by: b.by, cert })
        };
        let bad = backdoors().into_iter().map(with).collect::<Result<_, _>>()?;
        let (to_tree, to_chain, stay) = (
            cert_for("migrate_a_b")?,
            cert_for("migrate_b_a")?,
            cert_for("migrate_same")?,
        );
        let (tree_as_chain, chain_as_tree) = (cert_for("pareto_a_b")?, cert_for("pareto_b_a")?);
        Ok(Offers {
            statements: s.digest(),
            finder: *finder,
            good,
            bad,
            to_tree,
            to_chain,
            stay,
            tree_as_chain,
            chain_as_tree,
            proving,
        })
    }

    pub fn good(&self, name: &str) -> Option<&Offer> {
        self.good.iter().find(|o| o.name == name)
    }

    /// The certificate of the change of layout from `a` to `b`.
    pub fn carries(&self, a: &Impl, b: &Impl) -> &[u8] {
        if a.com == b.com { &self.stay } else if b.com == tree().com { &self.to_tree } else { &self.to_chain }
    }

    /// The programs that take `a` to `b`, with their certificate, if these are the chain's verifier and the tree's.
    pub fn same(&self, a: &Impl, b: &Impl) -> Option<(Translation, &[u8])> {
        let (chain, tree) = (chain(), tree());
        match (a, b) {
            (a, b) if *a == chain && *b == tree => Some((chain_to_tree(), &self.tree_as_chain)),
            (a, b) if *a == tree && *b == chain => Some((tree_to_chain(), &self.chain_as_tree)),
            _ => None,
        }
    }

    /// How a wallet begins under the key `key`, with the chain's verifier: lamports at its first port and the asset `token` at its second.
    pub fn first(&self, key: crate::agile_verifier::Cell, token: u64, store: Store, reward: u64, number: u64) -> Result<First, String> {
        let (o, no) = (&self.good[0], "not how a wallet begins");
        let state = Wallet { balances: [0; 2], key }.laid(&o.by).ok_or(no)?;
        let terms = Terms::new(wallet(), vec![0, token], store, reward, self.statements, [0; 50], number).ok_or(no)?;
        let (terms, held) = terms.beginning(o.by.clone(), &state)?;
        Ok(First { terms, by: held.by, state, admits: o.cert.clone() })
    }
}
