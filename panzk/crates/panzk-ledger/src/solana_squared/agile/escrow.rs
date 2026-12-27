// SPDX-License-Identifier: AGPL-3.0-or-later
//! A *fixed* wallet policy, selected before genesis. The Lean theorems
//! SlbcEscrow.defer_and_pay and SlbcEscrow.sweep_exit cover this one pair.
//! Check the exact layouts, guards, translator, migration, circuits and
//! schedules here. Every receiver also replays the submitted SLBC rewrite.
//! The same sealed ticket must carry a single closed SlbcAdmits shard.
//! The generic receiver never interprets an SLBC as a certificate.

use super::*;
use super::super::bounty_hunter::{Circuit, Order, Upgrade, Weights, check, decode_passes};
use super::super::slbc_upgrade;
use crate::zolean::{ZoleanCert, ZoleanWitness, kept::sharded_cert};
use crate::zolean_export::{HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler};
use dsig_binfield::BinDigest;

const PASSES: &[u8] = include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/rewrite.passes");

/// Generated directly from SlbcEscrow.routed and .ports by agile-kat-emit --slbc-escrow.
/// The holder, private relation, public replay and terms all read these bytes.
pub(super) fn bytes(routed: bool) -> (&'static [u8], &'static [u8]) {
    if routed {
        (include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/routed.slbc"),
         include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/routed.slrn"))
    } else {
        (include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/ports.slbc"),
         include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/ports.slrn"))
    }
}

pub(super) fn circuit(routed: bool) -> Result<Circuit, String> {
    Circuit::decode(bytes(routed).0).map_err(|e| format!("wallet SLBC: {e:?}"))
}

pub(super) fn explanation(finder: &[u8; 32]) -> Result<(Upgrade, Vec<u8>), String> {
    let (a, p) = bytes(true);
    let (b, q) = bytes(false);
    let before = circuit(true)?;
    let after = circuit(false)?;
    let up = Upgrade {
        slbc: b.to_vec(), slrn: q.to_vec(),
        passes: decode_passes(PASSES).map_err(|e| format!("escrow explanation: {e:?}"))?,
        before: before.cost(), after: after.cost(), words: [before.words, after.words],
    };
    let cert = up.certificate(a, p, finder);
    Ok((up, cert))
}

fn root_of_floor() -> Result<BinDigest, String> {
    crate::zolean_statement::env_root("slbc_upgrade", &BTreeSet::new())
        .ok_or_else(|| "no genesis root for SlbcAdmits".into())
}

/// The four inputs are the balances and inboxes. A request fits when
/// each sum plus one is at most two times 2^63. Each literal is a word.
pub(super) fn exit_identity() -> slbc_upgrade::Ident {
    use slbc_upgrade::{Ident, Poly, Rel};
    let add = |a, b| Poly::Add(Box::new(a), Box::new(b));
    let pair = |a, b| Rel::And(Box::new(a), Box::new(b));
    let total = |i| add(Poly::At(i), Poly::At(i + 2));
    let fits = |i| Rel::Le(add(total(i), Poly::Num(1)), add(Poly::Num(1 << 63), Poly::Num(1 << 63)));
    Ident {
        request: pair(fits(0), fits(1)),
        floor: pair(Rel::Eq(total(0), Poly::At(4)), Rel::Eq(total(1), Poly::At(5))),
    }
}

fn statement(finder: &[u8; 32]) -> Result<BinDigest, String> {
    let order = Order::decode(bytes(false).1).map_err(|e| format!("exit schedule: {e:?}"))?;
    let offer = slbc_upgrade::read(&circuit(false)?, &order, 4)?;
    let before = circuit(true)?;
    slbc_upgrade::goal(&exit_identity(), before.rows.len() + before.muls.len(), &offer, finder)
}

pub(super) fn witness(dir: &Path, finder: &[u8; 32]) -> Result<(ZoleanWitness, HolographicEnv), String> {
    let face = ZkLeanFace::parse(&read(dir, "zklean_slbc_upgrade.zlface")?).map_err(|e| format!("{e:?}"))?
        .genesis_env("slbc_upgrade", &BTreeSet::new()).map_err(|e| format!("{e:?}"))?;
    let mut file = LeanExportFile::parse(&read(dir, "slbc_escrow/exit.export")?).map_err(|e| format!("{e:?}"))?;
    let env = HolographicExportEnv::from_zlface_and_export(&face, &read(dir, "zklean_slbc_upgrade.zlnames")?, &file)
        .map_err(|e| format!("{e:?}"))?;
    let name = crate::named_goal::name_theorem(&mut file, "PanZk.ZkLean.SlbcEscrow.Export.exit", finder)?;
    let w = ZoleanDerivationCompiler::compile_sharded_theorem(&env, &file, &name, &[], None, true)
        .map_err(|e| format!("compile exit: {e:?}"))?.witness;
    if !w.bus_ports.is_empty() || w.compute_goal_hash().map_err(|e| format!("{e:?}"))? != statement(finder)? {
        return Err("the export does not prove this finder's closed SlbcAdmits goal".into());
    }
    Ok((w, face))
}

pub(super) fn split_proof<'a>(same: &'a [u8], finder: &[u8; 32]) -> Result<(&'a [u8], &'a [u8]), String> {
    let prefix = explanation(finder)?.1;
    let proof = same.strip_prefix(prefix.as_slice()).ok_or("wrong escrow ParetoEquiv explanation or finder")?;
    // This decoder checks the standalone magic and calls Reader::finish.
    let cert = ZoleanCert::from_bytes(proof).ok_or("expected a single SlbcAdmits shard")?;
    if !cert.bus_port_commits.is_empty() {
        return Err("the exit shard must be closed".into());
    }
    Ok((&same[..prefix.len()], proof))
}

impl Statements {
    /// Opt into the public replay rule after selecting a sealed committee.
    /// The creator can always compute the explanation. Delivery authenticates the ticket.
    /// Neither the plain nor the ordinary sealed policy accepts this wire.
    /// Standard deferrals with all three Agile certificates remain available.
    pub fn with_slbc_escrow(mut self) -> Result<Self, String> {
        if self.sealed.is_none() || self.slbc_escrow {
            return Err("select a fresh sealed policy before SLBC escrow".into());
        }
        let (a, p) = bytes(true);
        let (b, q) = bytes(false);
        let pins = [
            self.of.admits(&wallet(), &tree())?,
            self.of.migrates(&to_tree(), &chain(), &tree())?,
            self.of.pareto(&wallet(), &chain(), &tree(), &chain_to_tree())?,
        ].map(|g| term_hash(&g, &BTreeSet::new()));
        self.digest = digest50(b"solana-squared.agile.slbc-escrow/v1",
            &[&self.digest, &pins[0], &pins[1], &pins[2], a, p, b, q, PASSES, &root_of_floor()?, &statement(&[0; 32])?]);
        self.slbc_escrow = true;
        Ok(self)
    }

    /// Construct an offer from the two published layouts, without a state
    /// opening. The caller supplies the payout and seals the returned move.
    pub fn escrow_offer(&self, dir: &Path, payee: Payee) -> Result<Move, String> {
        if !self.slbc_escrow {
            return Err("SLBC escrow is not enabled".into());
        }
        let (up, mut cert) = explanation(&payee.finder)?;
        let (w, env) = witness(dir, &payee.finder)?;
        let seed = crate::fresh_zk_seed(b"solana-squared/slbc-escrow/v1", [0; 32]).map_err(|e| e.to_string())?;
        let (proof, _took) = sharded_cert(None, "slbc_escrow", &[&payee.finder], w, &env, FLOOR_PROFILE, true, seed)?;
        #[cfg(test)]
        eprintln!("SLBC_PROVER prove_us={}", _took.expect("cold proof").as_micros());
        cert.extend(proof);
        Ok(Move::Defer {
            next: Box::new(tree()), by: Box::new(chain_to_tree()), moves: to_tree(),
            admits: up.slbc, carries: up.slrn, same: cert, to: payee,
        })
    }
}

/// Called after delivery, statement, root, delta and finder payment checks.
/// Only a deferred chain-to-tree migration has this alternative encoding.
pub(super) fn verify(leg: &AgileLeg) -> Result<(), String> {
    let Move::Defer { next, by, moves, admits, carries, same, to } = &leg.action else {
        return Err("expected a deferral".into());
    };
    if leg.terms.identity != wallet() || leg.terms.store != Store::Committed ||
        leg.before.by != chain() || leg.before.written.is_some() || **next != tree() ||
        **by != chain_to_tree() || *moves != to_tree() {
        return Err("wrong escrow identity, verifier or migration".into());
    }
    let (a, p) = bytes(true);
    let (b, q) = bytes(false);
    if admits.as_slice() != b || carries.as_slice() != q {
        return Err("SLBC escrow requires the exact exit circuit and Migrates schedule".into());
    }
    let (rewrite, proof) = split_proof(same, &to.finder)?;
    let [old, new] = check((a, p), (admits, carries), rewrite, &to.finder, &Weights::default(), 4)
        .map_err(|e| format!("escrow ParetoEquiv replay: {e:?}"))?;
    // Held::after debits the difference of verifier steps. Require that
    // exact difference here, so the paid amount also prices this rewrite.
    if old.checked_sub(new) != Some(4) || steps(&leg.before.by.code).checked_sub(steps(&next.code)) != Some(4) {
        return Err("wrong SLBC escrow saving".into());
    }
    check_certificate(&root_of_floor()?, &statement(&to.finder)?, proof, true, FLOOR_PROFILE)
        .map_err(|e| format!("escrow SlbcAdmits: {e:?}"))?;
    Ok(())
}
