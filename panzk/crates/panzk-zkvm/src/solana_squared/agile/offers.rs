// SPDX-License-Identifier: AGPL-3.0-or-later
//! Certificates of what [`family`](super::family) has, from the statements that `scripts/emit-all panzk/zklean-agile` writes.

use std::path::Path;
use std::time::Duration;

use super::super::self_upgrade::certificate;
use super::{Backdoor, Digest, First, Statements, Store, Terms, Wallet, backdoors, chain, chain_to_tree, fold, tree, tree_to_chain, wallet};
use crate::agile_verifier::{Impl, Translation};

/// A verifier, and a certificate that comes with it.
#[derive(Clone)]
pub struct Offer {
    pub name: &'static str,
    pub by: Impl,
    pub cert: Vec<u8>,
}

pub struct Offers {
    pub statements: Digest,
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

impl Offers {
    /// Read the statements in `dir` and prove those with no certificate in `kept`.
    pub fn load(dir: &Path, kept: Option<&Path>) -> Result<Self, String> {
        let s = Statements::read(dir)?;
        let mut proving = Vec::new();
        let mut cert = |name: &'static str| -> Result<Vec<u8>, String> {
            let (c, took) = certificate(dir, kept, s.env(), &format!("zklean_agile_{name}"))?;
            proving.extend(took.map(|t| (name, t)));
            Ok(c)
        };
        let good = vec![
            Offer { name: "chain", by: chain(), cert: cert("direct")? },
            Offer { name: "tree", by: tree(), cert: cert("tree")? },
            Offer { name: "rounds", by: fold(), cert: cert("fold")? },
        ];
        let (dead, told) = (cert("dead_caged")?, cert("attested")?);
        let with = |b: Backdoor| {
            let cert = match b.name {
                "never-exits" => dead.clone(),
                "smuggles-assumption" => told.clone(),
                _ => good[0].cert.clone(),
            };
            Offer { name: b.name, by: b.by, cert }
        };
        let bad = backdoors().into_iter().map(with).collect();
        let (to_tree, to_chain, stay) = (cert("migrate_a_b")?, cert("migrate_b_a")?, cert("migrate_same")?);
        let (tree_as_chain, chain_as_tree) = (cert("pareto_a_b")?, cert("pareto_b_a")?);
        Ok(Offers { statements: s.digest(), good, bad, to_tree, to_chain, stay, tree_as_chain, chain_as_tree, proving })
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
