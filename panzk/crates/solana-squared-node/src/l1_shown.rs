// SPDX-License-Identifier: AGPL-3.0-or-later
//! What shows L1 the claims that a batch's proof leaves.
//!
//! A vault that settles by proofs takes nobody's word for a claim: its program establishes each ([`claim_run`]), in an account that `CHECK_SETTLE` reads beside the
//! check of the proof. Here the ledger runs no Solana programs, and an action of the network's own that would leave a claim is refused
//! ([`crate::book::CLAIMLESS`]). What is left is what somebody put into L1's queue and the ledger could not take in: a message, or an account whose place is taken.
//! Anybody can put such an entry there, no batch may leave it out, and the claim that it does not stay is one call of the L1 program.

use dsig_solana_wire::bridge_vault::CLAIMS_STUCK;
use dsig_solana_wire::claim_run::{self, stuck};
use dsig_solana_wire::semvm::machine;
use panzk_zkvm::solana_squared::evidence::{Address, Proof};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::l1_claims::{Show, opening, script};
use serde::{Deserialize, Serialize};

use crate::book::Env;

/// Bytes of the account: the calls here keep nothing beside its head.
pub const SPACE: usize = claim_run::space(0, 0, 0, 0).next_multiple_of(8);

/// The data of `CLAIMS_OPEN`, and the calls after it, each its opcode and data, in the claims' order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Shown {
    pub opening: Vec<u8>,
    pub calls: Vec<Vec<u8>>,
}

impl Shown {
    /// For the claims of a batch of `env`'s ledger, given their proofs; `None` where it leaves none.
    pub fn of(env: &Env, claims: &[Claim], proofs: &[Proof]) -> Result<Option<Self>, String> {
        if claims.is_empty() {
            return Ok(None);
        }
        let s = script(&env.world, &env.of, claims, proofs, &Default::default())?;
        let call = |(i, show): (usize, &Show)| match show {
            Show::Stuck(p) if p.message.is_empty() && p.accounts.is_empty() && p.paths.is_empty() => Ok([&[CLAIMS_STUCK][..], &p.data].concat()),
            _ => Err(format!("claim {i}: a vault that settles by proofs leaves only what its queue could not bring in")),
        };
        Ok(Some(Shown { opening: opening(&env.world, &env.of, &s)?, calls: s.shows.iter().enumerate().map(call).collect::<Result<_, _>>()? }))
    }

    /// The account of `payer` for `vault` after the opening and after each call, by the program's own code.
    pub fn states(&self, payer: &Address, vault: &Address) -> Result<Vec<Vec<u64>>, String> {
        let mut w = vec![0u64; SPACE / 8];
        // SAFETY: words are bytes.
        let bytes = |w: &mut Vec<u64>| unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr().cast::<u8>(), 8 * w.len()) };
        {
            let (h, m) = claim_run::split(bytes(&mut w)).ok_or("the size of an account of claims")?;
            claim_run::open(h, m, payer, vault, &self.opening, 0, |_| None).map_err(|e| format!("the opening of the claims: {e:?}"))?;
        }
        let mut all = vec![w.clone()];
        for (i, call) in self.calls.iter().enumerate() {
            let (h, m) = claim_run::split(bytes(&mut w)).ok_or("the size of an account of claims")?;
            let data = call.strip_prefix(&[CLAIMS_STUCK]).ok_or_else(|| format!("claim {i}: not a call that shows one here"))?;
            stuck::stuck(h, m, data).map_err(|e| format!("claim {i}: {e:?}"))?;
            all.push(w.clone());
        }
        Ok(all)
    }

    /// The account when all is shown, for whoever checks as L1 does and pays for nothing.
    pub fn whole(&self, vault: &Address) -> Result<Vec<u64>, String> {
        self.states(&[0; 32], vault)?.pop().ok_or_else(|| "no account of claims".into())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        serde_json::to_vec(self).expect("calls are JSON")
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        serde_json::from_slice(b).ok()
    }
}

/// The bytes of an account that [`Shown::states`] tells of.
pub fn bytes(state: &[u64]) -> &[u8] {
    machine::bytes(state)
}
