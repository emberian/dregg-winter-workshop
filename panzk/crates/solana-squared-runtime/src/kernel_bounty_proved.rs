// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lane-18 proof discharge for `(SLBC, SLRN)` kernel bounty accounts on `L1ZkProof` networks.
//!
//! A proved kernel bounty account is registered under `ProvenKey { shapes, terms: short(&terms.digest()), asset: 0 }.bound_vk()`
//! with `floor = None` (zero `Claim::Floor`). Its commitment is bit-for-bit identical to
//! `KernelContract::commitment_at_weight`. Isolated trials and members execute the registered SemVM book
//! and check its room bounds; only the batch maker builds the `ClosingBook` lane-18 `ProgramCall` proof.

use std::sync::OnceLock;

use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::{
    Account, VkAccount,
    bounty::{
        KernelContract, KernelPayout, KernelTerms,
        port::{BOOKS, Entry, Transition, proven_key as build_proven_key},
    },
    evidence::Proof,
    step::{
        Ledger, Root,
        claims::Claim,
        closing::{Place, ProgramCall, ProvenKey, descriptor},
        short, wide,
    },
};
use panzk_zkvm::verifier_machine::Descriptor;

use crate::book::{Env, PLAIN, Work, vk_account};

struct Registry {
    books: Vec<SemVmProgram>,
    shapes: Vec<Descriptor>,
    shape_digests: Vec<Root>,
}

fn registry() -> Result<&'static Registry, String> {
    static INSTALLED: OnceLock<Result<Registry, String>> = OnceLock::new();
    INSTALLED
        .get_or_init(|| {
            let root = crate::core::rooms_dir()
                .parent()
                .ok_or("missing program directory")?
                .join("kernel_bounty");
            let mut books = Vec::with_capacity(BOOKS.len());
            let mut shapes = Vec::with_capacity(BOOKS.len());
            for name in BOOKS {
                let file = root.join(format!("{name}.semstate"));
                let bytes = std::fs::read(&file).map_err(|e| {
                    format!("{}: {e} (scripts/emit-all panzk/kernel-bounty-descriptors)", file.display())
                })?;
                books.push(
                    SemVmProgram::from_lean_state_book_bytes(&bytes)
                        .map_err(|e| format!("invalid {name}: {e:?}"))?,
                );
                shapes.push(
                    descriptor(&root, name)
                        .map_err(|e| format!("{e} (scripts/emit-all panzk/kernel-bounty-descriptors)"))?,
                );
            }
            let shape_digests = shapes.iter().map(|d| d.digest()).collect();
            Ok(Registry { books, shapes, shape_digests })
        })
        .as_ref()
        .map_err(Clone::clone)
}

pub(crate) fn proven_key(terms: &KernelTerms) -> Result<ProvenKey, String> {
    let reg = registry()?;
    Ok(build_proven_key(reg.shape_digests.clone(), terms))
}

pub(crate) fn vk(terms: &KernelTerms) -> Result<Root, String> {
    Ok(proven_key(terms)?.bound_vk())
}

/// Whether `v` is the bound lane-18 ledger account for `(terms, contract)`.
pub(crate) fn holds(terms: &KernelTerms, contract: &KernelContract, v: &VkAccount) -> bool {
    let Ok(expected_vk) = vk(terms) else { return false };
    let Ok(com) = contract.commitment(terms) else { return false };
    v.floor.is_none() && v.vk == wide(&expected_vk) && v.commitment == wide(&short(&com))
}

/// Whether `ledger[key]` is a bound lane-18 kernel bounty account for `terms`.
pub(crate) fn holds_key(ledger: &Ledger, key: &Root, terms: &KernelTerms) -> bool {
    let Ok(expected_vk) = vk(terms) else { return false };
    ledger
        .get(key)
        .and_then(Account::as_vk)
        .is_some_and(|v| v.floor.is_none() && v.vk == wide(&expected_vk))
}

/// Whether the ledger account at `key` uses the bound lane-18 kernel bounty VK (not legacy `VkDesc::KernelBounty`).
pub(crate) fn is_bound(ledger: &Ledger, key: &Root, terms: &KernelTerms) -> bool {
    holds_key(ledger, key, terms)
}

/// Deferred lane-18 proof for a kernel bounty leg. Isolated trials and members execute
/// the SemVM book and check room bounds; only the batch maker proves and attaches `Proof::Proven`.
#[derive(Clone)]
pub(crate) struct Pending {
    index: usize,
    entry: Entry,
    terms: KernelTerms,
    transition: Transition,
}

impl Pending {
    pub(crate) fn index(&self) -> usize {
        self.index
    }

    pub(crate) fn matches(&self, index: usize, claim: &Claim) -> bool {
        self.index == index && self.transition.claim() == *claim
    }

    pub(crate) fn prove(self, env: &Env, w: &mut Work) -> Result<(), String> {
        let claim = w.batch.claims().get(self.index).ok_or("missing kernel bounty claim")?;
        let reg = registry()?;
        let key = build_proven_key(reg.shape_digests.clone(), &self.terms);
        let entropy = env.seed(
            b"kernel-bounty-lane18",
            &[&wide(&claim.digest(&env.inst).ok_or("missing claim digest")?)],
        );
        let i = self.entry.index();
        let by = self
            .transition
            .prove_book(&reg.books[i], &key, &reg.shapes[i], claim, entropy)?;
        let bytes = by.node_bytes().map_err(|e| format!("kernel bounty transmission: {e:?}"))?;
        let receipt = ProgramCall::from_node_bytes(&bytes)?;
        receipt.check_node(&env.inst, claim)?;
        w.set_proof(self.index, Proof::Proven(Box::new(receipt)));
        Ok(())
    }
}

pub(crate) fn check_fund(
    w: &Work,
    env: &Env,
    key: Root,
    terms: KernelTerms,
    before: &KernelContract,
    principal: u64,
    bounty: u64,
    tx: Root,
) -> Result<Transition, String> {
    let reg = registry()?;
    let held = vk_account(w.batch.ledger(), &key)?;
    if !holds(&terms, before, held) {
        return Err("not the bound kernel bounty account as it is now".into());
    }
    let my_vk = vk(&terms)?;
    let place = Place { inst: env.inst, key, nonce: held.nonce, slot: w.slot(), tx };
    let t = Transition::fund(my_vk, terms, before, principal, bounty, place)?;
    let exec = t.execute(&reg.books[Entry::Fund.index()])?;
    t.room(&reg.books[Entry::Fund.index()], &exec)?;
    Ok(t)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_improve(
    w: &Work,
    env: &Env,
    key: Root,
    terms: KernelTerms,
    before: &KernelContract,
    new_slbc: Vec<u8>,
    new_slrn: Vec<u8>,
    certificate: &[u8],
    finder: [u8; 32],
    salt: Root,
    payout: KernelPayout,
) -> Result<Transition, String> {
    let reg = registry()?;
    let held = vk_account(w.batch.ledger(), &key)?;
    if !holds(&terms, before, held) {
        return Err("not the bound kernel bounty account as it is now".into());
    }
    let my_vk = vk(&terms)?;
    let t = Transition::improve_at(
        my_vk,
        terms,
        before,
        new_slbc,
        new_slrn,
        certificate,
        finder,
        salt,
        payout,
        env.inst,
        key,
        held.nonce,
        w.slot(),
    )?;
    let exec = t.execute(&reg.books[Entry::Improve.index()])?;
    t.room(&reg.books[Entry::Improve.index()], &exec)?;
    Ok(t)
}

/// The owner takes `lamports` of the principal ([`Entry::Pay`]), or the sponsor what no prize can reach
/// ([`Entry::Refund`]), to `to` above. The transaction is of this account and of theirs.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_release(
    w: &Work,
    env: &Env,
    entry: Entry,
    key: Root,
    terms: KernelTerms,
    before: &KernelContract,
    lamports: u64,
    to: Root,
    salt: Root,
) -> Result<Transition, String> {
    let reg = registry()?;
    let held = vk_account(w.batch.ledger(), &key)?;
    if !holds(&terms, before, held) {
        return Err("not the bound kernel bounty account as it is now".into());
    }
    let t = Transition::release(entry, vk(&terms)?, terms, before, lamports, to, PLAIN, salt, env.inst, key, held.nonce, w.slot())?;
    let exec = t.execute(&reg.books[entry.index()])?;
    t.room(&reg.books[entry.index()], &exec)?;
    Ok(t)
}

pub(crate) fn stage(w: &mut Work, index: usize, terms: KernelTerms, transition: Transition) {
    let entry = transition.entry();
    w.mark_recursive();
    w.kernel_bounty.push(Pending { index, entry, terms, transition });
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::{
        Account,
        bounty_hunter::{Circuit, Order, Weights},
        step::Batch,
    };

    #[test]
    fn bound_kernel_account_opens_without_floor_and_rejects_tamper() {
        let slbc = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slbc");
        let slrn = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slrn");
        let c = Circuit::decode(slbc).unwrap();
        let o = Order::decode(slrn).unwrap();
        let terms = KernelTerms {
            owner: [0x55; 32],
            sponsor: [0x56; 32],
            reward: 10_000_000,
            given: 3,
            weights: Weights { mul: 16, and: 0, shifted: 0, shout: 0 },
            max_steps: o.defs.len() as u64,
            max_nodes: c.nodes(&o),
            number: 0,
        };
        let first = KernelContract::new(slbc.to_vec(), slrn.to_vec());
        let my_vk = vk(&terms).unwrap();
        let mut batch = Batch::new([7; 4], &Ledger::genesis(vec![], &[]).unwrap());
        batch.register(my_vk).unwrap();
        let at = batch.create(my_vk, None, short(&first.commitment(&terms).unwrap()), 0).unwrap();
        assert!(batch.claims().is_empty(), "bound kernel bounty creation must emit zero Claim::Floor");
        let v = batch.ledger().get(&at).and_then(Account::as_vk).unwrap();
        assert!(holds(&terms, &first, v));
        assert!(holds_key(batch.ledger(), &at, &terms));

        let mut bad_terms = terms;
        bad_terms.reward += 1;
        assert!(!holds(&bad_terms, &first, v));
        let mut bad_contract = first.clone();
        bad_contract.bounty += 1;
        assert!(!holds(&terms, &bad_contract, v));
    }
}
