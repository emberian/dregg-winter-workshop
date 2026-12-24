// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checks of the proofs of ledgers below, beside a batch's settlement ([`crate::l1_shown::ChildCheck`]).
//!
//! The vault's program checks such a proof as it checks the batch's own, under the same key, in an account of its own. What the proof leaves to be claimed is shown first, in an account of claims for that
//! ledger, and may have checks of the ledgers inside it. Both accounts are at addresses that the payer and the ledger's name determine: an attempt that stopped is gone on with by the next one, and what is
//! left of an earlier batch is closed.

use super::settling::{Call, Check, HEAD, Settling, Work};
use super::*;
use crate::l1_shown::{ChildCheck, Shown};

impl<R: L1Rpc> VaultClient<R> {
    /// The payer's accounts for the check of a proof of the ledger called `name`, and for the claims of its batches, each with its seed.
    fn below_addresses(&self, name: &Address) -> Result<[(Pubkey, String); 2], String> {
        let me = self.payer()?.pubkey();
        let at = |what: &str| {
            let seed = hex::encode(&name[..15]) + what;
            Pubkey::create_with_seed(&me, &seed, &self.program()).map(|at| (at, seed)).map_err(|e| format!("the address of a check: {e:?}"))
        };
        Ok([at("-p")?, at("-q")?])
    }
}

impl<R: L1Rpc> Settling<'_, R> {
    /// Have the proof of a batch of a ledger below checked, and what it leaves shown, from wherever their accounts are: the check's account and, where it leaves claims, theirs.
    pub(super) fn child_checked(&mut self, c: &ChildCheck) -> Result<Option<Vec<Pubkey>>, String> {
        let Work::Check(own) = self.work else { return Err("a claim of a batch without a proof".into()) };
        if sealed_key_digest(own.vk_words) != c.under {
            return Err("a proof of a ledger below that is not under the vault's own key".into());
        }
        let [(at, seed), (claims, claims_seed)] = self.l1.below_addresses(&c.name)?;
        let mut all = vec![at];
        if let Some(s) = &c.claims {
            if !self.show(s, &c.name, claims, &claims_seed)? {
                return Ok(None);
            }
            all.push(claims);
        }
        let check = Check { between: &[], vk_words: own.vk_words, book_words: own.book_words, proof_words: &c.proof, flows: [&[], &[]], shown: None };
        let payer = self.l1.payer()?;
        for _ in 0..3 {
            let next = match self.now(&at, HEAD)? {
                Some(head) if check.fits(&head, self.h)? => return Ok(self.check_at(check, at, false)?.then_some(all)),
                Some(_) => vec![self.l1.ix(vec![signer(payer), rw(at)], vec![vault::CHECK_CLOSE])],
                None => self.l1.check_opened(&check, at, &seed, false)?,
            };
            if !self.sent_all(&[Call::new(next, CALL_UNITS)], true)? {
                return Ok(None);
            }
        }
        Err("the account of a check that does not stay".into())
    }

    /// The instructions that close the accounts of everything that `shown` had made, but its own: their rent goes back to who paid it.
    pub(super) fn unshown(&self, shown: &Shown) -> Result<Vec<Instruction>, String> {
        let payer = self.l1.payer()?;
        let mut all = self.unchecked(&shown.checks)?;
        for c in &shown.children {
            let [(at, _), (claims, _)] = self.l1.below_addresses(&c.name)?;
            all.push(self.l1.ix(vec![signer(payer), rw(at)], vec![vault::CHECK_CLOSE]));
            if let Some(s) = &c.claims {
                all.push(self.l1.ix(vec![signer(payer), rw(claims)], vec![vault::CLAIMS_CLOSE]));
                all.extend(self.unshown(s)?);
            }
        }
        Ok(all)
    }
}
