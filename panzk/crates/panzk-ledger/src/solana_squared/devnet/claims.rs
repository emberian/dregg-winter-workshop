// SPDX-License-Identifier: AGPL-3.0-or-later
//! Present individual claims to the vault program in LiteSVM. The proof's check
//! accepts this account only when its digest matches the entire chain of claims.

use super::super::step::l1_claims::{Script, Show};
use super::*;

impl Devnet {
    /// Open a fresh claims account for a ledger with no deployed guest programs.
    pub fn open_claims(&mut self, opening: &[u8], script: &Script) -> Result<Address, String> {
        let vault = self.vault;
        let (account, _) = self.open_account(script.space, 400_000, |payer, account| {
            ix(vec![payer, ro(vault), rw(account)], [&[l1::CLAIMS_OPEN][..], opening].concat())
        })?;
        Ok(account.to_bytes())
    }

    /// Submit a call or show an admission beside a finished check of its floor certificate.
    /// A signed call refers to instruction zero, the Ed25519 precompile in the same transaction.
    pub fn show(&mut self, claims: &Address, show: &Show, check: Option<Address>) -> Result<Spent, String> {
        let mut spent = Spent::default();
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(Pubkey::new_from_array(*claims))];
        match (show, check) {
            (Show::Call { op, data, signed }, None) if signed.is_empty() => {
                spent.add(self.send(&[ix(accounts, [&[*op][..], data].concat())], false, CRANK)?);
            }
            (Show::Call { op, data, signed }, None) => {
                accounts.push(ro(SYSVAR_INSTRUCTIONS));
                let call = ix(accounts, [&[*op, 0][..], data].concat());
                spent.add(self.send(&[ed25519_ix(signed), call], false, CRANK)?);
            }
            (Show::Admitted { numbers, data, .. }, Some(check)) => {
                for n in numbers {
                    let number = ix(accounts.clone(), [&[l1::CLAIMS_NUMBER][..], &n.to_le_bytes()].concat());
                    spent.add(self.send(&[number], false, CRANK)?);
                }
                accounts.push(ro(Pubkey::new_from_array(check)));
                spent.add(self.send(&[ix(accounts, [&[l1::CLAIMS_ADMITTED][..], data].concat())], false, CRANK)?);
            }
            (Show::Admitted { .. }, None) => return Err("no check of the floor certificate".into()),
            (_, Some(_)) => return Err("a floor certificate supplied for another kind of claim".into()),
            _ => return Err("a claim that needs more than a call or an admission".into()),
        }
        Ok(spent)
    }
}
