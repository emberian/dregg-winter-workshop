// SPDX-License-Identifier: AGPL-3.0-or-later
//! Receipts made entirely from local openings of the reconstructed frozen root.
use super::*;
use crate::l1_shown::SlabCheck;
use panzk_zkvm::solana_squared::{frozen_escape as frozen, shielded_amm::Shielded};

impl<R: L1Rpc> VaultClient<R> {
    /// Pay an unspent note or the money leg of an order. Only the owner has
    /// the input for the slab proof. The caller pays for its verification.
    pub fn pay_frozen_item(&self, pins: &Pins, notes: &Shielded, opening: &[u8], item: frozen::EscapeItem) -> Result<u64, String> {
        let programs = &self.settings()?.programs;
        let h = self.head()?;
        if !h.frozen || pins.circuit_id() != programs.escape_circuit {
            return Err("the vault is not frozen under these escape circuits".into());
        }
        let nullifier = self.pda(&[b"SSQESCAP", &self.vault_address, &item.item.id()]);
        if self
            .account(&nullifier)?
            .is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP"))
        {
            return Err("this frozen item has already been paid".into());
        }
        let payer = self.payer()?;
        let program = Pubkey::new_from_array(programs.verifier(true));
        let salt: [u8; 8] = crate::cli::fresh_secret()?[..8].try_into().unwrap();
        let run = Pubkey::find_program_address(&[frozen::RUN_SEED, payer.pubkey().as_ref(), &salt], &program).0;
        let send = |accounts, data| {
            self.send(
                &[Instruction {
                    program_id: program,
                    accounts,
                    data,
                }],
                &[payer],
                HEAVY_UNITS,
            )
        };
        let begun = notes.escape_begun(&item, &self.vault_address, &h.state, h.consumed, pins, opening);
        let pieces = notes.escape_items(&item)?;
        let mut units = send(vec![signer(payer), rw(run), ro(SYSTEM)], [&[frozen::OPEN][..], &salt, &begun].concat())?;
        let paid = (|| -> Result<u64, String> {
            for piece in pieces {
                let feed = |data: &[u8], held: Option<Pubkey>| {
                    let metas = [signer(payer), rw(run)].into_iter().chain(held.map(ro)).collect();
                    send(metas, [&[frozen::ITEMS][..], data].concat())
                };
                units += if piece.len() <= 3_000 {
                    feed(&[&[0][..], &piece].concat(), None)?
                } else {
                    self.with_escape_bytes(program, u64::from_le_bytes(salt), &piece, |at, data| feed(&data, Some(at)))?
                };
            }
            let stage = self.check_proof(&SlabCheck {
                verifier: pins.verifier,
                proof: item.proof,
            })?;
            units += send(vec![signer(payer), rw(run), ro(pins.verifier.into()), rw(stage)], vec![frozen::CERTIFY])?;
            units += self.escape_frozen(run.to_bytes(), None)?;
            Ok(units)
        })();
        let closed = send(vec![signer(payer), rw(run), rw(payer.pubkey())], vec![frozen::CLOSE]);
        if let Err(e) = &closed {
            eprintln!("receipt rent remains at {run} after close failed: {e}");
        }
        paid.map(|n| n + closed.unwrap_or_default())
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "da_test.rs"]
mod tests;
