// SPDX-License-Identifier: AGPL-3.0-or-later
//! Receipts made entirely from local openings of the reconstructed frozen root (SOL and bridged tokens).
use super::*;
use crate::l1_shown::SlabCheck;
use dsig_solana_wire::escape_item as item;
use panzk_zkvm::solana_squared::{frozen_escape as frozen, shielded_amm::Shielded};

/// Maximum bytes sent inline in `OPEN` / `OPEN_TOKEN` / `ITEMS`; larger slices travel via `SSQEBYTS`
/// so every transaction stays below Solana's 1,232-byte legacy packet limit.
const NOTE_INLINE: usize = 450;

impl<R: L1Rpc> VaultClient<R> {
    /// Pay an unspent SOL note or the SOL money leg of an order. Only the owner has
    /// the input for the slab proof. The caller pays for its verification.
    pub fn pay_frozen_item(&self, pins: &Pins, notes: &Shielded, opening: &[u8], item_out: frozen::EscapeItem) -> Result<u64, String> {
        let (mint, _) = item_out.item.mint_decimals();
        if mint != [0; 32] {
            return Err("use pay_frozen_token_item with bridge_opening for bridged-token notes or goods legs".into());
        }
        self.pay_frozen_item_inner(pins, notes, opening, None, item_out, None)
    }

    /// Pay an unspent bridged-token note or the bridged-token goods leg of a cleared Flow order
    /// (`OPEN_TOKEN = 34`, SPL Token or Token-2022 `TransferChecked`).
    pub fn pay_frozen_token_item(
        &self,
        pins: &Pins,
        notes: &Shielded,
        opening: &[u8],
        bridge_opening: &[u8],
        item_out: frozen::EscapeItem,
        destination: Option<Address>,
    ) -> Result<u64, String> {
        let (mint, _) = item_out.item.mint_decimals();
        if mint == [0; 32] {
            return Err("expected a bridged-token note or goods leg".into());
        }
        self.pay_frozen_item_inner(pins, notes, opening, Some(bridge_opening), item_out, destination)
    }

    /// Submit pre-proved frozen note/leg parts (as exported in a browser `FrozenEscapeBundle`, zero spend keys).
    #[allow(clippy::too_many_arguments)]
    pub fn pay_proved_note_parts(
        &self,
        pins: &Pins,
        item_id: &Address,
        mint: &Address,
        to: &Address,
        proof: dsig_solana_wire::prover::ProvedSlab,
        head: &[u8],
        body: &[u8],
        pieces: &[Vec<u8>],
        destination: Option<Address>,
    ) -> Result<u64, String> {
        let programs = &self.settings()?.programs;
        let h = self.head()?;
        if !h.can_wind_out() || pins.circuit_id() != programs.escape_circuit {
            return Err("the vault is not frozen under these escape circuits".into());
        }
        let nullifier = self.pda(&[b"SSQESCAP", &self.vault_address, item_id]);
        if self
            .account(&nullifier)?
            .is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP"))
        {
            return Err("this frozen item has already been paid".into());
        }
        let payer = self.payer()?;
        let program = Pubkey::new_from_array(programs.verifier(true));
        let salt: [u8; 8] = crate::cli::fresh_secret()?[..8].try_into().unwrap();
        let salt_u64 = u64::from_le_bytes(salt);
        let run = Pubkey::find_program_address(&[frozen::RUN_SEED, payer.pubkey().as_ref(), &salt], &program).0;
        let send = |accounts, data| {
            self.send(
                &[Instruction { program_id: program, accounts, data }],
                &[payer],
                HEAVY_UNITS,
            )
        };
        let mut units = 0;
        if *mint != [0; 32] {
            if let Some(dest) = destination {
                self.validate_token_destination(mint, to, &dest)?;
            } else {
                units += self.ensure_ata(mint, to)?;
            }
        }
        units += if *mint == [0; 32] {
            if body.len() <= NOTE_INLINE {
                send(vec![signer(payer), rw(run), ro(SYSTEM)], [&[frozen::OPEN][..], &salt, head, body].concat())?
            } else {
                self.with_escape_bytes(program, salt_u64, body, |at, descr| {
                    send(
                        vec![signer(payer), rw(run), ro(SYSTEM), ro(at)],
                        [&[frozen::OPEN][..], &salt, head, &descr].concat(),
                    )
                })?
            }
        } else if body.len() <= NOTE_INLINE {
            send(
                vec![signer(payer), rw(run), ro(SYSTEM), ro(SYSTEM)],
                [&[frozen::OPEN_TOKEN][..], &salt, head, &[0], body].concat(),
            )?
        } else {
            self.with_escape_bytes(program, salt_u64, body, |at, descr| {
                send(
                    vec![signer(payer), rw(run), ro(SYSTEM), ro(at)],
                    [&[frozen::OPEN_TOKEN][..], &salt, head, &descr].concat(),
                )
            })?
        };
        let paid = (|| -> Result<u64, String> {
            for piece in pieces {
                let feed = |data: &[u8], held: Option<Pubkey>| {
                    let metas = [signer(payer), rw(run)].into_iter().chain(held.map(ro)).collect();
                    send(metas, [&[frozen::ITEMS][..], data].concat())
                };
                units += if piece.len() <= NOTE_INLINE {
                    feed(&[&[0][..], piece].concat(), None)?
                } else {
                    self.with_escape_bytes(program, salt_u64, piece, |at, data| feed(&data, Some(at)))?
                };
            }
            let stage = self.check_proof(&SlabCheck {
                verifier: pins.verifier,
                proof,
            })?;
            units += send(vec![signer(payer), rw(run), ro(pins.verifier.into()), rw(stage)], vec![frozen::CERTIFY])?;
            units += self.escape_frozen(run.to_bytes(), destination)?;
            Ok(units)
        })();
        let closed = send(vec![signer(payer), rw(run), rw(payer.pubkey())], vec![frozen::CLOSE]);
        if let Err(e) = &closed {
            eprintln!("receipt rent remains at {run} after close failed: {e}");
        }
        paid.map(|n| n + closed.unwrap_or_default())
    }

    fn pay_frozen_item_inner(
        &self,
        pins: &Pins,
        notes: &Shielded,
        opening: &[u8],
        bridge_opening: Option<&[u8]>,
        item_out: frozen::EscapeItem,
        destination: Option<Address>,
    ) -> Result<u64, String> {
        let h = self.head()?;
        let (mint, _) = item_out.item.mint_decimals();
        let pieces = notes.escape_items(&item_out)?;
        let (head, body) = match bridge_opening {
            None => notes.escape_begun_parts(&item_out, &self.vault_address, &h.state, h.consumed, pins, opening),
            Some(bo) => notes.escape_token_begun(&item_out, &self.vault_address, &h.state, h.consumed, pins, opening, bo)?,
        };
        self.pay_proved_note_parts(pins, &item_out.item.id(), &mint, &item_out.to, item_out.proof, &head, &body, &pieces, destination)
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "da_test.rs"]
mod tests;
