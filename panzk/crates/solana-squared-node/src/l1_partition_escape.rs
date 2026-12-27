// SPDX-License-Identifier: AGPL-3.0-or-later
//! An owner's proof, the public run over the market view, then one vault payment.
use super::*;
use panzk_zkvm::solana_squared::{frozen_escape as frozen, partition_market::Market, shielded_note::Owned};

impl<R: L1Rpc> VaultClient<R> {
    /// Refuse to build a proof for a different snapshot. On a retry skip notes
    /// already paid, including a payment whose transaction response was lost.
    pub fn escape_partition(&self, m: &NetworkManifest, state: &Address, market: &Market, address: &Root,
        record: &[u8], owned: &Owned, to: &Address, seed: Address) -> Result<bool, String> {
        let programs = &self.settings()?.programs;
        let pins = escape_pins(m)?;
        let head = self.head()?;
        if !head.can_wind_out() || head.state != *state {
            return Err("the vault is still settling or has moved to another state".into());
        }
        if programs.escape_circuit != pins.circuit_id() || pins.verifier == [0; 32] {
            return Err("this vault has no matching verifier for market notes".into());
        }
        let payer = self.payer()?;
        let me = payer.pubkey();
        let program = Pubkey::new_from_array(programs.verifier(true));
        let (_, _, id) = market.frozen_claim(owned)?;
        let used = self.pda(&[b"SSQESCAP", &self.vault_address, &id]);
        if self.account(&used)?.is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP")) {
            return Ok(false);
        }
        let claim = market.escape_claim(owned, to, &self.vault_address, state, record, pins.tier, seed)?;
        let salt = head.slot.rotate_left(20) ^ u64::from_le_bytes(id[..8].try_into().unwrap());
        let at = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &program).0;
        let run = at(&[frozen::RUN_SEED, me.as_ref(), &salt.to_le_bytes()]);
        let share = at(&[item::SHARE_SEED, &self.vault_address, state, &id]);
        let count = at(&[item::COUNT_SEED, &self.vault_address, state, dsig_solana_wire::claim_run::bytes(address)]);
        let send = |accounts, data| self.send(&[Instruction { program_id: program, accounts, data }], &[payer], HEAVY_UNITS);
        let begin = |buffer: Option<Pubkey>, part: Vec<u8>| {
            let accounts = [signer(payer), rw(run), ro(SYSTEM)].into_iter().chain(buffer.map(ro)).collect();
            send(accounts, claim.data(salt, &self.vault_address, state, head.consumed, &pins, &part))
        };
        if claim.opening.len() <= 3000 {
            begin(None, [&[0][..], &claim.opening].concat())?;
        } else {
            self.with_escape_bytes(program, salt, &claim.opening, |a, b| begin(Some(a), b))?;
        }
        let result = (|| {
            for piece in &claim.items {
                if piece.len() <= 3000 {
                    send(vec![signer(payer), rw(run)], [&[frozen::ITEMS, 0][..], piece].concat())?;
                } else {
                    self.with_escape_bytes(program, salt, piece, |a, b| {
                        send(vec![signer(payer), rw(run), ro(a)], [&[frozen::ITEMS][..], &b].concat())
                    })?;
                }
            }
            let stage = self.check_proof(&l1_shown::SlabCheck { verifier: pins.verifier, proof: claim.item.proof })?;
            send(vec![signer(payer), rw(run), ro(pins.verifier.into()), rw(stage), ro(self.vault()), ro(SYSTEM), rw(share), rw(count)], vec![frozen::CERTIFY])?;
            self.escape_frozen(run.to_bytes(), None)?;
            Ok(true)
        })();
        if let Err(e) = send(vec![signer(payer), rw(run), rw(me)], vec![item::CLOSE]) {
            eprintln!("receipt rent remains at {run} after close failed: {e}");
        }
        result
    }
}
