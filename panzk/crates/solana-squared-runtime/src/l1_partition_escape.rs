// SPDX-License-Identifier: AGPL-3.0-or-later
//! An owner's proof, the public run over the market view, then one vault payment.
use super::*;
use dsig_solana_wire::claim_run::{Reader, dg};
use panzk_zkvm::solana_squared::step::short;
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
        let (_, amount, id) = market.frozen_claim(owned)?;
        let mut r = Reader(record);
        let account = wind_out::account(&wide(&dg(state)), head.consumed, &mut r).map_err(|_| "wrong frozen account opening")?;
        if !r.0.is_empty() || account[0] != *address || account[1] != short(&market.key.digest())
            || account[4] != short(&market.state.commitment()) || !matches!(account[2][0], 5 | 6)
            || account[5][0] == 0 || account[5][1] < amount || amount == 0 || *to == [0; 32] {
            return Err("the settled account cannot pay this claim to this recipient".into());
        }
        // The same payer can recover the run after an interrupted submission.
        let tag = HostKeccak256.keccak256_slices(&[b"SSQERUNP", &self.vault_address, state, &id]);
        let salt = u64::from_le_bytes(tag[..8].try_into().unwrap());
        let at = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &program).0;
        let run = at(&[frozen::RUN_SEED, me.as_ref(), &salt.to_le_bytes()]);
        let share = at(&[item::SHARE_SEED, &self.vault_address, state, &id]);
        let count = at(&[item::COUNT_SEED, &self.vault_address, state, dsig_solana_wire::claim_run::bytes(address)]);
        let send = |accounts, data| self.send(&[Instruction { program_id: program, accounts, data }], &[payer], HEAVY_UNITS);
        let close = || send(vec![signer(payer), rw(run), rw(me)], vec![item::CLOSE]);
        let refund = || {
            if let Err(e) = close() {
                eprintln!("receipt rent remains at {run} after close failed: {e}");
            }
        };
        let used = self.pda(&[b"SSQESCAP", &self.vault_address, &id]);
        let paid = self.account(&used)?.is_some_and(|a| a.owner == self.program_id && a.data.starts_with(b"SSQESCAP"));
        if !paid {
            crate::ops::has_room(self, to, amount)?;
        }
        if let Some(old) = self.account(&run)?.filter(|a| !a.data.is_empty()) {
            let expected = item::statement(&self.vault_address, state, id, to, amount).to_bytes();
            if old.owner == program.to_bytes() && old.data.get(136..392) == Some(&expected[..]) {
                if !paid {
                    self.escape_frozen(run.to_bytes(), None)?;
                }
                refund();
                return Ok(!paid);
            }
            if old.owner != program.to_bytes() || !old.data.starts_with(frozen::RUN_SEED)
                || old.data.get(40..72) != Some(&self.vault_address[..]) || old.data.get(512..544) != Some(&state[..])
                || old.data.get(544..576) != Some(&id[..]) {
                return Err(format!("another run or a receipt for a different recipient occupies {run}"));
            }
            close()?;
        }
        if paid {
            return Ok(false);
        }
        if let Some(taken) = self.account(&share)?.filter(|a| !a.data.is_empty()) {
            if taken.owner != program.to_bytes() || !taken.data.starts_with(item::SHARE_SEED)
                || taken.data.get(8..40) != Some(&to[..]) || taken.data.get(40..48) != Some(&amount.to_le_bytes()[..]) {
                return Err("this share already has a receipt, repeat with the original recipient".into());
            }
        }
        let claim = market.escape_claim(owned, to, &self.vault_address, state, record, pins.tier, seed)?;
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
            for (i, piece) in claim.items.iter().enumerate() {
                if piece.len() <= 3000 {
                    send(vec![signer(payer), rw(run)], [&[frozen::ITEMS, 0][..], piece].concat())?;
                } else {
                    self.with_escape_bytes(program, salt.wrapping_add(1 + i as u64), piece, |a, b| {
                        send(vec![signer(payer), rw(run), ro(a)], [&[frozen::ITEMS][..], &b].concat())
                    })?;
                }
            }
            let stage = self.check_proof(&l1_shown::SlabCheck { verifier: pins.verifier, proof: claim.item.proof })?;
            send(vec![signer(payer), rw(run), ro(pins.verifier.into()), rw(stage), ro(self.vault()), ro(SYSTEM), rw(share), rw(count)], vec![frozen::CERTIFY])?;
            self.escape_frozen(run.to_bytes(), None)?;
            Ok(true)
        })();
        refund();
        result
    }
}
