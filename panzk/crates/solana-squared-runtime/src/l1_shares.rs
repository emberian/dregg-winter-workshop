// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ask the pinned program for a public share, redeem it, then return the receipt's rent.
use super::*;
use item::public_share::Share;

/// Inline openings share a 1,232-byte Solana packet with 7 accounts and the 322-byte share header.
const INLINE_OPENING: usize = 350;

impl<R: L1Rpc> VaultClient<R> {
    pub fn escape_share(&self, m: &NetworkManifest, share: &Share, opening: &[u8], holder: Option<&Keypair>) -> Result<u64, String> {
        let programs = &self.settings()?.programs;
        let head = self.head()?;
        if !head.can_wind_out() {
            return Err("the vault still settles: leave by an exit".into());
        }
        let mut read = dsig_solana_wire::claim_run::Reader(opening);
        let record = wind_out::account(&wide(&dsig_solana_wire::claim_run::dg(&head.state)), head.consumed, &mut read)
            .map_err(|_| "the supplied opening does not match the vault's state")?;
        if record[0] != share.holding {
            return Err("the opening names a different holding account".into());
        }
        let pins = escape_pins(m)?;
        if pins.circuit_id() != programs.escape_circuit {
            return Err("the vault pins another escape circuit or ledger".into());
        }
        let program = Pubkey::new_from_array(programs.verifier(true));
        let payer = self.payer()?;
        let me = payer.pubkey();
        let id = share.id(&HostKeccak256).ok_or("unknown public share")?;
        let salt = head.slot.rotate_left(20) ^ u64::from_le_bytes(id[..8].try_into().unwrap());
        let at = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &program).0;
        let receipt = at(&[item::ACCOUNT_SEED, me.as_ref(), &salt.to_le_bytes()]);
        let taken = at(&[item::SHARE_SEED, &self.vault_address, &head.state, &id]);
        let count = at(&[item::COUNT_SEED, &self.vault_address, &head.state, dsig_solana_wire::claim_run::bytes(&share.holding)]);
        let pay = |source, brought: Vec<u8>| {
            let signer_key = holder.map_or_else(|| ro(SYSTEM), |h| AccountMeta::new_readonly(h.pubkey(), true));
            let mut accounts = vec![signer(payer), rw(receipt), ro(SYSTEM), ro(source), signer_key, rw(taken), rw(count)];
            if share.op == item::public_share::CHANNEL && share.selector[0] == 1 {
                let first = Share { selector: [0; 32], ..*share }.id(&HostKeccak256).unwrap();
                accounts.push(ro(at(&[item::SHARE_SEED, &self.vault_address, &head.state, &first])));
            }
            let data = share.data(salt, &self.vault_address, &head.state, head.consumed, &pins.to_bytes(), &brought);
            let mut keys = vec![payer];
            if let Some(h) = holder.filter(|h| h.pubkey() != me) {
                keys.push(h);
            }
            self.send(&[Instruction { program_id: program, accounts, data }], &keys, HEAVY_UNITS)
        };
        let mut units = if opening.len() <= INLINE_OPENING {
            pay(SYSTEM, [&[0][..], opening].concat())?
        } else {
            self.with_escape_bytes(program, salt, opening, pay)?
        };
        let paid = self.escape_frozen(receipt.to_bytes(), None);
        let close = Instruction { program_id: program, accounts: vec![signer(payer), rw(receipt), rw(me)], data: vec![item::CLOSE] };
        let closed = self.send(&[close], &[payer], CALL_UNITS);
        units += paid?;
        match closed {
            Ok(n) => units += n,
            Err(e) => eprintln!("share paid, but the rent remains in {receipt}: {e}"),
        }
        Ok(units)
    }
}
