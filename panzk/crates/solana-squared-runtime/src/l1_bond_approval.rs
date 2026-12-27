// SPDX-License-Identifier: AGPL-3.0-or-later
//! A voter sends only a recent blockhash and its signature. The operator
//! reconstructs the one instruction from its own manifest, voter and amount.
//! No instruction or transaction bytes from the voter are ever co-signed.
use super::*;

impl<R: L1Rpc> VaultClient<R> {
    fn bond_message(&self, owner: Pubkey, voter: Pubkey, amount: u64, vrf: &[u64; 4], hash: Hash) -> Result<VersionedMessage, String> {
        if owner == voter {
            return Err("the voter and funder must have different public keys".into());
        }
        let mut ix = self.bond_ix(owner, voter.as_array(), amount, vrf)?;
        ix.accounts.push(AccountMeta::new_readonly(voter, true));
        let budget = ComputeBudgetInstruction::set_compute_unit_limit(HEAVY_UNITS);
        let msg = Message::new_with_blockhash(&[ix, budget], Some(&owner), &hash);
        if msg.header.num_required_signatures != 2 || msg.account_keys.get(..2) != Some(&[owner, voter][..]) {
            return Err("unexpected bond signers".into());
        }
        Ok(VersionedMessage::Legacy(msg))
    }

    pub fn approve_bond(&self, owner: Pubkey, voter: &Keypair, amount: u64, vrf: &[u64; 4]) -> Result<[u8; 96], String> {
        let hash = self.rpc.latest_blockhash()?;
        let msg = self.bond_message(owner, voter.pubkey(), amount, vrf, hash)?;
        let mut out = [0; 96];
        out[..32].copy_from_slice(hash.as_ref());
        out[32..].copy_from_slice(voter.sign_message(&msg.serialize()).as_ref());
        Ok(out)
    }

    pub fn bond_approved(&self, voter: Pubkey, amount: u64, vrf: &[u64; 4], approval: &[u8; 96]) -> Result<u64, String> {
        let owner = self.operator()?;
        let hash = Hash::new_from_array(approval[..32].try_into().unwrap());
        let sig = Signature::from(<[u8; 64]>::try_from(&approval[32..]).unwrap());
        let message = self.bond_message(owner.pubkey(), voter, amount, vrf, hash)?;
        let bytes = message.serialize();
        if !sig.verify(voter.as_ref(), &bytes) {
            return Err("voter did not approve this bond".into());
        }
        let signatures = vec![owner.sign_message(&bytes), sig];
        Ok(self.rpc.submit(&VersionedTransaction { signatures, message })?)
    }
}
