// SPDX-License-Identifier: Apache-2.0 OR MIT
//! In-process Agave SBF VM backend of [`ChainClient`] (feature `litesvm-harness`): tests and local
//! harnesses run the compiled programs here. A default build of the node does not link it.

use std::collections::BTreeSet;
use std::path::Path;

use dreggference_sdk::loader_program_address;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_message::Message;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_transaction::Transaction;
use spl_token_2022_interface::state::{
    Account as TokenAccountState, AccountState, Mint as TokenMintState,
};

use super::{AccountInfoSummary, ChainClient, ChainError, ProgramAccount, TxReceipt};
use crate::stream_dispute::{DisputeTxError, DisputeTxExecutor};

pub struct LiteSvmChainClient {
    pub svm: LiteSVM,
    indexed_accounts: BTreeSet<Address>,
}

impl LiteSvmChainClient {
    pub fn new() -> Self {
        let mut svm = LiteSVM::new();
        // The same spec-compliant precompile the tab end-to-end harness runs: inline (`0xFFFF`)
        // and cross-instruction (`Instructions` sysvar) offsets both behave as on Solana L1.
        crate::channel::install_full_ed25519_precompile(&mut svm);
        Self {
            svm,
            indexed_accounts: BTreeSet::new(),
        }
    }

    pub fn load_program_from_file(
        &mut self,
        program_id: Address,
        so_path: &Path,
    ) -> Result<(), ChainError> {
        self.svm
            .add_program_from_file(program_id, so_path)
            .map_err(|e| ChainError::Rpc(format!("load SBF {}: {e:?}", so_path.display())))
    }

    pub fn set_program_authority(
        &mut self,
        program_id: &Address,
        authority: &Address,
    ) -> Result<(), ChainError> {
        let pdata = dreggference_sdk::program_data_address(program_id);
        let mut bytes = vec![0u8; 45];
        bytes[..4].copy_from_slice(&3u32.to_le_bytes());
        bytes[12] = 1;
        bytes[13..45].copy_from_slice(authority.as_ref());
        self.set_raw_account(pdata, bytes, loader_program_address())
    }

    /// Every account this client created or a confirmed transaction wrote: the set
    /// [`ChainClient::get_program_accounts`] scans.
    pub fn indexed_addresses(&self) -> impl Iterator<Item = Address> + '_ {
        self.indexed_accounts.iter().copied()
    }

    pub fn warp_to_slot(&mut self, slot: u64) {
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.slot = slot;
        self.svm.set_sysvar::<Clock>(&clock);
    }

    pub fn advance_slots(&mut self, delta: u64) -> u64 {
        let next = self.get_slot().unwrap_or(0).saturating_add(delta);
        self.warp_to_slot(next);
        next
    }

    pub fn set_raw_account(
        &mut self,
        address: Address,
        data: Vec<u8>,
        owner: Address,
    ) -> Result<(), ChainError> {
        let lamports = self
            .svm
            .minimum_balance_for_rent_exemption(data.len())
            .max(1);
        let acc = Account {
            lamports,
            data,
            owner,
            executable: false,
            rent_epoch: 0,
        };
        self.svm
            .set_account(address, acc)
            .map_err(|e| ChainError::Rpc(format!("set_raw_account: {e:?}")))?;
        self.indexed_accounts.insert(address);
        Ok(())
    }

    pub fn create_mint(
        &mut self,
        mint_addr: Address,
        token_program: Address,
        mint_authority: Address,
        decimals: u8,
    ) -> Result<(), ChainError> {
        let mint = TokenMintState {
            mint_authority: COption::Some(mint_authority),
            supply: 1_000_000_000_000_000,
            decimals,
            is_initialized: true,
            freeze_authority: COption::None,
        };
        let mut data = vec![0u8; TokenMintState::LEN];
        TokenMintState::pack(mint, &mut data)
            .map_err(|e| ChainError::Decode(format!("pack mint: {e:?}")))?;
        self.svm
            .set_account(
                mint_addr,
                Account {
                    lamports: 10_000_000,
                    data,
                    owner: token_program,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .map_err(|e| ChainError::Rpc(format!("set_account mint: {e:?}")))?;
        Ok(())
    }

    pub fn create_token_account(
        &mut self,
        token_program: Address,
        mint: Address,
        owner: Address,
        amount: u64,
    ) -> Result<Address, ChainError> {
        let addr = Address::new_unique();
        self.create_token_account_at(addr, token_program, mint, owner, amount)?;
        Ok(addr)
    }

    pub fn create_token_account_at(
        &mut self,
        addr: Address,
        token_program: Address,
        mint: Address,
        owner: Address,
        amount: u64,
    ) -> Result<(), ChainError> {
        let acc = TokenAccountState {
            mint,
            owner,
            amount,
            delegate: COption::None,
            state: AccountState::Initialized,
            is_native: COption::None,
            delegated_amount: 0,
            close_authority: COption::None,
        };
        let mut data = vec![0u8; TokenAccountState::LEN];
        TokenAccountState::pack(acc, &mut data)
            .map_err(|e| ChainError::Decode(format!("pack token acc: {e:?}")))?;
        self.svm
            .set_account(
                addr,
                Account {
                    lamports: 10_000_000,
                    data,
                    owner: token_program,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .map_err(|e| ChainError::Rpc(format!("set_account token: {e:?}")))?;
        Ok(())
    }
}

impl Default for LiteSvmChainClient {
    fn default() -> Self {
        Self::new()
    }
}

impl ChainClient for LiteSvmChainClient {
    fn wait_for_slot(&mut self, target: u64) -> Result<(), ChainError> {
        self.svm.warp_to_slot(target);
        Ok(())
    }

    fn get_slot(&self) -> Result<u64, ChainError> {
        Ok(self.svm.get_sysvar::<Clock>().slot)
    }

    fn get_account_info(&self, address: &Address) -> Result<Option<AccountInfoSummary>, ChainError> {
        Ok(self.svm.get_account(address).map(|a| AccountInfoSummary {
            owner: a.owner,
            lamports: a.lamports,
            executable: a.executable,
            data: a.data,
        }))
    }

    fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
        Ok(self.svm.get_account(address).map(|a| a.data))
    }

    fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError> {
        Ok(self.svm.get_account(address).map(|a| a.owner))
    }

    fn get_lamports(&self, address: &Address) -> Result<u64, ChainError> {
        Ok(self.svm.get_account(address).map(|a| a.lamports).unwrap_or(0))
    }

    fn get_program_accounts(
        &self,
        program_id: &Address,
        discriminator: &[u8; 8],
    ) -> Result<Vec<ProgramAccount>, ChainError> {
        let mut out = Vec::new();
        for addr in &self.indexed_accounts {
            if let Some(acc) = self.svm.get_account(addr) {
                if acc.owner == *program_id
                    && acc.data.len() >= 8
                    && &acc.data[..8] == discriminator
                {
                    out.push(ProgramAccount {
                        address: *addr,
                        data: acc.data,
                        lamports: acc.lamports,
                    });
                }
            }
        }
        Ok(out)
    }

    fn send_and_confirm(
        &mut self,
        ixs: &[Instruction],
        payer: &dyn Signer,
        signers: &[&dyn Signer],
    ) -> Result<TxReceipt, ChainError> {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
        let mut tx = Transaction::new_unsigned(msg);
        tx.try_sign(signers, bh).map_err(|e| ChainError::Signing(e.to_string()))?;
        let meta = self
            .svm
            .send_transaction(tx)
            .map_err(|e| ChainError::TransactionFailed {
                message: format!("{:?}", e.err),
                logs: e.meta.logs.join("\n"),
            })?;
        for ix in ixs {
            for acc in &ix.accounts {
                if acc.is_writable {
                    self.indexed_accounts.insert(acc.pubkey);
                }
            }
        }
        Ok(TxReceipt {
            signature: meta.signature.to_string(),
            slot: self.get_slot()?,
            compute_units: meta.compute_units_consumed,
            fee_lamports: meta.fee,
            logs: meta.logs,
        })
    }

    fn request_airdrop(&mut self, address: &Address, lamports: u64) -> Result<String, ChainError> {
        let meta = self
            .svm
            .airdrop(address, lamports)
            .map_err(|e| ChainError::Rpc(format!("airdrop failed: {:?}", e.err)))?;
        Ok(meta.signature.to_string())
    }
}

/// A borrowed raw `LiteSVM` as a `Dispute58` court executor: one fresh blockhash per transaction,
/// and waiting for a slot warps the `Clock` sysvar there.
pub struct LiteSvmDisputeExecutor<'a>(pub &'a mut LiteSVM);

impl DisputeTxExecutor for LiteSvmDisputeExecutor<'_> {
    fn submit(&mut self, ixs: &[Instruction], signer: &dyn Signer) -> Result<(), DisputeTxError> {
        self.0.expire_blockhash();
        let mut tx = Transaction::new_unsigned(Message::new(ixs, Some(&signer.pubkey())));
        tx.try_sign(&[signer], self.0.latest_blockhash())
            .map_err(|e| DisputeTxError::Transport(format!("transaction signing failed: {e}")))?;
        self.0
            .send_transaction(tx)
            .map(|_| ())
            .map_err(|e| DisputeTxError::Rejected(format!("{:?}\n{}", e.err, e.meta.logs.join("\n"))))
    }

    fn account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, String> {
        Ok(self.0.get_account(address).map(|a| a.data))
    }

    fn current_slot(&self) -> Result<u64, String> {
        Ok(self.0.get_sysvar::<Clock>().slot)
    }

    fn wait_until_slot(&mut self, slot: u64) -> Result<(), String> {
        let mut clock = self.0.get_sysvar::<Clock>();
        if clock.slot < slot {
            clock.slot = slot;
            self.0.set_sysvar::<Clock>(&clock);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use solana_keypair::Keypair;
    use dreggference_sdk::{ed25519_program_address, instructions_sysvar_address};
    use ed25519_dalek::{Signer, SigningKey};
    use solana_instruction::AccountMeta;
    use solana_signer::Signer as _;

    /// One-signature `Ed25519SigVerify` data whose offsets point into instruction `ix` (or this
    /// instruction for `u16::MAX`), followed by `tail`.
    fn ed25519_ix(ix: u16, pk_off: u16, sig_off: u16, msg_off: u16, msg_len: u16, tail: &[u8]) -> Instruction {
        let mut data = vec![1u8, 0];
        for (v, x) in [(sig_off, ix), (pk_off, ix), (msg_off, msg_len)] {
            data.extend_from_slice(&v.to_le_bytes());
            data.extend_from_slice(&x.to_le_bytes());
        }
        data.extend_from_slice(&ix.to_le_bytes());
        data.extend_from_slice(tail);
        Instruction {
            program_id: ed25519_program_address(),
            accounts: vec![AccountMeta::new_readonly(instructions_sysvar_address(), false)],
            data,
        }
    }

    #[test]
    fn litesvm_ed25519_precompile_resolves_cross_instruction_offsets() {
        let mut chain = LiteSvmChainClient::new();
        let payer = Keypair::new();
        chain.request_airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        let sk = SigningKey::from_bytes(&[0x5A; 32]);
        let msg = b"DRGCHN cross-instruction precompile offsets";
        let (pk_off, sig_off, msg_off) = (16u16, 48u16, 112u16);
        let mut tail = sk.verifying_key().to_bytes().to_vec();
        tail.extend_from_slice(&sk.sign(msg).to_bytes());
        tail.extend_from_slice(msg);
        let n = msg.len() as u16;
        // ix 0 carries the key, signature and message inline; ix 1 verifies the same triple by
        // pointing at ix 0 through the Instructions sysvar.
        let inline = ed25519_ix(u16::MAX, pk_off, sig_off, msg_off, n, &tail);
        let cross = ed25519_ix(0, pk_off, sig_off, msg_off, n, &[]);
        chain.send_and_confirm(&[inline.clone(), cross], &payer, &[&payer]).expect("cross-ix offsets verify");

        // A message window shifted by one byte inside ix 0, or an instruction index past the
        // transaction, must fail exactly as Solana's precompile does.
        let shifted = ed25519_ix(0, pk_off, sig_off, msg_off + 1, n - 1, &[]);
        assert!(chain.send_and_confirm(&[inline.clone(), shifted], &payer, &[&payer]).is_err());
        let missing = ed25519_ix(5, pk_off, sig_off, msg_off, n, &[]);
        assert!(chain.send_and_confirm(&[inline, missing], &payer, &[&payer]).is_err());
    }
}
