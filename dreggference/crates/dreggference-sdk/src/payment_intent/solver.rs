// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solver-side admission for a named ETH → SOL quote. No maker wallet,
//! recipient contact or authorization file participates. A second solver
//! may endorse and fill exactly the same funded order on its own account.
//! The public program continues to accept open fills.
//!
//! The solver must authenticate both ledgers, including the escrow's code,
//! the gate it asks about Solana's records, and origin finality. Re-read both
//! on retry. Racing another fill or deposit can still cost a signature fee.

use super::{
    escrow_address, ApprovedRoute, ChainDomain, Error, EscrowRead, EscrowWord, OrderVault, Outcome,
    INVOICE,
};
use crate::pool_tab::build_zk_tx_v1;
use dsig_solana_wire::bridge_vault::DEPOSIT_LEN;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_message::Hash;
use solana_signer::{Signer, SignerError};
use solana_transaction::versioned::VersionedTransaction;

/// Local configuration. The fee is included in the ETH payout.
/// The SOL limit covers deposit, new account rent and transaction fee.
#[derive(Clone, Copy)]
pub struct SolverPolicy {
    /// The chain, and the escrow on it as the vault address.
    pub origin: ChainDomain,
    pub payout: [u8; 20],
    pub principal_wei: u128,
    pub fee_wei: u64,
    pub deposit_lamports: u64,
    pub max_debit_lamports: u64,
}

/// Confirm the order has no record and read the number of the vault's next
/// deposit ([`OrderVault::next_deposit`]), the balance and the fee of one
/// signature from the same bank.
#[derive(Clone, Copy)]
pub struct Liquidity {
    pub payer: Address,
    pub balance: u64,
    pub deposit: u64,
    pub outcome_exists: bool,
    pub timestamp: u64,
    pub fee: u64,
}

pub struct AdmittedFill {
    instruction: Instruction,
    debit: u64,
}

/// Total debit for a successful single-signature order. The rent of the
/// deposit's record comes back when a batch has taken the deposit in.
pub fn fill_debit(gross: u64, fee: u64, rent: impl Fn(usize) -> u64) -> Result<u64, Error> {
    [gross, rent(Outcome::LEN), rent(DEPOSIT_LEN), fee]
        .into_iter()
        .try_fold(0u64, u64::checked_add)
        .ok_or(Error::OverBudget)
}

impl SolverPolicy {
    /// Build only the exact instruction this solver agreed to fund.
    /// `route` is this solver's verified endorsement, independently of
    /// which endorsement the maker used to select the price.
    pub fn admit(
        &self,
        route: &ApprovedRoute<'_>,
        vault: OrderVault,
        invoice: &[u8; INVOICE],
        funding: EscrowRead,
        bank: Liquidity,
        rent: impl Fn(usize) -> u64,
    ) -> Result<AdmittedFill, Error> {
        let t = route.terms();
        if escrow_address(&self.origin).is_none()
            || self.origin != funding.origin
            || t.owner_root[..12] != [0; 12]
        {
            return Err(Error::WrongOrigin);
        }
        if self.payout != route.payout() || self.payout == [0; 20] {
            return Err(Error::WrongRoute);
        }
        if self.principal_wei == 0
            || self.fee_wei != route.fee()
            || self.principal_wei.checked_add(self.fee_wei.into()) != Some(t.sell_amount)
            || t.min_buy_amount != u128::from(self.deposit_lamports)
        {
            return Err(Error::OverBudget);
        }
        if bank.timestamp > t.expiry_timestamp {
            return Err(Error::OutsideWindow);
        }
        if funding.of(t)? != EscrowWord::Funded {
            return Err(Error::WrongEscrow);
        }
        if bank.outcome_exists {
            return Err(Error::Conflict);
        }
        let instruction = vault
            .fill_order(bank.payer, bank.deposit, t, invoice, self.payout)
            .ok_or(Error::WrongInvoice)?;
        let debit = fill_debit(self.deposit_lamports, bank.fee, rent)?;
        if debit > self.max_debit_lamports || debit > bank.balance {
            return Err(Error::OverBudget);
        }
        Ok(AdmittedFill { instruction, debit })
    }
}

impl AdmittedFill {
    pub fn debit_lamports(&self) -> u64 {
        self.debit
    }

    pub fn instruction(&self) -> &Instruction {
        &self.instruction
    }

    /// Verify the signature over this exact instruction and recent blockhash.
    pub fn sign(
        self,
        payer: &impl Signer,
        blockhash: Hash,
    ) -> Result<VersionedTransaction, SignerError> {
        let expected = self.instruction.accounts[0].pubkey;
        if payer.try_pubkey()? != expected {
            return Err(SignerError::KeypairPubkeyMismatch);
        }
        let tx = build_zk_tx_v1(
            &[self.instruction],
            &expected,
            &[payer],
            blockhash,
            Some(1_400_000),
        )?;
        // The transaction builder also accepts placeholders for missing
        // signers. A matching public key alone cannot commit liquidity.
        if tx.verify_with_results() != [true] {
            return Err(SignerError::InvalidInput("invalid solver signature".into()));
        }
        Ok(tx)
    }
}
