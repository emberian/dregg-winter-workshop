// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Solver-side admission for a named ETH → SOL quote. No maker wallet,
//! recipient contact or authorization file participates. A second solver
//! may endorse and fill exactly the same funded order on its own account.
//! The public program continues to accept open fills.
//!
//! The solver must authenticate both ledgers, including the pinned adapter
//! deployment, checkpoint authority and origin finality. Re-read both on
//! retry. Racing another fill or append can still cost a signature fee.

use super::{
    adapter_pin, escrow_status, ApprovedRoute, ChainDomain, Error, EscrowLifecycle,
    ReverseObservation, RowVault,
};
use crate::pool_tab::build_zk_tx_v1;
use dsig_solana_wire::{
    row_order::Outcome,
    row_vault::{CAPSULE_LEN, POOL_LEN},
};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_message::Hash;
use solana_signer::{Signer, SignerError};
use solana_transaction::versioned::VersionedTransaction;

/// Local configuration. The fee is included in the ETH payout.
/// The SOL limit covers deposit, new account rent and transaction fee.
#[derive(Clone, Copy)]
pub struct SolverPolicy {
    pub origin: ChainDomain,
    pub wrapper: [u8; 20],
    pub payout: [u8; 20],
    pub principal_wei: u128,
    pub fee_wei: u64,
    pub deposit_lamports: u64,
    pub max_debit_lamports: u64,
}

/// Confirm the outcome account is absent and read the append index,
/// balance and single-signature fee from the same bank. Index zero means
/// a new pool, whose rent is charged to the first solver.
#[derive(Clone, Copy)]
pub struct Liquidity {
    pub payer: Address,
    pub balance: u64,
    pub first: u64,
    pub outcome_exists: bool,
    pub timestamp: u64,
    pub fee: u64,
}

pub struct AdmittedFill {
    instruction: Instruction,
    debit: u64,
}

/// Total debit for a successful single-signature order. Quote against
/// the cold pool before funding. Admission recomputes from the live bank.
pub fn fill_debit(
    gross: u64,
    first: u64,
    fee: u64,
    rent: impl Fn(usize) -> u64,
) -> Result<u64, Error> {
    [
        gross,
        rent(Outcome::LEN),
        rent(CAPSULE_LEN),
        if first == 0 { rent(POOL_LEN) } else { 0 },
        fee,
    ]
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
        vault: RowVault,
        invoice: &[u8],
        funding: ReverseObservation<'_>,
        bank: Liquidity,
        rent: impl Fn(usize) -> u64,
    ) -> Result<AdmittedFill, Error> {
        let t = route.terms();
        if !matches!(self.origin, ChainDomain::Evm { .. })
            || self.origin != funding.origin
            || self.wrapper != funding.adapter
            || self.origin.pool_scope() != t.origin_chain_scope
            || self.wrapper == [0; 20]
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
        if funding.timestamp > t.expiry_timestamp || bank.timestamp > t.expiry_timestamp {
            return Err(Error::OutsideWindow);
        }
        // Only Open is admissible, so a nonzero refund deadline is
        // rejected outright and the challenge grace period is immaterial.
        if funding.intent != t.intent_id()
            || funding.deadline != 0
            || funding.pin == [0; 32]
            || funding.pin != adapter_pin(vault, t)
            || escrow_status(t, self.wrapper, 0, funding.escrow, 0)? != EscrowLifecycle::Open
        {
            return Err(Error::WrongEscrow);
        }
        if bank.outcome_exists || bank.first >= 1 << 32 {
            return Err(Error::Conflict);
        }
        let instruction = vault
            .fill_order(bank.payer, bank.first, t, invoice, self.payout)
            .ok_or(Error::WrongInvoice)?;
        let debit = fill_debit(self.deposit_lamports, bank.first, bank.fee, rent)?;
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
