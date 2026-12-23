// SPDX-License-Identifier: AGPL-3.0-or-later
//! Restart a funded ETH → SOL payment without the billing agent, directory
//! or solver. The wallet still needs its private payment book and a
//! trustworthy reader of the two chains.
use super::*;

/// Where the order stands, and what anybody could do for it now. None of it
/// authorizes funding. Use the returned payment's exact terms throughout.
#[derive(Debug, PartialEq, Eq)]
pub enum ReverseAction {
    /// Funded, and there is time to fill it. A solver needs the terms and
    /// this invoice, which a fill makes public. Keep it private before then.
    AwaitFill { invoice: [u8; INVOICE] },
    /// Its time passed with no fill: anybody may send
    /// [`OrderVault::expire_order`], and the record it leaves refunds.
    Expire,
    /// The order has its record. Once the escrow's gate knows of it, anybody
    /// may send this call, with no value, and the escrow pays by the record.
    Settle {
        escrow: [u8; 20],
        calldata: [u8; SETTLE_CALL],
    },
    /// The escrow closed by a record that this read of Solana did not have.
    ReadRecord,
    Paid,
    Refunded,
}

impl PaymentBook {
    pub fn resume_reverse(
        &self,
        invoice: Word,
        vault: OrderVault,
        origin: EscrowRead,
        bank: BankRead,
    ) -> Result<(AuthorizedPayment, ReverseAction), Error> {
        let payment = self.lookup(invoice)?.ok_or(Error::Unknown)?;
        let t = payment.terms();
        if vault.scope() != t.target_chain_scope {
            return Err(Error::WrongInvoice);
        }
        let action = match self.observe_escrow(invoice, origin, bank.record.as_ref()) {
            Err(Error::AwaitingRecord) => ReverseAction::ReadRecord,
            Err(e) => return Err(e),
            Ok(view) => match (view.escrows[&t.intent_id()].1, bank.record) {
                (EscrowLifecycle::SettledToSolver, _) => ReverseAction::Paid,
                (EscrowLifecycle::RefundedToMaker, _) => ReverseAction::Refunded,
                (_, Some(record)) => ReverseAction::Settle {
                    escrow: escrow_address(&origin.origin).ok_or(Error::WrongOrigin)?,
                    calldata: settle_call(&vault, t, &record),
                },
                (_, None) if bank.timestamp > t.expiry_timestamp => ReverseAction::Expire,
                (_, None) => ReverseAction::AwaitFill {
                    invoice: *self.restore_invoice(vault, &payment)?.invoice(),
                },
            },
        };
        let current = self.lookup(invoice)?.ok_or(Error::Unknown)?;
        if current.terminal().is_some()
            && !matches!(action, ReverseAction::Paid | ReverseAction::Refunded)
        {
            return Err(Error::Conflict);
        }
        Ok((current, action))
    }
}
