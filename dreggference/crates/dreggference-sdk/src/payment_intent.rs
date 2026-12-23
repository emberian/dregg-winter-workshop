// SPDX-License-Identifier: AGPL-3.0-or-later
//! A named ETH → SOL payment. Reserve the *bill*, before signing, even
//! though the two contracts deduplicate by the hash of the entire order.
//! Changing seller, quote, origin or nonce cannot buy another attempt.
//!
//! Every signer must use the same independently retained guard and wallet
//! unlock. Both copies are encrypted. A stale working copy recovers from
//! the guard on lookup. Use private local storage with reliable exclusive
//! file locks, atomic rename and directory sync. Rolling back both copies,
//! replacing the guard or paying from another book defeats deduplication.
//! Keep entries after refund or expiry. Ask for a fresh bill to pay again.

mod escrow;
mod reverse;
pub mod solver;
mod storage;
pub use escrow::*;
pub use reverse::*;
pub use storage::PaymentBook;
use storage::{Records, Slot};

use crate::{
    capability_directory::ApprovedRoute, dreggfi_router::ChainDomain,
    named_recipient::ApprovedInvoice,
    vault_order::{OrderVault, Outcome, FILLED, INVOICE},
};
use dreggference_wire::{
    interchain::{
        CrossChainCoReceiptTerms as Terms, EscrowLifecycle, InterchainSettlementVerifier,
    },
    receipt::sha256,
};
use dsig_solana_wire::{
    keccak::HostKeccak256,
    vault_order::Order,
};
use std::io;
use zeroize::Zeroizing;

type Word = [u8; 32];

/// Independently chosen by the maker. Principal and solver fee are in
/// source base units. The gas budget for a transaction is separate.
/// Times are Unix seconds. The wallet window is half-open [from, until).
#[derive(Clone, Copy)]
pub struct PaymentLimits {
    /// The chain, and the escrow on it as the vault address.
    pub origin: ChainDomain,
    pub maker: [u8; 20],
    /// The scope under which a Lair watches this payment.
    pub spine: Word,
    pub asset: Word,
    pub principal: u128,
    pub max_fee: u64,
    pub valid_from: u64,
    pub valid_until: u64,
}

#[derive(Debug)]
pub enum Error {
    InvalidTerms,
    WrongInvoice,
    WrongOrigin,
    WrongRoute,
    OverBudget,
    OutsideWindow,
    /// Use lookup to recover the first order, even after a lost reply.
    Conflict,
    Unknown,
    Corrupt,
    WrongEscrow,
    /// A record of another order, or of this one that it cannot have.
    WrongRecord,
    Funded,
    /// The escrow has closed. Whom it paid is in the order's Solana record.
    AwaitingRecord,
    Terminal(EscrowLifecycle),
    Storage(io::Error),
}

impl From<io::Error> for Error {
    fn from(e: io::Error) -> Self {
        Self::Storage(e)
    }
}

/// A durable choice, not evidence of submission. Reconcile by intent_id()
/// against the pinned origin before retry. Reauthorize the identical order
/// with the current approved route and invoice for every funding attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthorizedPayment {
    terms: Terms,
    invoice: Word,
    recipient: Word,
    route: Word,
    payout: [u8; 20],
    spine: Word,
    fee: u64,
    max_fee: u64,
    valid_from: u64,
    valid_until: u64,
    terminal: Option<EscrowLifecycle>,
}

impl AuthorizedPayment {
    /// Maximum fee per gas for one funding attempt. Includes the entire
    /// approved escrow value in the debit cap. The host must set both
    /// transaction bounds before signing. A replacement needs a new
    /// allowance for fees already sunk.
    pub fn funding_price_limit(&self, max_debit_wei: u128, gas_limit: u64) -> Result<u128, Error> {
        if self.terminal.is_some() {
            return Err(Error::Conflict);
        }
        max_debit_wei
            .checked_sub(self.terms.sell_amount)
            .and_then(|n| n.checked_div(u128::from(gas_limit)))
            .filter(|n| *n > 0)
            .ok_or(Error::OverBudget)
    }

    pub fn terms(&self) -> &Terms {
        &self.terms
    }
    /// The bill this pays, under which the book keeps it.
    pub fn invoice(&self) -> Word {
        self.invoice
    }
    /// Destination to propose to the chosen solver. Open settlement
    /// credits the actual winning fill, which may name a different solver.
    pub fn payout(&self) -> [u8; 20] {
        self.payout
    }
    /// Reopen the locally retained ApprovedInvoice snapshot with this pin.
    pub fn recipient_pin(&self) -> Word {
        self.recipient
    }
    pub fn terminal(&self) -> Option<EscrowLifecycle> {
        self.terminal
    }
    pub fn fee(&self) -> u64 {
        self.fee
    }

    const LEN: usize = 8 + Terms::LEN + 32 * 4 + 20 + 8 * 4 + 32;

    fn encode(&self) -> Vec<u8> {
        // Terms already bind the maker, invoice pin, principal + fee,
        // chain scopes and assets. The recipient pin covers the separate
        // variable-length private snapshot appended to this header.
        let mut b = [
            b"DRGPAY03".as_slice(),
            &self.terms.encode(),
            &self.invoice,
            &self.recipient,
            &self.route,
            &self.payout,
            &self.spine,
            &self.fee.to_be_bytes(),
            &self.max_fee.to_be_bytes(),
            &self.valid_from.to_be_bytes(),
            &self.valid_until.to_be_bytes(),
        ]
        .concat();
        b.extend_from_slice(&sha256(&[&b]));
        b
    }

    fn decode(invoice: Word, b: &[u8]) -> Option<Self> {
        fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
            let (v, tail) = b.split_first_chunk()?;
            *b = tail;
            Some(*v)
        }
        if b.len() != Self::LEN {
            return None;
        }
        let (mut data, checksum) = b.split_at(Self::LEN - 32);
        if sha256(&[data]) != checksum || take::<8>(&mut data)? != *b"DRGPAY03" {
            return None;
        }
        let terms = Terms::decode(&take::<{ Terms::LEN }>(&mut data)?)?;
        terms.validate().ok()?;
        if take::<32>(&mut data)? != invoice {
            return None;
        }
        Some(Self {
            terms,
            invoice,
            recipient: take(&mut data)?,
            route: take(&mut data)?,
            payout: take(&mut data)?,
            spine: take(&mut data)?,
            fee: u64::from_be_bytes(take(&mut data)?),
            max_fee: u64::from_be_bytes(take(&mut data)?),
            valid_from: u64::from_be_bytes(take(&mut data)?),
            valid_until: u64::from_be_bytes(take(&mut data)?),
            terminal: None,
        })
    }

    /// How the order ended, by its record.
    fn ended(&self, record: &Outcome) -> Result<EscrowLifecycle, Error> {
        let bytes = self.terms.encode();
        Order::parse(&HostKeccak256, &bytes, &self.terms.target_chain_scope)
            .filter(|order| order.accepts(record))
            .map(|_| {
                if record.kind == FILLED {
                    EscrowLifecycle::SettledToSolver
                } else {
                    EscrowLifecycle::RefundedToMaker
                }
            })
            .ok_or(Error::WrongRecord)
    }
}

impl PaymentBook {
    pub fn authorize(
        &self,
        invoice: &ApprovedInvoice,
        route: &ApprovedRoute<'_>,
        limits: &PaymentLimits,
        terms: &Terms,
        now: u64,
    ) -> Result<AuthorizedPayment, Error> {
        let t = terms;
        t.validate().map_err(|_| Error::InvalidTerms)?;
        // A Lair watches an escrow by its bus port.
        if t.drglink_bus_commit48 == [0; 48] {
            return Err(Error::InvalidTerms);
        }
        if t.target_proceeds_cm != invoice.invoice_pin()
            || t.receive_precommit != invoice.invoice_pin()
            || t.target_chain_scope != invoice.domain().pool_scope()
            || t.min_buy_amount != u128::from(invoice.amount())
            || t.buy_asset != invoice.asset()
        {
            return Err(Error::WrongInvoice);
        }
        if escrow_address(&limits.origin).is_none()
            || t.origin_chain_scope != limits.origin.pool_scope()
            || limits.asset != [0; 32]
            || t.sell_asset != limits.asset
            || limits.spine == [0; 32]
            || t.owner_root[..12] != [0; 12]
            || t.owner_root[12..] != limits.maker
        {
            return Err(Error::WrongOrigin);
        }
        if now < limits.valid_from
            || now >= t.expiry_timestamp
            || t.expiry_timestamp >= limits.valid_until
            || t.expiry_timestamp >= route.valid_until()
        {
            return Err(Error::OutsideWindow);
        }
        if limits.principal == 0
            || route.fee() > limits.max_fee
            || limits.principal.checked_add(u128::from(route.fee())) != Some(t.sell_amount)
        {
            return Err(Error::OverBudget);
        }
        // Approval compares the entire endorsed order, including bus,
        // nonce and source nullifier, and authenticates the solver payout.
        if !route.matches(t) {
            return Err(Error::WrongRoute);
        }
        // The escrow would keep what the vault's program cannot read.
        if !invoice.vault().takes(t) {
            return Err(Error::InvalidTerms);
        }
        let id = invoice.id();
        let choice = AuthorizedPayment {
            terms: *t,
            invoice: id,
            recipient: invoice.pin(),
            route: route.pin(),
            payout: route.payout(),
            spine: limits.spine,
            fee: route.fee(),
            max_fee: limits.max_fee,
            valid_from: limits.valid_from,
            valid_until: limits.valid_until,
            terminal: None,
        };
        // Publish the approval and its recovery material atomically.
        let mut record = Zeroizing::new(choice.encode());
        record.extend_from_slice(&Zeroizing::new(invoice.snapshot()));
        let records = self.records()?;
        records.put(id, Slot::Approval, &record)?;
        let (saved, funded) = records.lookup(id)?.ok_or(Error::Unknown)?;
        if let Some(status) = saved.terminal {
            return Err(Error::Terminal(status));
        }
        if choice != saved {
            return Err(Error::Conflict);
        }
        if funded {
            return Err(Error::Funded);
        }
        Ok(saved)
    }

    /// Immediately after authorize, read the escrow's word for this order
    /// at the authenticated origin before signing [`fund_call`]. A missing
    /// response is never an unknown order. After an uncertain submission, the
    /// only possible retry uses the same order ID against the same deployment.
    /// Gas can still be lost racing an in-flight submission.
    pub fn can_fund(
        &self,
        payment: &AuthorizedPayment,
        read: EscrowRead,
        now: u64,
    ) -> Result<bool, Error> {
        let word = read.of(&payment.terms)?;
        let (current, funded) = self
            .records()?
            .lookup(payment.invoice)?
            .ok_or(Error::Unknown)?;
        if current.terminal.is_some() || funded {
            return Ok(false);
        }
        if &current != payment {
            return Err(Error::Conflict);
        }
        Ok(word == EscrowWord::Unknown
            && now >= payment.valid_from
            && now < payment.terms.expiry_timestamp)
    }

    /// Reopen only the approved destination of this order. This recovers
    /// neither a live solver endorsement nor authority for another payment.
    pub fn restore_invoice(
        &self,
        vault: OrderVault,
        payment: &AuthorizedPayment,
    ) -> Result<ApprovedInvoice, Error> {
        let id = payment.invoice;
        let record = self
            .records()?
            .get(id, Slot::Approval)?
            .ok_or(Error::Unknown)?;
        let snapshot = record
            .strip_prefix(payment.encode().as_slice())
            .ok_or(Error::Conflict)?;
        let invoice = ApprovedInvoice::restore(vault, snapshot, payment.recipient_pin())
            .map_err(|_| Error::Corrupt)?;
        if invoice.id() != id || invoice.invoice_pin() != payment.terms.receive_precommit {
            return Err(Error::WrongInvoice);
        }
        Ok(invoice)
    }

    /// Recover the original wire order and any terminal observation, even
    /// when the contact, grant, or price is no longer available.
    pub fn lookup(&self, invoice: Word) -> Result<Option<AuthorizedPayment>, Error> {
        Ok(self.records()?.lookup(invoice)?.map(|(payment, _)| payment))
    }
}

impl Records<'_> {
    fn lookup(&self, invoice: Word) -> Result<Option<(AuthorizedPayment, bool)>, Error> {
        let decision = self.get(invoice, Slot::Result)?;
        let funded = self.get(invoice, Slot::Funded)?;
        let Some(record) = self.get(invoice, Slot::Approval)? else {
            return if decision.is_none() && funded.is_none() {
                Ok(None)
            } else {
                Err(Error::Corrupt)
            };
        };
        let (bytes, snapshot) = record
            .split_at_checked(AuthorizedPayment::LEN)
            .ok_or(Error::Corrupt)?;
        let mut payment = AuthorizedPayment::decode(invoice, bytes).ok_or(Error::Corrupt)?;
        if sha256(&[snapshot]) != payment.recipient_pin() {
            return Err(Error::Corrupt);
        }
        if let Some(b) = decision {
            let (record, checksum) = b.split_at_checked(Outcome::LEN).ok_or(Error::Corrupt)?;
            if sha256(&[bytes, record]) != checksum {
                return Err(Error::Corrupt);
            }
            let terms = payment.terms.encode();
            let status = Order::parse(&HostKeccak256, &terms, &payment.terms.target_chain_scope)
                .and_then(|order| Outcome::decode(&order, record))
                .ok_or(Error::Corrupt)
                .and_then(|record| payment.ended(&record))?;
            payment.terminal = Some(status);
        }
        if funded
            .as_ref()
            .is_some_and(|id| id.as_slice() != payment.terms.intent_id())
        {
            return Err(Error::Corrupt);
        }
        Ok(Some((payment, funded.is_some())))
    }
}

impl PaymentBook {
    /// Feed a Lair's watch_escrow / poll_escrow from authenticated reads of
    /// both chains ([`EscrowRead`], [`BankRead`]). The escrow pays by the
    /// order's Solana record, so a closed one is resolved by reading that. A
    /// record alone resolves nothing: the escrow has still to be told of it.
    /// A terminal result prevents regressions and grants no payout authority.
    pub fn observe_escrow(
        &self,
        invoice: Word,
        escrow: EscrowRead,
        record: Option<&Outcome>,
    ) -> Result<InterchainSettlementVerifier, Error> {
        let records = self.records()?;
        let (payment, _) = records.lookup(invoice)?.ok_or(Error::Unknown)?;
        let word = escrow.of(&payment.terms)?;
        let ended = record.map(|r| payment.ended(r)).transpose()?;
        let status = if let Some(old) = payment.terminal {
            if word != EscrowWord::Settled || ended.is_some_and(|new| new != old) {
                return Err(Error::Conflict);
            }
            old
        } else {
            if word == EscrowWord::Unknown {
                return Err(Error::WrongEscrow);
            }
            // A later stale zero read must not trigger another submission.
            records.put(invoice, Slot::Funded, &payment.terms.intent_id())?;
            if word == EscrowWord::Funded {
                EscrowLifecycle::Open
            } else {
                let (record, status) = record.zip(ended).ok_or(Error::AwaitingRecord)?;
                let record = record.encode();
                let checksum = sha256(&[&payment.encode(), &record]);
                records.put(invoice, Slot::Result, &[&record[..], &checksum].concat())?;
                status
            }
        };
        // No clock of the origin's own refunds, so there is no grace period.
        let mut view = InterchainSettlementVerifier::new(payment.spine, 0);
        view.escrows
            .insert(payment.terms.intent_id(), (payment.terms, status));
        Ok(view)
    }
}
