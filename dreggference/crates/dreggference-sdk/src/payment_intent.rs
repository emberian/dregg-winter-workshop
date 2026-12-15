// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A named ETH → SOL payment. Reserve the *invoice*, before signing, even
//! though the two contracts deduplicate by the hash of the entire order.
//! Changing seller, quote, origin or nonce cannot buy another attempt.
//!
//! Every signer must use the same independently retained guard and wallet
//! unlock. Both copies are encrypted. A stale working copy recovers from
//! the guard on lookup. Use private local storage with reliable exclusive
//! file locks, atomic rename and directory sync. Rolling back both copies,
//! replacing the guard or paying from another book defeats deduplication.
//! Keep entries after refund or expiry. Ask for a fresh invoice to pay again.

mod reverse;
pub mod solver;
mod storage;
pub use reverse::*;
pub use storage::PaymentBook;
use storage::{Records, Slot};

use crate::{
    capability_directory::ApprovedRoute, dreggfi_router::ChainDomain,
    named_recipient::ApprovedInvoice, pool_tab::row::RowVault,
};
use dreggference_wire::{
    interchain::{
        CrossChainCoReceiptTerms as Terms, EscrowLifecycle, InterchainSettlementVerifier,
    },
    receipt::sha256,
};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use std::io;
use zeroize::Zeroizing;

type Word = [u8; 32];

/// Independently chosen by the maker. Principal and solver fee are in
/// source base units. The gas budget for a transaction is separate.
/// Times are Unix seconds. The wallet window is half-open [from, until).
#[derive(Clone, Copy)]
pub struct PaymentLimits {
    pub origin: ChainDomain,
    pub maker: [u8; 20],
    pub wrapper: [u8; 20],
    pub spine: Word,
    pub grace: u64,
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
    Funded,
    /// The adapter holds the finalized refund. Anyone can call collect
    /// with these terms. Read both contracts again before resolving.
    AwaitingCollection,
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
    recipient: Word,
    route: Word,
    adapter_pin: Word,
    payout: [u8; 20],
    wrapper: [u8; 20],
    spine: Word,
    grace: u64,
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

    const LEN: usize = 8 + Terms::LEN + 32 * 4 + 20 * 2 + 8 * 5 + 32;

    fn encode(&self) -> Vec<u8> {
        // Terms already bind the maker, invoice pin, principal + fee,
        // chain scopes and assets. The recipient pin covers the separate
        // variable-length private snapshot appended to this header.
        let mut b = [
            b"DRGPAY02".as_slice(),
            &self.terms.encode(),
            &self.recipient,
            &self.route,
            &self.adapter_pin,
            &self.payout,
            &self.wrapper,
            &self.spine,
            &self.grace.to_be_bytes(),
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
        if sha256(&[data]) != checksum || take::<8>(&mut data)? != *b"DRGPAY02" {
            return None;
        }
        let terms = Terms::decode(&take::<{ Terms::LEN }>(&mut data)?)?;
        terms.validate().ok()?;
        if terms.target_proceeds_cm != invoice {
            return None;
        }
        Some(Self {
            terms,
            recipient: take(&mut data)?,
            route: take(&mut data)?,
            adapter_pin: take(&mut data)?,
            payout: take(&mut data)?,
            wrapper: take(&mut data)?,
            spine: take(&mut data)?,
            grace: u64::from_be_bytes(take(&mut data)?),
            fee: u64::from_be_bytes(take(&mut data)?),
            max_fee: u64::from_be_bytes(take(&mut data)?),
            valid_from: u64::from_be_bytes(take(&mut data)?),
            valid_until: u64::from_be_bytes(take(&mut data)?),
            terminal: None,
        })
    }

    fn status(&self, escrow: &[u8], deadline: u64) -> Result<EscrowLifecycle, Error> {
        escrow_status(&self.terms, self.wrapper, self.grace, escrow, deadline)
    }
}

fn adapter_pin(vault: RowVault, t: &Terms) -> Word {
    HostKeccak256.keccak256_slices(&[
        vault.verifier.as_ref(),
        &vault.genesis,
        vault.outcome(t).as_ref(),
    ])
}

// Exact ABI of Lean DreggFiVault.crossChainEscrows(intentId).
fn escrow_status(
    t: &Terms,
    wrapper: [u8; 20],
    grace: u64,
    escrow: &[u8],
    deadline: u64,
) -> Result<EscrowLifecycle, Error> {
    let mut expected = [0; 320];
    expected[12..32].copy_from_slice(&wrapper);
    expected[32..64].copy_from_slice(&t.sell_asset);
    expected[80..96].copy_from_slice(&t.sell_amount.to_be_bytes());
    expected[120..128].copy_from_slice(&t.expiry_timestamp.to_be_bytes());
    expected[128..160].copy_from_slice(&t.target_chain_scope);
    expected[160..192].copy_from_slice(&t.fill_key());
    expected[192..224].copy_from_slice(&t.owner_root);
    expected[224..272].copy_from_slice(&t.drglink_bus_commit48);
    if escrow.len() != expected.len() || escrow[..319] != expected[..319] {
        return Err(Error::WrongEscrow);
    }
    match (escrow[319], deadline) {
        (1, 0) => Ok(EscrowLifecycle::Open),
        (2, 0) => Ok(EscrowLifecycle::SettledToSolver),
        (3, 0) => Ok(EscrowLifecycle::RefundedToMaker),
        (4, challenge_deadline) => {
            let requested_at = challenge_deadline
                .checked_sub(grace)
                .ok_or(Error::WrongEscrow)?;
            let earliest = t
                .expiry_timestamp
                .checked_add(grace)
                .ok_or(Error::WrongEscrow)?;
            if requested_at <= earliest {
                return Err(Error::WrongEscrow);
            }
            Ok(EscrowLifecycle::RefundRequested {
                requested_at,
                challenge_deadline,
            })
        }
        _ => Err(Error::WrongEscrow),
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
        if t.drglink_bus_commit48 == [0; 48] {
            return Err(Error::InvalidTerms);
        }
        if t.target_proceeds_cm != invoice.commitment()
            || t.receive_precommit != invoice.invoice_pin()
            || t.target_chain_scope != invoice.domain().pool_scope()
            || t.min_buy_amount != u128::from(invoice.amount())
            || t.buy_asset != invoice.asset()
        {
            return Err(Error::WrongInvoice);
        }
        if !matches!(limits.origin, ChainDomain::Evm { .. })
            || t.origin_chain_scope != limits.origin.pool_scope()
            || limits.asset != [0; 32]
            || t.sell_asset != limits.asset
            || limits.wrapper == [0; 20]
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
        let adapter_pin = adapter_pin(invoice.vault(), t);
        if adapter_pin == [0; 32] {
            return Err(Error::WrongInvoice);
        }
        let choice = AuthorizedPayment {
            adapter_pin,
            terms: *t,
            recipient: invoice.pin(),
            route: route.pin(),
            payout: route.payout(),
            wrapper: limits.wrapper,
            spine: limits.spine,
            grace: limits.grace,
            fee: route.fee(),
            max_fee: limits.max_fee,
            valid_from: limits.valid_from,
            valid_until: limits.valid_until,
            terminal: None,
        };
        let id = invoice.commitment();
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

    /// Immediately after authorize, check the authenticated origin's
    /// crossChainEscrows(intentId) before signing. A missing response is
    /// never an empty escrow. After an uncertain submission, the only
    /// possible retry uses the same order ID against the same deployment.
    /// Gas can still be lost racing an in-flight submission.
    pub fn can_fund(
        &self,
        payment: &AuthorizedPayment,
        escrow: &[u8],
        now: u64,
    ) -> Result<bool, Error> {
        if escrow.len() != 320 {
            return Err(Error::WrongEscrow);
        }
        let id = payment.terms.target_proceeds_cm;
        let (current, funded) = self.records()?.lookup(id)?.ok_or(Error::Unknown)?;
        if current.terminal.is_some() || funded {
            return Ok(false);
        }
        if &current != payment {
            return Err(Error::Conflict);
        }
        Ok(escrow == [0; 320] && now >= payment.valid_from && now < payment.terms.expiry_timestamp)
    }

    /// Reopen only the approved destination of this order. This recovers
    /// neither a live solver endorsement nor authority for another payment.
    pub fn restore_invoice(
        &self,
        vault: RowVault,
        payment: &AuthorizedPayment,
    ) -> Result<ApprovedInvoice, Error> {
        let id = payment.terms.target_proceeds_cm;
        let record = self
            .records()?
            .get(id, Slot::Approval)?
            .ok_or(Error::Unknown)?;
        let snapshot = record
            .strip_prefix(payment.encode().as_slice())
            .ok_or(Error::Conflict)?;
        let invoice = ApprovedInvoice::restore(vault, snapshot, payment.recipient_pin())
            .map_err(|_| Error::Corrupt)?;
        if invoice.commitment() != id || invoice.invoice_pin() != payment.terms.receive_precommit {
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
            let (evidence, checksum) = b.split_at_checked(352).ok_or(Error::Corrupt)?;
            let (escrow, pin) = evidence.split_at(320);
            if pin != [0; 32] || sha256(&[bytes, evidence]) != checksum {
                return Err(Error::Corrupt);
            }
            let status = payment.status(escrow, 0).map_err(|_| Error::Corrupt)?;
            if status == EscrowLifecycle::Open {
                return Err(Error::Corrupt);
            }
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
    /// Feed a Lair's watch_escrow / poll_escrow from a current authenticated
    /// origin read. The caller authenticates the chain, code and finality.
    /// Read crossChainEscrows, refundDeadlines and the adapter pin for
    /// this intent at the same block. The adapter is the vault's maker.
    /// Status 3 with the original pin still set means the wallet must
    /// await collect. Only a cleared pin proves forwarding to the maker.
    /// A terminal result prevents regressions and grants no payout authority.
    pub fn observe_escrow(
        &self,
        invoice: Word,
        escrow: &[u8],
        refund_deadline: u64,
        pin: Word,
    ) -> Result<InterchainSettlementVerifier, Error> {
        let records = self.records()?;
        let (payment, _) = records.lookup(invoice)?.ok_or(Error::Unknown)?;
        let status = payment.status(escrow, refund_deadline)?;
        if payment
            .terminal
            .is_some_and(|old| status != old || pin != [0; 32])
        {
            return Err(Error::Conflict);
        }
        let terminal = matches!(
            status,
            EscrowLifecycle::SettledToSolver | EscrowLifecycle::RefundedToMaker
        );
        if terminal && pin == [0; 32] {
            let checksum = sha256(&[&payment.encode(), escrow, &pin]);
            records.put(invoice, Slot::Result, &[escrow, &pin, &checksum].concat())?;
        } else {
            if pin != payment.adapter_pin || status == EscrowLifecycle::SettledToSolver {
                return Err(Error::WrongEscrow);
            }
            // A later stale zero read must not trigger another submission.
            records.put(invoice, Slot::Funded, &payment.terms.intent_id())?;
            if status == EscrowLifecycle::RefundedToMaker {
                return Err(Error::AwaitingCollection);
            }
        }
        let mut view = InterchainSettlementVerifier::new(payment.spine, payment.grace);
        view.escrows
            .insert(payment.terms.intent_id(), (payment.terms, status));
        Ok(view)
    }
}
