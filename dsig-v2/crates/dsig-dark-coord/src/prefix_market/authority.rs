//! Signed, timed reservations for the fixed-width prefix program.
//!
//! Each wallet independently commits to its own input. An advance mandate
//! permits any authenticated completion under these exact terms. A joint
//! mandate additionally pins all three input commitments. Both pay the
//! enrolled account, never an address supplied at collection.
//!
//! Assumptions: a trusted genesis (including unique ledger domain, pinned
//! keys, asset identities and actual balances), a single serializing ledger
//! and an external monotonic clock. Proof acceptance authenticates the
//! programmed relation subject to its own cryptographic assumptions.
//! The authority layer does not hide the roster, approval modes, reserves,
//! time, or amounts disclosed when a claim opens.
use super::wire::take;
use super::{
    ASSETS, Accounts, Claim, Digest, Error, Leg, MAX_LEGS, OWNERS, Program, Receipt, SLOTS, Wallet,
};
use crate::pq_adaptor_sig::{self, PqAdaptorParams, PqPublicKey, PqSecretKey, PqSignature};
use dsig_field::keccak::{hash_leaf, hash_leaf_n};
use std::{array, collections::BTreeMap};

pub mod journal;

pub type InputRoots = [Digest; OWNERS];
pub type Assets = [[u8; 32]; ASSETS];

#[derive(Clone, Copy, PartialEq, Eq)]
struct Scope {
    domain: [u8; 32],
    assets: Assets,
    owners: [Digest; OWNERS],
}

impl Scope {
    fn epoch(&self, serial: u64, deadline: u64, maturity: u64) -> [u8; 32] {
        let mut bytes = b"prefix-market/epoch/v1".to_vec();
        bytes.extend(self.domain);
        bytes.extend(self.assets.into_iter().flatten());
        bytes.extend(self.owners.into_iter().flatten());
        for n in [serial, deadline, maturity] {
            bytes.extend(n.to_le_bytes());
        }
        hash_leaf_n(&bytes)
    }
}

/// May be reviewed before other wallets have selected their private policies.
/// Reconstruct these terms from the independently agreed context. The program
/// digest covers the epoch, clauses, payer order, selectors and both endpoints.
#[derive(Clone)]
pub struct Offer {
    scope: Scope,
    serial: u64,
    deadline: u64,
    maturity: u64,
    program: Program,
}

impl Offer {
    pub fn serial(&self) -> u64 {
        self.serial
    }

    /// Last admissible time is strictly before this slot.
    pub fn deadline(&self) -> u64 {
        self.deadline
    }

    pub fn maturity(&self) -> u64 {
        self.maturity
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    pub fn domain(&self) -> [u8; 32] {
        self.scope.domain
    }

    pub fn assets(&self) -> Assets {
        self.scope.assets
    }

    pub fn owners(&self) -> [Digest; OWNERS] {
        self.scope.owners
    }

    /// A proving role reconstructs the same circuit using this public
    /// value and the ordered leg list. It needs no wallet signing key.
    pub fn epoch(&self) -> [u8; 32] {
        self.scope.epoch(self.serial, self.deadline, self.maturity)
    }

    fn message(&self, i: usize, input: &Digest, consent: &Consent) -> Vec<u8> {
        let mut message = b"prefix-market/mandate/v1".to_vec();
        message.extend(self.program.id);
        message.push(i as u8);
        for amount in self.program.reservations()[i] {
            message.extend(amount.to_le_bytes());
        }
        message.extend(input);
        consent.append(&mut message);
        message
    }
}

#[derive(Clone, Copy)]
pub enum Consent {
    /// Authorization for one wallet's commitment. Other wallets may choose
    /// later, within the agreed program, or decline to participate.
    Own,
    /// Identical funding terms, restricted to one agreed vector of inputs.
    Roster(InputRoots),
}

impl Consent {
    fn append(&self, bytes: &mut Vec<u8>) {
        match self {
            Self::Own => bytes.push(0),
            Self::Roster(inputs) => {
                bytes.push(1);
                bytes.extend(inputs.iter().flatten());
            }
        }
    }
}

pub struct Approval {
    input: Digest,
    consent: Consent,
    signature: PqSignature,
}

impl Approval {
    pub const MAX_BYTES: usize = 32 * 1024;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = self.input.to_vec();
        self.consent.append(&mut bytes);
        bytes.extend(self.signature.to_bytes());
        bytes
    }

    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > Self::MAX_BYTES {
            return Err(Error::Encoding);
        }
        let input = take(&mut bytes)?;
        let consent = match take(&mut bytes)? {
            [0] => Consent::Own,
            [1] => Consent::Roster([take(&mut bytes)?, take(&mut bytes)?, take(&mut bytes)?]),
            _ => return Err(Error::Encoding),
        };
        let signature = PqSignature::from_bytes(bytes).map_err(|_| Error::Encoding)?;
        Ok(Self {
            input,
            consent,
            signature,
        })
    }
}

impl Wallet {
    /// The wallet must review the public terms before signing. Only the
    /// wallet's own already committed selector planes are left private.
    pub fn authorize(
        &self,
        offer: &Offer,
        key: &PqSecretKey,
        consent: Consent,
    ) -> Result<Approval, Error> {
        if offer.program.id != self.program
            || offer.scope.owners[self.owner] != hash_leaf(&key.pk.to_bytes())
            || matches!(consent, Consent::Roster(roots) if roots[self.owner] != self.digest)
        {
            return Err(Error::Admission);
        }
        let signature =
            pq_adaptor_sig::sign(key, &offer.message(self.owner, &self.digest, &consent))
                .map_err(|_| Error::Admission)?;
        Ok(Approval {
            input: self.digest,
            consent,
            signature,
        })
    }
}

struct Book {
    offer: Offer,
    inputs: InputRoots,
    receipt: Option<Receipt>,
    collected: [bool; OWNERS],
}

/// A single writer owns the balances and the consumed serial frontier.
/// Use [journal::Journal] for durable operation and pin its acknowledged head.
pub struct Ledger {
    scope: Scope,
    keys: [PqPublicKey; OWNERS],
    free: Accounts,
    serial: u64,
    clock: u64,
    books: BTreeMap<u64, Book>,
}

impl Ledger {
    /// Check the total per asset once. Conservation then bounds every owner's
    /// credit even when many outstanding books collect in arbitrary order.
    pub fn new(
        domain: [u8; 32],
        assets: Assets,
        keys: [PqPublicKey; OWNERS],
        balances: Accounts,
    ) -> Result<Self, Error> {
        if assets[0] == assets[1] {
            return Err(Error::Shape);
        }
        for a in 0..ASSETS {
            balances
                .iter()
                .try_fold(0u64, |total, row| total.checked_add(row[a]))
                .ok_or(Error::Shape)?;
        }
        for (i, key) in keys.iter().enumerate() {
            if key.params != PqAdaptorParams::default()
                || keys[..i].contains(key)
                || PqPublicKey::from_bytes(&key.to_bytes()).as_ref().ok() != Some(key)
            {
                return Err(Error::Admission);
            }
        }
        let owners = array::from_fn(|i| hash_leaf(&keys[i].to_bytes()));
        Ok(Self {
            scope: Scope {
                domain,
                assets,
                owners,
            },
            keys,
            free: balances,
            serial: 0,
            clock: 0,
            books: BTreeMap::new(),
        })
    }

    pub fn serial(&self) -> u64 {
        self.serial
    }

    pub fn available(&self) -> Accounts {
        self.free
    }

    pub fn book(&self, serial: u64) -> Option<&Offer> {
        self.books.get(&serial).map(|b| &b.offer)
    }

    pub fn inputs(&self, serial: u64) -> Option<InputRoots> {
        self.books.get(&serial).map(|b| b.inputs)
    }

    pub fn receipt(&self, serial: u64) -> Option<&Receipt> {
        self.books.get(&serial)?.receipt.as_ref()
    }

    pub fn collected(&self, serial: u64) -> Option<[bool; OWNERS]> {
        self.books.get(&serial).map(|b| b.collected)
    }

    pub fn offer(&self, deadline: u64, maturity: u64, legs: &[Leg]) -> Result<Offer, Error> {
        if deadline <= self.clock || maturity < deadline {
            return Err(Error::Shape);
        }
        let program = Program::compile(self.scope.epoch(self.serial, deadline, maturity), legs)?;
        Ok(Offer {
            scope: self.scope,
            serial: self.serial,
            deadline,
            maturity,
            program,
        })
    }

    /// Debit the complete reservations together. Only a successful reservation
    /// consumes this serial. Each signature is verified against the pinned key
    /// for that owner and the exact commitment submitted by that owner.
    pub fn reserve(
        &mut self,
        now: u64,
        offer: &Offer,
        approvals: [&Approval; OWNERS],
    ) -> Result<u64, Error> {
        if now < self.clock
            || now >= offer.deadline
            || offer.scope != self.scope
            || offer.serial != self.serial
        {
            return Err(Error::Admission);
        }
        let next = self.serial.checked_add(1).ok_or(Error::Shape)?;
        let inputs = approvals.map(|a| a.input);
        let mut free = self.free;
        for (i, (a, need)) in approvals
            .into_iter()
            .zip(offer.program.reservations())
            .enumerate()
        {
            if matches!(a.consent, Consent::Roster(exact) if exact != inputs)
                || !pq_adaptor_sig::verify(
                    &self.keys[i],
                    &offer.message(i, &a.input, &a.consent),
                    &a.signature,
                )
            {
                return Err(Error::Admission);
            }
            for (available, debit) in free[i].iter_mut().zip(need) {
                *available = available.checked_sub(debit).ok_or(Error::Admission)?;
            }
        }
        self.books.insert(
            self.serial,
            Book {
                offer: offer.clone(),
                inputs,
                receipt: None,
                collected: [false; OWNERS],
            },
        );
        self.serial = next;
        self.clock = now;
        self.free = free;
        Ok(offer.serial)
    }

    pub fn post(&mut self, now: u64, serial: u64, receipt: &Receipt) -> Result<(), Error> {
        let book = self.books.get_mut(&serial).ok_or(Error::Admission)?;
        if now < self.clock || now >= book.offer.deadline || book.receipt.is_some() {
            return Err(Error::Admission);
        }
        if receipt.proof.len() > Receipt::MAX_BYTES - Receipt::HEADER_BYTES {
            return Err(Error::Encoding);
        }
        book.offer.program.verify(book.inputs, receipt)?;
        book.receipt = Some(receipt.clone());
        self.clock = now;
        Ok(())
    }

    /// Anyone may return a stalled book's reservations to the enrolled
    /// accounts once the exclusive posting interval ends.
    pub fn expire(&mut self, now: u64, serial: u64) -> Result<(), Error> {
        let book = self.books.get(&serial).ok_or(Error::Admission)?;
        if now < self.clock || now < book.offer.deadline || book.receipt.is_some() {
            return Err(Error::Admission);
        }
        let mut free = self.free;
        for (row, refund) in free.iter_mut().zip(book.offer.program.reservations()) {
            for (account, credit) in row.iter_mut().zip(refund) {
                *account = account.checked_add(credit).ok_or(Error::Shape)?;
            }
        }
        self.books.remove(&serial);
        self.clock = now;
        self.free = free;
        Ok(())
    }

    /// Any submitter may open a claim, but only its bound account is credited.
    /// Obtain the claim using the local wallet record and posted public data.
    pub fn collect(&mut self, now: u64, serial: u64, claim: &Claim) -> Result<(), Error> {
        let book = self.books.get_mut(&serial).ok_or(Error::Admission)?;
        let receipt = book.receipt.as_ref().ok_or(Error::Admission)?;
        let i = claim.owner;
        if now < self.clock || now < book.offer.maturity || book.collected[i] {
            return Err(Error::Admission);
        }
        if claim.amount.iter().any(|&a| a > (MAX_LEGS * SLOTS) as u64)
            || claim.digest(&book.offer.program) != receipt.claims[i]
        {
            return Err(Error::Certificate);
        }
        let mut row = self.free[i];
        for (account, credit) in row.iter_mut().zip(claim.amount) {
            *account = account.checked_add(credit).ok_or(Error::Shape)?;
        }
        self.free[i] = row;
        book.collected[i] = true;
        self.clock = now;
        Ok(())
    }
}
