// SPDX-License-Identifier: AGPL-3.0-or-later
//! Frozen exit for an existing native three-device port (Lean `EscapeItem.PortOut`).
//! The key names exactly one descriptor and the seven policy blocks. All devices sign
//! with their reserved last Step leaf. A missed live turn cannot consume that leaf.
//! The payer can replace every temporary account without asking for another signature.
//! They sign the recorded balance. The program pays what is left of it when it issues the
//! receipt, so a turn of one or two devices in between does not spend the three signatures.

use super::{Digest, Dg, ZERO, bytes, chain_from, dg, program::bound_key, public_share::Share};
use crate::claim_run::{Reader, Refused};
use crate::ledger_run::{LIMIT, wide};
use crate::wind_out::{account, consent};

pub const PORT: u8 = 39;
/// Existing wallet-authority descriptor, also pinned by wallet-wasm/src/port.rs.
pub const SHAPE: Dg = [0xa7aa73df61c3efb0, 0x936085c7186f5330, 0x248468157e8081a4, 0x77c77debb3386a50];

pub fn key(terms: &[Dg; 7]) -> Dg {
    bound_key(chain_from(ZERO, &[SHAPE]), chain_from(ZERO, terms), 0)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exit<'a> {
    pub account: Dg,
    pub vk: Dg,
    pub commitment: Dg,
    pub nonce: u64,
    pub slot: u64,
    /// As the frozen record has it. What is paid is this without what the port's count has.
    pub lamports: u64,
    pub devices: [Dg; 3],
    pub payee: Digest,
    /// The account argument of each device's `consent_data` (generation zero).
    pub scope: Dg,
    /// Only sign after checking the frozen root, vault and local account identity.
    pub message: Dg,
    vault: Digest,
    root: Digest,
    inbox: u64,
    opening: &'a [u8],
    terms: [Dg; 7],
    state: [Dg; 4],
}

impl<'a> Exit<'a> {
    /// Authenticate the whole record and both preimages. Supply the final state root
    /// of the pinned vault, the ledger's account opening, Policy::words and State::words.
    pub fn open(vault: &Digest, root: &Digest, inbox: u64, opening: &'a [u8], terms: [Dg; 7], state: [Dg; 4]) -> Result<Self, Refused> {
        let mut r = Reader(opening);
        let [account, vk, meta, floor, commitment, port] = account(&wide(&dg(root)), inbox, &mut r)?;
        if !r.0.is_empty() || meta != [5, meta[1], 0, 0] || floor != ZERO || !matches!(port[0], 1 | 2) {
            return Err(Refused::Shape);
        }
        let [_, a, b, c, to, caps, policy] = terms;
        let devices = [a, b, c];
        if a == b || a == c || b == c || devices.contains(&ZERO) || to == ZERO || caps[0] == 0 || policy[0] == 0
            || caps.iter().chain(&policy[..2]).any(|&n| n >= LIMIT) {
            return Err(Refused::Rule);
        }
        if key(&terms) != vk || chain_from(ZERO, &state) != commitment {
            return Err(Refused::State);
        }
        let (nonce, lamports) = (meta[1], port[1]);
        if !(1..LIMIT).contains(&lamports) {
            return Err(Refused::Amount);
        }
        // The slot is word ten of the authenticated state opening.
        let slot = u64::from_le_bytes(opening[80..88].try_into().expect("account read the header"));
        let scope = chain_from(ZERO, &[[0x5741504558495431, 0, 0, 0], dg(root), account, vk, commitment, [nonce, lamports, slot, 0]]);
        let payee = *bytes(&to);
        let message = consent(vault, &scope, &payee);
        Ok(Self { account, vk, commitment, nonce, slot, lamports, devices, payee, scope, message, vault: *vault, root: *root, inbox, opening, terms, state })
    }

    pub fn share(&self) -> Share {
        Share { op: PORT, holding: self.account, selector: *bytes(&self.commitment), amount: self.lamports, to: self.payee }
    }

    /// Public opening for the payer's SSQEBYTS buffer.
    #[cfg(feature = "std")]
    pub fn payload(&self) -> alloc::vec::Vec<u8> {
        let mut body = self.opening.to_vec();
        for block in self.terms.iter().chain(&self.state) {
            body.extend_from_slice(bytes(block));
        }
        body
    }

    /// Accounts in order are payer, receipt, System, buffer, vault, share, count,
    /// then the three completed consent runs in the order of the policy.
    #[cfg(feature = "std")]
    pub fn data(&self, salt: u64, pins: &[u8; super::PINS]) -> alloc::vec::Vec<u8> {
        let len = self.opening.len() + 32 * (self.terms.len() + self.state.len());
        self.share().data(salt, &self.vault, &self.root, self.inbox, pins, &super::buffered(len as u32))
    }
}
