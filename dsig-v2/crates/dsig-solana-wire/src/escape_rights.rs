// SPDX-License-Identifier: AGPL-3.0-or-later
//! StepExit on the custody program. The issuer stream is split after the
//! second account opening. The holder stream is unchanged for a signer.
use super::{Dg, Digest, Keccak256Oracle, PINS, Vec, bytes};
use crate::claim_run::{Reader, Refused};
use crate::wind_out::{account, rights::Quote};

pub const RIGHT: u8 = 16;

/// Public share id. Also the name of the unit counter for either cell,
/// including a pool with several independently spendable notes.
pub fn cell_id(h: &impl Keccak256Oracle, right: &Dg, owner: &Dg) -> Digest {
    h.keccak256_slices(&[b"SSQERITE", bytes(right), bytes(owner)])
}

/// The first byte after the opcode selects the format. Zero begins a
/// normal header and is also the low byte of the run's PDA salt.
pub fn run_salt(n: u64) -> [u8; 8] {
    (n << 8).to_le_bytes()
}

pub fn split<'a>(root: &Digest, inbox: u64, issuer: &'a [u8]) -> Result<(&'a [u8], &'a [u8]), Refused> {
    let mut r = Reader(issuer);
    r.take(16)?;
    let state = crate::ledger_run::wide(&crate::claim_run::dg(root));
    account(&state, inbox, &mut r)?;
    account(&state, inbox, &mut r)?;
    Ok(issuer.split_at(issuer.len() - r.0.len()))
}

/// The fields a signer sees beside the share id. A note proof binds the
/// recipient, the vault, the exact right asset and the units.
pub struct Request<'a> {
    pub vault: &'a Digest,
    pub root: &'a Digest,
    pub inbox: u64,
    pub pins: &'a [u8; PINS],
    pub to: &'a Digest,
    pub lamports: u64,
}

impl Request<'_> {
    fn header(&self, n: u64, phase: u8) -> Vec<u8> {
        [&[RIGHT][..], &run_salt(n), &[phase], self.vault, self.root, &self.inbox.to_le_bytes(), self.pins, self.to, &self.lamports.to_le_bytes()].concat()
    }

    /// Payer, run, System, source. Each stream is prefixed by 0 for bytes
    /// in the instruction or 1 and two u32s for offset and length in source.
    pub fn issue(&self, n: u64, stream: &[u8]) -> Vec<u8> {
        [self.header(n, 0).as_slice(), stream].concat()
    }

    /// Payer, run, System, source. For a signer add holder, vault, share
    /// record and the three counts, in the order returned by counts().
    /// For a note append the pool key to the holder stream.
    pub fn redeem(&self, id: &Digest, anchor: Option<&Digest>, stream: &[u8]) -> Vec<u8> {
        [self.header(0, if anchor.is_some() { 3 } else { 2 }).as_slice(), id, anchor.unwrap_or(&[0; 32]), stream].concat()
    }
}

/// Payer, run, source.
pub fn price(stream: &[u8]) -> Vec<u8> {
    [&[RIGHT, 1][..], stream].concat()
}

pub fn counts(h: &impl Keccak256Oracle, q: &Quote, owner: &Dg) -> [Digest; 3] {
    [cell_id(h, &q.vk, owner), cell_id(h, &q.vk, &q.home), *bytes(&q.home)]
}

/// After the unspent blocks. Payer, run, verifier, stage, vault, System,
/// share record, holder count, issuer count and cash count.
pub fn certify(q: &Quote, balance: u64) -> Vec<u8> {
    [&[RIGHT, 4][..], bytes(&q.vk), &q.units.to_le_bytes(), &balance.to_le_bytes(), &q.debt.to_le_bytes()].concat()
}
