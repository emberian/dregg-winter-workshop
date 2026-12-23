// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a wallet leaves for the prover on the same device when its user has approved a name: all that a registration or a change is made from, the owner's secret
//! among it. The browser wallet (`dreggference/web/wallet-ext/wallet-wasm`) writes it by this file, and `names-wasm` reads it.

use zeroize::Zeroize;

pub const MAGIC: &[u8; 8] = b"DRGNJOB1";
const PAYMENT_ADDRESS: usize = 1_584;
const FIXED: usize = 8 + 4 * 32 + 8 + 2 * 32 + PAYMENT_ADDRESS;

/// The secret of whoever owns the name is `secret`, a secret for this name alone, so that nobody can tell two names of one owner by their owner roots.
#[derive(Clone)]
pub struct Job {
    pub secret: [u8; 32],
    /// Fresh for this job: of the proof, the sealing and the fee's nullifier.
    pub random: [u8; 32],
    /// The directory's.
    pub scope: [u8; 32],
    /// Reserved: the root of a policy under which guardians take the name over. Zero: there are none.
    pub guardians: [u8; 32],
    /// `None` registers the name, `Some(n)` replaces its record number `n`.
    pub replaces: Option<u64>,
    /// The name's account on the ledger, its address on Solana, and its payment address.
    pub account: [u8; 32],
    pub solana: [u8; 32],
    pub payment: [u8; PAYMENT_ADDRESS],
    pub name: String,
}

impl Drop for Job {
    fn drop(&mut self) {
        self.secret.zeroize();
        self.random.zeroize();
    }
}

impl Job {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(FIXED + self.name.len());
        out.extend(MAGIC);
        for x in [&self.secret, &self.random, &self.scope, &self.guardians] {
            out.extend(x);
        }
        // Zero for a new name, and else one more than the number.
        out.extend(self.replaces.map_or(0, |n| n + 1).to_le_bytes());
        out.extend(self.account);
        out.extend(self.solana);
        out.extend(self.payment);
        out.extend(self.name.as_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (head, name) = b.split_at_checked(FIXED)?;
        let mut rest = head.strip_prefix(MAGIC)?;
        let mut take = |n: usize| {
            let (a, r) = rest.split_at(n);
            rest = r;
            a
        };
        let mut root = || -> [u8; 32] { take(32).try_into().expect("32 bytes") };
        let (secret, random, scope, guardians) = (root(), root(), root(), root());
        let replaces = u64::from_le_bytes(take(8).try_into().expect("8 bytes")).checked_sub(1);
        let mut root = || -> [u8; 32] { take(32).try_into().expect("32 bytes") };
        let (account, solana) = (root(), root());
        let payment = take(PAYMENT_ADDRESS).try_into().expect("an address");
        Some(Job { secret, random, scope, guardians, replaces, account, solana, payment, name: String::from_utf8(name.to_vec()).ok()? })
    }
}
