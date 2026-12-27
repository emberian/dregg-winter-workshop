// SPDX-License-Identifier: AGPL-3.0-or-later
//! Entries of a vault's queue that nobody can read before their place is fixed (Lean `SolanaSquaredBook/Mempool`).
//!
//! [`SEAL`] posts a message as [`crate::bridge_vault::POST`] does, but hidden: the entry shows who signs it, its lamports, a commitment
//! ([`commitment`]) and an envelope that `t` of the vault's `n` key holders can open together (`panzk_zkvm::solana_squared::sealed_queue`). The
//! envelope itself is in the transaction alone; the record has its digest. Solana's order is the order, so a holder opens an entry once its place is
//! final, and there are no tickets, no rounds and no vote.
//!
//! [`RESOLVE`] says what the first entries that wait have become, in their order (Lean `Turn`):
//! * [`CLEAR`]: one that was never hidden, and waited behind one that was;
//! * [`OPENED`]: the key and the message under the commitment, on the word of `t` holders ([`word`]), within [`crate::bridge_vault::V_KEYS`] slots.
//!   A message that its signers may not send becomes no message;
//! * [`NONE`]: no key and message make the envelope, on the word of `t` holders;
//! * [`EXPIRED`]: its time is over, on nobody's word.
//!
//! A sealed entry that is resolved is a call like any other. No message has the salt zero, so one without a message goes back when a batch takes it.
//!
//! **Why the holders' word**, when the commitment already fixes the message: a sender who could open alone would wait to see what comes before
//! its entry, and open it or not. An envelope that is not sound is opened for nobody (`sender_has_no_choice`).

use crate::bridge_vault::{DEPOSIT_LEN, message_salt, message_signers};
use crate::keccak::{Digest, Keccak256Oracle};
use crate::ledger_run::{Dg, ZERO};

pub const SEAL: u8 = 84;
pub const RESOLVE: u8 = 85;
/// Maximum byte size of a single-tx `2.1–2.4 kB` silent GGM envelope (or compact Hint-MLWE flow curve) posted directly via L1 `SEAL (84)`.
pub const MAX_DIRECT_SEAL_ENVELOPE: usize = 2496;

/// The kind of a record whose entry is not resolved. No crossing has it.
pub const SEALED: u64 = 4;
/// After a sealed record's fields: the digest of who signs its message, and that of its envelope.
pub const S_SIGNERS: usize = DEPOSIT_LEN;
pub const S_ENVELOPE: usize = S_SIGNERS + 32;
pub const SEALED_LEN: usize = S_ENVELOPE + 32;

/// The most key holders a vault names. With three an envelope and its message fit a transaction of 4,096 bytes.
pub const MAX_HOLDERS: usize = 32;

pub const CLEAR: u8 = 0;
pub const OPENED: u8 = 1;
pub const NONE: u8 = 2;
pub const EXPIRED: u8 = 3;

/// The digest of who signs a message, in its order.
pub fn signers_digest(h: &impl Keccak256Oracle, signers: &[u8]) -> Digest {
    h.keccak256_slices(&[b"SSQSIGN1", signers])
}

/// What a sealed entry of `vault`, sent by the signers with the digest `signers`, shows of its message. A copy of it under other signers opens to
/// nothing.
pub fn commitment(h: &impl Keccak256Oracle, vault: &Digest, signers: &Digest, key: &[u8; 32], message: &[u8]) -> Digest {
    h.keccak256_slices(&[b"SSQSEAL1", vault, signers, key, message])
}

pub fn envelope_digest(h: &impl Keccak256Oracle, envelope: &[u8]) -> Digest {
    h.keccak256_slices(&[b"SSQENVL1", envelope])
}

/// The root of a vault's key holders: their Ed25519 keys in order.
pub fn holders_root(h: &impl Keccak256Oracle, holders: &[u8]) -> Digest {
    h.keccak256_slices(&[b"SSQHOLD1", holders])
}

pub const WORD: usize = 8 + 32 + 8 + 32;

/// What a holder signs: that the entries of `vault` from number `first` on became `outcomes`, as [`RESOLVE`]'s data has them.
pub fn word(h: &impl Keccak256Oracle, vault: &Digest, first: u64, outcomes: &[u8]) -> [u8; WORD] {
    let mut w = [0; WORD];
    w[..8].copy_from_slice(b"SSQOPEN1");
    w[8..40].copy_from_slice(vault);
    w[40..48].copy_from_slice(&first.to_le_bytes());
    w[48..].copy_from_slice(&h.keccak256(outcomes));
    w
}

/// What one entry became.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome<'a> {
    Clear,
    Opened { key: &'a [u8; 32], message: &'a [u8] },
    None,
    Expired,
}

impl<'a> Outcome<'a> {
    /// The first of `b`, and the rest.
    pub fn read(b: &'a [u8]) -> Option<(Self, &'a [u8])> {
        let (&tag, b) = b.split_first()?;
        Some(match tag {
            CLEAR => (Outcome::Clear, b),
            OPENED => {
                let (key, b) = b.split_first_chunk::<32>()?;
                let (n, b) = b.split_first_chunk::<2>()?;
                let (message, b) = b.split_at_checked(u16::from_le_bytes(*n) as usize)?;
                (Outcome::Opened { key, message }, b)
            }
            NONE => (Outcome::None, b),
            EXPIRED => (Outcome::Expired, b),
            _ => return None,
        })
    }

    /// Whether the holders have to say so.
    pub fn is_theirs(&self) -> bool {
        matches!(self, Outcome::Opened { .. } | Outcome::None)
    }

    #[cfg(any(test, feature = "std"))]
    pub fn write(&self, out: &mut alloc::vec::Vec<u8>) {
        match self {
            Outcome::Clear => out.push(CLEAR),
            Outcome::Opened { key, message } => {
                out.push(OPENED);
                out.extend_from_slice(&key[..]);
                out.extend_from_slice(&(message.len() as u16).to_le_bytes());
                out.extend_from_slice(message);
            }
            Outcome::None => out.push(NONE),
            Outcome::Expired => out.push(EXPIRED),
        }
    }
}

/// The salt an opened message goes on under: its own when those who sent the entry are those who must sign it, in its order, else zero (Lean `Sealing.salt`,
/// `Sealing.void`).
pub fn opened_salt(h: &impl Keccak256Oracle, signers: &Digest, message: &[u8]) -> Dg {
    match message_signers(message) {
        Some(by) if signers_digest(h, by.as_flattened()) == *signers => message_salt(message),
        _ => ZERO,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;

    #[test]
    fn outcomes_read_back_and_nothing_cut_short_does() {
        let all = [Outcome::Clear, Outcome::Opened { key: &[7; 32], message: &[1, 2, 3] }, Outcome::None, Outcome::Expired];
        let mut b = alloc::vec::Vec::new();
        all.iter().for_each(|o| o.write(&mut b));
        let (mut rest, mut got) = (&b[..], alloc::vec::Vec::new());
        while !rest.is_empty() {
            let (o, r) = Outcome::read(rest).unwrap();
            (rest, got) = (r, { got.push(o); got });
        }
        assert_eq!(got, all);
        assert_eq!(Outcome::read(&b[1..b.len() - 3]), None);
        assert_eq!(Outcome::read(&[4]), None);
    }

    /// Each part of what is committed to and signed is in it.
    #[test]
    fn what_is_shown_binds_all_of_it() {
        let c = |v: u8, s: u8, k: u8, m: &[u8]| commitment(&H, &[v; 32], &[s; 32], &[k; 32], m);
        let x = c(1, 2, 3, b"m");
        assert!([c(9, 2, 3, b"m"), c(1, 9, 3, b"m"), c(1, 2, 9, b"m"), c(1, 2, 3, b"n")].iter().all(|y| *y != x));
        let w = word(&H, &[1; 32], 5, b"o");
        assert!([word(&H, &[2; 32], 5, b"o"), word(&H, &[1; 32], 6, b"o"), word(&H, &[1; 32], 5, b"p")].iter().all(|y| *y != w));
        // A legacy message of one signer goes on under its salt for that signer alone.
        let m = [&[1, 0, 0, 1][..], &[8; 32], &[0; 32], &[0]].concat();
        assert_eq!(opened_salt(&H, &signers_digest(&H, &[8; 32]), &m), message_salt(&m));
        assert_eq!(opened_salt(&H, &signers_digest(&H, &[9; 32]), &m), ZERO);
        assert_eq!(opened_salt(&H, &signers_digest(&H, &[8; 32]), &m[..20]), ZERO);
    }
}
