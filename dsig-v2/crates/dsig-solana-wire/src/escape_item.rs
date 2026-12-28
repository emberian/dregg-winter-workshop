// SPDX-License-Identifier: AGPL-3.0-or-later
//! What `escape_item.so` (Lean `SolanaLift.Shown.EscapeItem`) is told of an account that leaves a frozen vault whole: the program whose receipts `ESCAPE_FROZEN` pays.
//!
//! An account of the ledger is one item, under one id, or it holds for others: then what is in it leaves by items of its own (a private note, a cleared order), or by counted shares (a child ledger, a venue).
//! Which it is stands in its record, so nothing is paid as both (Lean `PanZk.Zkvm.FrozenVaultItems`).
//!
//! * [`Account`] asks for one: a Solana account by its key's own signature in the transaction ([`SELF`]), an account of a key by what [`crate::wind_out::Escape::asks`] says, what waits at the address of one that
//!   nobody made ([`Account::unmade`]), and the account of a Solana program that came down ([`GUEST`]), which goes to its own address and is what `crossing.so` asks for.
//! * A treasury and an account under a book's key leave by steps ([`STEP`]): the run counts what they release, and the step that its holder calls the last makes the receipt. The id is used once, so what the last step leaves
//!   in the account stays in the vault.

#[cfg(feature = "std")]
#[path = "escape_rights.rs"]
pub mod rights;

pub mod below;
pub mod bridged;

use crate::bridge_vault::EscapeStatementV3;
use crate::claim_run::{bytes, dg};
use crate::keccak::{Digest, Keccak256Oracle};
use crate::ledger_run::{Dg, ZERO, chain_from};
use crate::wind_out::Unmade;
#[cfg(doc)]
use crate::wind_out::SELF;
#[cfg(feature = "std")]
use alloc::vec::Vec;

pub mod public_share;
pub mod program;
pub mod port;

/// The instructions beside those of a note's or an order's run (10, 11, 12).
pub const CLOSE: u8 = 2;
pub const ACCOUNT: u8 = 13;
pub const STEP: u8 = 14;
pub const BELOW: u8 = 15;
/// A run that reads the signature of a one-time key ([`crate::ledger_run`]'s items), its items, and its end.
pub const CONSENT: u8 = 63;
pub const CONSENT_ITEMS: u8 = 43;
pub const CONSENT_CLOSE: u8 = 44;

/// How an account is asked for: [`crate::wind_out`]'s kinds from [`SELF`] to [`crate::wind_out::PROVED`], or the account of a program that came down.
pub const GUEST: u8 = 7;

/// An initialized classic SPL account created in the ledger. The owner signs and receives its lamports.
pub const TOKEN_LAMPORTS: u8 = 30;

/// The ledger commits the quantity separately from the account data.
#[cfg(feature = "std")]
pub fn token_opening(raw: &[u8; 165]) -> Vec<u8> {
    let mut data = *raw;
    data[64..72].fill(0);
    [&crate::claim_run::TOKEN[..], &data].concat()
}

/// An account's run or receipt is at `[ACCOUNT_SEED, payer, salt]`, and a signature's run at `[ledger_run::RUN_SEED, vault, payer, salt]`.
pub const ACCOUNT_SEED: &[u8; 8] = b"SSQESACT";
/// The record of a share that left a holding account, at `[SHARE_SEED, vault, root, id]`, and the count of all that did, at `[COUNT_SEED, vault, root, the holding ledger's name]`.
pub const SHARE_SEED: &[u8; 8] = b"SSQETAKN";
pub const COUNT_SEED: &[u8; 8] = b"SSQECNT0";
/// Ledgers inside one another that an account may lie in.
pub const MOST_BELOW: usize = 3;

/// A holder of units of a claims market leaves under the note nullifier.
#[cfg(feature = "std")]
pub mod partition;

/// Write a piece of a public opening, or close the payer's buffer with size and offset both zero.
pub const BUFFER: u8 = 19;
pub const BUFFER_SEED: &[u8; 8] = b"SSQEBYTS";
pub const BUFFER_HEADER: u32 = 40;
pub const MAX_OPENING: usize = 10_240 - 192; // Crossing.maxData

#[cfg(feature = "std")]
pub fn buffer_data(salt: u64, size: u32, offset: u32, piece: &[u8]) -> Vec<u8> {
    [&[BUFFER][..], &salt.to_le_bytes(), &size.to_le_bytes(), &offset.to_le_bytes(), piece].concat()
}

/// The tag and slice that `Crossing.brought` reads from the supplied buffer.
#[cfg(feature = "std")]
pub fn buffered(size: u32) -> Vec<u8> {
    [&[1][..], &BUFFER_HEADER.to_le_bytes(), &size.to_le_bytes()].concat()
}

/// Bytes of what a vault pins, as the program is shown them: the ledger's instance, the verifier program, the digests of the circuits of a note and of a leg, the least tier in eight bytes, and the digest of
/// a note's circuit for a tree that grew to depth 20.
pub const PINS: usize = 168;

/// The id under which the account at `key` leaves, whatever its kind: made or not, it is one account. One that came down has the digest of its record for an id ([`crate::crossing::marked`]).
pub fn account_id(h: &impl Keccak256Oracle, key: &Dg) -> Digest {
    h.keccak256_slices(&[b"SSQEACCT", bytes(key)])
}

/// The name under which a vault pins the program's circuits (`bridge_vault::escape_vk_hash_v3`'s circuit).
pub fn pinned_name(h: &impl Keccak256Oracle, pins: &[u8; PINS]) -> Digest {
    h.keccak256_slices(&[b"SSQESCK1", pins])
}

/// One account of a settled state, and how it is asked for.
#[derive(Clone, Copy, Debug)]
pub struct Account<'a> {
    pub by: u8,
    pub vault: &'a [u8; 32],
    /// The state's root and how many entries it took in.
    pub root: &'a [u8; 32],
    pub inbox: u64,
    pub pins: &'a [u8; PINS],
    pub to: &'a [u8; 32],
    /// The opening of the record at the account's address (`step::Ledger::opening`).
    pub opening: &'a [u8],
    /// What the address is made of, where nobody made the account.
    pub unmade: Option<&'a Unmade>,
}

#[cfg(feature = "std")]
impl Account<'_> {
    /// The data of [`ACCOUNT`]. `shows` is what the kind asks for beside: for one that signs with an Ed25519 key which of the transaction's instructions has the signature and then `asks`' data; for one that came down
    /// the number it left L1 under, its owner, and its bytes ([`crate::crossing`]'s, after a 0; or a 1 and where they are in the fourth account); else nothing.
    pub fn data(&self, salt: u64, shows: &[u8]) -> Vec<u8> {
        let made_of = self.unmade.map(Unmade::bytes);
        [
            &[ACCOUNT][..], &salt.to_le_bytes(), &[self.by], self.vault, self.root, &self.inbox.to_le_bytes(), self.pins, self.to, &[made_of.is_some() as u8], self.opening,
            made_of.as_ref().map_or(&[][..], |b| &b[..]), shows,
        ]
        .concat()
    }

    /// Payload for buffered [`ACCOUNT`] (`dUnmade = 2`, 5 accounts) so SOL escapes fit in 1,232-byte legacy Solana transactions.
    pub fn sol_payload(&self, shows: &[u8]) -> Vec<u8> {
        let made_of = self.unmade.map(Unmade::bytes);
        [&[made_of.is_some() as u8][..], self.opening, made_of.as_ref().map_or(&[][..], |b| &b[..]), shows].concat()
    }

    /// Instruction data for buffered [`ACCOUNT`] referencing `(at, len)` inside the `SSQEBYTS` buffer account.
    pub fn buffered_data(&self, salt: u64, at: u32, len: u32) -> Vec<u8> {
        [
            &[ACCOUNT][..], &salt.to_le_bytes(), &[self.by], self.vault, self.root, &self.inbox.to_le_bytes(), self.pins, self.to,
            &[2u8, 1u8], &at.to_le_bytes(), &len.to_le_bytes(),
        ]
        .concat()
    }
}

/// The id of the account at `key` of the ledger named `name` ([`crate::crossing::name_along`]), which is below the vault's.
pub fn below_id(h: &impl Keccak256Oracle, name: &[u8; 32], key: &Dg) -> Digest {
    h.keccak256_slices(&[b"SSQEBELO", name, bytes(key)])
}

/// A ledger on the way down: what opens its record in the one above, what its key is of ([`crate::claim_run::child::vk`]), and how many entries it had taken in.
#[derive(Clone, Copy, Debug)]
pub struct Down<'a> {
    pub opening: &'a [u8],
    pub program: Dg,
    pub tree: Dg,
    pub inbox: u64,
}

#[cfg(feature = "std")]
impl Account<'_> {
    /// What [`BELOW`] reads for an account that `way` leads to: `self.opening` and `self.unmade` are of the ledger it is in, and what its holder signs names that one.
    pub fn below(&self, way: &[Down<'_>], shows: &[u8]) -> Vec<u8> {
        let made_of = self.unmade.map(Unmade::bytes);
        let mut all: Vec<u8> = way.iter().flat_map(|d| [d.opening, bytes(&d.program), bytes(&d.tree), &d.inbox.to_le_bytes()].concat()).collect();
        all.extend([&[made_of.is_some() as u8][..], self.opening, made_of.as_ref().map_or(&[][..], |b| &b[..]), shows].concat());
        all
    }

    /// The data of [`BELOW`], `deep` ledgers down: with `all` in it, or where that begins in the fourth account and how long it is.
    pub fn below_data(&self, salt: u64, deep: u8, all: Result<&[u8], (u32, u32)>) -> Vec<u8> {
        let there = match all {
            Ok(b) => [&[0][..], b].concat(),
            Err((at, n)) => [&[1][..], &at.to_le_bytes(), &n.to_le_bytes()].concat(),
        };
        [&[BELOW][..], &salt.to_le_bytes(), &[self.by], self.vault, self.root, &self.inbox.to_le_bytes(), self.pins, self.to, &[deep], &there].concat()
    }
}

/// What the receipt says of `amount` lamports of the item `id`.
pub fn statement(vault: &[u8; 32], root: &[u8; 32], id: Digest, to: &[u8; 32], amount: u64) -> EscapeStatementV3 {
    EscapeStatementV3 { instance_id: *vault, frozen_state_root: *root, escape_item_id: id, mint: [0; 32], recipient: *to, decimals: 0, amount }
}

/// The data of [`CONSENT`]: the last one-time key of `vk`, a key of `generation`, signs [`crate::wind_out::consent`] with the salt `signed`.
#[cfg(feature = "std")]
pub fn consent_data(salt: u64, vault: &[u8; 32], key: &Dg, vk: &Dg, to: &[u8; 32], signed: u64, generation: u64) -> Vec<u8> {
    [&[CONSENT][..], &salt.to_le_bytes(), bytes(key), bytes(vk), to, &signed.to_le_bytes(), &generation.to_le_bytes(), vault].concat()
}

/// What the owner of a treasury signs for one step of it ([`crate::wind_out::release`]): `last` says that nothing more is asked of it.
pub fn release(vault: &[u8; 32], key: &Dg, to: &[u8; 32], from: u64, after: u64, last: bool) -> Dg {
    chain_from(ZERO, &[dg(vault), *key, dg(to), [11, from, after, last as u64]])
}

/// The transaction that a leg of an account under a book's key names ([`crate::wind_out::exit_leg`]), and whether the leg is the last.
pub fn exit_tx(vault: &[u8; 32], key: &Dg, to: &[u8; 32], last: bool) -> Dg {
    chain_from(ZERO, &[dg(vault), *key, dg(to), [12, last as u64, 0, 0]])
}
