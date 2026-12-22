// SPDX-License-Identifier: AGPL-3.0-or-later
//! What leaves a frozen vault: the accounts of the last settled state, each with a path to it.
//!
//! The vault has the root of the state (Lean `rootOf`). Whoever has the ledger opens it down to one record
//! ([`Escape::read`]), and the record says how many lamports there are and whose. Nobody's word is taken for
//! either, and a place of the tree is paid once (Lean `PanZk.Zkvm.SolanaSquared.Book.WindOut`).
//!
//! **To whom.** The lamports of a Solana account go to its address, which is an address here too. An account of a
//! key has only a key: its holder signs where they go ([`consent`]), with the last of its one-time keys or with
//! the Ed25519 key it is under. The owner of a program's account signs as well, unless the account has a floor:
//! an owner may give an account without one any key, so could take the lamports before, and with one could not.

use dsig_field::keccak::digest50_framed;

use crate::claim_run::{Reader, Refused, dg};
use crate::ledger_run::{DEPTH, Dg, LIMIT, ZERO, chain_from, compress, wide};

/// The record opened, 1 + 96 + 192 + 1,024 bytes of [`Escape::read`]'s data.
pub const DATA: usize = 1 + 96 + 6 * 32 + 32 * DEPTH;

/// An account of the state, and how its lamports are asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Escape {
    /// How the recipient is known: [`SELF`], [`ONE_TIME`], [`SIGNER`] or [`OWNER`].
    pub by: u8,
    pub key: Dg,
    /// The verifier key of an account of a key.
    pub vk: Dg,
    pub lamports: u64,
    /// Its place in the tree.
    pub place: u32,
}

/// A Solana account's own address.
pub const SELF: u8 = 0;
/// The last one-time key of the account's key.
pub const ONE_TIME: u8 = 1;
/// The Ed25519 key the account is under.
pub const SIGNER: u8 = 2;
/// The owner of the program the account is under.
pub const OWNER: u8 = 3;

impl Escape {
    /// Open the state `state` of a vault that took in `inbox` deposits. Data: the kind, the roots of the done transactions and of the
    /// registry, the ledger's vault, fees, slot and bond pool, the record, the siblings of its place from the leaf up.
    pub fn read(state: &[u8], inbox: u64, r: &mut Reader<'_>) -> Result<Self, Refused> {
        let by = r.u8()?;
        let (done, reg) = (r.dg()?, r.dg()?);
        let (vault, fees, slot, bond) = (r.u64()?, r.u64()?, r.u64()?, r.u64()?);
        let blocks = r.take(6 * 32)?;
        let rec: [Dg; 6] = core::array::from_fn(|i| dg(&blocks[32 * i..]));
        let [key, x, m, _, _, pt] = rec;
        let place = key[0] as u32;
        let mut v = chain_from(ZERO, &rec);
        for l in 0..DEPTH {
            let s = r.dg()?;
            v = if place >> l & 1 == 1 { compress(&s, &v) } else { compress(&v, &s) };
        }
        let a = chain_from(ZERO, &[v, done, [fees, inbox, 0, 0]]);
        if wide(&chain_from(ZERO, &[a, reg, [vault, slot, bond, 0]]))[..] != *state {
            return Err(Refused::Account);
        }
        let (lamports, vk) = match (m[0], by) {
            (1..=3, SELF) => (m[1], ZERO),
            (5 | 6, ONE_TIME | SIGNER) | (5, OWNER) => (if pt[0] == 0 { 0 } else { pt[1] }, x),
            _ => return Err(Refused::Rule),
        };
        if lamports == 0 || lamports >= LIMIT {
            return Err(Refused::Amount);
        }
        Ok(Escape { by, key, vk, lamports, place })
    }
}

/// What the holder of the account at `key` signs to have its lamports at `to` when `vault` is frozen: its four words with a one-time
/// key, and the 50 bytes of [`wide`] with an Ed25519 key. It is of fewer blocks than a leg, so is no leg's digest.
pub fn consent(vault: &[u8; 32], key: &Dg, to: &[u8; 32]) -> Dg {
    chain_from(ZERO, &[dg(vault), *key, dg(to), [10, 0, 0, 0]])
}

/// The key of an account whose holder signs with `pk`, itself or as the owner of a program: `of` is the digests of the program and
/// the circuit then.
pub fn holder_vk(pk: &[u8; 32], of: Option<(&[u8], &[u8])>) -> Dg {
    dg(&match of {
        None => digest50_framed(b"solana-squared.vk.signer/v1", &[pk]),
        Some((prog, circuit)) => digest50_framed(b"solana-squared.vk.program/v1", &[prog, circuit, pk]),
    }[..32])
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    /// The data that opens a state of one record at its place, with siblings of zero, and the state.
    fn state(by: u8, rec: [Dg; 6]) -> (Vec<u8>, [u8; 50]) {
        let mut v = chain_from(ZERO, &rec);
        for l in 0..DEPTH {
            v = if rec[0][0] >> l & 1 == 1 { compress(&ZERO, &v) } else { compress(&v, &ZERO) };
        }
        let a = chain_from(ZERO, &[v, [7; 4], [2, 3, 0, 0]]);
        let root = chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]]);
        let words = [&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec, &[ZERO; DEPTH]].concat();
        ([by].into_iter().chain(words.as_flattened().iter().flat_map(|w| w.to_le_bytes())).collect(), wide(&root))
    }

    /// Each kind of account by each kind of consent. The owner of a program with a floor cannot take what the program keeps.
    #[test]
    fn who_may_ask_for_what() {
        let sol = |tag| [[9, 1, 1, 1], [2; 4], [tag, 50, 0, 0], ZERO, ZERO, ZERO];
        let key = |tag, port| [[9, 1, 1, 1], [2; 4], [tag, 0, 0, 0], [3; 4], [4; 4], port];
        let read = |by, rec| {
            let (d, s) = state(by, rec);
            assert_eq!(d.len(), DATA);
            Escape::read(&s, 3, &mut Reader(&d)).map(|e| (e.lamports, e.place))
        };
        for tag in 1..=3 {
            assert_eq!(read(SELF, sol(tag)), Ok((50, 9)));
            assert!([ONE_TIME, SIGNER, OWNER].iter().all(|by| read(*by, sol(tag)) == Err(Refused::Rule)));
        }
        for by in [ONE_TIME, SIGNER, OWNER] {
            assert_eq!(read(by, key(5, [2, 60, 7, 8])), Ok((60, 9)));
            assert_eq!(read(by, key(5, ZERO)), Err(Refused::Amount));
            assert_eq!(read(by, key(6, [1, 60, 0, 0])), if by == OWNER { Err(Refused::Rule) } else { Ok((60, 9)) });
        }
        assert_eq!(read(SELF, key(5, [1, 60, 0, 0])), Err(Refused::Rule));
        assert_eq!(read(SELF, sol(4)), Err(Refused::Rule));
        // Another number of deposits taken in is another state.
        let (d, s) = state(SELF, sol(1));
        assert_eq!(Escape::read(&s, 2, &mut Reader(&d)), Err(Refused::Account));
    }
}
