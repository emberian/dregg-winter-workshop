// SPDX-License-Identifier: AGPL-3.0-or-later
//! Which ledger a vault is of.
//!
//! What the owner of a note proves, and the nullifier by which the note is spent once, are scoped to the ledger's instance: a digest of the vault, of the step
//! book and of what the ledger runs. A vault does not have that digest at hand. It has one of three things that only one ledger goes with:
//!
//! * the instance, where L1 runs the batches ([`crate::bridge_vault::V_EXECUTION`]);
//! * the name of the instance and of the keys of its proofs, where L1 checks those ([`crate::semvm::settle::name`]);
//! * nothing there, where a committee vouches for the batches; but its address is of a namespace, and that is of the ledger's code ([`namespace`]).
//!
//! So whoever asks something of the vault that is scoped to the ledger shows what the ledger is made of, and [`instance`] computes the digest and holds it against
//! what the vault has. To take what a vault has for the instance itself would give each note a second nullifier, which nobody has recorded.

use dsig_field::keccak::digest50_framed;

use crate::claim_run::{Key, Reader, Refused, bytes, dg};
use crate::keccak::Keccak256Oracle;
use crate::ledger_run::{Dg, wide};
use crate::semvm::settle;

type D50 = [u8; 50];
type Res<T> = Result<T, Refused>;

/// What a ledger is made of beside its vault (the engine's `StepChain`).
#[derive(Clone, Copy, Debug)]
pub struct Parts<'a> {
    book: &'a [u8],
    profile: &'a [u8],
    /// Of the Solana programs it runs, if it runs any: its assets, those that are bridged, the digest of each program, the token program, and the rent they see.
    solana: Option<[&'a [u8]; 5]>,
    /// The digest of the checker of its treasuries' floors.
    floors: Option<&'a [u8]>,
}

impl<'a> Parts<'a> {
    /// The digest of the step book and the proofs' profile; then a 0, or a 1 and what the ledger runs, the first three each after its length (`u32`); then a 0, or a 1 and
    /// the checker's digest.
    pub fn read(r: &mut Reader<'a>) -> Res<Self> {
        let (book, profile) = (r.take(48)?, r.take(1)?);
        let there = |r: &mut Reader<'a>| match r.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Refused::Shape),
        };
        let solana = if there(r)? { Some([r.long()?, r.long()?, r.long()?, r.take(32)?, r.take(17)?]) } else { None };
        let floors = if there(r)? { Some(r.take(50)?) } else { None };
        Ok(Parts { book, profile, solana, floors })
    }

    fn chain(&self, what: &[u8], id: &[u8]) -> Option<D50> {
        self.solana.map(|[assets, bridged, programs, token, rent]| digest50_framed(what, &[id, assets, bridged, programs, token, self.profile, rent]))
    }

    /// The instance that is the ledger of `vault` (the engine's `StepChain::instance`, [`crate::claim_run::open`]).
    pub fn instance(&self, vault: &Key) -> Dg {
        let mut id = wide(&dg(vault));
        if let Some(chain) = self.chain(b"solana-squared.chain/v1", &id) {
            id = digest50_framed(b"solana-squared.step-solana/v1", &[&id, &chain]);
        }
        if let Some(checker) = self.floors {
            id = digest50_framed(b"solana-squared.step-floors/v1", &[&id, checker]);
        }
        dg(&digest50_framed(b"solana-squared.step-instance/v1", &[&id, self.book])[..32])
    }

    /// All of it but which vault it is of (the engine's `StepChain::code`).
    pub fn code(&self) -> D50 {
        let chain = self.chain(b"solana-squared.chain-code/v1", &[]);
        let chain = chain.as_ref().map_or(&[][..], |c| &c[..]);
        digest50_framed(b"solana-squared.step-code/v1", &[self.book, self.profile, chain, self.floors.unwrap_or(&[])])
    }
}

/// The namespace of a vault for a ledger of the code `code`: 8 bytes that tell apart vaults of one authority, and 24 of a digest of them and the code. The vault's address is of
/// it, and so every header, deposit and entry that names the vault names the code.
pub fn namespace(salt: [u8; 8], code: &D50) -> Key {
    let mut n = [0; 32];
    n[..8].copy_from_slice(&salt);
    n[8..].copy_from_slice(&digest50_framed(b"solana-squared.namespace/v1", &[&salt, code])[..24]);
    n
}

/// The instance of the ledger of `vault`, which has `execution` and is at `space`. Data: how many keys of proofs the vault names (one byte), each, and [`Parts::read`]'s.
/// [`Refused::Chain`] where the vault is not of this ledger.
#[inline(never)]
pub fn instance(h: &impl Keccak256Oracle, vault: &Key, execution: &Key, space: &Key, r: &mut Reader<'_>) -> Res<Dg> {
    let n = r.u8()? as usize;
    let keys = r.take(32 * n)?;
    let p = Parts::read(r)?;
    let i = p.instance(vault);
    let ours = if *execution == [0; 32] {
        n == 0 && *space == namespace(space[..8].try_into().expect("8 bytes"), &p.code())
    } else if n == 0 {
        execution == bytes(&i)
    } else {
        *execution == settle::name(h, &i, keys)
    };
    if ours { Ok(i) } else { Err(Refused::Chain) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;
    use alloc::vec;
    use alloc::vec::Vec;

    const VAULT: Key = [7; 32];

    fn parts(book: u8, solana: bool) -> Vec<u8> {
        let long = |b: &[u8]| [&(b.len() as u32).to_le_bytes()[..], b].concat();
        let runs = if solana { [&[1][..], &long(&[1; 58]), &long(&[2; 8]), &long(&[3; 50]), &[4; 32], &[5; 17]].concat() } else { vec![0] };
        [&[book; 48][..], &[1], &runs, &[0]].concat()
    }

    /// A vault of each kind takes the parts of its own ledger, and gives that ledger's instance; of another book, another vault, other keys or another namespace it takes none.
    #[test]
    fn a_vault_knows_its_ledger_and_no_other() {
        let keys = [[8u8; 32], [9; 32]].concat();
        for solana in [false, true] {
            let (own, other) = (parts(6, solana), parts(16, solana));
            let p = Parts::read(&mut Reader(&own)).unwrap();
            let i = p.instance(&VAULT);
            assert_ne!(i, p.instance(&[17; 32]));
            let (space, zero) = (namespace([3; 8], &p.code()), [0; 32]);
            let proofs = settle::name(&H, &i, &keys);
            let ask = |vault: &Key, execution: &Key, space: &Key, keys: &[u8], parts: &[u8]| {
                instance(&H, vault, execution, space, &mut Reader(&[&[(keys.len() / 32) as u8][..], keys, parts].concat()))
            };
            for (execution, space, keys) in [(zero, space, &[][..]), (*bytes(&i), zero, &[]), (proofs, zero, &keys)] {
                assert_eq!(ask(&VAULT, &execution, &space, keys, &own), Ok(i));
                assert_eq!(ask(&VAULT, &execution, &space, keys, &other), Err(Refused::Chain));
                assert_eq!(ask(&VAULT, &execution, &[1; 32], keys, &own).is_ok(), execution != zero);
                assert_eq!(ask(&[17; 32], &execution, &space, keys, &own).is_ok(), execution == zero, "its own namespace is a committee's vault's, whose address is of it");
            }
            assert_eq!(ask(&VAULT, &proofs, &zero, &keys[..32], &own), Err(Refused::Chain));
            // What the vault has is not the instance.
            assert_eq!(ask(&VAULT, &proofs, &zero, &[], &own), Err(Refused::Chain));
        }
    }
}
