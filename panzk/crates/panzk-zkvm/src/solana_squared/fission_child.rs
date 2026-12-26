// SPDX-License-Identifier: AGPL-3.0-or-later
//! A pool's orders proved for the one verifier of transparent proofs ([`crate::verifier_machine`]), which another proof runs inside
//! itself: the run of [`super::fission::book`] over `GF(2^192)`, padded to one room, so that one key is of every run of at most
//! [`ORDERS`] orders.
//!
//! A market's account is under the name of the shape of these proofs ([`key_of`]), so whoever proves a batch takes the proof of its leg in ([`super::step::closing`]), with that of the
//! legs of its orders ([`super::step::orders`]). What goes on to L1 is one proof, which leaves nothing of the market to be shown.

use std::sync::Arc;

use super::fission::{self, Ask, Outcome, Pool, PoolKey, Rate, Terms, book, run};
use super::step::claims::Claim;
use super::step::closing::{ProvenKey, ProvenLeg};
use super::step::last_wire::{LastOpening, LastWireProof};
use super::step::{LIMIT, Root, narrow};
use super::{Digest, LegStatement};
use crate::sem_vm::{SemTileCounts, SemVmBinPcsProof, SemVmError};
use crate::verifier_machine::Descriptor;

/// The most orders of a run in the room.
pub const ORDERS: usize = 8;

/// The counts every run is padded to: those of [`ORDERS`] orders.
pub fn room() -> SemTileCounts {
    SemTileCounts { activations: vec![1, ORDERS, 1], arena_words: 92, hash_ops: ORDERS + 2 }
}

/// Prove that `asks` take `pool` where [`run`] does, for the one verifier. The proof hides nothing.
pub fn prove(key: &PoolKey, pool: &Pool, asks: &[Ask], entropy: [u8; 32]) -> Result<(Outcome, LastWireProof), SemVmError> {
    let (outcome, exec) = run(key, pool, asks)?;
    Ok((outcome, LastWireProof::of(book(), exec, LastOpening::ROOM, &room(), entropy)?))
}

/// What the account of a market is under, whose proofs are of the shape called `shape` ([`Descriptor::digest`]).
pub fn key_of(key: &PoolKey, shape: Root) -> ProvenKey {
    ProvenKey { shapes: vec![shape], terms: key.terms.words(), asset: key.asset }
}

/// The leg of a market's account: what [`prove`] made, but for what the leg states of it.
#[derive(Clone, Debug)]
pub struct ProvedPool {
    pub key: PoolKey,
    /// The name of the proof's shape, which the account's key has.
    pub shape: Root,
    pub orders: u64,
    /// The digest of the orders with what each was paid.
    pub fills: Root,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: Arc<Vec<u8>>,
}

impl ProvedPool {
    /// Prove that `asks` take `pool` where [`run`] does, for the leg of a market under [`key_of`] `key` and `shape`.
    pub fn prove(key: &PoolKey, shape: Root, pool: &Pool, asks: &[Ask], entropy: [u8; 32]) -> Result<(Outcome, Self), SemVmError> {
        let (outcome, p) = prove(key, pool, asks, entropy)?;
        let s = &p.statement;
        let fills = s.outs[3..].try_into().expect("a digest of the orders");
        Ok((outcome, ProvedPool { key: *key, shape, orders: s.outs[0], fills, ret0: s.ret0, fuel_out: s.fuel_out, proof: Arc::new(p.proof.to_bytes()) }))
    }

    /// The proof, of a run that takes the market from `before` to `after` and gains `gained`. It is still to be checked.
    fn read(&self, before: &Root, after: &Root, gained: &[i64; 2]) -> Result<LastWireProof, String> {
        let statement = fission::statement(&self.key.terms, self.orders, &self.fills, [self.ret0, self.fuel_out], before, after, gained);
        let proof = SemVmBinPcsProof::decode(&self.proof).ok_or("not a proof of a market's orders")?;
        Ok(LastWireProof { program: book(), statement, proof, opening: LastOpening::ROOM })
    }

    /// Whether the proof is one of its statement, in the room that its shape is of. It is checked once, beside whoever defers its checks ([`crate::checked`]).
    fn holds(&self, before: &Root, after: &Root, gained: &[i64; 2]) -> Result<LastWireProof, String> {
        let p = self.read(before, after, gained)?;
        let key = crate::checked::key("a market's orders", &[book().book_digest(), &p.statement.to_bytes(), &self.proof]);
        let check = |p: &LastWireProof| {
            if p.proof.trace_shape != book().shape_in_room(&room()) {
                return Err("a proof of a market's orders in another room".to_string());
            }
            p.verify().map_err(|e| format!("a market's orders: {e:?}"))
        };
        crate::checked::once(key, || check(&p), || {
            let p = p.clone();
            Box::new(move || check(&p))
        })?;
        Ok(p)
    }

    /// Check the leg that `st` states, where `shape` is the name that the receiver knows of the shape of these proofs. A key may name any other, and no proof is taken in under that. The
    /// account's key is compared by the caller, and the orders by [`fission::Book::settle`].
    pub(super) fn verify_leg(&self, st: &LegStatement, shape: &Root) -> Result<(), String> {
        if self.shape != *shape {
            return Err("a market whose key is of another shape of proofs".into());
        }
        let root = |d: &Digest| narrow(d).ok_or("a market's commitment has 32 bytes");
        self.holds(&root(&st.before)?, &root(&st.after)?, &fission::moved(st, self.key.asset)?).map(drop)
    }

    /// What shows the claim `claim` to a proof that takes this one in; `shape` is what [`Self::shape`] names.
    pub fn proven(&self, shape: &Descriptor, claim: &Claim) -> Result<ProvenLeg, String> {
        let Claim::Leg { commitment, moves, before, .. } = claim else { return Err("a claim that is no market's leg".into()) };
        if shape.digest() != self.shape {
            return Err("the proofs of markets made here are of another shape than the market's key has".into());
        }
        Ok(ProvenLeg { key: key_of(&self.key, self.shape), shape: shape.clone(), proof: self.holds(before, commitment, &[moves.lamports, moves.amount])? })
    }
}

/// What Lean reads of the shape of these proofs, `(name, text)`: the same of every run.
pub fn shape_files() -> Result<Vec<(&'static str, String)>, SemVmError> {
    let none = Rate { parts: 0, cap: LIMIT };
    let key = PoolKey { terms: Terms { fee: none, transfer: none }, asset: 1 };
    let pool = Pool { lamports: 1_000_000, tokens: 1_000_000, fees: 0, withheld: 0 };
    let asks = [Ask { sell: false, amount: 1_000, least: 1 }; ORDERS];
    prove(&key, &pool, &asks, [0; 32])?.1.files()
}

#[cfg(test)]
#[path = "fission_child_tests.rs"]
mod tests;
