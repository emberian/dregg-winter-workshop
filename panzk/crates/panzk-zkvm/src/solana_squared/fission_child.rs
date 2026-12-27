// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders on the constant-product pool, concentrated pool and limit order book proved for the one verifier of transparent proofs ([`crate::verifier_machine`]), which another proof runs inside
//! itself: a state book of ProofFission over `GF(2^192)`, padded to one room, so that one key is of every run of at most
//! [`ORDERS`] orders.
//!
//! A market's account is under the name of the shape of these proofs ([`key_of`]), so whoever proves a batch takes the proof of its leg in ([`super::step::closing`]), with that of the
//! legs of its orders ([`super::step::orders`]). What goes on to L1 is one proof, which leaves nothing of the market to be shown.

use std::sync::Arc;

use super::fission::{self, Ask, Outcome, Pool, PoolKey, Rate, Terms, book, run};
use super::fission_clmm::{self, ClmmKey, ClmmOrder, ClmmPool, Tick};
use super::fission_lob::{self, LobKey, LobOp, Orderbook, SLOTS, Slot};
use super::step::claims::Claim;
use super::step::closing::{ProvenKey, ProvenLeg};
use super::step::last_wire::{LastOpening, LastWireProof};
use super::step::{LIMIT, Root, narrow};
use super::{Digest, LegStatement};
use crate::sem_vm::{SemTileCounts, SemVmBinPcsProof, SemVmError, SemVmProgram};
use crate::verifier_machine::Descriptor;

/// The most orders of a run in the room.
pub const ORDERS: usize = 8;

/// The counts every run is padded to: those of [`ORDERS`] orders.
pub fn room() -> SemTileCounts {
    SemTileCounts { activations: vec![1, ORDERS, 1], arena_words: 92, hash_ops: ORDERS + 2 }
}

/// Names of the additional market descriptors beside `closing::MARKET`.
pub const CLMM: &str = "clmm";
pub const ORDERBOOK: &str = "orderbook";

/// One walk per order. The last step may have no match. Crucially, no
/// activation of lob_make fits this descriptor. The four terms contain rates,
/// not the maker ring, and signed taker orders cannot authorize a withdrawal.
pub const ORDERBOOK_STEPS: usize = 16;
pub const CLMM_STEPS: usize = 8;

pub fn orderbook_room() -> SemTileCounts {
    let steps = ORDERBOOK_STEPS;
    SemTileCounts {
        activations: vec![1, 1, 0, steps],
        arena_words: 76 + 8 * ORDERS + 4 * steps + 20,
        hash_ops: 2 * (2 + 2 * SLOTS) + 2 * steps,
    }
}

/// Each walk either passes a tick or finishes. Bound the sum of the
/// walks separately from the number of orders: the verifier's word checks
/// share 4096 lanes with the batch or previous closing and the orders proof.
pub fn clmm_room() -> SemTileCounts {
    const TICKS: usize = 16;
    let steps = CLMM_STEPS;
    SemTileCounts {
        activations: vec![1, TICKS, steps, 1],
        arena_words: 12 + 4 * TICKS + 8 * ORDERS + 4 * steps + 24,
        hash_ops: TICKS + 6 + 2 * steps,
    }
}

#[derive(Clone, Copy)]
enum Venue {
    Cpmm,
    Clmm,
    Orderbook,
}

impl Venue {
    fn program(self) -> &'static SemVmProgram {
        match self {
            Self::Cpmm => book(),
            Self::Clmm => fission_clmm::book(),
            Self::Orderbook => fission_lob::book(),
        }
    }

    fn room(self) -> SemTileCounts {
        match self {
            Self::Cpmm => room(),
            Self::Clmm => clmm_room(),
            Self::Orderbook => orderbook_room(),
        }
    }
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
        Ok((outcome, Self::pack(*key, shape, p)))
    }

    /// Prove the pool's transition under the concentrated-pool commitment.
    /// A range owner's separate fee-growth commitment is not this root.
    pub fn prove_clmm(
        key: &ClmmKey, shape: Root, pool: &ClmmPool, orders: &[ClmmOrder], entropy: [u8; 32],
    ) -> Result<(fission_clmm::Outcome, Self), SemVmError> {
        if orders.len() > ORDERS || orders.iter().any(|o| o.limit.is_some()) {
            return Err(SemVmError::Execution("expected signed taker orders without price limits".into()));
        }
        let (outcome, exec) = fission_clmm::run(key, pool, orders)?;
        let p = LastWireProof::of(fission_clmm::book(), exec, LastOpening::ROOM, &clmm_room(), entropy)?;
        Ok((outcome, Self::pack(PoolKey { terms: key.terms, asset: key.asset }, shape, p)))
    }

    /// Only the taker format checked by the signed orders book is admitted.
    pub fn prove_orderbook(
        key: &LobKey, shape: Root, at: &Orderbook, ops: &[LobOp], entropy: [u8; 32],
    ) -> Result<(fission_lob::Outcome, Self), SemVmError> {
        if ops.len() > ORDERS || !ops.iter().all(|op| matches!(op, LobOp::Take { limit: None, .. })) {
            return Err(SemVmError::Execution("expected signed taker orders without price limits".into()));
        }
        let (outcome, exec) = fission_lob::run(key, at, ops)?;
        let p = LastWireProof::of(fission_lob::book(), exec, LastOpening::ROOM, &orderbook_room(), entropy)?;
        Ok((outcome, Self::pack(PoolKey { terms: key.terms, asset: key.asset }, shape, p)))
    }

    fn pack(key: PoolKey, shape: Root, p: LastWireProof) -> Self {
        let s = &p.statement;
        let fills = s.outs[3..].try_into().expect("a digest of the orders");
        Self { key, shape, orders: s.outs[0], fills, ret0: s.ret0, fuel_out: s.fuel_out, proof: Arc::new(p.proof.to_bytes()) }
    }

    /// The proof, of a run that takes the market from `before` to `after` and gains `gained`. It is still to be checked.
    fn read(&self, venue: Venue, before: &Root, after: &Root, gained: &[i64; 2]) -> Result<LastWireProof, String> {
        let statement = fission::statement(&self.key.terms, self.orders, &self.fills, [self.ret0, self.fuel_out], before, after, gained);
        let proof = SemVmBinPcsProof::decode(&self.proof).ok_or("not a proof of a market's orders")?;
        Ok(LastWireProof { program: venue.program(), statement, proof, opening: LastOpening::ROOM })
    }

    /// Whether the proof is one of its statement, in the room that its shape is of. It is checked once, beside whoever defers its checks ([`crate::checked`]).
    fn holds(&self, venue: Venue, before: &Root, after: &Root, gained: &[i64; 2]) -> Result<LastWireProof, String> {
        let p = self.read(venue, before, after, gained)?;
        let key = crate::checked::key("a market's orders", &[p.program.book_digest(), &p.statement.to_bytes(), &self.proof]);
        let check = move |p: &LastWireProof| {
            if p.proof.trace_shape != p.program.shape_in_room(&venue.room()) {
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

    /// Dispatch from the receiver's pinned shape names, never from a program named by the sender.
    pub(super) fn verify_leg(&self, st: &LegStatement, cpmm: Option<Root>, venues: Option<[Root; 2]>) -> Result<(), String> {
        let venue = if Some(self.shape) == cpmm {
            Venue::Cpmm
        } else if let Some([clmm, lob]) = venues {
            if self.shape == clmm { Venue::Clmm } else if self.shape == lob { Venue::Orderbook } else {
                return Err("unknown market proof shape".into());
            }
        } else {
            return Err("a market whose key is of another shape of proofs".into());
        };
        let root = |d: &Digest| narrow(d).ok_or("a market's commitment has 32 bytes");
        self.holds(venue, &root(&st.before)?, &root(&st.after)?, &fission::moved(st, self.key.asset)?).map(drop)
    }

    /// What shows the claim `claim` to a proof that takes this one in; `shape` is what [`Self::shape`] names.
    pub fn proven(&self, shape: &Descriptor, claim: &Claim) -> Result<ProvenLeg, String> {
        self.proven_in(Venue::Cpmm, shape, claim)
    }

    /// Use the corresponding pinned descriptor for a non-CPMM venue.
    pub fn proven_venue(&self, name: &str, shape: &Descriptor, claim: &Claim) -> Result<ProvenLeg, String> {
        let venue = match name {
            CLMM => Venue::Clmm,
            ORDERBOOK => Venue::Orderbook,
            _ => return Err("unknown venue".into()),
        };
        self.proven_in(venue, shape, claim)
    }

    fn proven_in(&self, venue: Venue, shape: &Descriptor, claim: &Claim) -> Result<ProvenLeg, String> {
        let Claim::Leg { commitment, moves, before, vk, .. } = claim else { return Err("a claim that is no market's leg".into()) };
        if shape.digest() != self.shape {
            return Err("the proofs of markets made here are of another shape than the market's key has".into());
        }
        let key = key_of(&self.key, self.shape);
        if *vk != key.vk() || moves.asset != key.asset {
            return Err("the market proof does not match this account or asset".into());
        }
        Ok(ProvenLeg { key, shape: shape.clone(), proof: self.holds(venue, before, commitment, &[moves.lamports, moves.amount])? })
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

/// Record a real fill in each padded room. Its descriptor is independent of
/// the price, terms, asset and the number of active steps of the walk.
pub fn venue_shape_files(name: &str) -> Result<Vec<(&'static str, String)>, SemVmError> {
    let none = Rate { parts: 0, cap: LIMIT };
    let terms = Terms { fee: none, transfer: none };
    let ask = Ask { sell: false, amount: 1_000, least: 1 };
    match name {
        CLMM => {
            let pool = ClmmPool {
                reserves: Pool { lamports: 1_000_000, tokens: 1_000_000, fees: 0, withheld: 0 },
                sqrt_price: 1 << 64, tick: 0, liquidity: 1_000_000,
                ticks: vec![Tick { sqrt_price: 1 << 63, net: 1_000_000 }, Tick { sqrt_price: 2 << 64, net: -1_000_000 }],
            };
            let (_, exec) = fission_clmm::run(&ClmmKey { terms, asset: 1 }, &pool, &[ask.into()])?;
            LastWireProof::of(fission_clmm::book(), exec, LastOpening::ROOM, &clmm_room(), [0; 32])?.files()
        }
        ORDERBOOK => {
            let mut at = Orderbook::EMPTY;
            at.slots[0] = Slot { maker: 1, ask: true, price: fission_lob::SCALE, qty: 1_000_000, ..Slot::default() };
            at.reserves.tokens = at.slots[0].qty;
            at.next = 1;
            let (_, exec) = fission_lob::run(&LobKey { terms, asset: 1, makers: vec![] }, &at, &[ask.into()])?;
            LastWireProof::of(fission_lob::book(), exec, LastOpening::ROOM, &orderbook_room(), [0; 32])?.files()
        }
        _ => Err(SemVmError::Execution("unknown venue".into())),
    }
}

#[cfg(test)]
#[path = "fission_child_tests.rs"]
mod tests;
