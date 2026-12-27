// SPDX-License-Identifier: AGPL-3.0-or-later
//! A taker signs the same order for each of the three ProofFission books.
//! The account key pins the book, the rates and the traded asset. Only the
//! pool itself is in the concentrated-pool statement. There are no writable
//! range positions or maker slots under these keys.

use super::*;
use panzk_zkvm::solana_squared::{
    fission::{self, PoolKey},
    fission_child::{self, ProvedPool},
    fission_clmm,
};

// A descriptor digest may have a limb above TOML's signed integer limit.
// Use the same byte order as the proved pool's shape_hex.
pub(super) mod shapes {
    use super::*;
    use serde::{Deserialize, Serialize};

    pub fn serialize<S: serde::Serializer>(pins: &Option<[Root; 2]>, s: S) -> Result<S::Ok, S::Error> {
        pins.map(|pair| pair.map(|root| hex::encode(address_of(&root)))).serialize(s)
    }

    pub fn deserialize<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<[Root; 2]>, D::Error> {
        let root = |s: &str| decode_hex_exact::<32>("proof shape", s).map(|bytes| key_of(&bytes)).map_err(<D::Error as serde::de::Error>::custom);
        Option::<[String; 2]>::deserialize(d)?.map(|[a, b]| Ok([root(&a)?, root(&b)?])).transpose()
    }
}

impl MarketsEnv {
    pub(crate) fn proved_market(&self, at: &Root) -> Option<Root> {
        let [clmm, book] = self.proof_shapes?;
        if *at == self.clmm { Some(clmm) } else if *at == self.book { Some(book) } else { None }
    }

    fn proved_vk(&self, at: &Root) -> Option<Root> {
        let shape = self.proved_market(at)?;
        Some(fission_child::key_of(&PoolKey { terms: self.terms, asset: self.asset }, shape).vk())
    }

    pub(crate) fn has_proved_key(&self, ledger: &Ledger, at: &Root) -> bool {
        self.proved_vk(at).is_some_and(|vk| {
            ledger.get(at).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk))
        })
    }

    pub(super) fn venue_vk(&self, at: &Root, native: &VkDesc) -> Root {
        self.proved_vk(at).unwrap_or_else(|| vk_of(native))
    }

    pub(super) fn clmm_root(&self, clmm: &Ranged) -> Root {
        if self.proof_shapes.is_some() { clmm.pool.commitment() } else { clmm.commitment() }
    }
}

impl Markets {
    // Nothing outside the proved root can be introduced by a restored opening.
    pub(super) fn fixed_openings(&self, e: &MarketsEnv) -> bool {
        self.clmm.ranges.is_empty() && self.clmm.over == Default::default() && self.clmm.next == 0
            && self.clmm.grown.len() == self.clmm.pool.ticks.len() && self.clmm.grown.iter().all(|n| *n == 0)
            && self.books.len() == 1 && self.books.get(&e.book).is_some_and(|b| {
                b.key.terms == e.terms && b.key.asset == e.asset && b.key.makers == [wide(&holding(&e.house, 0))]
            })
    }
}

pub(crate) struct Fill {
    pub commitment: Root,
    pub moves: Moves,
    pub paid: Vec<u64>,
    pub proof: Option<ProvedPool>,
}

fn orders(asks: &[Ask]) -> Vec<ClmmOrder> {
    asks.iter().copied().map(ClmmOrder::from).collect()
}

impl Work {
    /// Preview only those orders that will share this transaction.
    pub(crate) fn can_fill(&self, env: &Env, at: Root, asks: &[Ask]) -> Result<(), String> {
        let p = env.pool.as_ref().and_then(|p| p.proved).ok_or("no proved pool")?;
        if at == p.at {
            return fission::replay(&p.key, &self.state.proved_pool.ok_or("no pool opening")?, asks)
                .map(drop).ok_or_else(|| "an order the pool has no lane for".into());
        }
        // A single order may cross several ticks or consume several slots.
        // Check the entire walk, including earlier orders in this transaction,
        // before taking the owner's nonce or committing any opening.
        let (e, m) = self.venues_ref(env)?;
        m.proof_steps(e, at, asks).map(drop)
    }

    /// Called under Work::try_append so a failed owner leg or a full batch
    /// rolls back the opening together with its ledger account.
    pub(crate) fn fill_proved(&mut self, env: &Env, at: Root, asks: &[Ask], prove: bool) -> Result<Fill, String> {
        let p = env.pool.as_ref().and_then(|p| p.proved).ok_or("no proved pool")?;
        let seed = env.seed(b"proved pool", &[&self.state.ledger.commitment(), &self.state.seq.to_le_bytes(), &address_of(&at)]);
        let moves = |[lamports, amount]: [i64; 2], asset| Moves { lamports, asset, amount };
        if at == p.at {
            let pool = self.state.proved_pool.ok_or("no pool opening")?;
            let (o, proof) = if prove {
                let (o, l) = ProvedPool::prove(&p.key, p.shape, &pool, asks, seed).map_err(why)?;
                (o, Some(l))
            } else {
                (fission::run(&p.key, &pool, asks).map_err(why)?.0, None)
            };
            self.state.proved_pool = Some(o.after);
            return Ok(Fill { commitment: o.after.commitment(), moves: moves(o.gained, p.key.asset), paid: o.paid, proof });
        }
        let e = env.markets.as_ref().ok_or("no markets")?;
        let shape = e.proved_market(&at).ok_or("no proved venue here")?;
        let m = self.state.markets.as_mut().ok_or("no venue opening")?;
        if at == e.clmm {
            let orders = orders(asks);
            let (o, proof) = if prove {
                let (o, l) = ProvedPool::prove_clmm(&e.clmm_key, shape, &m.clmm.pool, &orders, seed).map_err(why)?;
                (o, Some(l))
            } else {
                (fission_clmm::run(&e.clmm_key, &m.clmm.pool, &orders).map_err(why)?.0, None)
            };
            m.clmm.pool = o.after;
            Ok(Fill { commitment: m.clmm.pool.commitment(), moves: moves(o.gained, e.asset), paid: o.paid, proof })
        } else {
            let b = m.books.get_mut(&at).ok_or("no book opening")?;
            let ops: Vec<_> = asks.iter().copied().map(LobOp::from).collect();
            let (o, proof) = if prove {
                let (o, l) = ProvedPool::prove_orderbook(&b.key, shape, &b.book, &ops, seed).map_err(why)?;
                (o, Some(l))
            } else {
                (fission_lob::run(&b.key, &b.book, &ops).map_err(why)?.0, None)
            };
            let paid = o.answers.into_iter().map(|a| match a {
                Answer::Paid(n) => Ok(n),
                _ => Err("a maker operation in a taker proof"),
            }).collect::<Result<_, _>>()?;
            b.book = o.after;
            Ok(Fill { commitment: b.book.commitment(), moves: moves(o.gained, e.asset), paid, proof })
        }
    }
}

pub(super) use fission_child::{CLMM_STEPS, ORDERBOOK_STEPS};

impl Markets {
    /// The quote and admission use the same verifier dimensions. A walk can
    /// exceed them even with one order, after the pool price reaches one end.
    pub(super) fn proof_steps(&self, e: &MarketsEnv, at: Root, asks: &[Ask]) -> Result<usize, String> {
        e.proved_market(&at).ok_or("no proved venue here")?;
        let walk = |prefix: &[Ask]| -> Result<Option<usize>, String> {
            let (steps, exec, room) = if at == e.clmm {
                let (o, exec) = fission_clmm::run(&e.clmm_key, &self.clmm.pool, &orders(prefix)).map_err(why)?;
                (o.steps, exec, fission_child::clmm_room())
            } else {
                let b = self.books.get(&at).ok_or("no book opening")?;
                let ops: Vec<_> = prefix.iter().copied().map(LobOp::from).collect();
                let (o, exec) = fission_lob::run(&b.key, &b.book, &ops).map_err(why)?;
                (o.steps, exec, fission_child::orderbook_room())
            };
            Ok(panzk_zkvm::sem_vm::SemTileCounts::of(&exec).fits(&room).then_some(steps))
        };
        if let Some(steps) = walk(asks)? {
            return Ok(steps);
        }
        if asks.len() > 1 && walk(&asks[asks.len() - 1..])?.is_some() {
            return Err(crate::book::NO_ROOM.into());
        }
        Err("this order exceeds one venue proof at the current price. Send a smaller order".into())
    }
}
