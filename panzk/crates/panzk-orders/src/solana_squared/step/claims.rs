// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claims and the digests that orders sign.
use dsig_solana_wire::ledger_run::Crossing;
use super::{Account, Moves, Root, chain, encoding::record};

/// One thing a transaction did, as its evidence states it (Lean `EvItem`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvItem {
    Write { key: Root, old: Option<Account>, new: Account },
    Call { key: Root, commitment: Root, moves: Moves },
    Exit(Crossing),
    /// Tokens of the layer above left, of this asset.
    Sent(Crossing, u64),
    /// An entry of the queue ordered the message, and nobody signed it here (Lean `EvItem.posted`): first, if it is there.
    Posted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    Leg { tx: Root, key: Root, commitment: Root, moves: Moves, before: Root, vk: Root, nonce: u64, slot: u64 },
    Consent { vk: Root, key: Root, next: Root, nonce: u64 },
    Floor { floor: Root, vk: Root },
    Evidence { tx: Root, slot: u64, fee: u64, items: Vec<EvItem> },
    /// In the state with this root the entry for `to` that carries `what` does not stay: by its kind, a message that does not run or an account that cannot be let in
    /// (Lean `stuckOf`).
    Stuck { root: Root, to: Root, what: Root, lamports: u64, kind: u64 },
}

/// The digest a change of key is done under (Lean `handoverOf`).
pub fn handover(key: &Root, next: &Root, nonce: u64) -> Root {
    chain(&[*key, *next, [3, nonce, 0, 0]])
}

impl Claim {
    /// The blocks of its digest (Lean `legOf`, `consentOf`, `floorOf`, `evBlocks`), for the instance `inst`. `None` for an account
    /// the program does not keep.
    fn blocks(&self, inst: &Root) -> Option<Vec<Root>> {
        Some(match self {
            Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } => {
                vec![*tx, *key, *commitment, moves.words(), *before, *vk, *inst, [1, *nonce, *slot, 0]]
            }
            Claim::Consent { vk, key, next, nonce } => vec![*vk, handover(key, next, *nonce), [4, 0, 0, 0]],
            Claim::Floor { floor, vk } => vec![*floor, *vk, [5, 0, 0, 0]],
            Claim::Evidence { tx, slot, fee, items } => {
                let leaf = |k: &Root, a: &Account| Some(chain(&record(k, a).filter(|_| a.as_vk().is_none())?));
                let mut l = vec![*tx];
                for i in items {
                    l.extend(match i {
                        EvItem::Write { key, old, new } => {
                            let old = old.as_ref().map_or(Some(super::ZERO), |a| leaf(key, a))?;
                            [[6, 0, 0, 0], chain(&[old, leaf(key, new)?])]
                        }
                        EvItem::Call { key, commitment, moves } => [[7, 0, 0, 0], chain(&[*tx, *key, *commitment, moves.words()])],
                        EvItem::Exit(x) => {
                            l.extend([[8, x.n, x.kind, 0], x.to, x.data]);
                            continue;
                        }
                        EvItem::Sent(x, a) => {
                            l.extend([[20, x.n, x.kind, *a], x.to, x.data]);
                            continue;
                        }
                        EvItem::Posted => {
                            l.push([10, 0, 0, 0]);
                            continue;
                        }
                    });
                }
                l.push([9, *fee, *slot, 0]);
                l
            }
            Claim::Stuck { root, to, what, lamports, kind } => dsig_solana_wire::claim_run::stuck::blocks(root, to, what, *lamports, *kind).to_vec(),
        })
    }

    pub fn digest(&self, inst: &Root) -> Option<Root> {
        self.blocks(inst).map(|b| chain(&b))
    }
}
