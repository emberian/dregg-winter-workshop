// SPDX-License-Identifier: AGPL-3.0-or-later
//! An agile-verifier account whose moves are proved on `ClosingBook` lane 18
//! (`panzk_zkvm::solana_squared::step::agile_book`).
//!
//! Mirrors `book/proven_contract.rs`: no committee node vouches for `Proof::AgileFirst` or
//! `Proof::Agile`. Every move (`Init`, `Fund`, `Deposit`, `Step`, `Replace`, `Improve`) brings a
//! `ProgramCall` (`SSQREG01`) of `[agile-step, agile-upgrade]` verified at admission by
//! `ProgramCall::check_node` and discharged inside `ClosingBook` lane 18 (`BOUND`).

use std::path::{Path, PathBuf};

use panzk_zkvm::agile_verifier::{Impl, Mig, Translation};
use panzk_zkvm::floor_checker::ZkLeanFace;
use panzk_zkvm::solana_squared::agile::{Identity, impl_bytes, impl_of, mig_bytes, mig_of, translation_bytes, translation_of};
use panzk_zkvm::solana_squared::step::agile_book::{
    AgileHeld, AgileTerms, STEP_SHAPE, UPGRADE_SHAPE, ZOLEAN_SHARD_SHAPE, eval_pure_tm,
};
use panzk_zkvm::solana_squared::step::closing::{ProgramCall, descriptor};
use panzk_zkvm::solana_squared::step::contract::Statement;
use panzk_zkvm::solana_squared::step::{LIMIT, Root, ZERO, wide};
use panzk_zkvm::solana_squared::{NATIVE, VkAccount};
use panzk_zkvm::zolean::HolographicEnv;

use crate::book::{unhex, why};
use crate::wire::AcrossLeg;

/// Pinned `[agile-step, agile-upgrade]` verifier shapes, `zolean-agile-shard` shape, and the
/// canonical `AgileVerifierEnv` statement loaded once at `Env::new`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenAgileEnv {
    pub shapes: [Root; 2],
    pub zolean_shard_shape: Root,
    pub statement: Statement,
}

impl ProvenAgileEnv {
    fn local_verifier_dir(artifacts: &Path) -> PathBuf {
        let flat = artifacts.join("verifier");
        if flat.is_dir() {
            flat
        } else {
            artifacts.join("sem_vm/verifier")
        }
    }

    pub fn load_strict(artifacts: &Path) -> Result<Self, String> {
        Self::load_with_dir(artifacts, &Self::local_verifier_dir(artifacts))
    }

    pub fn load(artifacts: &Path) -> Result<Self, String> {
        let local = Self::local_verifier_dir(artifacts);
        let dir = if local.join(STEP_SHAPE).join("verifier.desc").exists() {
            local
        } else {
            std::env::var_os(crate::core::ROOMS_DIR)
                .and_then(|d| PathBuf::from(d).parent().map(|p| p.join("verifier")))
                .filter(|d| d.join(STEP_SHAPE).join("verifier.desc").exists())
                .unwrap_or_else(|| {
                    PathBuf::from(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../panzk-zkvm/artifacts/sem_vm/verifier"
                    ))
                })
        };
        Self::load_with_dir(artifacts, &dir)
    }

    fn load_with_dir(artifacts: &Path, dir: &Path) -> Result<Self, String> {
        let shapes = [
            descriptor(dir, STEP_SHAPE)?.digest(),
            descriptor(dir, UPGRADE_SHAPE)?.digest(),
        ];
        let zolean_shard_shape = descriptor(dir, ZOLEAN_SHARD_SHAPE)?.digest();
        let zlface_text = std::fs::read_to_string(artifacts.join("zklean_agile.zlface"))
            .map_err(|e| format!("{}/zklean_agile.zlface: {e}", artifacts.display()))?;
        let face = ZkLeanFace::parse(&zlface_text).map_err(|e| format!("{e:?}"))?;
        let env = face.genesis_env("agile", &std::collections::BTreeSet::new()).map_err(|e| format!("{e:?}"))?;
        Ok(Self { shapes, zolean_shard_shape, statement: Statement::of(&env) })
    }
}

/// Public opening accompanying an `AcrossProof::Agile` move on the wire so nodes can index
/// `/state` (`provenCells`) without trusting any unproved claim (the cryptographic validity is
/// enforced by `ProgramCall::check_node` and `ClosingBook` lane 18).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AgileOpening {
    Init { first: Impl, state: Vec<Root>, steward: Root },
    Fund { bounty: u64 },
    Deposit { amounts: [u64; 2] },
    Step { inn: [u64; 2], out: [u64; 2], swept: [u64; 2], new_root: Root, new_steward: Root, state: Option<Vec<Root>> },
    Replace { next: Impl, mig: Mig, new_root: Root, state: Option<Vec<Root>> },
    Improve { next: Impl, trans: Translation, new_root: Root, state: Option<Vec<Root>> },
}

/// On-node indexed view of a proof-settled agile account (`DeskState::proven_cells`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenAgile {
    pub shapes: [Root; 2],
    pub terms: AgileTerms,
    /// `None` between `AgileOpen` (commitment = `ZERO`) and `AgileOpening::Init`.
    pub held: Option<AgileHeld>,
    /// Public state words when `!terms.committed`.
    pub state: Option<Vec<Root>>,
}

impl ProvenAgile {
    pub fn vk(&self) -> Result<Root, String> {
        Ok(self.terms.key(self.shapes).map_err(why)?.bound_vk())
    }

    pub fn commitment(&self) -> Result<Root, String> {
        match &self.held {
            Some(h) => h.commitment().map_err(why),
            None => Ok(ZERO),
        }
    }

    /// Verify that `opening` + `proof` advance `self` to match the ledger leg `l` on account `at`
    /// under the manifest-pinned `ProvenAgileEnv`.
    pub(crate) fn after(
        &self,
        pinned: &ProvenAgileEnv,
        opening: &AgileOpening,
        proof_hex: &str,
        l: &AcrossLeg,
        at: &VkAccount,
    ) -> Result<Self, String> {
        let shapes = ProgramCall::from_node_bytes(&unhex("an agile account's proof", proof_hex)?)?.shapes()?;
        let shapes: [Root; 2] = shapes.try_into().map_err(|_| "a proof of another program than an agile account's")?;
        if shapes != pinned.shapes || self.shapes != pinned.shapes {
            return Err("agile proof shapes do not match the manifest's agile verifiers".into());
        }
        if self.terms.statement != pinned.statement || self.terms.zolean_shard_shape != pinned.zolean_shard_shape {
            return Err("agile terms do not pin the canonical AgileVerifier environment and shard shape".into());
        }
        let vk = self.vk()?;
        let before_com = self.commitment()?;
        if at.vk != wide(&vk) || at.commitment != wide(&before_com) {
            return Err("not the agile account as it is now".into());
        }
        let few = |n: Option<u64>| n.filter(|n| *n < LIMIT).ok_or_else(|| "amount out of range".to_string());
        let (next_held, next_state, g0, g1) = match (self.held.as_ref(), opening) {
            (None, AgileOpening::Init { first, state, steward }) => {
                let root = eval_pure_tm(state, &first.com).map_err(why)?;
                let h = AgileHeld { by: first.clone(), root, bounty: 0, inbox: [0, 0], steward: *steward };
                let st = (!self.terms.committed).then(|| state.clone());
                (h, st, 0i64, 0i64)
            }
            (Some(b), AgileOpening::Fund { bounty }) => {
                let nb = few(b.bounty.checked_add(*bounty))?;
                (AgileHeld { bounty: nb, ..b.clone() }, self.state.clone(), few(Some(*bounty))? as i64, 0)
            }
            (Some(b), AgileOpening::Deposit { amounts }) => {
                let in0 = few(b.inbox[0].checked_add(amounts[0]))?;
                let in1 = few(b.inbox[1].checked_add(amounts[1]))?;
                (
                    AgileHeld { inbox: [in0, in1], ..b.clone() },
                    self.state.clone(),
                    few(Some(amounts[0]))? as i64,
                    few(Some(amounts[1]))? as i64,
                )
            }
            (Some(b), AgileOpening::Step { inn, out, swept, new_root, new_steward, state }) => {
                let in0 = b.inbox[0].checked_sub(swept[0]).ok_or("sweeps more than inbox[0]")?;
                let in1 = b.inbox[1].checked_sub(swept[1]).ok_or("sweeps more than inbox[1]")?;
                let net0 = inn[0].checked_sub(swept[0]).ok_or("swept[0] > inn[0]")?;
                let net1 = inn[1].checked_sub(swept[1]).ok_or("swept[1] > inn[1]")?;
                let g0 = net0 as i64 - out[0] as i64;
                let g1 = net1 as i64 - out[1] as i64;
                if let Some(s) = state {
                    let r = eval_pure_tm(s, &b.by.com).map_err(why)?;
                    if r != *new_root {
                        return Err("opened state does not hash to new_root".into());
                    }
                }
                let st = (!self.terms.committed).then(|| state.clone()).flatten();
                (AgileHeld { root: *new_root, inbox: [in0, in1], steward: *new_steward, ..b.clone() }, st, g0, g1)
            }
            (Some(b), AgileOpening::Replace { next, new_root, state, .. }) => {
                if let Some(s) = state {
                    let r = eval_pure_tm(s, &next.com).map_err(why)?;
                    if r != *new_root {
                        return Err("opened state does not hash to new_root".into());
                    }
                }
                let st = (!self.terms.committed).then(|| state.clone()).flatten();
                (AgileHeld { by: next.clone(), root: *new_root, ..b.clone() }, st, 0, 0)
            }
            (Some(b), AgileOpening::Improve { next, new_root, state, .. }) => {
                let old_s = panzk_zkvm::solana_squared::agile::steps(&b.by.code);
                let new_s = panzk_zkvm::solana_squared::agile::steps(&next.code);
                if new_s >= old_s {
                    return Err("improved verifier must take strictly fewer steps".into());
                }
                let prize = (u128::from(self.terms.reward).saturating_mul(old_s - new_s)).min(b.bounty as u128) as u64;
                if let Some(s) = state {
                    let r = eval_pure_tm(s, &next.com).map_err(why)?;
                    if r != *new_root {
                        return Err("opened state does not hash to new_root".into());
                    }
                }
                let st = (!self.terms.committed).then(|| state.clone()).flatten();
                (AgileHeld { by: next.clone(), root: *new_root, bounty: b.bounty - prize, ..b.clone() }, st, -(prize as i64), 0)
            }
            _ => return Err("agile move does not match initialization state".into()),
        };

        let after_com = next_held.commitment().map_err(why)?;
        // `ClosingBook` lane 18 (`ProvenKey::bound_vk`) pins `asset = self.terms.asset1` on every leg.
        if (l.commitment, l.lamports, l.asset, l.amount) != (after_com, g0, self.terms.asset1, g1) {
            return Err("the leg does not move what the agile account does".into());
        }
        Ok(ProvenAgile { held: Some(next_held), state: next_state, ..self.clone() })
    }
}

/* ---------------------------------- compact binary codecs ---------------------------------- */

fn push_u32(w: &mut Vec<u8>, v: usize) {
    w.extend((v as u32).to_le_bytes());
}

fn push_bytes(w: &mut Vec<u8>, b: &[u8]) {
    push_u32(w, b.len());
    w.extend_from_slice(b);
}

fn push_root(w: &mut Vec<u8>, r: &Root) {
    for x in r {
        w.extend(x.to_le_bytes());
    }
}

fn push_roots(w: &mut Vec<u8>, rs: &[Root]) {
    push_u32(w, rs.len());
    for r in rs {
        push_root(w, r);
    }
}

fn take_u8(r: &mut &[u8]) -> Option<u8> {
    let (&b, rest) = r.split_first()?;
    *r = rest;
    Some(b)
}

fn take_u32(r: &mut &[u8]) -> Option<usize> {
    let (a, rest) = r.split_first_chunk::<4>()?;
    *r = rest;
    Some(u32::from_le_bytes(*a) as usize)
}

fn take_u64(r: &mut &[u8]) -> Option<u64> {
    let (a, rest) = r.split_first_chunk::<8>()?;
    *r = rest;
    Some(u64::from_le_bytes(*a))
}

fn take_bytes<'a>(r: &mut &'a [u8]) -> Option<&'a [u8]> {
    let n = take_u32(r)?;
    let (a, rest) = r.split_at_checked(n)?;
    *r = rest;
    Some(a)
}

fn take_root(r: &mut &[u8]) -> Option<Root> {
    Some([take_u64(r)?, take_u64(r)?, take_u64(r)?, take_u64(r)?])
}

fn take_roots(r: &mut &[u8]) -> Option<Vec<Root>> {
    let n = take_u32(r)?;
    if n > 256 {
        return None;
    }
    (0..n).map(|_| take_root(r)).collect()
}

fn push_opt_roots(w: &mut Vec<u8>, s: &Option<Vec<Root>>) {
    match s {
        None => w.push(0),
        Some(rs) => {
            w.push(1);
            push_roots(w, rs);
        }
    }
}

fn take_opt_roots(r: &mut &[u8]) -> Option<Option<Vec<Root>>> {
    match take_u8(r)? {
        0 => Some(None),
        1 => Some(Some(take_roots(r)?)),
        _ => None,
    }
}

impl AgileOpening {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        match self {
            Self::Init { first, state, steward } => {
                w.push(0);
                push_bytes(&mut w, &impl_bytes(first));
                push_roots(&mut w, state);
                push_root(&mut w, steward);
            }
            Self::Fund { bounty } => {
                w.push(1);
                w.extend(bounty.to_le_bytes());
            }
            Self::Deposit { amounts } => {
                w.push(2);
                w.extend(amounts[0].to_le_bytes());
                w.extend(amounts[1].to_le_bytes());
            }
            Self::Step { inn, out, swept, new_root, new_steward, state } => {
                w.push(3);
                for x in [inn[0], inn[1], out[0], out[1], swept[0], swept[1]] {
                    w.extend(x.to_le_bytes());
                }
                push_root(&mut w, new_root);
                push_root(&mut w, new_steward);
                push_opt_roots(&mut w, state);
            }
            Self::Replace { next, mig, new_root, state } => {
                w.push(4);
                push_bytes(&mut w, &impl_bytes(next));
                push_bytes(&mut w, &mig_bytes(mig));
                push_root(&mut w, new_root);
                push_opt_roots(&mut w, state);
            }
            Self::Improve { next, trans, new_root, state } => {
                w.push(5);
                push_bytes(&mut w, &impl_bytes(next));
                push_bytes(&mut w, &translation_bytes(trans));
                push_root(&mut w, new_root);
                push_opt_roots(&mut w, state);
            }
        }
        w
    }

    pub fn from_bytes(mut r: &[u8]) -> Option<Self> {
        let out = match take_u8(&mut r)? {
            0 => Self::Init {
                first: impl_of(take_bytes(&mut r)?)?,
                state: take_roots(&mut r)?,
                steward: take_root(&mut r)?,
            },
            1 => Self::Fund { bounty: take_u64(&mut r)? },
            2 => Self::Deposit { amounts: [take_u64(&mut r)?, take_u64(&mut r)?] },
            3 => Self::Step {
                inn: [take_u64(&mut r)?, take_u64(&mut r)?],
                out: [take_u64(&mut r)?, take_u64(&mut r)?],
                swept: [take_u64(&mut r)?, take_u64(&mut r)?],
                new_root: take_root(&mut r)?,
                new_steward: take_root(&mut r)?,
                state: take_opt_roots(&mut r)?,
            },
            4 => Self::Replace {
                next: impl_of(take_bytes(&mut r)?)?,
                mig: mig_of(take_bytes(&mut r)?)?,
                new_root: take_root(&mut r)?,
                state: take_opt_roots(&mut r)?,
            },
            5 => Self::Improve {
                next: impl_of(take_bytes(&mut r)?)?,
                trans: translation_of(take_bytes(&mut r)?)?,
                new_root: take_root(&mut r)?,
                state: take_opt_roots(&mut r)?,
            },
            _ => return None,
        };
        r.is_empty().then_some(out)
    }
}

pub fn write_agile_terms(w: &mut Vec<u8>, t: &AgileTerms) {
    let mut id_bytes = Vec::new();
    let legacy = panzk_zkvm::solana_squared::agile::Terms {
        identity: t.identity.clone(),
        assets: vec![0, t.asset1],
        store: if t.committed {
            panzk_zkvm::solana_squared::agile::Store::Committed
        } else {
            panzk_zkvm::solana_squared::agile::Store::Opened
        },
        reward: t.reward,
        statements: [0; 50],
        first: [0; 50],
        number: t.number,
    };
    legacy.write(&mut id_bytes);
    push_bytes(w, &id_bytes);
    for x in t.statement.root {
        w.extend(x.to_le_bytes());
    }
    w.extend(t.statement.depth.to_le_bytes());
    push_root(w, &t.zolean_shard_shape);
}

pub fn read_agile_terms(r: &mut &[u8]) -> Option<AgileTerms> {
    let mut id_slice = take_bytes(r)?;
    let legacy = panzk_zkvm::solana_squared::agile::Terms::read(&mut id_slice)?;
    if !id_slice.is_empty() || legacy.assets.len() != 2 || legacy.assets[0] != 0 {
        return None;
    }
    let root = [
        take_u64(r)?, take_u64(r)?, take_u64(r)?,
        take_u64(r)?, take_u64(r)?, take_u64(r)?,
    ];
    let depth = take_u64(r)?;
    let zolean_shard_shape = take_root(r)?;
    Some(AgileTerms {
        identity: legacy.identity,
        asset1: legacy.assets[1],
        committed: legacy.store == panzk_zkvm::solana_squared::agile::Store::Committed,
        reward: legacy.reward,
        number: legacy.number,
        statement: Statement { root, depth },
        zolean_shard_shape,
    })
}

impl ProvenAgile {
    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        push_root(&mut w, &self.shapes[0]);
        push_root(&mut w, &self.shapes[1]);
        write_agile_terms(&mut w, &self.terms);
        match &self.held {
            None => w.push(0),
            Some(h) => {
                w.push(1);
                push_bytes(&mut w, &impl_bytes(&h.by));
                push_root(&mut w, &h.root);
                w.extend(h.bounty.to_le_bytes());
                w.extend(h.inbox[0].to_le_bytes());
                w.extend(h.inbox[1].to_le_bytes());
                push_root(&mut w, &h.steward);
            }
        }
        push_opt_roots(&mut w, &self.state);
        w
    }

    pub(crate) fn from_bytes(mut r: &[u8]) -> Option<Self> {
        let shapes = [take_root(&mut r)?, take_root(&mut r)?];
        let terms = read_agile_terms(&mut r)?;
        let held = match take_u8(&mut r)? {
            0 => None,
            1 => Some(AgileHeld {
                by: impl_of(take_bytes(&mut r)?)?,
                root: take_root(&mut r)?,
                bounty: take_u64(&mut r)?,
                inbox: [take_u64(&mut r)?, take_u64(&mut r)?],
                steward: take_root(&mut r)?,
            }),
            _ => return None,
        };
        let state = take_opt_roots(&mut r)?;
        r.is_empty().then_some(Self { shapes, terms, held, state })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::agile::{chain, chain_to_tree, fold, stay, tree, wallet};

    #[test]
    fn proven_agile_terms_openings_and_state_roundtrip() {
        let terms = AgileTerms {
            identity: wallet(),
            asset1: 7,
            committed: true,
            reward: 1_000_000,
            number: 3,
            statement: Statement { root: [1, 2, 3, 4, 5, 6], depth: 12 },
            zolean_shard_shape: [9; 4],
        };
        let mut tb = Vec::new();
        write_agile_terms(&mut tb, &terms);
        let mut s = tb.as_slice();
        assert_eq!(read_agile_terms(&mut s), Some(terms.clone()));
        assert!(s.is_empty());

        let openings = [
            AgileOpening::Init { first: chain(), state: vec![ZERO, ZERO, [5; 4]], steward: [5; 4] },
            AgileOpening::Fund { bounty: 42_000 },
            AgileOpening::Deposit { amounts: [100, 200] },
            AgileOpening::Step {
                inn: [100, 0], out: [40, 0], swept: [100, 0],
                new_root: [8; 4], new_steward: [5; 4], state: None,
            },
            AgileOpening::Replace { next: fold(), mig: stay(), new_root: [8; 4], state: None },
            AgileOpening::Improve {
                next: tree(), trans: chain_to_tree(), new_root: [9; 4],
                state: Some(vec![[5; 4], [60, 0, 0, 0], ZERO]),
            },
        ];
        for o in &openings {
            let enc = o.to_bytes();
            assert_eq!(AgileOpening::from_bytes(&enc).as_ref(), Some(o));
        }

        let cell_uninit = ProvenAgile { shapes: [[1; 4], [2; 4]], terms: terms.clone(), held: None, state: None };
        assert_eq!(ProvenAgile::from_bytes(&cell_uninit.to_bytes()), Some(cell_uninit));

        let cell_init = ProvenAgile {
            shapes: [[1; 4], [2; 4]],
            terms,
            held: Some(AgileHeld { by: fold(), root: [7; 4], bounty: 500, inbox: [10, 20], steward: [5; 4] }),
            state: Some(vec![[5; 4], [10, 0, 0, 0], ZERO]),
        };
        assert_eq!(ProvenAgile::from_bytes(&cell_init.to_bytes()), Some(cell_init));
    }
}
