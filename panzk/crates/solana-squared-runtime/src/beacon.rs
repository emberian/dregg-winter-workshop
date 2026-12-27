// SPDX-License-Identifier: AGPL-3.0-or-later
//! The beacon of a network's agents ([`panzk_zkvm::solana_squared::agent::beacon`]): who has its seeds, and how the secrets of a slot come to whoever makes an episode.
//!
//! The manifest names the roots of the trees and who holds the seed of each ([`BeaconConfig`]). With four members or more there is a tree for every two of four of them: three of those four know the draws together
//! beforehand, two of them can keep one back together, and no single one can do either. A network with fewer members has one tree, whose seed they all have, or its only member.
//!
//! A member gives a slot's secrets out when the batch of that slot is certified in the state that it goes by, and an agent waits for them ([`Beacon::due`]). Whoever takes them checks each against the manifest's root, so it
//! matters to nobody who sent it. What nobody gives out in time is no loss but of that episode: anybody passes over it.
//!
//! **Operational note.** [`deal`] generates every tree's seed on the machine that runs key generation, so whoever ran key generation knows every future draw unless seeds are generated per holder subset.
//! Also, a batch maker that dislikes an opened draw can withhold the crank for `Terms::lapse` slots, after which anybody may pass over the episode.

use std::collections::BTreeMap;
use std::path::Path;

use panzk_zkvm::solana_squared::agent::{self, BeaconTree, Opening, Secret};
use panzk_zkvm::solana_squared::step::Root;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::config::{decode_hex_exact, write_private};

/// Levels of the trees of a network: a draw for each of its first 2^22 batches. An agent cuts no letters after them.
pub const DEPTH: u64 = 22;
/// And of a network that is made for a test: 2^14 batches.
pub const SHORT: u64 = 14;
/// What the file of a member's trees is called, after the name of its master key's.
pub const FILE: &str = "beacon";
/// Members that hold seeds, and holders of each seed, where there are so many.
const HOLDERS: usize = 4;
const TOGETHER: usize = 2;
/// Slots whose secrets a node keeps.
const KEPT: usize = 4096;

/// The beacon in the manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BeaconConfig {
    pub depth: u64,
    pub roots_hex: Vec<String>,
    /// The members that have the seed of each tree.
    pub holders: Vec<Vec<u32>>,
}

fn root_hex(r: &Root) -> String {
    hex::encode(r.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>())
}

fn root_of(what: &str, h: &str) -> Result<Root, String> {
    let b = decode_hex_exact::<32>(what, h)?;
    Ok(std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"))))
}

impl BeaconConfig {
    pub fn beacon(&self) -> Result<agent::Beacon, String> {
        let roots = self.roots_hex.iter().map(|r| root_of("agent_beacon.roots_hex", r)).collect::<Result<_, _>>()?;
        Some(agent::Beacon { depth: self.depth, roots }).filter(|b| b.fits() && self.holders.len() == b.roots.len()).ok_or_else(|| "agent_beacon: not a beacon that agents' terms can name".into())
    }
}

/// Make the trees of a network of `n` members, and write each member's to `file(member)`: the tree's number, and [`BeaconTree::to_bytes`].
pub fn deal(n: u32, depth: u64, fresh: impl Fn(&str) -> Result<[u8; 32], String>, file: impl Fn(u32) -> std::path::PathBuf) -> Result<BeaconConfig, String> {
    let holders = if n as usize >= HOLDERS { agent::beacon::shares(HOLDERS, TOGETHER) } else { Some(vec![(0..n as usize).collect()]) }.ok_or("the holders of the beacon's seeds")?;
    let seeds = (0..holders.len()).map(|j| root_of("a seed", &hex::encode(fresh(&format!("agent beacon {j}"))?))).collect::<Result<Vec<_>, _>>()?;
    let trees = std::thread::scope(|s| {
        let work: Vec<_> = seeds.iter().enumerate().map(|(j, seed)| s.spawn(move || BeaconTree::new(*seed, depth, j as u64))).collect();
        work.into_iter().map(|w| w.join().map_err(|_| "a tree of the beacon".to_string())).collect::<Result<Vec<_>, _>>()
    })?;
    for i in 0..n {
        let own: Vec<u8> = holders.iter().enumerate().filter(|(_, h)| h.contains(&(i as usize)))
            .flat_map(|(j, _)| [(j as u32).to_le_bytes().to_vec(), trees[j].to_bytes()].concat()).collect();
        if !own.is_empty() {
            write_private(&file(i), &own)?;
        }
    }
    Ok(BeaconConfig { depth, roots_hex: trees.iter().map(|t| root_hex(&t.root())).collect(), holders: holders.iter().map(|h| h.iter().map(|i| *i as u32).collect()).collect() })
}

/// What a node knows of the beacon.
#[derive(Default)]
pub struct Beacon {
    of: agent::Beacon,
    /// The trees that this member has the seeds of, with their numbers.
    held: Vec<(u32, BeaconTree)>,
    /// The secrets that came, by slot and tree. Each was checked.
    came: BTreeMap<u64, Vec<Option<Secret>>>,
    /// When this member last gave out the secrets of a slot.
    gave_ms: BTreeMap<u64, u64>,
}

impl Beacon {
    /// The network's beacon, and the seeds in `seeds` if the file is there. A member whose seeds are of other trees is told so, for nobody would take its secrets.
    pub fn open(config: Option<&BeaconConfig>, seeds: Option<&Path>) -> Result<Self, String> {
        let Some(config) = config else { return Ok(Beacon::default()) };
        let of = config.beacon()?;
        let mut held = vec![];
        if let Some(p) = seeds.filter(|p| p.exists()) {
            let bytes = std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
            let one = 4 + BeaconTree::bytes_of(of.depth);
            if bytes.len() % one != 0 {
                return Err(format!("{}: not the trees of a beacon of this depth", p.display()));
            }
            for x in bytes.chunks_exact(one) {
                let j = u32::from_le_bytes(x[..4].try_into().expect("4 bytes"));
                let tree = BeaconTree::from_bytes(&x[4..], of.depth, u64::from(j)).ok_or("a tree of the beacon")?;
                if of.roots.get(j as usize) != Some(&tree.root()) {
                    return Err(format!("{}: a seed of another beacon than the manifest's", p.display()));
                }
                held.push((j, tree));
            }
        }
        Ok(Beacon { of, held, ..Beacon::default() })
    }

    pub fn terms(&self) -> &agent::Beacon {
        &self.of
    }

    /// Take a secret that somebody gave out, if it opens `slot` under the root of its tree.
    pub fn take(&mut self, slot: u64, tree: u32, secret: Secret) -> Result<(), String> {
        self.of.opens(slot, tree as usize, &secret)?;
        let all = self.came.entry(slot).or_insert_with(|| vec![None; self.of.roots.len()]);
        all[tree as usize] = Some(secret);
        while self.came.len() > KEPT {
            self.came.pop_first();
        }
        Ok(())
    }

    /// The secrets that this member has to give out now: of the slots in `waited` that are settled for it, up to `settled`, again after `again_ms`. Nothing is given out of a later slot, whoever asks.
    pub fn due(&mut self, waited: impl Iterator<Item = u64>, settled: u64, now_ms: u64, again_ms: u64) -> Vec<(u64, Vec<(u32, Secret)>)> {
        let mut out = vec![];
        for slot in waited.filter(|s| *s <= settled) {
            if self.held.is_empty() || self.gave_ms.get(&slot).is_some_and(|t| now_ms < t + again_ms) {
                continue;
            }
            self.gave_ms.insert(slot, now_ms);
            let own: Vec<(u32, Secret)> = self.held.iter().filter_map(|(j, t)| Some((*j, t.open(slot)?))).collect();
            own.iter().for_each(|(j, s)| self.take(slot, *j, s.clone()).expect("a secret of a tree that was compared with its root"));
            out.push((slot, own));
        }
        while self.gave_ms.len() > KEPT {
            self.gave_ms.pop_first();
        }
        out
    }

    /// What opens `slot`, once the secrets of all trees have come.
    pub fn opening(&self, slot: u64) -> Option<Opening> {
        self.came.get(&slot)?.iter().cloned().collect::<Option<Vec<_>>>().map(Opening)
    }

    /// `GET /agents/beacon/<slot>`: what opens it, or the trees whose secrets are missing.
    pub fn shown(&self, slot: u64) -> Value {
        let missing: Vec<usize> = (0..self.of.roots.len()).filter(|j| self.came.get(&slot).is_none_or(|a| a[*j].is_none())).collect();
        json!({ "slot": slot.to_string(), "opening_hex": self.opening(slot).map(|o| hex::encode(o.to_bytes())), "missing": missing })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_draw_takes_two_of_four_and_comes_from_any_three() {
        let dir = tempfile::tempdir().unwrap();
        let file = |i: u32| dir.path().join(format!("{i}.beacon"));
        let fresh = |what: &str| Ok(*blake3::hash(what.as_bytes()).as_bytes());
        let config = deal(5, 6, fresh, file).unwrap();
        assert_eq!((config.holders.len(), file(4).exists()), (6, false), "the fifth member holds none");
        let mut nodes: Vec<_> = (0..5).map(|i| Beacon::open(Some(&config), Some(&file(i))).unwrap()).collect();
        // Nothing of a slot that is not settled, and nothing twice at once.
        assert!(nodes[0].due([9].into_iter(), 8, 0, 100).is_empty());
        let given: Vec<_> = (0..4).map(|i| nodes[i].due([9].into_iter(), 9, 0, 100)).collect();
        assert!(nodes[0].due([9].into_iter(), 9, 99, 100).is_empty() && !nodes[0].due([9].into_iter(), 9, 100, 100).is_empty());
        let mut reader = nodes.pop().unwrap();
        let mut give = |i: usize| given[i].iter().flat_map(|(s, l)| l.iter().map(|x| (*s, x.clone()))).for_each(|(s, (j, x))| reader.take(s, j, x).unwrap());
        give(0);
        give(3);
        assert!(reader.opening(9).is_none() && reader.shown(9)["missing"].as_array().unwrap().len() == 1);
        let (_, x) = &given[1][0].1[0];
        assert!(reader.take(8, given[1][0].1[0].0, x.clone()).is_err(), "a secret of another slot");
        for (j, x) in &given[1][0].1 {
            reader.take(9, *j, x.clone()).unwrap();
        }
        let o = reader.opening(9).unwrap();
        config.beacon().unwrap().draw(9, &o).unwrap();
        // One operator's network has one tree.
        let other_fresh = |what: &str| Ok(*blake3::hash(format!("other {what}").as_bytes()).as_bytes());
        let alone = deal(1, 6, other_fresh, |_| dir.path().join("alone")).unwrap();
        assert_eq!(alone.holders, [vec![0]]);
        assert!(Beacon::open(Some(&config), Some(&dir.path().join("alone"))).is_err(), "seeds of another beacon");
    }
}
