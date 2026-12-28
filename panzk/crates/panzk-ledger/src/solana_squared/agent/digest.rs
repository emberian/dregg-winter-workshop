// SPDX-License-Identifier: AGPL-3.0-or-later
//! The digests of an agent, by the step ledger's compression of two blocks of four words (Lean `SovereignReflex`, `Agent.dg` and the functions before it).
//!
//! An agent's commitment is of ten blocks, one a field or two, so a proof of a move opens what the move reads and nothing else ([`super::book`]). A list is the hash chain of its entries: an entry is added
//! by one hash.

use super::super::step::{Root, chain, h, wide};
use super::super::Digest;
use super::{Agent, Amount, AssetCap, AssetDue, AssetVault, BrainAsks, Cut, Does, Due, Letter, Mind, Rule, Terms, Way, Whom};
use crate::soonvar::SoonPortHeader;

pub const ZERO: Root = [0; 4];
/// `"SSQ/AGT/"`.
const TAG: u64 = u64::from_le_bytes(*b"SSQ/AGT/");

/// Lean `tagD`.
pub fn tag(n: u64, a: u64, b: u64) -> Root {
    [TAG, n, a, b]
}

fn words(b: &[u8]) -> Root {
    std::array::from_fn(|i| {
        let mut w = [0; 8];
        let part = b.get(8 * i..).unwrap_or(&[]);
        let n = part.len().min(8);
        w[..n].copy_from_slice(&part[..n]);
        u64::from_le_bytes(w)
    })
}

/// The first 32 bytes of a key, and the others with a number after them (Lean `nar`, `hiN`).
pub fn low(k: &Digest) -> Root {
    words(&k[..32])
}
pub fn high(k: &Digest, n: u64) -> Root {
    let [a, b, c, _] = words(&k[32..]);
    [a, b, c, n]
}

/// Lean `wordsD`.
pub fn of_words(ws: &[u64]) -> Root {
    chain(&ws.iter().map(|w| [*w, 0, 0, 0]).collect::<Vec<_>>())
}

pub fn amounts(l: &[(u64, u64)]) -> Root {
    chain(&l.iter().map(|(a, n)| [*a, *n, 0, 0]).collect::<Vec<_>>())
}

/// Lean `pairD`: zero for two empty lists.
fn pair(a: Root, b: Root) -> Root {
    if a == ZERO && b == ZERO { ZERO } else { h(a, b) }
}

impl Letter {
    pub fn blocks(&self) -> [Root; 3] {
        [low(&self.sender), high(&self.sender, self.fee), of_words(&self.words)]
    }

    pub fn dg(&self) -> Root {
        chain(&self.blocks())
    }
}

pub fn letters(l: &[Letter]) -> Root {
    chain(&l.iter().map(Letter::dg).collect::<Vec<_>>())
}

impl Due {
    pub fn blocks(&self) -> [Root; 4] {
        let (tag, more) = match &self.way {
            Way::Here => (0, ZERO),
            Way::Above => (1, ZERO),
            Way::Letter(ws) => (2, of_words(ws)),
            Way::Call(a) => (3, [a.episode, a.place, 1, 0]),
        };
        [[tag, self.lamports, self.last, 0], low(&self.to), high(&self.to, 0), more]
    }

    pub fn dg(&self) -> Root {
        chain(&self.blocks())
    }
}

pub fn dues(l: &[Due]) -> Root {
    chain(&l.iter().map(Due::dg).collect::<Vec<_>>())
}

impl Cut {
    pub fn blocks(&self) -> [Root; 4] {
        [
            [self.slot, u64::from(self.woke), self.reward, self.budget],
            [self.places, self.asset_places, 0, 0],
            letters(&self.letters),
            pair(amounts(&self.asset_spent), amounts(&self.asset_budgets)),
        ]
    }

    pub fn dg(&self) -> Root {
        chain(&self.blocks())
    }
}

fn promise(p: &SoonPortHeader) -> Root {
    let vk = &p.constraint_book_vk;
    chain(&[
        [p.soon_id, p.mode.tag(), p.open_era, p.expiry_era],
        low(vk),
        high(vk, 0),
        words(&p.full_membrane_root),
        words(&p.stapled_value_digest),
        words(&p.lattice_bound_digest),
    ])
}

impl Amount {
    fn cell(&self) -> [u64; 2] {
        match self {
            Amount::Lit(n) => [0, *n],
            Amount::Word(k) => [1, *k],
        }
    }
}

impl Does {
    /// Lean `Does.blocks`.
    pub fn blocks(&self) -> [Root; 4] {
        let whom = |w: &Whom| match w {
            Whom::Sender => (0, [0; 50]),
            Whom::Lit(k) => (1, *k),
        };
        let row = |n: u64, (t, k): (u64, Digest), [a, b]: [u64; 2], more: Root| [[n, t, a, b], low(&k), high(&k, 0), more];
        let nobody = (1, [0; 50]);
        match self {
            Does::Pay { to, lamports } => row(0, whom(to), lamports.cell(), ZERO),
            Does::Send { to, lamports } => row(1, whom(to), lamports.cell(), ZERO),
            Does::Write { to, words, fee } => row(2, whom(to), fee.cell(), of_words(words)),
            Does::Ask { request, lamports } => row(3, (1, *request), lamports.cell(), ZERO),
            Does::Wake { after } => row(4, nobody, [0, *after], ZERO),
            Does::Become { mind } => row(5, (1, *mind), [0, 0], ZERO),
            Does::Soon(p) => row(6, nobody, [0, 0], promise(p)),
            Does::PayVec { to, deltas } => row(7, whom(to), [0, 0], chain(&deltas.iter().map(|(a, n)| { let [t, v] = n.cell(); [*a, t, v, 0] }).collect::<Vec<_>>())),
        }
    }

    pub fn dg(&self) -> Root {
        chain(&self.blocks())
    }
}

impl Rule {
    /// Lean `Rule.head`, and the digest of what the rule does.
    pub fn blocks(&self) -> [Root; 2] {
        [[u64::from(self.tag.is_some()), self.tag.unwrap_or(0), self.odds, self.times], chain(&self.does.iter().map(Does::dg).collect::<Vec<_>>())]
    }
}

impl Mind {
    pub fn dg(&self) -> Root {
        match self {
            Mind::Reflex(r) => chain(&std::iter::once(tag(1, 0, 0)).chain(r.iter().map(|r| chain(&r.blocks()))).collect::<Vec<_>>()),
            Mind::Vk(d) => chain(&[tag(2, 0, 0), low(d), high(d, 0)]),
        }
    }

    pub fn digest(&self) -> Digest {
        wide(&self.dg())
    }
}

pub fn asset_vaults(vs: &[AssetVault]) -> Root {
    chain(&vs.iter().map(|v| [v.asset, v.treasury, v.spent, 0]).collect::<Vec<_>>())
}

pub fn asset_due(d: &AssetDue) -> Root {
    chain(&[low(&d.to), high(&d.to, d.last), amounts(&d.deltas)])
}

pub fn asset_dues(ds: &[AssetDue]) -> Root {
    chain(&ds.iter().map(asset_due).collect::<Vec<_>>())
}

fn assets(vs: &[AssetVault], ds: &[AssetDue]) -> Root {
    pair(asset_vaults(vs), asset_dues(ds))
}

pub fn wake(w: Option<u64>) -> Root {
    w.map_or(ZERO, |n| [1, n, 0, 0])
}

pub fn next(n: &Option<(Digest, u64)>) -> Root {
    n.map_or(ZERO, |(d, n)| h(low(&d), high(&d, n)))
}

impl Agent {
    /// Lean `Agent.blocks`.
    pub fn blocks(&self) -> [Root; 10] {
        let fees = self.inbox.iter().fold(0u64, |n, l| n.wrapping_add(l.fee));
        [
            [self.treasury, self.epoch, self.spent, self.episode],
            [self.inbox.len() as u64, fees, self.dues.len() as u64, 0],
            wake(self.wake_at),
            self.mind.dg(),
            of_words(&self.memory),
            letters(&self.inbox),
            self.cut.as_ref().map_or(ZERO, Cut::dg),
            dues(&self.dues),
            next(&self.next),
            assets(&self.asset_vaults, &self.asset_dues),
        ]
    }

    /// Lean `Agent.dg`: the account's commitment.
    pub fn root(&self) -> Root {
        chain(&std::iter::once(tag(3, 0, 0)).chain(self.blocks()).collect::<Vec<_>>())
    }

    pub fn commitment(&self) -> Digest {
        wide(&self.root())
    }

    /// Lean `seedD`.
    pub fn seed_of(&self, t: &Terms, me: &Digest, cut: &Cut, draw: &Root) -> Root {
        chain(&[tag(6, self.episode, self.spent), low(me), t.root(), self.mind.dg(), of_words(&self.memory), cut.dg(), *draw])
    }
}

/// Lean `draw`: the luck of the thing at place `i`, one of 256.
pub fn luck(seed: &Root, i: u64) -> u64 {
    h(*seed, tag(7, i, 0))[0] & 255
}

impl Terms {
    /// Lean `Terms.blocks`.
    pub fn blocks(&self) -> [Root; 7] {
        let cap = |c: &AssetCap| [c.asset, c.reserve, c.epoch_cap, 0];
        let asks = |a: BrainAsks| chain(&[[a.reward, a.weights.mul, a.weights.and, a.weights.shifted], [a.weights.shout, 0, 0, 0]]);
        [
            [self.least, self.reserve, self.epoch_cap, self.epoch_slots],
            [self.bounty, self.room, self.words, self.lapse],
            [self.delay, self.beacon.depth, 0, 0],
            chain(&self.beacon.roots),
            chain(&self.asset_caps.iter().map(cap).collect::<Vec<_>>()),
            chain(&self.soon_vks.iter().map(|d| h(low(d), high(d, 0))).collect::<Vec<_>>()),
            self.asks.map_or(ZERO, asks),
        ]
    }

    /// Lean `Terms.dg`: what the account's key names.
    pub fn root(&self) -> Root {
        chain(&std::iter::once(tag(4, 0, 0)).chain(self.blocks()).collect::<Vec<_>>())
    }

    pub fn digest(&self) -> Digest {
        wide(&self.root())
    }
}
