// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a market of claims is under, and its notes as their owners hold them: the legs and what each is paid, the names of the legs' notes, and what a
//! split, a payment and a way out are of. [`super::partition_market`] is the account that takes them.
//!
//! The browser wallet (`dreggference/web/wallet-ext`) includes this file, so what it shows its user is what a receiver checks. It needs hashes alone, no
//! prover: [`super::partition_split`] proves a split.

use dreggference_wire::pool5::{DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::turboshake256;
use dsig_realcrypto::mlkem_diversified::Address as PayTo;
use panzk_unimodular_clearing::scoring_dealer::{NurbsSpec, Q62_BITS};

use super::Digest;
use super::market_rule::Rule;
use super::portfolio::Part;
use super::shielded_note::{CIRCUITS, Hash, Job, NoteRecord, Owned, PROFILES, bytes, pay_of, words};
use super::step::Root;
use crate::bushel_host::digest50;
use zeroize::Zeroizing;

/// Legs a market may have.
pub const MAX_LEGS: usize = 64;
/// The most a spline's degree may be.
pub const MAX_DEGREE: u32 = 4;
/// Lean `Split.sizes`: the places of each circuit of a split.
pub const SIZES: [usize; 5] = [3, 6, 12, 32, 64];
/// The original four digests for keys of up to 32 legs. A test of [`super::partition_market`] holds them against the circuits.
pub const SPLITS: [Digest; 4] = [
    [
        0x8a, 0x9f, 0xcd, 0xc0, 0x69, 0x08, 0xb0, 0x59, 0xce, 0x63, 0x40, 0xe0, 0xaa, 0xc3, 0xd0, 0x24, 0xe8,
        0x2a, 0x23, 0x29, 0x20, 0xfe, 0x11, 0x82, 0xa9, 0xe3, 0x61, 0x30, 0xd9, 0xdf, 0x7a, 0x42, 0xa2, 0x8b,
        0xc7, 0x02, 0xbb, 0xb2, 0x5a, 0x6f, 0xc9, 0x37, 0x69, 0x23, 0x4c, 0xe3, 0x00, 0x6d, 0xe6, 0xb8,
    ],
    [
        0xd4, 0x75, 0x58, 0xc6, 0x2b, 0x0a, 0xc3, 0x73, 0x16, 0xb7, 0x02, 0xbc, 0x55, 0x17, 0xa5, 0x51, 0xdd,
        0x90, 0x6d, 0x9a, 0xc9, 0xe1, 0xdc, 0xca, 0x42, 0xe9, 0x12, 0x55, 0x2c, 0x95, 0xc6, 0xd1, 0xa2, 0x50,
        0x85, 0x0a, 0x54, 0x99, 0x71, 0x65, 0xc9, 0x1e, 0x45, 0x1c, 0x73, 0xb3, 0xe2, 0x14, 0xd7, 0xeb,
    ],
    [
        0x06, 0x54, 0xe5, 0xed, 0xe0, 0x17, 0xc2, 0xd7, 0x9f, 0xd9, 0x24, 0x8c, 0xf2, 0x47, 0xbe, 0xcd, 0x9f,
        0xb2, 0xc4, 0x99, 0xb0, 0xd4, 0x76, 0x7b, 0x9b, 0x57, 0xe2, 0x83, 0xad, 0xf1, 0x77, 0xc4, 0x43, 0x60,
        0x4f, 0xe6, 0x57, 0xa0, 0x9f, 0x98, 0x41, 0xf2, 0xec, 0x1e, 0x2f, 0xd9, 0xe9, 0x26, 0xda, 0xf3,
    ],
    [
        0x36, 0x3c, 0x4a, 0xd0, 0x7a, 0xe5, 0x8f, 0x7b, 0xf7, 0x49, 0x48, 0x4d, 0xd4, 0xe9, 0xdf, 0x47, 0xc0,
        0x3e, 0x2e, 0xbd, 0xe5, 0xf5, 0x5e, 0x51, 0xeb, 0xaf, 0xf6, 0x89, 0x92, 0x60, 0x60, 0xf9, 0xb9, 0xc8,
        0xd8, 0x85, 0x22, 0x6b, 0xee, 0x40, 0x6a, 0xf5, 0x26, 0xc2, 0xa5, 0x90, 0xab, 0x37, 0xfb, 0x05,
    ],
];

/// The fifth split circuit. Keep the four digest slots of the v4 key and
/// SSQCLAM1. A wide market can still issue a smaller split on a Hall fill,
/// so the last slot commits to both of the largest circuits.
pub const SPLIT64: Digest = [
    0x12, 0x5b, 0x2e, 0xa7, 0x68, 0xc5, 0x41, 0xce, 0x67, 0x87, 0xa2, 0xd6, 0xb6, 0xb2, 0xc8, 0x36, 0xcd,
    0xfb, 0x90, 0x96, 0xb3, 0x81, 0xd9, 0x7d, 0x3c, 0xab, 0x4d, 0x38, 0xd4, 0xf3, 0xf9, 0x8a, 0xd4, 0xe8,
    0xbe, 0x9d, 0xbc, 0x19, 0xdb, 0x5d, 0xeb, 0xa4, 0x45, 0xc5, 0x83, 0x50, 0x6c, 0x89, 0xad, 0xb7,
];

pub fn split_pins(legs: usize) -> [Digest; 4] {
    let mut pins = SPLITS;
    if legs > 32 {
        pins[3] = digest50(b"solana-squared.partition-wide-splits/v1", &[&SPLITS[3], &SPLIT64]);
    }
    pins
}

/// Numbers that a market over knots tells apart.
pub const MOST_NUMBERS: u64 = 256;
/// Amounts are below this.
const LIMIT: u64 = 1 << 62;

/// What each leg of a set is paid, for the number the market comes to: the steps of a path that rises from nothing to the price of the set
/// (Lean `Basis.ofCumulative`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Basis {
    /// One leg for each range between rising `cuts`, which has all (Lean `ranges`).
    Ranges { cuts: Vec<u64> },
    /// The number is a value, paid out from the bottom up: each leg has what of it is between two points of `attach`, and the last what is
    /// left of the set (Lean `tranches`).
    Tranches { attach: Vec<u64> },
    /// A set is collateral, and the number what `unit` atoms of it are worth. Each leg is owed up to its sum of `owed`, the first leg first, and the
    /// last, the borrower's, has the rest (Lean `waterfall`).
    Waterfall { unit: u64, owed: Vec<u64> },
    /// Bumps of degree `degree` over `cells` cells of `width`: a forecast (Lean `spline`).
    Spline { cells: u32, width: u64, degree: u32 },
    /// The first leg when the number is 0, and otherwise the second (Lean `escrow`).
    Escrow,
    /// Bumps of degree `degree` over `knots`, which need not be evenly apart (Lean `CanonicalMarkets.knots`). Where a knot is twice or more the curve bends, so a leg can be about one level. The
    /// number is taken for the one under it that is so many times `step` from the first knot. So there are few outcomes, and a dealer that is solvent at each of them is solvent
    /// ([`Self::outcomes`]).
    Knots { degree: u32, knots: Vec<u64>, step: u64 },
}

/// The bumps of [`Basis::Knots`].
fn bumps_over(degree: u32, knots: &[u64]) -> Option<NurbsSpec> {
    let knots = knots.iter().map(|k| i64::try_from(*k).ok()).collect::<Option<_>>()?;
    Some(NurbsSpec::uniform_bspline(degree, knots)).filter(NurbsSpec::sound)
}

/// The ends of what the bumps are over.
fn over(degree: u32, knots: &[u64]) -> Option<(u64, u64)> {
    let (d, k) = (degree as usize, knots.len().checked_sub(degree as usize + 1)?);
    Some((*knots.get(d)?, *knots.get(k)?)).filter(|(lo, hi)| lo < hi)
}

/// Whether each knot is a number that is told apart, those are few, and each leg is paid at one of them.
fn knots_sound(degree: u32, knots: &[u64], step: u64) -> bool {
    let ends = (step != 0).then(|| bumps_over(degree, knots).and_then(|_| over(degree, knots))).flatten();
    let Some((lo, hi)) = ends else { return false };
    let paid = |w: &[u64]| w[0].max(lo) < w[w.len() - 1].min(hi);
    knots.iter().all(|k| k.abs_diff(lo) % step == 0) && (hi - lo) / step < MOST_NUMBERS && knots.windows(degree as usize + 2).all(paid)
}

/// Lean `bumps`: the splines of degree `d` that are not zero at `r` in a cell of width `h`, over the denominator [`mass`].
fn bumps(h: u128, r: u128, d: u32) -> Option<Vec<u128>> {
    let mut w = vec![1u128];
    for n in 0..u128::from(d) {
        let mut next = vec![0u128; w.len() + 1];
        for (i, x) in w.iter().enumerate() {
            let left = ((i as u128 + 1) * h - r).checked_mul(*x)?;
            let right = (r + (n - i as u128) * h).checked_mul(*x)?;
            next[i] = next[i].checked_add(left)?;
            next[i + 1] = next[i + 1].checked_add(right)?;
        }
        w = next;
    }
    Some(w)
}

/// Lean `mass`: `d! h^d`.
fn mass(h: u128, d: u32) -> Option<u128> {
    (1..=u128::from(d)).try_fold(1u128, |m, i| m.checked_mul(i)?.checked_mul(h))
}

impl Basis {
    pub fn legs(&self) -> usize {
        match self {
            Basis::Ranges { cuts } => cuts.len() + 1,
            Basis::Tranches { attach } => attach.len() + 1,
            Basis::Waterfall { owed, .. } => owed.len() + 1,
            Basis::Spline { cells, degree, .. } => *cells as usize + *degree as usize,
            Basis::Escrow => 2,
            Basis::Knots { degree, knots, .. } => knots.len().saturating_sub((*degree as usize).saturating_add(1)),
        }
    }

    /// Whether every number has a path for sets of `q`.
    pub fn sound(&self, q: u64) -> bool {
        let shape = match self {
            Basis::Ranges { cuts: l } | Basis::Tranches { attach: l } => l.is_sorted(),
            Basis::Waterfall { unit, owed } => *unit != 0 && owed.is_sorted() && owed.iter().all(|d| d.checked_mul(*unit).is_some()),
            Basis::Spline { cells, width, degree } => {
                *cells != 0 && *width != 0 && *degree <= MAX_DEGREE && mass((*width).into(), *degree).and_then(|m| m.checked_mul(q.into())).is_some()
            }
            Basis::Escrow => true,
            Basis::Knots { degree, knots, step } => knots_sound(*degree, knots, *step),
        };
        shape && (2..=MAX_LEGS).contains(&self.legs())
    }

    /// What each leg of a set of `q` is paid at `x`: `q` together. `None` for a basis that is not [`Self::sound`].
    pub fn pays(&self, q: u64, x: u64) -> Option<Vec<u64>> {
        if !self.sound(q) {
            return None;
        }
        let k = self.legs();
        let one = |leg: usize| (0..k).map(|i| if i == leg { q } else { 0 }).collect();
        // What is paid up to each point before the last leg.
        let path: Vec<u64> = match self {
            Basis::Ranges { cuts } => return Some(one(cuts.iter().filter(|c| **c <= x).count())),
            Basis::Escrow => return Some(one(usize::from(x != 0))),
            Basis::Tranches { attach } => attach.iter().map(|a| (*a).min(x).min(q)).collect(),
            Basis::Waterfall { unit, owed } => owed.iter().map(|d| atoms(q, *unit, *d, x)).collect(),
            Basis::Spline { cells, width, degree } => {
                let cell = (x / width).min(u64::from(*cells) - 1);
                let inside = (x - cell * width).min(*width);
                let (w, all) = (bumps((*width).into(), inside.into(), *degree)?, mass((*width).into(), *degree)?);
                let mut sum = 0u128;
                (0..k - 1).map(|i| {
                    sum += (i as u64).checked_sub(cell).and_then(|j| w.get(j as usize)).copied().unwrap_or(0);
                    (u128::from(q) * sum / all) as u64
                }).collect()
            }
            Basis::Knots { degree, knots, step } => {
                let (lo, hi) = over(*degree, knots)?;
                let x = x.clamp(lo, hi);
                let w = bumps_over(*degree, knots)?.basis(i64::try_from(x - (x - lo) % step).ok()?);
                let mut sum = 0u128;
                w[..k - 1].iter().map(|w| {
                    sum += u128::from(*w);
                    (u128::from(q) * sum >> Q62_BITS) as u64
                }).collect()
            }
        };
        let ends = path.iter().copied().chain([q]);
        let mut before = 0;
        Some(ends.map(|e| e - std::mem::replace(&mut before, e)).collect())
    }

    /// What each leg of a set of `q` is paid at every outcome there is, the last of them [`Outcome::Failure`]. `None` where a basis tells too many numbers apart to say.
    pub fn outcomes(&self, q: u64) -> Option<Vec<Vec<u64>>> {
        let numbers: Vec<u64> = match self {
            Basis::Ranges { cuts } => [0].into_iter().chain(cuts.iter().copied()).collect(),
            Basis::Escrow => vec![0, 1],
            Basis::Knots { degree, knots, step } if self.sound(q) => over(*degree, knots).map(|(lo, hi)| (0..=(hi - lo) / step).map(|i| lo + i * step).collect())?,
            _ => return None,
        };
        numbers.into_iter().map(|x| self.pays(q, x)).chain([Some(even(self.legs(), q))]).collect()
    }

    fn to_bytes(&self) -> Vec<u8> {
        let (kind, words): (u8, Vec<u64>) = match self {
            Basis::Ranges { cuts } => (0, cuts.clone()),
            Basis::Tranches { attach } => (1, attach.clone()),
            Basis::Waterfall { unit, owed } => (2, [&[*unit], &owed[..]].concat()),
            Basis::Spline { cells, width, degree } => (3, vec![(*cells).into(), *width, (*degree).into()]),
            Basis::Escrow => (4, vec![]),
            Basis::Knots { degree, knots, step } => (5, [&[*step, (*degree).into()], &knots[..]].concat()),
        };
        std::iter::once(kind).chain((words.len() as u64).to_le_bytes()).chain(words.iter().flat_map(|w| w.to_le_bytes())).collect()
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let (kind, n) = (take::<1>(b)?[0], word(b)?);
        let mut words = (0..n.min(MAX_LEGS as u64 + 7)).map(|_| word(b)).collect::<Option<Vec<_>>>()?;
        Some(match (kind, words.len()) {
            _ if words.len() as u64 != n => return None,
            (0, _) => Basis::Ranges { cuts: words },
            (1, _) => Basis::Tranches { attach: words },
            (2, 1..) => Basis::Waterfall { unit: words.remove(0), owed: words },
            (3, 3) => Basis::Spline { cells: u32::try_from(words[0]).ok()?, width: words[1], degree: u32::try_from(words[2]).ok()? },
            (4, 0) => Basis::Escrow,
            (5, 2..) => Basis::Knots { step: words[0], degree: u32::try_from(words[1]).ok()?, knots: words.split_off(2) },
            _ => return None,
        })
    }
}

/// Lean `atoms`: the atoms of collateral, of `q`, that are worth `debt` when `unit` of them are worth `price`.
fn atoms(q: u64, unit: u64, debt: u64, price: u64) -> u64 {
    match (debt, price) {
        (0, _) => 0,
        (_, 0) => q,
        _ => (u128::from(debt) * u128::from(unit)).div_ceil(price.into()).min(q.into()) as u64,
    }
}

/// Lean `even`: what each of `k` legs is paid when nobody could say.
pub fn even(k: usize, q: u64) -> Vec<u64> {
    let at = |i: usize| (u128::from(q) * i as u128 / k as u128) as u64;
    (0..k).map(|i| at(i + 1) - at(i)).collect()
}

/// Where and when a market's legs trade in its own account ([`super::partition_hall`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HallTerms {
    /// How many of a leg are a lot, which is what orders and prices are of.
    pub lot: u64,
    /// Lamports from one price to the next, and how many prices there are.
    pub level: u64,
    pub levels: u32,
    /// Batch `b` takes orders before slot `start + (b + 1) * open`, and is dead `clear` slots after.
    pub start: u64,
    pub open: u64,
    pub clear: u64,
}

impl HallTerms {
    fn words(&self) -> [u64; 6] {
        [self.lot, self.level, self.levels.into(), self.start, self.open, self.clear]
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let (lot, level, levels) = (word(b)?, word(b)?, u32::try_from(word(b)?).ok()?);
        Some(HallTerms { lot, level, levels, start: word(b)?, open: word(b)?, clear: word(b)? })
    }
}

/// What a market is under, for good.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarketKey {
    pub basis: Basis,
    /// Lamports of a set.
    pub q: u64,
    /// How the number is taken from the states of chains.
    pub rule: Rule,
    /// The slots in which it is taken: from `opens` on, before `deadline`.
    pub opens: u64,
    pub deadline: u64,
    /// Slots of a nullifier epoch.
    pub epoch_slots: u64,
    /// `None`: its legs are not traded in it.
    pub hall: Option<HallTerms>,
}

impl MarketKey {
    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.partition/v4", &[&CIRCUITS[0], split_pins(self.basis.legs()).as_flattened(), &self.to_bytes()])
    }

    fn hall_bytes(&self) -> Vec<u8> {
        self.hall.iter().flat_map(|h| h.words()).flat_map(u64::to_le_bytes).collect()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.basis.to_bytes();
        b.extend([self.q, self.opens, self.deadline, self.epoch_slots].map(u64::to_le_bytes).as_flattened());
        self.rule.write(&mut b);
        b.push(self.hall.is_some().into());
        b.extend(self.hall_bytes());
        b
    }

    /// Read [`Self::to_bytes`] from the front of `b`.
    pub fn read(b: &mut &[u8]) -> Option<Self> {
        let basis = Basis::read(b)?;
        let (q, opens, deadline, epoch_slots) = (word(b)?, word(b)?, word(b)?, word(b)?);
        let rule = Rule::read(b)?;
        let hall = match take::<1>(b)? {
            [0] => None,
            [1] => Some(HallTerms::read(b)?),
            _ => return None,
        };
        Some(MarketKey { basis, q, rule, opens, deadline, epoch_slots, hall })
    }

    pub fn sound(&self) -> bool {
        self.q != 0 && self.q < LIMIT && self.basis.sound(self.q) && self.rule.sound() && self.epoch_slots != 0
    }

    /// What each leg of a set is paid at `outcome`.
    pub fn pays(&self, outcome: &Outcome) -> Option<Vec<u64>> {
        match outcome {
            Outcome::Valid(x) => self.basis.pays(self.q, *x),
            Outcome::Failure => Some(even(self.basis.legs(), self.q)),
        }
    }

    pub fn epoch(&self, slot: u64) -> u64 {
        slot / self.epoch_slots.max(1)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Valid(u64),
    Failure,
}

pub(super) fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
    let (x, rest) = b.split_first_chunk()?;
    *b = rest;
    Some(*x)
}

pub(super) fn word(b: &mut &[u8]) -> Option<u64> {
    take(b).map(u64::from_le_bytes)
}

// --- Notes ---

/// The asset id a note of leg `leg` has, in the market at `scope` (Lean `legAsset`, `leg_asset_names_leg`).
pub fn leg_asset(scope: &Hash, leg: usize) -> Hash {
    let mut id = [0; 32];
    turboshake256(&[&b"DRGLEG/1"[..], scope, &(leg as u64).to_le_bytes()].concat(), 0x1f, &mut id);
    id
}

fn hash32(tag: &[u8], parts: &[&[u8]]) -> Hash {
    digest50(tag, parts)[..32].try_into().expect("32 bytes")
}

/// `apart` tells two transactions with like records apart, or without any: the ledger does each digest once.
pub(super) fn records_salt(kind: &[u8], records: &[NoteRecord], apart: &[u8]) -> Root {
    let all: Vec<u8> = records.iter().flat_map(|n| [&n.cm[..], &n.body, &n.kem[..]].concat()).collect();
    words(&hash32(b"solana-squared.partition-records/v1", &[kind, &all, apart]))
}

/// The salt of a transaction that makes `notes` by a split: whoever pays for them signs its digest, so nobody puts another commitment or another
/// record in.
pub fn split_salt(notes: &[NoteRecord], nonce: u64) -> Root {
    records_salt(b"split", notes, &nonce.to_le_bytes())
}

/// The salt of a transaction that spends a leg's notes: of the records of what it makes. The spend is bound to it, so they are its owner's.
pub fn spend_salt(notes: &[NoteRecord]) -> Root {
    records_salt(b"spend", notes, &[0; 8])
}

/// Where lamports that leave a market go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
    /// An address on Solana.
    Above(Root),
    /// An account of this ledger, whose holder signs that it takes them.
    Here(Root),
}

/// Lamports that leave a market, and to whom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payout {
    pub to: To,
    pub fee: u64,
    /// Of the transaction.
    pub salt: Root,
}

/// What a spend that leaves is bound to: what of it leaves, to whom, in which transaction, and what other markets pay in it.
pub fn leave_binding(scope: &Hash, kind: &[u8], of: &[u64], p: &Payout, with: &[Part]) -> Hash {
    let of: Vec<u8> = of.iter().flat_map(|n| n.to_le_bytes()).collect();
    let with: Vec<u8> = with.iter().flat_map(|w| [&bytes(&w.market)[..], &w.gone.to_le_bytes()].concat()).collect();
    let (way, to) = match p.to {
        To::Above(k) => (0u8, k),
        To::Here(k) => (1, k),
    };
    hash32(b"solana-squared.partition-leave/v3", &[scope, kind, &of, &[way], &bytes(&to), &p.fee.to_le_bytes(), &bytes(&p.salt), &with])
}

pub fn pay_binding(scope: &Hash, salt: &Root) -> Hash {
    hash32(b"solana-squared.partition-pay/v2", &[scope, &bytes(salt)])
}

/// What a note of a leg becomes: `pays` of it for `to`, if anybody, and what is left of it, after `out` leaves, for `change`; each with its record, and an
/// empty note for every other place. `None` when it has less. `m` is the owner's fresh randomness.
pub fn becomes(owned: &Owned, out: u64, pays: Option<(&PayTo, u64)>, change: &PayTo, m: &Hash) -> Result<([DrgPool5Note; 3], Vec<NoteRecord>), String> {
    let asset = owned.note.asset_id;
    let left = owned.note.amount.checked_sub(out).and_then(|n| n.checked_sub(pays.map_or(0, |p| p.1))).ok_or("more than the note has")?;
    let of = |i: u8| hash32(b"solana-squared.partition-becomes/v1", &[m, &[i]]);
    let paid = pays.map(|(to, n)| pay_of(to, asset, n, &of(0))).transpose()?;
    let (rest, record) = pay_of(change, asset, left, &of(1))?;
    let empty = |i: u8| DrgPool5Note::standard(asset, 0, rest.owner_root, of(i)[..24].try_into().expect("24 bytes"));
    let mut records = vec![];
    let first = match paid {
        Some((n, r)) => {
            records.push(r);
            n
        }
        None => empty(2),
    };
    // Whether anything is left is told to the owner alone.
    records.push(record);
    Ok(([first, rest, empty(3)], records))
}

/// Notes of legs before they are proved: a split's, or what an order comes to. They are here with whose they are.
#[derive(Clone)]
pub struct Splitting {
    pub scope: Hash,
    /// The leg of each note, and its amount.
    pub of: Vec<(usize, u64)>,
    pub notes: Vec<DrgPool5Note>,
    pub records: Vec<NoteRecord>,
}

impl Splitting {
    /// Notes `of` these legs, each for the address that `to` says of its leg. `seed` is the owner's fresh randomness.
    pub fn new(scope: Hash, of: Vec<(usize, u64)>, to: impl Fn(usize) -> PayTo, seed: &Hash) -> Result<Self, String> {
        let one = |(leg, amount): &(usize, u64)| {
            let m = hash32(b"solana-squared.partition-split-record/v1", &[seed, &scope, &(*leg as u64).to_le_bytes()]);
            pay_of(&to(*leg), leg_asset(&scope, *leg), *amount, &m)
        };
        let (notes, records) = of.iter().map(one).collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
        Ok(Splitting { scope, of, notes, records })
    }
}

/// What the prover on an owner's device is given for one act: a split, spends of notes, or both. It has the owner's keys.
pub struct ClaimJob {
    pub profile: BinZkProfile,
    /// The split's randomness.
    pub seed: Hash,
    pub split: Option<Splitting>,
    pub spends: Vec<Job>,
}

impl ClaimJob {
    pub const TAG: &[u8; 8] = b"SSQCLAM1";

    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        let mut b = Zeroizing::new(Vec::with_capacity(1 << 17));
        b.extend(Self::TAG);
        b.push(PROFILES.iter().position(|p| *p == self.profile)? as u8);
        b.extend(self.seed);
        let legs = self.split.as_ref().map_or(0, |s| s.notes.len());
        if self.split.as_ref().is_some_and(|s| !(1..=MAX_LEGS).contains(&legs) || s.of.len() != legs) {
            return None;
        }
        b.extend(split_pins(legs).as_flattened());
        b.push(legs as u8);
        if let Some(s) = &self.split {
            b.extend(s.scope);
            for ((leg, amount), n) in s.of.iter().zip(&s.notes) {
                b.push(u8::try_from(*leg).ok()?);
                b.extend(amount.to_le_bytes());
                b.extend(n.preimage());
            }
        }
        for j in &self.spends {
            let j = j.to_bytes()?;
            b.extend((j.len() as u64).to_le_bytes());
            b.extend(&j[..]);
        }
        Some(b)
    }

    /// Read [`Self::to_bytes`]: `None` too where the splits' circuits are others than the wallet's.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut b = b.strip_prefix(Self::TAG)?;
        let b = &mut b;
        let (profile, seed) = (*PROFILES.get(usize::from(take::<1>(b)?[0]))?, take(b)?);
        let pins = take::<200>(b)?;
        let legs = usize::from(take::<1>(b)?[0]);
        if legs > MAX_LEGS || pins.as_slice() != split_pins(legs).as_flattened() {
            return None;
        }
        let split = if legs == 0 {
            None
        } else {
            let scope = take(b)?;
            let one = |b: &mut &[u8]| Some(((usize::from(take::<1>(b)?[0]), word(b)?), DrgPool5Note::from_preimage(&take::<POOL5_NOTE_PREIMAGE_LEN>(b)?)?));
            let (of, notes) = (0..legs).map(|_| one(b)).collect::<Option<Vec<_>>>()?.into_iter().unzip();
            Some(Splitting { scope, of, notes, records: vec![] })
        };
        let mut spends = vec![];
        while !b.is_empty() {
            let n = usize::try_from(word(b)?).ok()?;
            let (j, rest) = b.split_at_checked(n)?;
            spends.push(Job::from_bytes(j)?);
            *b = rest;
        }
        Some(ClaimJob { profile, seed, split, spends })
    }
}
