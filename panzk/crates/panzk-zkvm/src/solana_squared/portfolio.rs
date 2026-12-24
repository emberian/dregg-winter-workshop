// SPDX-License-Identifier: AGPL-3.0-or-later
//! Programs over the claims of several markets (Lean `PanZk.Zkvm.MarketPortfolio`): a spread, a basket, a leg of one market against a leg of another.
//!
//! A [`Prog`] is what somebody wants to be paid, and may be below nothing. It is held as notes alone ([`Plan`]): under each market lie just as many whole sets as its shortest leg needs, so
//! what a program can lose is there from the start, and it owes nothing at any outcome (Lean `held_worth`, `never_below`). It is opened by one transaction that splits sets in all its markets
//! ([`salt`]), and settled by one that redeems its notes in all of them for one payee ([`Part`]): the ledger does all of a transaction or none of it (Lean `opened_at_cost`,
//! `portfolio_settles`).
//!
//! A leg on condition of another market is a claim of a joint market, whose rule is [`super::market_rule::Rule::Joint`] of the two (Lean `conditional_leg_pays`).
//!
//! It needs hashes alone, so a wallet includes this file.

use super::shielded_note::words;
use super::step::Root;
use crate::bushel_host::digest50;

/// Markets of a program, which are legs of one transaction.
pub const MOST_MARKETS: usize = 8;

/// What one market pays out in a transaction in which several do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    pub market: Root,
    pub gone: u64,
}

/// The salt of a transaction that does several markets' moves, whose own salts are `each`: whoever signs it signs all of them.
pub fn salt(each: &[Root]) -> Root {
    let all: Vec<u8> = each.iter().flatten().flat_map(|w| w.to_le_bytes()).collect();
    words(&digest50(b"solana-squared.portfolio/v1", &[&all])[..32].try_into().expect("32 bytes"))
}

/// What somebody wants to be paid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Prog {
    /// One claim on a leg of a market.
    Claim { market: u16, leg: u16 },
    Both(Box<Prog>, Box<Prog>),
    /// The one, less the other.
    Less(Box<Prog>, Box<Prog>),
    Times(u32, Box<Prog>),
}

/// How a program is held.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    /// Whole sets under the program, a number a market (Lean `cover`).
    pub cover: Vec<u64>,
    /// Notes of each leg of each market (Lean `held`).
    pub held: Vec<Vec<u64>>,
}

impl Prog {
    /// How many of each claim there are in it, in markets of `legs` legs (Lean `coef`). `None` for a claim that is none of theirs, or too many.
    pub fn coef(&self, legs: &[usize]) -> Option<Vec<Vec<i64>>> {
        let zip = |a: Vec<Vec<i64>>, b: Vec<Vec<i64>>, f: fn(i64, i64) -> Option<i64>| -> Option<Vec<Vec<i64>>> {
            a.iter().zip(&b).map(|(a, b)| a.iter().zip(b).map(|(x, y)| f(*x, *y)).collect()).collect()
        };
        match self {
            Prog::Claim { market, leg } => {
                let mut all: Vec<Vec<i64>> = legs.iter().map(|n| vec![0; *n]).collect();
                *all.get_mut(usize::from(*market))?.get_mut(usize::from(*leg))? = 1;
                Some(all)
            }
            Prog::Both(a, b) => zip(a.coef(legs)?, b.coef(legs)?, i64::checked_add),
            Prog::Less(a, b) => zip(a.coef(legs)?, b.coef(legs)?, i64::checked_sub),
            Prog::Times(n, a) => a.coef(legs)?.into_iter().map(|m| m.into_iter().map(|x| x.checked_mul(i64::from(*n))).collect()).collect(),
        }
    }

    /// What it pays where the legs of the markets pay `pays` (Lean `Prog.worth`, `worth_by_leg`).
    pub fn worth(&self, pays: &[Vec<u64>]) -> Option<i128> {
        let legs: Vec<usize> = pays.iter().map(Vec::len).collect();
        self.coef(&legs)?.iter().flatten().zip(pays.iter().flatten()).try_fold(0i128, |s, (n, p)| s.checked_add(i128::from(*n) * i128::from(*p)))
    }

    pub fn plan(&self, legs: &[usize]) -> Option<Plan> {
        if legs.is_empty() || legs.len() > MOST_MARKETS {
            return None;
        }
        let coef = self.coef(legs)?;
        let cover: Vec<u64> = coef.iter().map(|m| m.iter().map(|n| n.min(&0).unsigned_abs()).max().unwrap_or(0)).collect();
        let held = coef.iter().zip(&cover).map(|(m, c)| m.iter().map(|n| u64::try_from(i128::from(*n) + i128::from(*c)).ok()).collect()).collect::<Option<_>>()?;
        Some(Plan { cover, held })
    }
}

impl Plan {
    /// The sets to split in each market for every note to be there, and how many of each leg are over, to sell.
    pub fn opens(&self) -> Vec<(u64, Vec<u64>)> {
        self.held.iter().map(|m| {
            let sets = m.iter().copied().max().unwrap_or(0);
            (sets, m.iter().map(|n| sets - n).collect())
        }).collect()
    }

    /// What its notes are paid where the legs pay `pays` (Lean `held_worth`).
    pub fn worth(&self, pays: &[Vec<u64>]) -> u128 {
        self.held.iter().flatten().zip(pays.iter().flatten()).map(|(n, p)| u128::from(*n) * u128::from(*p)).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claim(market: u16, leg: u16) -> Box<Prog> {
        Box::new(Prog::Claim { market, leg })
    }

    /// Lean `spread_table`, `spread_pays`; and at every outcome the notes are worth the program and the sets under it.
    #[test]
    fn a_program_is_its_notes() {
        let spread = Prog::Times(2, Box::new(Prog::Less(claim(0, 1), claim(1, 0))));
        let plan = spread.plan(&[2, 2]).unwrap();
        assert_eq!(plan, Plan { cover: vec![0, 2], held: vec![vec![0, 2], vec![0, 2]] });
        assert_eq!(plan.opens(), [(2, vec![2, 0]), (2, vec![2, 0])]);
        let (yes, no) = (vec![0, 10], vec![10, 0]);
        for (pays, worth, notes) in [([yes.clone(), yes.clone()], 20, 40), ([yes, no.clone()], 0, 20), ([no.clone(), no], -20, 0)] {
            assert_eq!((spread.worth(&pays), plan.worth(&pays)), (Some(worth), notes));
        }
        // A butterfly in one market and a leg of another against two of its cells.
        let fly = Prog::Less(Box::new(Prog::Both(claim(0, 1), claim(0, 3))), Box::new(Prog::Times(2, claim(0, 2))));
        let p = Prog::Both(Box::new(Prog::Times(3, Box::new(fly))), Box::new(Prog::Less(claim(1, 0), Box::new(Prog::Both(claim(1, 1), claim(1, 2))))));
        let plan = p.plan(&[5, 3]).unwrap();
        let (q0, q1) = (100u64, 7u64);
        for a in 0..=q0 {
            for b in 0..3 {
                // Any parts of a set that add up, not cells alone.
                let pays = [vec![0, a / 2, q0 - a, a - a / 2, 0], (0..3).map(|i| if i == b { q1 } else { 0 }).collect()];
                let under = u128::from(plan.cover[0] * q0 + plan.cover[1] * q1);
                assert_eq!(i128::try_from(plan.worth(&pays)).unwrap(), p.worth(&pays).unwrap() + i128::try_from(under).unwrap());
            }
        }
        assert!(claim(2, 0).plan(&[2, 2]).is_none() && claim(0, 2).plan(&[2, 2]).is_none() && claim(0, 0).plan(&[2; 9]).is_none());
    }
}
