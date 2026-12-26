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
        use std::collections::BTreeMap;
        type Coef = BTreeMap<(usize, usize), i64>;

        fn visit(p: &Prog, legs: &[usize]) -> Option<Coef> {
            match p {
                Prog::Claim { market, leg } => {
                    let key = (usize::from(*market), usize::from(*leg));
                    if key.1 >= *legs.get(key.0)? {
                        return None;
                    }
                    Some(BTreeMap::from([(key, 1)]))
                }
                Prog::Both(a, b) | Prog::Less(a, b) => {
                    let mut left = visit(a, legs)?;
                    let right = visit(b, legs)?;
                    let subtract = matches!(p, Prog::Less(..));

                    for (key, y) in right {
                        let x = left.get(&key).copied().unwrap_or(0);
                        let z = if subtract {
                            x.checked_sub(y)?
                        } else {
                            x.checked_add(y)?
                        };
                        if z == 0 {
                            left.remove(&key);
                        } else {
                            left.insert(key, z);
                        }
                    }
                    Some(left)
                }
                Prog::Times(n, a) => {
                    let mut row = visit(a, legs)?;
                    if *n == 0 {
                        row.clear();
                    } else if *n != 1 {
                        for v in row.values_mut() {
                            *v = v.checked_mul(i64::from(*n))?;
                        }
                    }
                    Some(row)
                }
            }
        }

        let sparse = visit(self, legs)?;
        let mut out: Vec<Vec<i64>> =
            legs.iter().map(|&k| vec![0; k]).collect();
        for ((m, i), n) in sparse {
            out[m][i] = n;
        }
        Some(out)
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

/// The public portfolio supplies its own sizes through the coefficients.
#[cfg(feature = "full")]
fn portfolio_salt(binding: &[u8]) -> super::polytope_margin::bands::Salt {
    let mut rng = dsig_field::rng::XofRng::bound([0; 32], b"SSQ/MARGIN/PUBLIC-SALT/v1", &[binding], &[]);
    [rng.next_u64(), rng.next_u64()]
}

/// The receiver recomputes the registered commitment from the public portfolio
/// and its binding. This keeps the existing wire representation.
#[cfg(feature = "full")]
#[derive(Clone, Debug)]
pub struct BandsCoverProof {
    pub sets: u64,
    pub binding: Vec<u8>,
    pub proof: dsig_slab::slab_circuit::SlabCircuitProof,
}

/// Cross-market collateral cover proof for a portfolio alongside separable per-market `cover[m]`.
#[cfg(feature = "full")]
#[derive(Clone, Debug)]
pub enum CoverProof {
    /// Separable per-market whole-set cover (`Plan::cover[m]`), zero cross-market netting.
    Separable(Vec<u64>),
    /// Cross-market polytope margin certificate (`PolytopeMarginCert`), with an accompanying
    /// `bands4.slbc` ZK proof whenever the portfolio's short band exposures fit the 4-band kernel.
    Polytope {
        posted: u64,
        cert: super::polytope_margin::PolytopeMarginCert,
        bands_proof: Option<BandsCoverProof>,
    },
}

/// Portfolio collateral plan paired with its accepted [`CoverProof`].
#[cfg(feature = "full")]
#[derive(Clone, Debug)]
pub struct CoveredPlan {
    /// Total required collateral in lamports/atoms under `proof`.
    pub posted: u64,
    /// Separable baseline collateral (`sum_m cover[m] * q_m`) for comparison.
    pub separable_collateral: u64,
    pub proof: CoverProof,
}

/// Canonical domain binding for a portfolio's `bands4.slbc` proof over `markets` and `salt`.
#[cfg(feature = "full")]
pub fn bands_binding(markets: &[Root], salt: &Root) -> Vec<u8> {
    let mut out = Vec::with_capacity((markets.len() + 1) * 32);
    for w in salt {
        out.extend_from_slice(&w.to_le_bytes());
    }
    for m in markets {
        for w in m {
            out.extend_from_slice(&w.to_le_bytes());
        }
    }
    out
}

/// Extract per-market short exposure sizes (up to `BANDS = 4` markets) when all markets share
/// a positive set payout `q` and every market's worst short fits within `sets = posted / q`.
#[cfg(feature = "full")]
fn band_sizes_for_cover(
    markets: &[super::polytope_margin::Terms],
    coef: &[Vec<i64>],
    posted: u64,
) -> Option<(u64, [u64; super::polytope_margin::bands::BANDS])> {
    use super::polytope_margin::bands::BANDS;
    if markets.is_empty() || markets.len() > BANDS || markets.len() != coef.len() {
        return None;
    }
    let q = markets[0].q();
    if q == 0 || markets.iter().any(|m| m.q() != q) {
        return None;
    }
    let sets = posted / q;
    let mut sizes = [0u64; BANDS];
    for (i, c) in coef.iter().enumerate() {
        let short_sets = c.iter().map(|n| n.min(&0).unsigned_abs()).max().unwrap_or(0);
        if short_sets > sets {
            return None;
        }
        sizes[i] = short_sets;
    }
    Some((sets, sizes))
}

/// Verify a [`CoverProof`] directly against explicit `markets` and per-market leg coefficients `coef`.
/// Returns the verified required collateral (in lamports/atoms) on acceptance.
#[cfg(feature = "full")]
pub fn verify_coef_cover(
    markets: &[super::polytope_margin::Terms],
    coef: &[Vec<i64>],
    prompt: bool,
    cover: &CoverProof,
    profile: dsig_binfield::BinZkProfile,
) -> Result<u64, String> {
    use super::polytope_margin::{Book, bands};
    if markets.is_empty() || markets.len() > MOST_MARKETS || markets.len() != coef.len() {
        return Err("portfolio market count mismatch".into());
    }
    match cover {
        CoverProof::Separable(covers) => {
            if covers.len() != markets.len() {
                return Err("separable cover length mismatch".into());
            }
            let mut total = 0u64;
            for ((m, c), &cov) in markets.iter().zip(coef).zip(covers) {
                if m.legs() != c.len() {
                    return Err("portfolio leg count mismatch".into());
                }
                let needed = c.iter().map(|n| n.min(&0).unsigned_abs()).max().unwrap_or(0);
                if cov < needed {
                    return Err("separable cover below short exposure".into());
                }
                let cost = cov.checked_mul(m.q()).ok_or("collateral overflow")?;
                total = total.checked_add(cost).ok_or("collateral overflow")?;
            }
            Ok(total)
        }
        CoverProof::Polytope { posted, cert, bands_proof } => {
            let book = Book::new(markets.to_vec(), coef.to_vec(), prompt).ok_or("invalid polytope book")?;
            book.check(*posted, cert).map_err(|e| format!("polytope margin cert refused: {e}"))?;
            if let Some(bp) = bands_proof {
                let (sets, sizes) = band_sizes_for_cover(markets, coef, *posted)
                    .ok_or("portfolio cannot use a four-band proof")?;
                if bp.sets != sets {
                    return Err("band set count disagrees with posted collateral".into());
                }
                let registered = bands::commit(&sizes, &portfolio_salt(&bp.binding))?;
                bands::verify(sets, &registered, &bp.binding, profile, &bp.proof)
                    .map_err(|e| format!("bands4.slbc proof refused: {e}"))?;
            }
            Ok(*posted)
        }
    }
}

/// Solve a cross-market [`PolytopeMarginCert`] for explicit `coef` and prove `bands4.slbc` whenever
/// the portfolio's exposures fit the 4-band kernel.
#[cfg(feature = "full")]
pub fn prove_coef_polytope_cover(
    markets: &[super::polytope_margin::Terms],
    coef: &[Vec<i64>],
    prompt: bool,
    binding: &[u8],
    profile: dsig_binfield::BinZkProfile,
    rng: &mut dsig_field::rng::XofRng,
) -> Result<CoveredPlan, String> {
    use super::polytope_margin::{Book, bands};
    if markets.is_empty() || markets.len() > MOST_MARKETS || markets.len() != coef.len() {
        return Err("portfolio market count mismatch".into());
    }
    let separable_collateral = markets
        .iter()
        .zip(coef)
        .try_fold(0u64, |acc, (m, c)| {
            let needed = c.iter().map(|n| n.min(&0).unsigned_abs()).max().unwrap_or(0);
            acc.checked_add(needed.checked_mul(m.q())?)
        })
        .ok_or("separable collateral overflow")?;
    let book = Book::new(markets.to_vec(), coef.to_vec(), prompt).ok_or("invalid polytope book")?;
    let (posted, cert) = book.solve().map_err(|e| format!("polytope margin solve failed: {e}"))?;
    let bands_proof = if let Some((sets, sizes)) = band_sizes_for_cover(markets, coef, posted) {
        let (_, proof) = bands::prove(sets, &sizes, &portfolio_salt(binding), binding, profile, rng)?;
        Some(BandsCoverProof { sets, binding: binding.to_vec(), proof })
    } else {
        None
    };
    let proof = CoverProof::Polytope { posted, cert, bands_proof };
    verify_coef_cover(markets, coef, prompt, &proof, profile)?;
    Ok(CoveredPlan { posted, separable_collateral, proof })
}

#[cfg(feature = "full")]
impl Prog {
    /// Solve the tight cross-market [`super::polytope_margin::PolytopeMarginCert`] for this program.
    pub fn plan_polytope(
        &self,
        markets: &[super::polytope_margin::Terms],
        prompt: bool,
    ) -> Result<(u64, super::polytope_margin::PolytopeMarginCert), &'static str> {
        let legs: Vec<usize> = markets.iter().map(super::polytope_margin::Terms::legs).collect();
        let coef = self.coef(&legs).ok_or("program does not fit markets")?;
        let book = super::polytope_margin::Book::new(markets.to_vec(), coef, prompt).ok_or("invalid polytope book")?;
        book.solve()
    }

    /// Build a [`CoveredPlan`] carrying a verified [`super::polytope_margin::PolytopeMarginCert`]
    /// and (when applicable) a live `bands4.slbc` ZK proof via [`super::polytope_margin::bands::prove`].
    pub fn prove_polytope_cover(
        &self,
        markets: &[super::polytope_margin::Terms],
        prompt: bool,
        binding: &[u8],
        profile: dsig_binfield::BinZkProfile,
        rng: &mut dsig_field::rng::XofRng,
    ) -> Result<CoveredPlan, String> {
        let legs: Vec<usize> = markets.iter().map(super::polytope_margin::Terms::legs).collect();
        let coef = self.coef(&legs).ok_or("program does not fit markets")?;
        prove_coef_polytope_cover(markets, &coef, prompt, binding, profile, rng)
    }

    /// Accept either separable `cover[m]` or a verified `PolytopeMarginCert` (+ optional `bands4.slbc` proof).
    pub fn verify_cover(
        &self,
        markets: &[super::polytope_margin::Terms],
        prompt: bool,
        cover: &CoverProof,
        profile: dsig_binfield::BinZkProfile,
    ) -> Result<u64, String> {
        let legs: Vec<usize> = markets.iter().map(super::polytope_margin::Terms::legs).collect();
        let coef = self.coef(&legs).ok_or("program does not fit markets")?;
        verify_coef_cover(markets, &coef, prompt, cover, profile)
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

    #[cfg(feature = "full")]
    #[test]
    fn polytope_margin_cover_beats_separable_and_proves_bands4() {
        use super::super::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
        use super::super::partition_key::Basis;
        use super::super::polytope_margin::{PolytopeMarginCert, Terms};
        use dsig_binfield::BinZkProfile;
        use dsig_field::rng::XofRng;

        let eth = Feed::Evm { chain: 1, account: [7; 20], slot: [3; 32] };
        let rule = Rule::Path(Path { feed: eth, read: Read::Whole(Bits::word(0)), window: Window { start: 100, every: 1, count: 3 }, stat: Stat::Last });
        let markets: Vec<Terms> = (0..4)
            .map(|m| Terms::new(&Basis::Ranges { cuts: vec![1000 + 100 * m, 1100 + 100 * m] }, 100, &rule, vec![100, 0, 0]).unwrap())
            .collect();
        let all = Prog::Both(Box::new(Prog::Both(claim(0, 1), claim(1, 1))), Box::new(Prog::Both(claim(2, 1), claim(3, 1))));
        let short_four_bands = Prog::Less(Box::new(Prog::Times(0, claim(0, 1))), Box::new(all));

        let sep = short_four_bands.plan(&[3; 4]).unwrap();
        assert_eq!(short_four_bands.verify_cover(&markets, true, &CoverProof::Separable(sep.cover.clone()), BinZkProfile::Everyday80).unwrap(), 400);

        let binding = bands_binding(&[[1; 4], [2; 4], [3; 4], [4; 4]], &[9; 4]);
        let mut rng = XofRng::from_seed([0x29; 32]);
        let covered = short_four_bands.prove_polytope_cover(&markets, true, &binding, BinZkProfile::Everyday80, &mut rng).unwrap();
        assert_eq!(covered.separable_collateral, 400);
        assert_eq!(covered.posted, 100);
        let CoverProof::Polytope { posted, ref cert, ref bands_proof } = covered.proof else { unreachable!() };
        assert_eq!(PolytopeMarginCert::from_bytes(&cert.to_bytes()), Some(cert.clone()));
        let bp = bands_proof.as_ref().expect("4-band portfolio proves bands4.slbc");
        assert_eq!(bp.sets, 1);
        assert_eq!(short_four_bands.verify_cover(&markets, true, &covered.proof, BinZkProfile::Everyday80).unwrap(), 100);

        // A genuine proof for an empty sale at the identical set count and binding
        // must fail even when paired with the original valid margin certificate.
        let mut empty = bp.clone();
        let (_, proof) = super::super::polytope_margin::bands::prove(
            1, &[0; 4], &portfolio_salt(&binding), &binding, BinZkProfile::Everyday80, &mut rng,
        ).unwrap();
        empty.proof = proof;
        let wrong_sale = CoverProof::Polytope { posted, cert: cert.clone(), bands_proof: Some(empty) };
        assert!(short_four_bands.verify_cover(&markets, true, &wrong_sale, BinZkProfile::Everyday80).is_err());

        // Under-posting or wrong binding on bands4.slbc is refused.
        assert!(short_four_bands.verify_cover(&markets, true, &CoverProof::Polytope { posted: posted - 1, cert: cert.clone(), bands_proof: None }, BinZkProfile::Everyday80).is_err());
        let mut bad_bp = bp.clone();
        bad_bp.binding[0] ^= 1;
        assert!(short_four_bands.verify_cover(&markets, true, &CoverProof::Polytope { posted, cert: cert.clone(), bands_proof: Some(bad_bp) }, BinZkProfile::Everyday80).is_err());
    }
}
