// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets of claims that add up, as a node keeps them ([`partition_market`]): a loan nobody can be liquidated of, a value cut in tranches, ranges of a
//! number, a forecast in smooth bumps. Each is an account of the ledger. Whoever pays for a set has a note of each leg, to keep or to pay on; the legs
//! together are always worth what the set cost.
//!
//! **What a node sees** is how many sets there are and the notes' commitments. A split comes with a proof that its notes are what was paid for, and with
//! records that their owners alone read. It is paid from an account in the open, or from a note of the shielded account.
//!
//! **The number** of every market here is a price of the network's concentrated pool over some batches of the ledger ([`outcomes`]). It is read under the ledger's own roots, and the first
//! batch in which it is known settles the market ([`Work::settle_claims`]): every node makes and checks the same, and nobody signs or sends anything for it. A market can be on condition of
//! another question about the price ([`Given`]). One whose number nobody could show ends at `deadline`, and each leg is paid an even part.
//!
//! **Several markets at once**: sets of several are split for one payer, and notes of several redeemed for one payee, in one transaction that does all or nothing
//! ([`panzk_zkvm::solana_squared::portfolio`]).
//!
//! **The legs trade** in a hall of the market's own account ([`partition_hall`]). A batch of it is resolved with all its orders, by itself, in the first batch of
//! the ledger after its window ([`Work::clear_claims`]), and what nobody would have of a leg is burned when there is an outcome ([`Work::burn_claims`]).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::SlabCircuitProof;
use dsig_solana_wire::ledger_run::Crossing;
use panzk_unimodular_clearing::account::{Deposit, Resolution, Stage};
use panzk_unimodular_clearing::bind::Terms as Opened;
use panzk_unimodular_clearing::ticket::{self, Ticket};
use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticLeg, AutopoieticMove, lp_kind, lp_sub_asset};
use panzk_zkvm::solana_squared::step::{Moves, StepRightsBook, claims::Claim};
use panzk_zkvm::solana_squared::evidence::{PolytopeEscrow, Proof, VkDesc};
use panzk_zkvm::solana_squared::bounty::{Contract, KernelPayout, Terms as ContractTerms};
use panzk_zkvm::solana_squared::canonical_markets;
use panzk_zkvm::solana_squared::market_evidence::{Seen, Shown};
use panzk_zkvm::solana_squared::market_rule::Feed;
use panzk_zkvm::solana_squared::partition_hall::{self, take_salt};
use panzk_zkvm::solana_squared::partition_market::{Basis, HallTerms, Market, MarketKey, Move, Outcome, Payout, Redeemed, To, spend_salt, split_salt};
use panzk_zkvm::solana_squared::polytope_margin::{self, PolytopeMarginCert, Settlement};
use panzk_zkvm::solana_squared::polytope_margin::settlement::{Cover, Destination, Pays, Plan, Position, Release, Side, half};
use panzk_zkvm::solana_squared::portfolio::{self, BandsCoverProof, CoverProof, Part};
use panzk_zkvm::solana_squared::scoring_dealer::{
    DealerKey, DealerMove, NurbsSpec, ScoringDealerLeg, ScoringDealerState, dealer_commitment, quote_bearer_fill,
    even_failure_state_q62, identity_states_q62, nurbs_states_q62, prices_of, state_inventory, project_and_certify_hull_prices,
    read_dealer_state, subsidy_of, write_dealer_state, Q62_ONE, MAX_DEALER_LEGS, MAX_DEALER_STATES,
};
use panzk_zkvm::solana_squared::shielded_amm::{Hash, NoteRecord, Opening, Spend};
use panzk_zkvm::solana_squared::shielded_note::pay_binding;
use panzk_zkvm::solana_squared::step::claims::{key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Auth, LIMIT, Ledger, Root, Transaction, home_of, narrow, short, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{Env, Work, address_of, dec, fresh, leg, signed, unhex, vk_account, why};
use crate::chains::{self, Anchor, Followed, Pins, Refused};
use crate::cohort_feeds;
use crate::config::decode_hex_exact;
use crate::outcomes::{self, Asks, Given, Reads, Watch};
use crate::core::venue_modes::ProofMode;
use crate::markets::{Markets, MarketsEnv, NotePays, not_in, would_fill};
use crate::wire::{BatchNotes, BinReader, BinWriter, ShieldedRecordWire};

#[path = "claims_finality.rs"]
pub(crate) mod finality;

/// Markets of a network at once.
const MOST_MARKETS: usize = 64;
/// A market's history, in bytes.
const MOST: usize = 64 << 20;
/// What one token is, in base units, and one SOL in lamports.
const TOKEN: u128 = 1_000_000;
const SOL: u128 = 1_000_000_000;
/// Slots in which a batch of a hall takes orders, and those after in which it can be resolved. The ledger does so in the first of them, so what is late is an order that waited when its market
/// came to its outcome: it goes back to its owner.
const OPEN: u64 = 3;
const CLEAR: u64 = 10;

// --- What a market is ---

/// [`Basis`], as a configuration has it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Shape {
    Ranges { cuts: Vec<u64> },
    Tranches { attach: Vec<u64> },
    /// A loan on the lamports of a set, `unit` of which are worth the number.
    Loan { unit: u64, owed: Vec<u64> },
    Forecast { cells: u32, width: u64, degree: u32 },
    /// A forecast whose bumps are not evenly apart.
    Curve { degree: u32, knots: Vec<u64>, step: u64 },
}

impl Shape {
    fn basis(&self) -> Basis {
        match self.clone() {
            Shape::Ranges { cuts } => Basis::Ranges { cuts },
            Shape::Tranches { attach } => Basis::Tranches { attach },
            Shape::Loan { unit, owed } => Basis::Waterfall { unit, owed },
            Shape::Forecast { cells, width, degree } => Basis::Spline { cells, width, degree },
            Shape::Curve { degree, knots, step } => Basis::Knots { degree, knots, step },
        }
    }

    /// Back, of a basis that a configuration has.
    pub fn of(b: &Basis) -> Option<Self> {
        Some(match b.clone() {
            Basis::Ranges { cuts } => Shape::Ranges { cuts },
            Basis::Tranches { attach } => Shape::Tranches { attach },
            Basis::Waterfall { unit, owed } => Shape::Loan { unit, owed },
            Basis::Spline { cells, width, degree } => Shape::Forecast { cells, width, degree },
            Basis::Knots { degree, knots, step } => Shape::Curve { degree, knots, step },
            Basis::Escrow => return None,
        })
    }
}

fn default_kappa_bps() -> u64 {
    12
}

fn default_kappa_prime_bps() -> u64 {
    18
}

/// Optional keyless Q62 Hull `ScoringDealer` seeded on a claims market (zero operator signing key).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DealerConfig {
    /// Base-2 LMSR liquidity depth parameter `b` (`0 < b <= 2^62`).
    pub b: u64,
    /// Founding subsidy cash seed in lamports (must cover `subsidy_of(b, M)`).
    pub subsidy: u64,
    /// Wash-invariant directional dispersion fee `κ` (bps).
    #[serde(default = "default_kappa_bps")]
    pub kappa_bps: u64,
    /// Strand residual span fee `κ'` (bps).
    #[serde(default = "default_kappa_prime_bps")]
    pub kappa_prime_bps: u64,
}

impl DealerConfig {
    /// Construct a solvent keyless `DealerConfig` whose founding subsidy equals the exact
    /// worst-case Q62 hull bound `subsidy_of(b, M)` for `basis`.
    pub fn for_basis(basis: &Basis, b: u64) -> Option<Self> {
        let (states, _, _) = basis_dealer_states(basis).ok()?;
        let subsidy = subsidy_of(b, states.len()).ok()?;
        Some(DealerConfig { b, subsidy, kappa_bps: default_kappa_bps(), kappa_prime_bps: default_kappa_prime_bps() })
    }
}

/// A market, but for its address.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimsConfig {
    pub name: String,
    pub reads: Reads,
    pub shape: Shape,
    /// One a leg.
    pub legs: Vec<String>,
    /// Lamports of a set.
    pub q: u64,
    /// When the price is looked at, and what is asked of it.
    pub watch: Watch,
    /// Of a market on condition: the last leg is for when the condition fails, and the others are of `shape`, which has ranges.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub given: Option<Given>,
    /// Another rule than on the pool's price, in the bytes that the market's key has it in ([`outcomes::own`]). `watch` is then when it looks at the ledger, and `reads` says nothing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rule_hex: Option<String>,
    /// Optional keyless Q62 hull-projected `ScoringDealer` seeded at market creation (zero house signing key).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dealer: Option<DealerConfig>,
    pub deadline: u64,
}

impl ClaimsConfig {
    /// Those that a network begins with, at the pool's price: lamports for tokens.
    pub fn standard(price: [u64; 2]) -> Vec<Self> {
        let [l, t] = price.map(u128::from);
        let sol = (SOL * t / l.max(1)) as u64;
        let token = (TOKEN * l / t.max(1)) as u64;
        let part = |n: u64, percent: u64| n / 100 * percent;
        let near = |n: &u64| format!("Around {}.{:02}", n / 1_000_000, n % 1_000_000 / 10_000);
        // One batch, or eight in a row or some apart.
        let at = |from| Watch { from, every: 1, count: 1, asks: Asks::Last };
        let over = |from, every, count, asks| Watch { from, every, count, asks };
        // At no price at all there is no curve about it, and the network begins without that market.
        let curve = canonical_markets::curve_about(sol).and_then(|(basis, about)| {
            let dealer = DealerConfig::for_basis(&basis, 100_000_000);
            Some(ClaimsConfig {
                name: "A forecast of the price".into(),
                reads: Reads::TokensForSol,
                shape: Shape::of(&basis)?,
                legs: about.iter().map(near).collect(),
                q: canonical_markets::SET,
                watch: at(100),
                given: None,
                rule_hex: None,
                dealer,
                deadline: 4_000,
            })
        });
        let ranges_cuts = [90, 98, 102, 110].map(|p| part(sol, p)).to_vec();
        let ranges_dealer = DealerConfig::for_basis(&Basis::Ranges { cuts: ranges_cuts.clone() }, 100_000_000);
        let mut all = vec![
            ClaimsConfig {
                name: "A loan on SOL".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Loan { unit: SOL as u64, owed: vec![part(sol, 6), part(sol, 8)] },
                legs: vec!["First lender".into(), "Second lender".into(), "Borrower".into()],
                q: 100_000_000,
                // The mean of eight batches: whoever moves the pool for one of them moves the loan by an eighth of that.
                watch: over(50, 1, 8, Asks::Mean),
                given: None,
                rule_hex: None,
                dealer: None,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "A token's price in tranches".into(),
                reads: Reads::LamportsForToken,
                shape: Shape::Tranches { attach: vec![part(token, 80), part(token, 110)] },
                legs: vec!["Senior".into(), "Mezzanine".into(), "Junior".into()],
                q: 2 * part(token, 100),
                watch: over(50, 1, 8, Asks::Mean),
                given: None,
                rule_hex: None,
                dealer: None,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "Where the price ends".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Ranges { cuts: ranges_cuts },
                legs: ["Down over 10%", "Down 2 to 10%", "Within 2%", "Up 2 to 10%", "Up over 10%"].map(String::from).to_vec(),
                q: 100_000_000,
                watch: at(30),
                given: None,
                rule_hex: None,
                dealer: ranges_dealer,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "Whether SOL falls by a tenth".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Ranges { cuts: vec![1] },
                legs: vec!["It does not".into(), "It does".into()],
                q: 100_000_000,
                watch: over(10, 5, 40, Asks::Touches { up: false, level: part(sol, 90) }),
                given: None,
                rule_hex: None,
                dealer: None,
                deadline: 2_000,
            },
            ClaimsConfig {
                name: "Where it ends if SOL rises by 5%".into(),
                reads: Reads::TokensForSol,
                shape: Shape::Ranges { cuts: vec![part(sol, 102), part(sol, 110)] },
                legs: ["Back under 2%", "Up 2 to 10%", "Up over 10%", "It did not rise so far"].map(String::from).to_vec(),
                q: 100_000_000,
                watch: at(160),
                given: Some(Given { watch: over(10, 5, 30, Asks::Touches { up: true, level: part(sol, 105) }), cuts: vec![1], row: 1 }),
                rule_hex: None,
                dealer: None,
                deadline: 2_000,
            },
        ];
        all.extend(curve);
        all
    }

    /// The first slot whose price it asks for, and the last.
    pub fn asks(&self) -> (u64, u64) {
        let all = [Some(&self.watch), self.given.as_ref().map(|g| &g.watch)];
        let all = || all.iter().flatten();
        (all().map(|w| w.from).min().unwrap_or(0), all().map(|w| w.end()).max().unwrap_or(0))
    }

    /// What the market is under, whose number is of the pool at `pool`, in a network that follows the chains of `pins`.
    pub fn key(&self, pool: Root, pins: &Pins) -> Result<MarketKey, String> {
        let (basis, rule) = match (&self.given, &self.shape) {
            (None, s) if let Some(r) = &self.rule_hex => (s.basis(), outcomes::own(&unhex("rule_hex", r)?, &self.watch, pins)?),
            (Some(_), _) if self.rule_hex.is_some() => return Err("a rule has its condition in it".into()),
            (None, s) => (s.basis(), outcomes::pool_rule(self.reads, &self.watch, None, pool, pins.fixed_clmm)?),
            // The rule gives a cell already, and the basis pays the leg of its number.
            (Some(g), Shape::Ranges { cuts }) => (Basis::Ranges { cuts: (1..=cuts.len() as u64 + 1).collect() }, outcomes::pool_rule(self.reads, &self.watch, Some((g, cuts)), pool, pins.fixed_clmm)?),
            (Some(_), _) => return Err("a market on condition has ranges".into()),
        };
        let (first, last) = self.asks();
        // A leg's price is so many hundredths of a set, and never over a hundred: whoever goes to one more has it at any price.
        let hall = HallTerms { lot: 1, level: (self.q / 100).max(1), levels: 102, start: 0, open: OPEN, clear: CLEAR };
        let k = MarketKey { basis, q: self.q, rule, opens: first, deadline: self.deadline, epoch_slots: 1_000, hall: Some(hall) };
        let named = self.legs.len() == k.basis.legs() && self.legs.iter().chain([&self.name]).all(|n| (1..=48).contains(&n.len()));
        if k.sound() && partition_hall::market(&k).is_some() && last.saturating_add(1) < self.deadline && named { Ok(k) } else { Err("not a market of claims".into()) }
    }

    /// Where the market number `i` of a new network is.
    pub fn address(i: usize) -> Root {
        key_of(&[0xe1 + i as u8; 32])
    }
}

/// Derive explicit Q62 state payoff rows, optional NURBS spec, and sample domain grid for any claims [`Basis`].
pub fn basis_dealer_states(basis: &Basis) -> Result<(Vec<Vec<u64>>, Option<NurbsSpec>, Vec<i64>), String> {
    match basis {
        Basis::Knots { degree, knots, step } => {
            if *step == 0 || *degree > 3 {
                return Err("unsupported knot spline degree or step for scoring dealer".into());
            }
            let knots_i64: Vec<i64> = knots.iter().map(|&k| i64::try_from(k).map_err(|_| "knot out of i64".to_string())).collect::<Result<_, _>>()?;
            let spec = NurbsSpec::uniform_bspline(*degree, knots_i64);
            if !spec.sound() {
                return Err("unsound NURBS knot vector".into());
            }
            let d = *degree as usize;
            let lo = spec.knots[d];
            let hi = spec.knots[spec.legs()];
            let step_i64 = i64::try_from(*step).map_err(|_| "step out of i64")?;
            let count = (hi - lo) / step_i64;
            if count >= 256 {
                return Err("more than 256 distinct spline outcomes".into());
            }
            let sample_states: Vec<i64> = (0..=count)
                .map(|i| (i128::from(lo) + i128::from(i) * i128::from(step_i64)) as i64)
                .collect();
            let states = nurbs_states_q62(&spec, &sample_states, true).map_err(|e| format!("nurbs states: {e:?}"))?;
            Ok((states, Some(spec), sample_states))
        }
        // Uniform splines clip their end cells differently from clamped NURBS.
        // Use the categorical envelope for these and other non-knot bases.
        _ => {
            let k = basis.legs();
            if !(2..=MAX_DEALER_LEGS).contains(&k) {
                return Err("unsupported dealer leg count".into());
            }
            let mut states = identity_states_q62(k);
            states.push(even_failure_state_q62(k));
            Ok((states, None, vec![]))
        }
    }
}

/// All distinct integer price intervals of a waterfall, or every integer
/// sample of a clipped forecast. A large domain keeps the categorical
/// envelope: using a truncated prefix would omit possible payouts.
fn finite_prices(basis: &Basis, q: u64) -> Option<Vec<u64>> {
    let cap = MAX_DEALER_STATES - 1; // leave a row for failure
    match basis {
        Basis::Spline { cells, width, .. } => {
            let end = u64::from(*cells).checked_mul(*width)?;
            (end < cap as u64).then(|| (0..=end).collect())
        }
        Basis::Waterfall { unit, owed } => {
            if q == 0 || !basis.sound(q) { return None; }
            let mut prices = vec![0];
            loop {
                let x = *prices.last()?;
                // ceil(debt / x) first drops below n at ceil(debt / (n-1)).
                let next = owed.iter().filter_map(|d| {
                    let debt = d * unit;
                    if debt == 0 { return None; }
                    let n = if x == 0 { q } else { debt.div_ceil(x).min(q) };
                    (n > 1).then(|| debt.div_ceil(n - 1))
                }).min();
                let Some(next) = next else { return Some(prices) };
                if prices.len() >= cap { return None; }
                prices.push(next);
            }
        }
        _ => None,
    }
}

/// Price new dealers at the integer payouts of this market, including failure.
/// Persisted dealers keep the matrix and identity they were founded with.
pub(crate) fn key_dealer_states(key: &MarketKey) -> Result<(Vec<Vec<u64>>, Option<NurbsSpec>, Vec<i64>), String> {
    let (mut states, spec, samples) = basis_dealer_states(&key.basis)?;
    if let Some(exact) = canonical_markets::states(key) {
        return Ok((exact, spec, samples));
    }
    let q = u128::from(key.q);
    if q == 0 {
        return Err("zero set payout".into());
    }
    // Round cumulative payouts so that every row sums to exactly one set.
    let lift = |mut row: Vec<u64>| {
        let (mut sum, mut previous) = (0u128, 0u128);
        for n in &mut row {
            sum += u128::from(*n);
            let end = sum * u128::from(Q62_ONE) / q;
            *n = (end - previous) as u64;
            previous = end;
        }
        row
    };
    if let Some(rows) = key.basis.outcomes(key.q) {
        states = rows.into_iter().map(lift).collect();
    } else if let Some(prices) = finite_prices(&key.basis, key.q) {
        states = prices.into_iter().map(Outcome::Valid).chain([Outcome::Failure])
            .map(|o| key.pays(&o).map(lift).ok_or("missing dealer payout")).collect::<Result<Vec<_>, _>>()?;
    } else {
        let failure = key.pays(&Outcome::Failure).ok_or("missing failure payout")?;
        *states.last_mut().ok_or("empty dealer matrix")? = lift(failure);
    }
    Ok((states, spec, samples))
}

/// Marginals of the very matrix used for the quote. Project state
/// probabilities back onto legs with cumulative rounding. The numerator
/// of every leg is retained even when the Q62 quotient is inexact.
/// Returns `Some((prices, numerators, q62_exact))` only when every payoff row
/// and the state weight vector lie on the `Q62_ONE` simplex, the exact convex
/// combination sums to `Q62_ONE^2`, and every rounded price stays strictly
/// within 1 ULP of its exact numerator (`|(p << 62) - n| < Q62_ONE`).
fn matrix_prices(s: &ScoringDealerState) -> Option<(Vec<u64>, Vec<u128>, bool)> {
    let k = s.inventory.len();
    if k == 0
        || s.states.is_empty()
        || !s.states.iter().all(|r| {
            r.len() == k && r.iter().try_fold(0u128, |a, &x| a.checked_add(u128::from(x))) == Some(u128::from(Q62_ONE))
        })
    {
        return None;
    }
    let values = s.states.iter().map(|r| state_inventory(r, &s.inventory).ok()).collect::<Option<Vec<_>>>()?;
    let weights = prices_of(s.b, Q62_ONE, &values).ok()?;
    if weights.len() != s.states.len()
        || weights.iter().try_fold(0u128, |a, &w| a.checked_add(u128::from(w))) != Some(u128::from(Q62_ONE))
    {
        return None;
    }
    let mut numerators = vec![0u128; k];
    for (row, weight) in s.states.iter().zip(weights) {
        for (n, x) in numerators.iter_mut().zip(row) {
            *n = n.checked_add(u128::from(*x) * u128::from(weight))?;
        }
    }
    let (mut sum, mut last) = (0u128, 0u64);
    let mut prices = Vec::with_capacity(k);
    let mut exact = true;
    for &n in &numerators {
        sum = sum.checked_add(n)?;
        let end = u64::try_from(sum >> 62).ok()?;
        let p = end.checked_sub(last)?;
        if (u128::from(p) << 62).abs_diff(n) >= u128::from(Q62_ONE) {
            return None;
        }
        prices.push(p);
        last = end;
        exact &= n % u128::from(Q62_ONE) == 0;
    }
    (sum == 1u128 << 124 && last == Q62_ONE).then_some((prices, numerators, exact))
}

/// Keyless Q62 hull-projected `ScoringDealer` vault bound to a claims market (zero operator signing key).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScoringDealerVault {
    pub address: Root,
    pub key: DealerKey,
    pub state: ScoringDealerState,
    pub nurbs: Option<NurbsSpec>,
    pub sample_states: Vec<i64>,
    pub trades: u64,
    pub fees_collected: u64,
}

use panzk_zkvm::solana_squared::venue_circuit::general as bound_dealer;
use panzk_zkvm::solana_squared::step::closing::{Place, ProgramCall, ProvenKey};

impl ScoringDealerVault {
    fn registration(&self, shape: Root) -> Result<ProvenKey, String> {
        if self.state.inventory.len() > bound_dealer::DEALER_COLUMNS || self.state.states.len() > bound_dealer::DEALER_ROWS {
            return Err("dealer exceeds the 16-column, 17-row settlement and frozen quote limits".into());
        }
        Ok(ProvenKey {
            shapes: vec![shape, bound_dealer::RIGHTS_MARK],
            terms: bound_dealer::dealer_terms(&self.key, &self.state)?,
            asset: NATIVE,
        })
    }

    pub(crate) fn bound_at(&self, ledger: &Ledger, shape: Root) -> bool {
        let Ok(key) = self.registration(shape) else { return false };
        let Ok(root) = bound_dealer::dealer_commitment(&self.state) else { return false };
        ledger.get(&self.address).and_then(Account::as_vk).is_some_and(|a|
            a.floor.is_none() && a.vk == wide(&key.bound_vk()) && a.commitment == wide(&root))
    }

    /// Seed a keyless `ScoringDealerVault` for `market_addr` under `key.basis` and `cfg`.
    pub fn seed(market_addr: Root, key: &MarketKey, cfg: &DealerConfig, number: u64) -> Result<Self, String> {
        let (states, nurbs, sample_states) = key_dealer_states(key)?;
        let state = ScoringDealerState::founded_with_states(cfg.b, i128::from(cfg.subsidy), states, cfg.kappa_bps, cfg.kappa_prime_bps)
            .map_err(|e| format!("keyless scoring dealer seed failed: {e:?}"))?;
        let dealer_key = DealerKey::of(market_addr, &state, number);
        let address = home_of(&vk_of(&VkDesc::ScoringDealer(dealer_key)), None, &short(&dealer_commitment(&state)), 0);
        Ok(Self { address, key: dealer_key, state, nurbs, sample_states, trades: 0, fees_collected: 0 })
    }

    /// Build the keyless dealer account view with live Q62 hull quotes, Carathéodory support atoms, and NURBS curve density.
    pub fn view(&self, env: &Env, ledger: &Ledger) -> Value {
        let subsidy = self.state.subsidy().unwrap_or(0);
        let potential = self.state.potential().unwrap_or(0);
        let (prices_q62, raw_simplex_q62, hull_atoms, hull_mass, exact_prices, q62_exact, dutch_book_free, nurbs_density) =
            if let Some(spec) = &self.nurbs {
                let cert = project_and_certify_hull_prices(spec, self.state.b, &self.state.inventory, &self.sample_states).ok();
                let density: Vec<Value> = self
                    .sample_states
                    .iter()
                    .take(65)
                    .map(|&x| {
                        let basis = spec.basis(x);
                        let price_q62 = cert
                            .as_ref()
                            .map(|c| {
                                state_inventory(&basis, &c.prices_q62).unwrap_or(0)
                            })
                            .unwrap_or(0);
                        json!({
                            "x": x.to_string(),
                            "basisQ62": basis.iter().map(|v| v.to_string()).collect::<Vec<_>>(),
                            "densityQ62": price_q62.to_string(),
                        })
                    })
                    .collect();
                match cert {
                    Some(c) => (
                        c.prices_q62.iter().map(|v| v.to_string()).collect::<Vec<_>>(),
                        c.raw_simplex_q62.iter().map(|v| v.to_string()).collect::<Vec<_>>(),
                        c.atoms.iter().map(|a| json!({ "world": a.world.to_string(), "weight": dec(a.weight) })).collect::<Vec<_>>(),
                        Some(c.mass.to_string()),
                        c.exact_num.iter().map(|v| v.to_string()).collect::<Vec<_>>(),
                        c.verify_q62_exact(spec),
                        c.verify_exact(spec) && c.verify_q62_ulp(spec),
                        density,
                    ),
                    None => (vec![], vec![], vec![], None, vec![], false, false, density),
                }
            } else {
                let raw = prices_of(self.state.b, Q62_ONE, &self.state.inventory).unwrap_or_default();
                let show = |v: Vec<u64>| v.iter().map(u64::to_string).collect::<Vec<_>>();
                match matrix_prices(&self.state) {
                    Some((p, numerators, exact)) => (
                        show(p),
                        show(raw),
                        vec![],
                        Some(Q62_ONE.to_string()),
                        numerators.iter().map(u128::to_string).collect(),
                        exact,
                        true,
                        vec![],
                    ),
                    None => (vec![], show(raw), vec![], None, vec![], false, false, vec![]),
                }
            };
        json!({
            "address": hex::encode(address_of(&self.address)),
            "proofMode": ProofMode::dealer(env, ledger, self),
            "l1Proved": env.proved,
            "keyless": true,
            "b": dec(self.state.b),
            "cash": self.state.cash.to_string(),
            "subsidy": dec(subsidy),
            "potential": potential.to_string(),
            "inventory": numbers(&self.state.inventory),
            "kappaBps": dec(self.state.kappa_bps),
            "kappaPrimeBps": dec(self.state.kappa_prime_bps),
            "stateCount": self.state.state_count(),
            "trades": dec(self.trades),
            "feesCollected": dec(self.fees_collected),
            "pricesQ62": prices_q62,
            "rawSimplexQ62": raw_simplex_q62,
            "hullAtoms": hull_atoms,
            "hullMass": hull_mass,
            "hullNumeratorsQ62": exact_prices,
            "pricesQ62Exact": q62_exact,
            "dutchBookFree": dutch_book_free,
            "nurbsDensity": nurbs_density,
        })
    }
}

/// The payer chooses both endpoints before signing the deposit. A shielded
/// refund address is essential because all note payers share one pool key.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Receiver {
    Account { signer_pubkey_hex: String },
    Note { payment_address_hex: String },
}

impl Receiver {
    fn destination(&self, env: &Env) -> Result<Destination, String> {
        match self {
            Self::Account { signer_pubkey_hex } => Ok(Destination::Account(crate::markets::holding(&decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?, 0))),
            Self::Note { payment_address_hex } => {
                let pool = env.pool.as_ref().ok_or("no shielded account")?.notes;
                let address = Box::new(decode_hex_exact("payment_address_hex", payment_address_hex)?);
                // Reject a malformed payment address before it can lock funds.
                panzk_zkvm::solana_squared::shielded_note::pay_to(&dsig_realcrypto::mlkem_diversified::Address(*address), NATIVE, 1, &[0; 32])?;
                Ok(Destination::Note { pool, address })
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Destinations {
    pub claimant: Receiver,
    pub refund: Receiver,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Receipt {
    pub signer_pubkey_hex: String,
    pub signature_hex: String,
}

/// One beneficiary's share of a settlement. Whoever is credited in an account signs for that
/// account alone, so each can take its share when the other does not sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Share {
    Claim,
    Refund,
}

impl Share {
    fn side(self) -> Side {
        match self {
            Share::Claim => Side::Claim,
            Share::Refund => Side::Refund,
        }
    }
}

/// An account cover saved before snapshots retained the position can be
/// opened by reproducing its exact input. No new beneficiary can be added.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LegacyPosition {
    pub salt: Root,
    pub coef: Vec<Vec<i64>>,
    pub prompt: bool,
}

fn position(env: &Env, salt: Root, coef: &[Vec<i64>], prompt: bool, destinations: Option<&Destinations>) -> Result<Position, String> {
    let destinations = match destinations {
        Some(d) => Some([d.claimant.destination(env)?, d.refund.destination(env)?]),
        None => None,
    };
    Ok(Position { salt, coef: coef.to_vec(), prompt, destinations })
}

pub(crate) const MOST_COVERS: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolytopeCoverRecord {
    pub cover: Cover,
    pub position: Option<Position>,
    pub settled: Option<Settlement>,
    /// Unsolicited L1 credits returned separately from the posted collateral.
    pub extra: u64,
    /// The share that a release paid by itself, and what the markets pay. It stays when the other is paid too.
    pub half: Option<(Settlement, Side)>,
}

/// A live deposit must remain discoverable. Only a previously certified
/// v1 script can reproduce the old rolling window at capacity. A refused
/// new deposit has a failed check in its script and never reaches here.
fn cover_slot(covers: &[PolytopeCoverRecord], replay_v1: bool) -> Result<Option<usize>, String> {
    if covers.len() < MOST_COVERS {
        return Ok(None);
    }
    if let Some(i) = covers.iter().position(|c| c.settled.is_some()) {
        return Ok(Some(i));
    }
    if replay_v1 && covers.iter().all(|c| c.position.is_none()) {
        return Ok(Some(0));
    }
    Err("all polytope escrows are live".into())
}

impl PolytopeCoverRecord {
    pub fn escrow(&self) -> PolytopeEscrow {
        self.cover.escrow()
    }

    pub fn backed(&self, ledger: &Ledger) -> bool {
        let escrow = self.escrow();
        let whole = |s: &Settlement| s.liability_owed.checked_add(s.excess_collateral_refund) == Some(escrow.posted);
        let (nonce, commitment, balance) = match (self.settled, self.half) {
            (Some(s), by) if whole(&s) && by.is_none_or(|(paid, _)| paid == s) => (2 + u64::from(by.is_some()), escrow.closed(s, self.extra), 0),
            (Some(_), _) => return false,
            // The other share is still there.
            (None, Some((paid, first))) if whole(&paid) && self.position.is_some() => {
                (2, half(&escrow, paid, first), if first == Side::Claim { paid.excess_collateral_refund } else { paid.liability_owed })
            }
            (None, Some(_)) => return false,
            (None, None) => (1, escrow.commitment(), escrow.posted),
        };
        ledger.get(&escrow.address()).and_then(Account::as_vk).is_some_and(|v| {
            v.vk == wide(&escrow.vk()) && v.commitment == wide(&commitment)
                // Direct inbound credits are possible even after close.
                && v.nonce == nonce && net(&v.port, NATIVE) >= i128::from(balance)
        })
    }

    pub fn write(&self, w: &mut BinWriter, extended: bool) {
        w.raw(&self.cover.bytes());
        if extended {
            w.opt(self.position.as_ref(), crate::wire::write_position);
            w.opt(self.settled.as_ref(), |w, s| {
                w.u64(s.liability_owed);
                w.u64(s.excess_collateral_refund);
                w.u64(self.extra);
            });
        }
    }

    pub fn read(r: &mut BinReader<'_>, extended: bool) -> Option<Self> {
        let cover = crate::wire::read_cover(r)?;
        let (position, settled) = if extended {
            let p = r.opt(|r| crate::wire::read_position(r, &cover))?;
            let s = r.opt(|r| Some(Settlement { liability_owed: r.u64()?, excess_collateral_refund: r.u64()? }))?;
            if p.is_none() && s.is_some() {
                return None;
            }
            (p, s)
        } else {
            (None, None)
        };
        let extra = if settled.is_some() { r.u64()? } else { 0 };
        Some(Self { cover, position, settled, extra, half: None })
    }

    /// The share paid by itself, which a snapshot has after all the covers, when one of them has it.
    pub fn write_half(&self, w: &mut BinWriter) {
        w.opt(self.half.as_ref(), |w, (paid, first)| {
            w.u64(paid.liability_owed);
            w.u64(paid.excess_collateral_refund);
            w.u8(*first as u8);
        });
    }

    pub fn read_half(&mut self, r: &mut BinReader<'_>) -> Option<()> {
        self.half = r.opt(|r| {
            let paid = Settlement { liability_owed: r.u64()?, excess_collateral_refund: r.u64()? };
            let first = match r.u8()? {
                0 => Side::Claim,
                1 => Side::Refund,
                _ => return None,
            };
            Some((paid, first))
        })?;
        // Only an opened position is released, and a closed one is closed at the amounts of its first share.
        (self.half.is_none() || self.position.is_some() && self.settled.is_none_or(|s| Some(s) == self.half.map(|h| h.0))).then_some(())
    }

    /// What the escrow still holds for its beneficiaries, direct credits aside.
    fn locked(&self) -> u64 {
        match (self.settled, self.half) {
            (Some(_), _) => 0,
            (None, Some((paid, Side::Claim))) => paid.excess_collateral_refund,
            (None, Some((paid, Side::Refund))) => paid.liability_owed,
            (None, None) => self.cover.posted,
        }
    }

    pub fn view(&self, env: &Env, ledger: &Ledger) -> Value {
        let c = &self.cover;
        json!({
            "owner": hex::encode(address_of(&c.owner)),
            "proofMode": ProofMode::margin(env, ledger, self),
            "l1Proved": env.proved,
            "escrow": hex::encode(address_of(&self.escrow().address())),
            "markets": c.markets.iter().map(|m| hex::encode(address_of(m))).collect::<Vec<_>>(),
            "posted": dec(c.posted),
            "lockedLamports": dec(self.locked()),
            "settled": self.settled.is_some(),
            "paidAlone": self.half.map(|(_, first)| if first == Side::Claim { "claim" } else { "refund" }),
            "needsOpening": self.position.is_none(),
            "extraLamportsReturned": dec(self.extra),
            "liabilityOwed": self.settled.or(self.half.map(|h| h.0)).map(|s| dec(s.liability_owed)),
            "excessCollateralRefund": self.settled.or(self.half.map(|h| h.0)).map(|s| dec(s.excess_collateral_refund)),
            "positionHex": hex::encode(address_of(&c.position)),
            "separableCollateral": dec(c.separable_collateral),
            "savings": dec(c.separable_collateral.saturating_sub(c.posted)),
            "bandsSets": c.bands_sets.map(dec),
            "bands4Proven": c.bands_sets.is_some(),
            "certDigest": hex::encode(c.cert_digest),
        })
    }
}

/// No amount or outcome comes from the caller. The observed legs of the
/// release prove these same market states to a receiver of the batch.
/// `only`: one share by itself. Without it, all that the escrow still owes.
fn settlement(env: &Env, m: &Markets, ledger: &Ledger, escrow_hex: &str, legacy: Option<&LegacyPosition>, only: Option<Share>) -> Result<(usize, Release, Plan), String> {
    let at = key_of(&decode_hex_exact("escrow_hex", escrow_hex)?);
    let i = m.polytope_covers.iter().position(|c| c.escrow().address() == at).ok_or("no such polytope escrow")?;
    let record = &m.polytope_covers[i];
    if record.settled.is_some() {
        return Err("polytope escrow already settled".into());
    }
    if !record.backed(ledger) {
        return Err("polytope escrow does not hold the posted amount".into());
    }
    let position = match (&record.position, legacy) {
        (Some(p), None) => p.clone(),
        (None, Some(p)) => position(env, p.salt, &p.coef, p.prompt, None)?,
        _ => return Err("supply the original position only for a legacy cover".into()),
    };
    if position.destinations.is_none() && env.pool.as_ref().is_some_and(|p| p.notes == record.cover.owner) {
        return Err("legacy note cover has no authenticated refund address".into());
    }
    let pays = match (record.half, only.map(Share::side)) {
        (None, None) => Pays::Both,
        (None, Some(side)) => Pays::First(side),
        (Some((_, first)), Some(side)) if side == first => return Err("that share of the polytope escrow is paid already".into()),
        (Some((_, first)), _) => Pays::Last { first },
    };
    let release = Release { cover: record.cover.clone(), position, pays };
    let markets = record.cover.markets.iter().map(|k| {
        let h = m.claims.get(k).ok_or("missing polytope market")?;
        Ok::<_, String>((&h.market.key, h.market.state.outcome))
    }).collect::<Result<Vec<_>, _>>()?;
    let balance = u64::try_from(net(&vk_account(ledger, &at)?.port, NATIVE)).map_err(|_| "polytope escrow balance")?;
    let paid = polytope_margin::settle(release.cover.posted, &release.position.coef, &markets)?;
    let plan = release.plan(&env.inst, release.debit(paid, balance), &markets)?;
    Ok((i, release, plan))
}

pub fn quote_settlement(env: &Env, m: &Markets, ledger: &Ledger, escrow_hex: &str, legacy: Option<&LegacyPosition>, only: Option<Share>) -> Result<Value, String> {
    let (_, release, plan) = settlement(env, m, ledger, escrow_hex, legacy, only)?;
    let slot = ledger.slot.checked_add(1).ok_or("slot overflow")?;
    let tx = plan.tx();
    let accounts = plan.accounts.iter().map(|&(key, amount)| {
        let account = vk_account(ledger, &key)?;
        let before = narrow(&account.commitment).ok_or("an account commitment")?;
        let vk = narrow(&account.vk).ok_or("an account key")?;
        let claim = Claim::Leg { tx, key, commitment: before, moves: Moves::lamports(signed(amount)?), before, vk, nonce: account.nonce, slot };
        Ok::<_, String>(json!({ "address": hex::encode(address_of(&key)), "lamports": dec(amount),
            "nonce": dec(account.nonce), "messageHex": hex::encode(wide(&claim.digest(&env.inst).ok_or("a receipt")?)) }))
    }).collect::<Result<Vec<_>, _>>()?;
    Ok(json!({
        "escrow": escrow_hex, "slot": dec(slot), "txHex": hex::encode(address_of(&tx)),
        "liabilityOwed": dec(plan.paid.liability_owed), "excessCollateralRefund": dec(plan.paid.excess_collateral_refund),
        "extraLamportsReturned": dec(plan.extra), "accounts": accounts, "notes": plan.records.iter().map(|r| hex::encode(r.cm)).collect::<Vec<_>>(),
        "closes": !matches!(release.pays, Pays::First(_)),
    }))
}

/// A market as the last batch has it.
#[derive(Clone, Debug)]
pub struct Held {
    /// The authenticated opening of a feed-only canonical market.
    pub finality: Option<panzk_zkvm::solana_squared::l2_rollup_finality::leg::State>,
    pub of: ClaimsConfig,
    pub market: Market,
    /// The last batch of its hall that was resolved, and in which of the ledger's.
    pub cleared: Option<(u64, Resolution)>,
    /// The pool's price at the slots that its rule has asked for, each opened under the ledger's root, until it has an outcome.
    pub shown: Vec<Shown>,
    /// Optional keyless Q62 hull-projected `ScoringDealer` quoting directly against this market.
    pub dealer: Option<ScoringDealerVault>,
}

impl PartialEq for Held {
    fn eq(&self, o: &Self) -> bool {
        self.finality == o.finality && self.of == o.of && self.cleared == o.cleared && self.shown == o.shown && self.dealer == o.dealer && self.market.to_bytes() == o.market.to_bytes()
    }
}
impl Eq for Held {}

pub type All = BTreeMap<Root, Held>;

fn desc(k: &MarketKey) -> VkDesc {
    VkDesc::Partition(Box::new(k.clone()))
}

fn commitment(m: &Market) -> Root {
    short(&m.state.commitment())
}

pub fn genesis(inst: &Root, pool: Root, pins: &Pins, all: &[ClaimsConfig]) -> Result<All, String> {
    all.iter().enumerate().map(|(i, c)| {
        let at = ClaimsConfig::address(i);
        let key = c.key(pool, pins)?;
        let dealer = c.dealer.as_ref().map(|cfg| ScoringDealerVault::seed(at, &key, cfg, 0)).transpose()?;
        Ok((at, Held { finality: None, of: c.clone(), market: Market::new(key, inst, &at, 0), cleared: None, shown: vec![], dealer }))
    }).collect()
}

/// The accounts of a ledger that begins with `all`, including any seeded keyless `ScoringDealer` accounts.
pub fn accounts(pool: Root, pins: &Pins, all: &[ClaimsConfig]) -> Result<Vec<(Root, Account)>, String> {
    accounts_with_dealer(pool, pins, all, None)
}

pub(crate) fn accounts_with_dealer(pool: Root, pins: &Pins, all: &[ClaimsConfig], shape: Option<Root>) -> Result<Vec<(Root, Account)>, String> {
    let market_acc = |h: &Held| Account::Vk(VkAccount { vk: wide(&vk_of(&desc(&h.market.key))), floor: None, commitment: wide(&commitment(&h.market)), port: vec![(NATIVE, 0)], nonce: 0 });
    let mut out = Vec::new();
    for (k, h) in genesis(&[0; 4], pool, pins, all)? {
        out.push((k, market_acc(&h)));
        if let Some(d) = &h.dealer {
            out.push((
                d.address,
                Account::Vk(VkAccount {
                    vk: wide(&match shape { Some(s) => d.registration(s)?.bound_vk(), None => vk_of(&VkDesc::ScoringDealer(d.key)) }),
                    floor: None,
                    commitment: wide(&match shape { Some(_) => bound_dealer::dealer_commitment(&d.state)?, None => short(&dealer_commitment(&d.state)) }),
                    port: vec![(NATIVE, 0)],
                    nonce: 0,
                }),
            ));
        }
    }
    Ok(out)
}

/// Founding L1 deposits required for genesis keyless `ScoringDealer` subsidies on `all`.
pub fn deposits(pool: Root, pins: &Pins, all: &[ClaimsConfig]) -> Result<Vec<([u8; 32], u64)>, String> {
    let mut out = Vec::new();
    for (_, h) in genesis(&[0; 4], pool, pins, all)? {
        if let Some(d) = &h.dealer {
            let sub = u64::try_from(d.state.cash).map_err(|_| "dealer founding cash out of u64")?;
            if sub > 0 {
                out.push((address_of(&d.address), sub));
            }
        }
    }
    Ok(out)
}

/// Whether the markets (and any attached keyless `ScoringDealer` vaults) are the ledger's.
pub fn holds(all: &All, l: &Ledger) -> bool {
    all.iter().all(|(k, h)| {
        let market_ok = l.get(k).and_then(Account::as_vk).is_some_and(|v| match &h.finality {
            Some(s) => finality::holds(h,k,s,v),
            None => v.vk == wide(&vk_of(&desc(&h.market.key))) && v.commitment == wide(&commitment(&h.market)),
        });
        let dealer_ok = h.dealer.as_ref().is_none_or(|d| {
            l.get(&d.address)
                .and_then(Account::as_vk)
                .is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::ScoringDealer(d.key))) && v.commitment == wide(&short(&dealer_commitment(&d.state))))
                || crate::core::dealer_descriptor().is_ok_and(|s| d.bound_at(l, s.digest()))
        });
        market_ok && dealer_ok
    })
}

pub fn write(w: &mut BinWriter, all: &All) {
    w.u32(all.len() as u32);
    for (k, h) in all {
        w.root(k);
        w.bytes(&serde_json::to_vec(&h.of).expect("a market is JSON"));
        w.bytes(&h.market.to_bytes());
        w.opt(h.cleared.as_ref(), |w, (seq, r)| {
            w.u64(*seq);
            let mut b = vec![];
            partition_hall::put_resolution(&mut b, r);
            w.bytes(&b);
        });
        // Legacy sample counts are bounded well below 2^31.
        w.u32(h.shown.len() as u32 | (u32::from(h.finality.is_some()) << 31));
        if let Some(s) = &h.finality {
            for &word in s { w.u64(word); }
        }
        h.shown.iter().for_each(|s| {
            let mut b = vec![];
            s.write(&mut b);
            w.bytes(&b);
        });
        w.opt(h.dealer.as_ref(), |w, d| {
            w.root(&d.address);
            w.bytes(&d.key.to_bytes());
            let mut sb = Vec::new();
            write_dealer_state(&mut sb, &d.state);
            w.bytes(&sb);
            w.u64(d.trades);
            w.u64(d.fees_collected);
        });
    }
}

pub fn read(inst: &Root, pool: Root, pins: &Pins, r: &mut BinReader<'_>) -> Option<All> {
    let one = |r: &mut BinReader<'_>| {
        let k = r.root()?;
        let of: ClaimsConfig = serde_json::from_slice(r.slice(MOST)?).ok()?;
        let key = of.key(pool, pins).ok()?;
        let market = Market::from_bytes(key.clone(), inst, &k, r.slice(MOST)?)?;
        let cleared = r.opt(|r| Some((r.u64()?, partition_hall::read_resolution(&mut r.slice(MOST)?)?)))?;
        let count = r.u32()?;
        let finality = if count >> 31 == 0 { None } else {
            let mut s = [0; panzk_zkvm::solana_squared::l2_rollup_finality::leg::STATES];
            for w in &mut s { *w = r.u64()?; }
            let open = finality::resume(&of, &key, &s).ok()?;
            if !finality::matches(&open,&k,&s,&market) { return None; }
            Some(s)
        };
        let count = count & 0x7fff_ffff;
        if finality.is_some() && count > 1 { return None; }
        let shown = (0..count).map(|_| Shown::read(&mut r.slice(MOST)?)).collect::<Option<_>>()?;
        let dealer = r.opt(|r| {
            let address = r.root()?;
            let dkey = DealerKey::from_bytes(r.slice(256)?)?;
            let mut sb = r.slice(MOST)?;
            let state = read_dealer_state(&mut sb).filter(|_| sb.is_empty())?;
            let trades = r.u64()?;
            let fees_collected = r.u64()?;
            let (_, nurbs, sample_states) = basis_dealer_states(&key.basis).ok()?;
            Some(ScoringDealerVault { address, key: dkey, state, nurbs, sample_states, trades, fees_collected })
        })?;
        Some((k, Held { finality, of, market, cleared, shown, dealer }))
    };
    (0..r.u32()?).map(|_| one(r)).collect()
}

// --- Actions ---

/// The two ordinary legs carry cash and at most one fungible reserve.
/// All bearer differences live in the same transaction as those legs.
struct BearerTrade {
    home: Root,
    holder: Root,
    after: Root,
    moved: Moves,
    rights: StepRightsBook,
    // Improvement proofs bind the venue first, then the finder.
    venue_first: bool,
}

impl BearerTrade {
    fn dealer(d: &ScoringDealerVault, holder: Root, receive: &[u64], deliver: &[u64]) -> Result<(Self, ScoringDealerLeg, ScoringDealerState), String> {
        let fill = quote_bearer_fill(&d.state, receive.to_vec(), deliver.to_vec())?;
        let proof = ScoringDealerLeg { key: d.key, before: d.state.clone(), action: DealerMove::Trade { fill } };
        let (after, gain) = proof.step()?;
        let mut rights = StepRightsBook::default();
        for (kind, (&r, &g)) in receive.iter().zip(deliver).enumerate() {
            rights.issue(d.address, kind as u64, holder, signed(g)? - signed(r)?).map_err(why)?;
        }
        let moved = Moves::lamports(signed_delta(gain)?);
        Ok((Self { home: d.address, holder, after: short(&dealer_commitment(&after)), moved, rights, venue_first: false }, proof, after))
    }

    fn dealer_limits(&self, max_cost: Option<u64>, min_payout: Option<u64>) -> Result<(), String> {
        let gain = self.moved.lamports;
        if gain > 0 {
            let cost = gain as u64;
            if max_cost.is_some_and(|cap| cost > cap) {
                return Err(format!("dealer cost {cost} exceeds max_cost"));
            }
        } else {
            let payout = gain.unsigned_abs();
            if min_payout.is_some_and(|floor| payout < floor) {
                return Err(format!("dealer payout {payout} below min_payout"));
            }
        }
        Ok(())
    }

    fn venue(env: &Env, seen: &Seen, ledger: &Ledger, slot: u64, mut holder: Root, proof: AutopoieticLeg, salt: Root, pool: Option<&Bearer>) -> Result<(Self, AutopoieticLeg, AutopoieticLeg), String> {
        let key = &proof.key;
        if !key.sound() {
            return Err("invalid venue terms".into());
        }
        let home = short(&key.home());
        let before = short(&proof.before.commitment());
        match ledger.get(&home).and_then(Account::as_vk) {
            Some(v) if v.commitment == wide(&before) && v.vk == wide(&short(&key.digest())) => {}
            Some(_) => return Err("stale venue opening".into()),
            None => {
                let k = &proof.before.gauge.kernel;
                if key.genesis(k.slbc.clone(), k.slrn.clone())? != proof.before {
                    return Err("a new venue must begin empty".into());
                }
            }
        }
        let mut rights = StepRightsBook::default();
        let lp = match &proof.action {
            AutopoieticMove::LockShieldedLp { shares, .. } => Some((slot / key.epoch_slots, signed(*shares)?)),
            AutopoieticMove::BurnShieldedLp { epoch, shares } => Some((*epoch, -signed(*shares)?)),
            AutopoieticMove::TradeWithFeeSplit { .. } | AutopoieticMove::Endow { .. }
            | AutopoieticMove::ClaimRelayerBounty { .. } | AutopoieticMove::TickGauge => None,
            AutopoieticMove::ClaimSupercompileUpgrade { salt: bound, finder, payout, .. } => {
                if salt != *bound {
                    return Err("another improvement salt".into());
                }
                if let KernelPayout::Here(to) = payout {
                    // pays_finder uses the signer's zero-commitment home, not the trading account.
                    let vk = vk_of(&VkDesc::Signer(*finder));
                    if holder != crate::markets::holding(finder, 0) || *to != home_of(&vk, None, &[0; 4], 0) {
                        return Err("another improvement payee".into());
                    }
                    holder = *to;
                } else if key.quote != NATIVE {
                    return Err("only lamports leave the ledger with a prize".into());
                }
                None
            }
        };
        let done = proof.before.step(key, slot, &proof.action, &env.inst, seen)?;
        let share = if let Some((epoch, n)) = lp {
            let custody = match pool {
                Some(Bearer::Pool { address, .. }) if *address != holder => *address,
                Some(_) => return Err("a separate shielded LP pool is required".into()),
                None => holder,
            };
            rights.issue(home, lp_kind(epoch), custody, n).map_err(why)?;
            Some(lp_sub_asset(&wide(&home), epoch))
        } else {
            if pool.is_some() { return Err("only a lock or burn moves shielded LP shares".into()); }
            None
        };
        let mut moved = Moves::lamports(signed_delta(net(&done.moved, NATIVE))?);
        for &(a, n) in &done.moved {
            if n == 0 || a == NATIVE || Some(a) == share {
                continue;
            }
            if moved.asset != NATIVE {
                return Err("a venue move needs more than one ordinary token reserve".into());
            }
            moved.asset = a;
            moved.amount = signed_delta(n)?;
        }
        let after = short(&done.after.commitment());
        let next = AutopoieticLeg { key: key.clone(), before: done.after, action: AutopoieticMove::TickGauge };
        Ok((Self { home, holder, after, moved, rights, venue_first: done.finder.is_some() }, proof, next))
    }

    fn note_payment(&self, out: &Moves, has_pool: bool) -> Result<(), String> {
        if self.venue_first || out.amount != 0 || out.lamports >= 0 || (!has_pool && !self.rights.0.is_empty()) {
            return Err("a note funds lamports only and LP shares need a separate pool".into());
        }
        Ok(())
    }

    fn transaction(&self, com: Root, salt: Root, fee: u64) -> Result<Transaction, String> {
        let cash = signed_delta(-i128::from(self.moved.lamports) - i128::from(fee))?;
        let mut legs = vec![
            leg(self.holder, com, cash, (self.moved.asset, -self.moved.amount), Auth::Claimed),
            leg(self.home, self.after, self.moved.lamports, (self.moved.asset, self.moved.amount), Auth::Claimed),
        ];
        if self.venue_first { legs.reverse(); }
        Ok(Transaction { salt, legs, fee, ..Transaction::default() })
    }

    fn execute(&self, work: &mut Work, com: Root, salt: Root, fee: u64, paid: Proof, venue: Proof) -> Result<(), String> {
        let (tx, cells) = work.batch.prepare_rights(&self.transaction(com, salt, fee)?, &self.rights).map_err(why)?;
        let mut proofs = if self.venue_first { vec![venue, paid] } else { vec![paid, venue] };
        proofs.extend(cells);
        work.run(&tx, proofs)
    }
}

fn venue_leg(leg_hex: &str) -> Result<AutopoieticLeg, String> {
    AutopoieticLeg::from_bytes(&unhex("a venue leg", leg_hex)?).ok_or("invalid venue leg".into())
}

fn signed_delta(n: i128) -> Result<i64, String> {
    i64::try_from(n).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("venue delta out of range".into())
}

/// Quote the next slot's exact signed payload, including all bearer changes.
/// The signature field in the supplied action can be empty.
pub fn quote_bearer(env: &Env, m: &Markets, ledger: &Ledger, act: &Act) -> Result<Value, String> {
    let slot = ledger.slot.checked_add(1).ok_or("slot overflow")?;
    let pool = match act { Act::ShieldedLp { pool, .. } => Some(pool), _ => None };
    let (trade, salt, fee, payer) = match act {
        Act::DealerTrade { market, receive, deliver, payer, salt, fee, max_cost, min_payout } => {
            let h = m.claims.get(market).ok_or("no such market")?;
            if h.market.state.outcome.is_some() { return Err("the market already has an outcome".into()); }
            let d = h.dealer.as_ref().ok_or("this market has no keyless scoring dealer")?;
            let trade = BearerTrade::dealer(d, payer.account(env)?, receive, deliver)?.0;
            trade.dealer_limits(*max_cost, *min_payout)?;
            (trade, *salt, *fee, payer)
        }
        Act::AutopoieticVenue { leg_hex, payer, salt, fee } | Act::ShieldedLp { leg_hex, payer, salt, fee, .. } => {
            let seen = crate::markets::gauge::seen(m, ledger, env.inst)?;
            let (trade, proof, _) = BearerTrade::venue(env, &seen, ledger, slot, payer.account(env)?, venue_leg(leg_hex)?, *salt, pool)?;
            if matches!(proof.action, AutopoieticMove::ClaimSupercompileUpgrade { payout: KernelPayout::Above, .. }) {
                return Err("submit a venue_prize for an L1 payout".into());
            }
            (trade, *salt, *fee, payer)
        }
        _ => return Err("expected a bearer trade".into()),
    };
    let holder = trade.holder;
    let v = vk_account(ledger, &holder)?;
    let before = narrow(&v.commitment).ok_or("a commitment")?;
    let t = trade.transaction(before, salt, fee)?;
    let keys: Vec<_> = t.legs.iter().map(|l| l.key).chain(pool.map(Bearer::key).transpose()?).chain(trade.rights.keys()).collect();
    let tx = tx_of(&salt, &[], keys.iter().copied());
    let moves = t.legs[usize::from(trade.venue_first)].moves;
    let claim = Claim::Leg { tx, key: holder, commitment: before, moves, before, vk: short(&v.vk), nonce: v.nonce, slot };
    let message_hex = match payer {
        Payer::Account { .. } => Some(hex::encode(trade.rights.message(&env.inst, &claim).ok_or("a signing message")?)),
        Payer::Note(_) => {
            if matches!(act, Act::DealerTrade { .. }) {
                if moves.lamports >= 0 {
                    return Err("a shielded note pays into the dealer; use an account to receive a net payout".into());
                }
            } else {
                trade.note_payment(&moves, pool.is_some())?;
            }
            None
        }
    };
    let mut holdings = Vec::new();
    for (cell, delta) in &trade.rights.0 {
        if cell.owner != trade.home {
            holdings.push(json!({ "asset": dec(cell.asset()), "kind": dec(cell.kind), "change": delta.to_string(),
                "balance": cell.balance(ledger).map_err(why)?.to_string() }));
        }
    }
    Ok(json!({ "message_hex": message_hex, "slot": dec(slot), "tx": hex::encode(address_of(&tx)),
        "holder": hex::encode(address_of(&holder)), "home": hex::encode(address_of(&trade.home)),
        "keys": keys.iter().map(|k| hex::encode(address_of(k))).collect::<Vec<_>>(),
        "lamports": moves.lamports.to_string(), "asset": dec(moves.asset), "amount": moves.amount.to_string(), "rights": holdings }))
}

/// A holder of a right, either an account or a pool with a verified
/// DRGPOOL5 shield or spend. The latter supplies its new state opening.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Bearer {
    Account { signer_pubkey_hex: String, signature_hex: String },
    Pool { address: Root, commitment: Root, proof_hex: String },
}

impl Bearer {
    fn key(&self) -> Result<Root, String> {
        match self {
            Self::Account { signer_pubkey_hex, .. } => Ok(crate::markets::holding(&decode_hex_exact("signer", signer_pubkey_hex)?, 0)),
            Self::Pool { address, .. } => Ok(*address),
        }
    }

    fn authorize(&self, work: &mut Work, receive: bool, asset: u64) -> Result<(Root, Proof), String> {
        let at = self.key()?;
        match self {
            Self::Account { signer_pubkey_hex, signature_hex } => {
                let com = narrow(&vk_account(work.batch.ledger(), &at)?.commitment).ok_or("a commitment")?;
                Ok((com, Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer", signer_pubkey_hex)?),
                    signature: decode_hex_exact("a signature", signature_hex)? }))
            }
            Self::Pool { commitment, proof_hex, .. } => {
                use panzk_zkvm::solana_squared::shielded_amm::{Op, Shielded};
                let wire = unhex("shielded proof", proof_hex)?;
                if wire.first() != Some(&5) { return Err("expected a shielded leg".into()); }
                let Some(Proof::Shielded(p)) = crate::wire::decode_claim_proof(&wire) else { return Err("invalid shielded leg".into()) };
                if p.key.asset != asset || p.key.epoch_slots == 0 ||
                    !matches!((receive, &p.op), (true, Op::Shield { .. }) | (false, Op::Pay { .. })) {
                    return Err("wrong pool asset or operation".into());
                }
                if work.batch.ledger().get(&at).and_then(Account::as_vk).is_none() {
                    let vk = short(&p.key.digest());
                    let first = Shielded::new(p.key, *work.batch.instance(), at, 0).commitment();
                    if !receive || home_of(&vk, None, &first, 0) != at { return Err("another pool home".into()); }
                    work.register(vk);
                    work.batch.create(vk, None, first, 0).map_err(why)?;
                }
                Ok((*commitment, Proof::Shielded(p)))
            }
        }
    }
}

/// Whose lamports pay for a split.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Payer {
    /// The first account of a key, which signs the leg.
    Account { signer_pubkey_hex: String, signature_hex: String },
    Note(Box<NotePays>),
}

/// Where the lamports of a merge or a redemption go.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Taker {
    /// The first account of a key, which signs that it takes them.
    Account { signer_pubkey_hex: String, signature_hex: String },
    /// An address on Solana.
    Above { address_hex: String },
}

/// Sets of one market that somebody pays for. The proof is that the records' commitments are of a note of each leg.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Sets {
    pub market: Root,
    pub sets: u64,
    pub records: Vec<ShieldedRecordWire>,
    pub proof_hex: String,
    pub nonce: u64,
}

/// Notes of one market that somebody redeems, each leg once and in order, and the records of what is left of them.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Redeems {
    pub market: Root,
    pub notes: Vec<RedeemedNote>,
    pub records: Vec<ShieldedRecordWire>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RedeemedNote {
    pub leg: u16,
    pub amount: u64,
    pub spend_hex: String,
}

/// What somebody does with a market of claims. The records of the notes that an act makes are named by its transaction, in this order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "do", rename_all = "snake_case")]
pub enum Act {
    /// Pay for sets, of one market or of several at once, and have a note of each leg.
    Split { of: Vec<Sets>, payer: Payer, fee: u64 },
    /// Give back a note of every leg, for what the sets cost.
    Merge { market: Root, sets: u64, spends_hex: Vec<String>, records: Vec<ShieldedRecordWire>, to: Taker, fee: u64 },
    /// A note becomes others of its leg.
    Pay { market: Root, spend_hex: String, records: Vec<ShieldedRecordWire> },
    /// Notes of legs, of one market or of several at once, for what they are paid.
    Redeem { of: Vec<Redeems>, to: Taker, fee: u64 },
    /// An order in the hall for `lots` at most of each leg from the first of `basket` to its last, at `limit` levels of the hall's prices at most for one of each together. Whoever has the key
    /// `owner_hex` takes out what it comes to.
    Bid { market: Root, batch: u64, limit: u64, lots: u64, basket: [u8; 2], salt_hex: String, owner_hex: String, payer: Payer, fee: u64 },
    /// An order to sell, at `limit` at least, with a spend of a note of each leg.
    Offer { market: Root, batch: u64, limit: u64, lots: u64, basket: [u8; 2], salt_hex: String, owner_hex: String, spends_hex: Vec<String>, records: Vec<ShieldedRecordWire> },
    /// Take out what an order came to: its lamports, if it has any, and a note of each leg.
    Take { market: Root, deposit_hex: String, records: Vec<ShieldedRecordWire>, proof_hex: Option<String>, to: Option<Taker>, fee: u64, signature_hex: String },
    /// A new market on the pool's price.
    Open { of: ClaimsConfig },
    /// Bring something of another chain that the network's configuration makes final: headers of Ethereum, or a slot of Solana ([`chains`]).
    Follow { of: Anchor },
    /// Show the state of another chain that the market's rule asks, under what the network follows of it. Whoever has the state may, and nobody signs it. The next batch settles the market
    /// when that is enough for its rule.
    Show { market: Root, shown_hex: String },
    /// Permissionlessly seed a keyless Q62 hull `ScoringDealer` on an open claims market (zero operator signing key).
    SeedDealer { market: Root, config: DealerConfig, salt: Root, payer: Payer, fee: u64 },
    /// Trade directly against a claims market's keyless Q62 hull `ScoringDealer` in a batch (zero operator signing key).
    DealerTrade {
        market: Root,
        receive: Vec<u64>,
        deliver: Vec<u64>,
        #[serde(default)]
        max_cost: Option<u64>,
        #[serde(default)]
        min_payout: Option<u64>,
        salt: Root,
        payer: Payer,
        fee: u64,
    },
    /// Transfer bearer units, including to or from a shielded account.
    /// The account side pays the fee on a withdrawal from notes.
    BearerTransfer { home: Root, kind: u64, from: Bearer, to: Bearer, amount: u64, salt: Root, fee: u64 },
    /// Canonical AutopoieticLeg bytes, including the current venue opening.
    /// The first lock creates the venue at its deterministic home.
    AutopoieticVenue { leg_hex: String, salt: Root, payer: Payer, fee: u64 },
    /// Fund or redeem reserves and mint or spend the cohort's Pool5 note atomically.
    ShieldedLp { leg_hex: String, salt: Root, payer: Payer, pool: Bearer, fee: u64 },
    /// A verified improvement paying its finder directly on Solana.
    VenuePrize { leg_hex: String },
    /// Verify and register a cross-market `PolytopeMarginCert` (+ optional `bands4.slbc` ZK proof) as accepted
    /// cross-market collateral cover alongside separable `cover[m]`.
    PolytopeCover {
        markets: Vec<Root>,
        coef: Vec<Vec<i64>>,
        prompt: bool,
        posted: u64,
        cert_hex: String,
        #[serde(default)]
        bands_proof_hex: Option<String>,
        #[serde(default)]
        bands_sets: Option<u64>,
        /// Omit only for a self-held account cover.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        destinations: Option<Destinations>,
        salt: Root,
        payer: Payer,
        fee: u64,
    },
    /// Pay the beneficiaries fixed at posting. Receipts follow the account
    /// order from the settlement quote. Notes need no receipt signature.
    /// `only` pays one share and leaves the other in the escrow for its beneficiary to take.
    PolytopeSettle {
        escrow_hex: String,
        #[serde(default)]
        receipts: Vec<Receipt>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        legacy: Option<LegacyPosition>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        only: Option<Share>,
    },
}

/// What a market does in a transaction, and the records of the notes that it makes.
type Moving<'a> = (Root, Move, &'a [ShieldedRecordWire]);

impl Payer {
    /// The account that pays.
    fn account(&self, env: &Env) -> Result<Root, String> {
        Ok(match self {
            Payer::Account { signer_pubkey_hex, .. } => crate::markets::holding(&decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?, 0),
            Payer::Note(_) => env.pool.as_ref().ok_or("no shielded account")?.notes,
        })
    }
}

impl Taker {
    fn to(&self) -> Result<To, String> {
        Ok(match self {
            Taker::Account { signer_pubkey_hex, .. } => To::Here(crate::markets::holding(&decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?, 0)),
            Taker::Above { address_hex } => To::Above(key_of(&decode_hex_exact("address_hex", address_hex)?)),
        })
    }
}

/// Every account of its owner that an act moves.
pub fn touches(a: &Act) -> Vec<Root> {
    let signer = match a {
        Act::AutopoieticVenue { leg_hex, payer: Payer::Account { signer_pubkey_hex, .. }, .. } => {
            if let Ok(AutopoieticLeg { action: AutopoieticMove::ClaimSupercompileUpgrade { payout: KernelPayout::Here(to), .. }, .. }) = venue_leg(leg_hex) {
                return vec![to];
            }
            signer_pubkey_hex
        }
        Act::ShieldedLp { payer, pool, .. } => {
            let owner = match payer {
                Payer::Account { signer_pubkey_hex, .. } => decode_hex_exact("", signer_pubkey_hex).ok().map(|pk| crate::markets::holding(&pk, 0)),
                Payer::Note(_) => None,
            };
            return owner.into_iter().chain(pool.key().ok()).collect();
        }
        Act::BearerTransfer { from, to, .. } => return [from, to].into_iter().filter_map(|x| x.key().ok()).collect(),
        Act::PolytopeSettle { escrow_hex, receipts, .. } => {
            return decode_hex_exact("", escrow_hex).map(|k| key_of(&k)).into_iter().chain(
                receipts.iter().filter_map(|r| decode_hex_exact("", &r.signer_pubkey_hex).ok().map(|pk| crate::markets::holding(&pk, 0)))
            ).collect();
        }
        Act::Split { payer: Payer::Account { signer_pubkey_hex: s, .. }, .. }
        | Act::Merge { to: Taker::Account { signer_pubkey_hex: s, .. }, .. }
        | Act::Redeem { to: Taker::Account { signer_pubkey_hex: s, .. }, .. }
        | Act::Bid { payer: Payer::Account { signer_pubkey_hex: s, .. }, .. }
        | Act::Take { to: Some(Taker::Account { signer_pubkey_hex: s, .. }), .. }
        | Act::SeedDealer { payer: Payer::Account { signer_pubkey_hex: s, .. }, .. }
        | Act::DealerTrade { payer: Payer::Account { signer_pubkey_hex: s, .. }, .. }
        | Act::PolytopeCover { payer: Payer::Account { signer_pubkey_hex: s, .. }, .. } => s,
        _ => return vec![],
    };
    decode_hex_exact::<32>("", signer).map(|s| crate::markets::holding(&s, 0)).into_iter().collect()
}

fn records(l: &[ShieldedRecordWire]) -> Result<Vec<NoteRecord>, String> {
    let one = |r: &ShieldedRecordWire| {
        Ok(NoteRecord {
            kem: Box::new(decode_hex_exact("a record", &r.ciphertext_hex)?),
            body: decode_hex_exact("a record", &r.body_hex)?,
            cm: decode_hex_exact("a record", &r.commitment_hex)?,
        })
    };
    l.iter().map(one).collect()
}

fn spend(h: &str) -> Result<Spend, String> {
    Spend::from_bytes(&unhex("a spend", h)?).ok_or("not a spend".into())
}

fn proof_of(h: &str) -> Result<SlabCircuitProof, String> {
    SlabCircuitProof::from_bytes(&unhex("a proof", h)?).ok_or("not a proof".into())
}

/// An order for the hall of `h`, its deposit, and the deposit's name.
fn order(h: &Held, t: &Ticket) -> Result<(Opened, Deposit, Hash), String> {
    let m = partition_hall::market(&h.market.key).ok_or("a market without a hall")?;
    let (terms, deposit) = t.open(&m).map_err(|e| format!("an order that the hall does not take: {e:?}"))?;
    Ok((terms, deposit, deposit.commitment(&m)))
}

fn ticket_of(sell: bool, batch: u64, limit: u64, lots: u64, basket: &[u8; 2], salt: &str, owner: &str) -> Result<Ticket, String> {
    Ok(Ticket { batch, limit, lots, sell, basket: (basket[0], basket[1]), owner: decode_hex_exact("owner_hex", owner)?, salt: decode_hex_exact("salt_hex", salt)? })
}

/// The ledger as the last batch left it, before anything is done in the next: its root, and the pool's price under it for every market that asks for this slot. What a receiver of legs in the
/// next batch has seen is in `env`.
pub fn follow(env: &mut Env, m: &mut Markets, contracts: &BTreeMap<Root, (ContractTerms, Contract)>, l: &Ledger) -> Result<(), String> {
    let open = |h: &&mut Held| h.market.state.outcome.is_none();
    let first = m.claims.values()
        .filter(|h| h.market.state.outcome.is_none())
        .flat_map(|h| h.market.key.rule.paths())
        .filter(|p| matches!(p.feed, Feed::Ledger { inst: Feed::HERE, .. }))
        .map(|p| p.window.start)
        .min();
    let feeds = crate::markets::bearer::follow(env, m, l)?;
    m.watched.follow(l, first.into_iter().chain(feeds).min())?;
    let sides = |key: &Root, x: &Root| contracts.get(key).map_or_else(|| m.clmm.sides(x), |(_, c)| c.sides(x));
    for h in m.claims.values_mut().filter(open) {
        h.shown.extend(outcomes::sample(&h.market.key.rule, l, &sides));
    }
    env.world.seen.ledgers.insert(env.inst, m.watched.0.clone());
    m.chains.seen(&mut env.world.seen);
    Ok(())
}

/// Take what somebody shows of another chain for the market `h` of the ledger `here`, where its rule asks it and it checks against what the network follows.
fn show(h: &mut Held, followed: &Followed, here: &Root, shown_hex: &str) -> Result<Value, Refused> {
    if h.market.state.outcome.is_some() || h.shown.len() >= outcomes::MOST_SAMPLES as usize {
        return Err(Refused::NotAsked);
    }
    let bytes = hex::decode(shown_hex).ok().filter(|b| b.len() <= chains::MOST_SHOWN).ok_or(Refused::Malformed("what shows a state"))?;
    let mut rest = &bytes[..];
    let shown = Shown::read(&mut rest).filter(|_| rest.is_empty()).ok_or(Refused::Malformed("what shows a state"))?;
    // A block of Ethereum is shown once, and nothing twice.
    let again = |s: &Shown| match (s, &shown) {
        (Shown::Evm { feed: f, time: t, .. }, Shown::Evm { feed, time, .. }) => f == feed && t == time,
        _ => *s == shown,
    };
    if h.shown.iter().any(again) {
        return Err(Refused::NotAsked);
    }
    let known = followed.shows(&h.market.key.rule, here, &shown)?;
    h.shown.push(shown);
    Ok(json!({ "shows": known.len() }))
}

/// The move that ends a market in `slot`, when it can end: its number, once the prices shown are enough for it, or that its time is over.
fn ends(env: &Env, h: &Held, slot: u64) -> Option<Move> {
    if h.market.state.outcome.is_some() {
        return None;
    }
    let k = &h.market.key;
    match (k.opens..k.deadline).contains(&slot) {
        true => cohort_feeds::settle(&h.market, &h.shown, &env.inst, &env.world.seen),
        false => (slot >= k.deadline).then_some(Move::Unwind),
    }
}

/// Whether a market waits for the ledger's next slot, which has all that it asks for, or an order in its hall for its batch, or to be late.
pub fn waits(all: &All, slot: u64) -> bool {
    let in_hall = |h: &Held| partition_hall::market(&h.market.key).is_some_and(|m| h.market.opened().values().any(|t| m.window(t.batch).is_some_and(|(_, dead)| slot < dead)));
    all.values().any(|h| h.market.state.outcome.is_none() && slot > h.of.asks().1 || in_hall(h))
}

impl Work {
    pub(crate) fn claims(&mut self, env: &Env, e: &MarketsEnv, m: &mut Markets, a: &Act) -> Result<Value, String> {
        let at = match a {
            Act::Open { of } => {
                // One that is over and whose account has only what was burned gives its place to a new one.
                if m.claims.len() >= MOST_MARKETS {
                    let over = m.claims.iter().find(|(k, h)| {
                        h.market.state.outcome.is_some()
                            // Even a resolved template still names its enrolled feed.
                            // Issuers and unpaid margin positions replay from these terms.
                            && !e.bearer_feeds.iter().any(|spec| ClaimsConfig::address(spec.source) == **k)
                            && !m.polytope_covers.iter().any(|c| c.settled.is_none() && c.cover.markets.contains(k))
                            && self.batch.ledger().get(k).is_none_or(|a| net(&a.holds(), NATIVE) == i128::from(h.burned()))
                    }).map(|(k, _)| *k);
                    m.claims.remove(&over.ok_or("this network has all the markets it takes at once: try again when one is over")?);
                }
                if of.asks().0 <= self.slot() {
                    return Err("a market on a price that is known already".into());
                }
                let key = of.key(e.clmm, &e.chains)?;
                m.chains.ahead(&key.rule)?;
                // Its address comes of its terms, and its name is none of them.
                if let Some(h) = m.claims.values().find(|h| h.market.key == key) {
                    return Err(format!("\"{}\" is open on the same terms: take part in that one, or change something", h.of.name));
                }
                if env.proved {
                    let open = finality::opening(&e.chains,of,&key)?;
                    if key.deadline.saturating_sub(self.slot()) > 100_000 {
                        return Err("a finality market must expire within 100000 slots".into());
                    }
                    open.create(&mut self.batch)?;
                    let at = open.key();
                    let market = Market::new(key,&env.inst,&at,self.slot());
                    m.claims.insert(at, Held { finality: Some(*open.initial()), of: of.clone(), market, cleared: None, shown: vec![], dealer: None });
                    return Ok(json!({ "address_hex": hex::encode(address_of(&at)), "l1_proof": true }));
                }
                let vk = vk_of(&desc(&key));
                self.register(vk);
                // The commitment of a market without notes says only which epoch it began in; its address comes of that and its key.
                let first = Market::new(key.clone(), &env.inst, &[0; 4], self.slot());
                let at = self.batch.create(vk, None, commitment(&first), 0).map_err(why)?;
                m.claims.insert(at, Held { finality: None, of: of.clone(), market: Market::new(key, &env.inst, &at, self.slot()), cleared: None, shown: vec![], dealer: None });
                return Ok(json!({ "address_hex": hex::encode(address_of(&at)) }));
            }
            Act::Follow { of } => {
                let prepared = match m.chains.prepare(&e.chains, of) {
                    Ok(ready) => ready,
                    Err(again @ Refused::Again { number, .. }) if env.proved => {
                        // A second market may still need a proof of this head.
                        let Some(at) = finality::follow(self, env, &mut m.claims, of)? else { return Err(again.into()) };
                        return Ok(json!({ "from": number, "to": number, "address_hex": hex::encode(address_of(&at)) }));
                    }
                    Err(e) => return Err(e.into()),
                };
                if env.proved && finality::follow(self, env, &mut m.claims, of)?.is_none() {
                    return Err("no open finality market needs this block".into());
                }
                let open = m.claims.values().filter(|h| h.market.state.outcome.is_none());
                let watched = chains::Watched::of(open.map(|h| &h.market.key.rule));
                return Ok(m.chains.apply(prepared, &watched));
            }
            Act::Show { market, shown_hex } => {
                let Markets { claims, chains, .. } = &mut *m;
                let h = claims.get_mut(market).ok_or("no such market")?;
                if env.proved && h.finality.is_none() { return Err("not a proved finality market".into()); }
                let reply = show(h,chains,&env.inst,shown_hex)?;
                if h.finality.is_some() {
                    finality::observe(self, env, chains, *market, h)?;
                }
                return Ok(reply);
            }
            Act::SeedDealer { market, config, salt, payer, fee } => {
                return self.seed_dealer(env, m, *market, config, *salt, payer, *fee);
            }
            Act::BearerTransfer { home, kind, from, to, amount, salt, fee } => {
                let (a, b) = (from.key()?, to.key()?);
                let rights = StepRightsBook::transfer(*home, *kind, a, b, *amount).map_err(why)?;
                let asset = rights.0[0].0.asset();
                let (ca, pa) = from.authorize(self, false, asset)?;
                let (cb, pb) = to.authorize(self, true, asset)?;
                let (fa, fb) = if matches!(from, Bearer::Pool { .. }) { (0, signed(*fee)?) } else { (signed(*fee)?, 0) };
                let legs = vec![leg(a, ca, -fa, (NATIVE, 0), Auth::Claimed), leg(b, cb, -fb, (NATIVE, 0), Auth::Claimed)];
                let t = Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() };
                let (tx, cells) = self.batch.prepare_rights(&t, &rights).map_err(why)?;
                self.run(&tx, [pa, pb].into_iter().chain(cells).collect())?;
                return Ok(json!({ "asset": dec(asset), "amount": dec(*amount) }));
            }
            Act::VenuePrize { leg_hex } => {
                let opening = venue_leg(leg_hex)?;
                let AutopoieticMove::ClaimSupercompileUpgrade { salt, finder, payout: KernelPayout::Above, .. } = opening.action
                    else { return Err("expected an improvement with an L1 payout".into()) };
                let (trade, proof, next) = BearerTrade::venue(env, &env.world.seen, self.batch.ledger(), self.slot(), key_of(&finder), opening, salt, None)?;
                let prize = trade.moved.lamports.unsigned_abs();
                let exits = if prize == 0 { vec![] } else { vec![Crossing::value(key_of(&finder), prize)] };
                let legs = vec![leg(trade.home, trade.after, trade.moved.lamports, (NATIVE, 0), Auth::Claimed)];
                self.run(&Transaction { salt, legs, exits, ..Transaction::default() }, vec![Proof::AutopoieticVenue(Box::new(proof))])?;
                let result = json!({ "prize": dec(prize), "finder": hex::encode(finder), "next_leg_hex": hex::encode(next.to_bytes()) });
                m.venues.insert(trade.home, std::sync::Arc::new(next));
                return Ok(result);
            }
            Act::AutopoieticVenue { leg_hex, salt, payer, fee } | Act::ShieldedLp { leg_hex, salt, payer, fee, .. } => {
                let pool = match a { Act::ShieldedLp { pool, .. } => Some(pool), _ => None };
                let from = payer.account(env)?;
                let (trade, proof, next) = BearerTrade::venue(env, &env.world.seen, self.batch.ledger(), self.slot(), from, venue_leg(leg_hex)?, *salt, pool)?;
                if matches!(proof.action, AutopoieticMove::ClaimSupercompileUpgrade { payout: KernelPayout::Above, .. }) {
                    return Err("submit a venue_prize for an L1 payout".into());
                }
                if self.batch.ledger().get(&trade.home).and_then(Account::as_vk).is_none() {
                    let vk = short(&proof.key.digest());
                    self.register(vk);
                    let created = self.batch.create(vk, None, short(&proof.before.commitment()), 0).map_err(why)?;
                    if created != trade.home { return Err("another venue home".into()); }
                }
                let (com, paid) = match payer {
                    Payer::Account { signer_pubkey_hex, signature_hex } => {
                        let com = narrow(&vk_account(self.batch.ledger(), &trade.holder)?.commitment).ok_or("a commitment")?;
                        let paid = Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?),
                            signature: decode_hex_exact("a signature", signature_hex)? };
                        (com, paid)
                    }
                    Payer::Note(x) => {
                        let out = trade.transaction([0; 4], *salt, *fee)?.legs[0].moves;
                        trade.note_payment(&out, pool.is_some())?;
                        let keys = [from, trade.home].into_iter().chain(pool.map(Bearer::key).transpose()?).chain(trade.rights.keys()).collect();
                        self.from_note(env, x, out.lamports.unsigned_abs(), *salt, Opening { exits: vec![], keys })?
                    }
                };
                let venue = Proof::AutopoieticVenue(Box::new(proof));
                if let Some(pool) = pool {
                    let (cell, n) = trade.rights.0.first().ok_or("missing LP shares")?;
                    let (after, shielded) = pool.authorize(self, *n > 0, cell.asset())?;
                    let mut t = trade.transaction(com, *salt, *fee)?;
                    t.legs.push(leg(cell.owner, after, 0, (NATIVE, 0), Auth::Claimed));
                    let (tx, cells) = self.batch.prepare_rights(&t, &trade.rights).map_err(why)?;
                    self.run(&tx, [paid, venue, shielded].into_iter().chain(cells).collect())?;
                } else {
                    trade.execute(self, com, *salt, *fee, paid, venue)?;
                }
                let g = &next.before.gauge;
                let result = json!({ "home": hex::encode(address_of(&trade.home)), "next_leg_hex": hex::encode(next.to_bytes()),
                    "epoch": dec(g.epoch), "spent": dec(g.spent), "endowment": dec(g.endowment), "keeperPot": dec(g.keeper_pot),
                    "proverPot": dec(g.kernel.bounty), "rewardPot": dec(next.before.vault.inc_pot),
                    "depth": dec(next.before.vault.depth()), "feePot": dec(next.before.vault.fee_pot) });
                m.venues.insert(trade.home, std::sync::Arc::new(next));
                return Ok(result);
            }
            Act::DealerTrade { market, receive, deliver, max_cost, min_payout, salt, payer, fee } => {
                return self.dealer_trade(env, m, *market, receive, deliver, *max_cost, *min_payout, *salt, payer, *fee);
            }
            Act::PolytopeCover { markets, coef, prompt, posted, cert_hex, bands_proof_hex, bands_sets, destinations, salt, payer, fee } => {
                return self.polytope_cover(env, m, markets, coef, *prompt, *posted, cert_hex, bands_proof_hex.as_deref(), *bands_sets, destinations.as_ref(), *salt, payer, *fee);
            }
            Act::PolytopeSettle { escrow_hex, receipts, legacy, only } => return self.polytope_settle(env, m, escrow_hex, receipts, legacy.as_ref(), *only),
            Act::Split { of, payer, fee } => return self.split_all(env, m, of, payer, *fee),
            Act::Redeem { of, to, fee } => return self.redeem_all(m, of, to, *fee),
            Act::Merge { market, .. } | Act::Pay { market, .. } | Act::Bid { market, .. } | Act::Offer { market, .. } | Act::Take { market, .. } => *market,
        };
        let h = m.claims.get_mut(&at).ok_or("no such market")?;
        match a {
            Act::Open { .. }
            | Act::Follow { .. }
            | Act::Show { .. }
            | Act::SeedDealer { .. }
            | Act::BearerTransfer { .. }
            | Act::AutopoieticVenue { .. }
            | Act::ShieldedLp { .. }
            | Act::VenuePrize { .. }
            | Act::DealerTrade { .. }
            | Act::PolytopeCover { .. }
            | Act::PolytopeSettle { .. }
            | Act::Split { .. }
            | Act::Redeem { .. } => unreachable!("done above"),
            Act::Merge { sets, spends_hex, records: told, to, fee, .. } => {
                let payout = Payout { to: to.to()?, fee: *fee, salt: spend_salt(&records(told)?) };
                let spends = spends_hex.iter().map(|s| spend(s)).collect::<Result<_, _>>()?;
                self.leaves(m, vec![(at, Move::Merge { sets: *sets, spends, payout, with: vec![] }, told)], &payout, to)
            }
            Act::Pay { spend_hex, records: told, .. } => {
                let salt = spend_salt(&records(told)?);
                self.alone(at, h, Move::Pay { spend: Box::new(spend(spend_hex)?), salt }, salt, told)
            }
            Act::Bid { batch, limit, lots, basket, salt_hex, owner_hex, payer, fee, .. } => {
                let t = ticket_of(false, *batch, *limit, *lots, basket, salt_hex, owner_hex)?;
                let (terms, deposit, name) = order(h, &t)?;
                let salt = short(&ticket::pay_in(&wide(&at), &[deposit], None, t.nonce()));
                let opening = Opening { exits: vec![], keys: vec![payer.account(env)?, at] };
                self.paid_for(env, m, payer, *fee, salt, opening.clone(), vec![(at, Move::Bid { deposit, terms, nonce: t.nonce(), opening }, &[])]).map_err(not_in)?;
                Ok(json!({ "deposit": hex::encode(name), "batch": dec(*batch) }))
            }
            Act::Offer { batch, limit, lots, basket, salt_hex, owner_hex, spends_hex, records: told, .. } => {
                let (terms, deposit, name) = order(h, &ticket_of(true, *batch, *limit, *lots, basket, salt_hex, owner_hex)?)?;
                let (salt, spends) = (spend_salt(&records(told)?), spends_hex.iter().map(|s| spend(s)).collect::<Result<_, _>>()?);
                self.alone(at, h, Move::Offer { deposit, terms, spends, salt }, salt, told).map_err(not_in)?;
                Ok(json!({ "deposit": hex::encode(name), "batch": dec(*batch) }))
            }
            Act::Take { deposit_hex, records: told, proof_hex, to, fee, signature_hex, .. } => {
                let notes = records(told)?;
                let name = decode_hex_exact("a deposit", deposit_hex)?;
                let salt = take_salt(&name, &notes);
                let proof = proof_hex.as_deref().map(|p| proof_of(p).map(Box::new)).transpose()?;
                let whom = to.as_ref().map(Taker::to).transpose()?.map(|t| (t, *fee));
                let action = Move::Take { name, notes, proof, to: whom, signature: decode_hex_exact("a signature", signature_hex)? };
                match to.as_ref().zip(whom) {
                    Some((t, (to, fee))) => self.leaves(m, vec![(at, action, told)], &Payout { to, fee, salt }, t),
                    None => self.alone(at, h, action, salt, told),
                }
            }
        }
    }

    /// Sets of all of `of` for one payer, who signs one transaction or none of it.
    fn split_all(&mut self, env: &Env, m: &mut Markets, of: &[Sets], payer: &Payer, fee: u64) -> Result<Value, String> {
        if of.is_empty() || of.len() > portfolio::MOST_MARKETS {
            return Err("sets of no market, or of too many".into());
        }
        let notes = of.iter().map(|s| records(&s.records)).collect::<Result<Vec<_>, _>>()?;
        let each: Vec<Root> = of.iter().zip(&notes).map(|(s, n)| split_salt(n, s.nonce)).collect();
        let (salt, with) = if let [one] = each[..] { (one, vec![]) } else { (portfolio::salt(&each), each) };
        let keys = std::iter::once(payer.account(env)?).chain(of.iter().map(|s| s.market)).collect();
        let opening = Opening { exits: vec![], keys };
        let mut moves: Vec<Moving<'_>> = vec![];
        for (s, notes) in of.iter().zip(notes) {
            moves.push((s.market, Move::Split { sets: s.sets, notes, proof: Box::new(proof_of(&s.proof_hex)?), nonce: s.nonce, opening: opening.clone(), with: with.clone() }, &s.records));
        }
        self.paid_for(env, m, payer, fee, salt, opening.clone(), moves)?;
        Ok(json!({ "sets": of.iter().map(|s| dec(s.sets)).collect::<Vec<_>>() }))
    }

    /// All members execute both books. Only the maker needs the dealer's proof.
    pub(crate) fn issue_claim(&mut self, env: &Env, a: &crate::markets::MarketAct, prove: bool) -> Result<Value, String> {
        use panzk_zkvm::solana_squared::step::{Signature, rights_proof::{Issue, RightsTx, Signed}};
        if matches!(a, crate::markets::MarketAct::PublishFeed { .. } | crate::markets::MarketAct::ResolveFeed { .. }) {
            return self.feed_action(env, a, prove);
        }
        if let crate::markets::MarketAct::Margin { order, signature_hex } = a {
            return self.margin_order(env, order, signature_hex, prove);
        }
        if let crate::markets::MarketAct::VenueOrder { order, signature_hex } = a {
            return self.venue_order(env, order, signature_hex, prove);
        }
        let crate::markets::MarketAct::DealerFill { owner_key, market, signer_pubkey_hex, number, kind, units, cost, fee, until, signature_hex } = a
            else { return Err("a single dealer fill".into()) };
        let mut m = self.state.markets.clone().ok_or("no markets")?;
        let h = m.claims.get_mut(market).ok_or("no such market")?;
        if h.market.state.outcome.is_some() { return Err("the market already has an outcome".into()); }
        let d = h.dealer.as_mut().ok_or("no dealer")?;
        if !signer_pubkey_hex.is_empty() || ProofMode::dealer(env, self.batch.ledger(), d) != ProofMode::L1Proof ||
            *units == 0 || units.unsigned_abs() >= LIMIT || *kind >= d.state.inventory.len() as u64 {
            return Err("not a supported one-time dealer fill".into());
        }
        let actor = vk_account(self.batch.ledger(), owner_key)?;
        let com = narrow(&actor.commitment).ok_or("holder commitment")?;
        let signed = Signed { by: Signature::from_bytes(&unhex("signature", signature_hex)?).ok_or("a one-time signature")?, until: *until };
        let mut receive = vec![0; d.state.inventory.len()];
        let mut deliver = receive.clone();
        (if *units > 0 { &mut deliver } else { &mut receive })[*kind as usize] = units.unsigned_abs();
        let (trade, proof, after) = BearerTrade::dealer(d, *owner_key, &receive, &deliver)?;
        let DealerMove::Trade { fill } = proof.action else { unreachable!() };
        if trade.moved.lamports != *cost { return Err("the dealer price changed".into()); }
        let delta = signed_delta(-i128::from(*cost) - i128::from(*fee))?;
        let parts = bound_dealer::Parties { holder: *owner_key, number: *number };
        let holder = leg(*owner_key, com, delta, (NATIVE, 0), Auth::Claimed);
        let issuer = leg(d.address, bound_dealer::dealer_commitment(&after)?, *cost, (NATIVE, 0), Auth::Claimed);
        let tx = RightsTx::new(*number, vec![issuer], vec![holder], trade.rights, *fee).map_err(why)?;
        let first = self.batch.claims().len();
        self.issue(&tx)?;
        let claims = &self.batch.claims()[first..];
        let desc = crate::core::dealer_descriptor()?;
        let key = d.registration(desc.digest())?;
        let run = bound_dealer::trade(&d.key, &d.state, &after, &fill, parts, Place::of(&env.inst, &claims[0]).ok_or("dealer leg")?.outs())?;
        run.check_leg(&env.inst, &claims[0], desc.digest())?;
        // Execute both books before spending time on a proof for this order.
        panzk_zkvm::solana_squared::step::rights_proof::run(&env.inst, &[0; 4], &tx, claims, &[&key], std::slice::from_ref(&signed)).map_err(why)?;
        if !matches!(&claims[1], Claim::Leg { nonce, .. } if *nonce == signed.by.nonce) { return Err("wrong holder nonce".into()); }
        if prove {
            let seed = env.seed(b"issued dealer right", &[&address_of(&tx.digest()), &self.slot().to_le_bytes()]);
            let proven = run.bound(&env.inst, &claims[0], &desc, bound_dealer::dealer_room(), seed)?;
            let program = ProgramCall::from_node_bytes(&proven.node_bytes().map_err(why)?)?;
            let issue = Issue { program, number: *number, changes: panzk_zkvm::solana_squared::step::rights_proof::Changes::Single { kind: *kind, units: *units }, signed };
            issue.checked(&env.inst, claims)?;
            self.set_proof(first, Proof::Issued(Box::new(issue)));
        } else {
            run.execute()?;
        }
        d.state = after;
        d.trades = d.trades.checked_add(1).ok_or("trade count overflow")?;
        d.fees_collected = d.fees_collected.checked_add(fill.fee).ok_or("fee overflow")?;
        let result = json!({"dealer": hex::encode(address_of(&d.address)), "trades": dec(d.trades), "netLamportsIntoDealer": cost.to_string()});
        self.state.markets = Some(m);
        Ok(result)
    }

    /// Permissionlessly seed a keyless Q62 hull `ScoringDealer` account on an open claims market.
    #[allow(clippy::too_many_arguments)]
    fn seed_dealer(&mut self, env: &Env, m: &mut Markets, market: Root, cfg: &DealerConfig, salt: Root, payer: &Payer, fee: u64) -> Result<Value, String> {
        let h = m.claims.get_mut(&market).ok_or("no such market")?;
        if h.market.state.outcome.is_some() {
            return Err("cannot seed a scoring dealer on a settled market".into());
        }
        if h.dealer.is_some() {
            return Err("this market already has a keyless scoring dealer".into());
        }
        let (states, nurbs, sample_states) = key_dealer_states(&h.market.key)?;
        let zero_state = ScoringDealerState {
            b: cfg.b,
            cash: 0,
            inventory: vec![0u64; h.market.key.basis.legs()],
            states,
            kappa_bps: cfg.kappa_bps,
            kappa_prime_bps: cfg.kappa_prime_bps,
        };
        let key = DealerKey::of(market, &zero_state, 0);
        let init_com = short(&dealer_commitment(&zero_state));
        let vk = vk_of(&VkDesc::ScoringDealer(key));
        self.register(vk);
        let address = self.batch.create(vk, None, init_com, 0).map_err(why)?;
        let leg_proof = ScoringDealerLeg { key, before: zero_state, action: DealerMove::Fund { amount: cfg.subsidy } };
        let (after, gain) = leg_proof.step()?;
        let out = cfg.subsidy.checked_add(fee).filter(|n| *n < LIMIT).ok_or("an amount")?;
        let from = payer.account(env)?;
        let opening = Opening { exits: vec![], keys: vec![from, address] };
        let (com, paid) = match payer {
            Payer::Account { signer_pubkey_hex, signature_hex } => {
                let com = narrow(&vk_account(self.batch.ledger(), &from)?.commitment).ok_or("a commitment")?;
                (com, Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?), signature: decode_hex_exact("a signature", signature_hex)? })
            }
            Payer::Note(x) => self.from_note(env, x, out, salt, opening)?,
        };
        let legs = vec![
            leg(from, com, -signed(out)?, (NATIVE, 0), Auth::Claimed),
            leg(address, short(&dealer_commitment(&after)), signed(gain as u64)?, (NATIVE, 0), Auth::Claimed),
        ];
        let proofs = vec![paid, Proof::ScoringDealer(Box::new(leg_proof))];
        self.run(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)?;
        let vault = ScoringDealerVault { address, key, state: after, nurbs, sample_states, trades: 0, fees_collected: 0 };
        let out_json = vault.view(env, self.batch.ledger());
        h.dealer = Some(vault);
        Ok(out_json)
    }

    /// Execute a permissionless trade directly against a claims market's keyless `ScoringDealer` (zero operator signature).
    #[allow(clippy::too_many_arguments)]
    fn dealer_trade(
        &mut self,
        env: &Env,
        m: &mut Markets,
        market: Root,
        receive: &[u64],
        deliver: &[u64],
        max_cost: Option<u64>,
        min_payout: Option<u64>,
        salt: Root,
        payer: &Payer,
        fee: u64,
    ) -> Result<Value, String> {
        let h = m.claims.get_mut(&market).ok_or("no such market")?;
        if h.market.state.outcome.is_some() {
            return Err("the market already has an outcome".into());
        }
        let d = h.dealer.as_mut().ok_or("this market has no keyless scoring dealer")?;
        let from = payer.account(env)?;
        let (trade, leg_proof, after) = BearerTrade::dealer(d, from, receive, deliver)?;
        let DealerMove::Trade { fill } = &leg_proof.action else { unreachable!() };
        let (fee_collected, debit) = (fill.fee, fill.debit);
        let gain = trade.moved.lamports;
        let trader_lamports = signed_delta(-i128::from(gain) - i128::from(fee))?;
        trade.dealer_limits(max_cost, min_payout)?;
        let opening = Opening { exits: vec![], keys: [from, d.address].into_iter().chain(trade.rights.keys()).collect() };
        let (com, paid) = match payer {
            Payer::Account { signer_pubkey_hex, signature_hex } => {
                let com = narrow(&vk_account(self.batch.ledger(), &from)?.commitment).ok_or("a commitment")?;
                (com, Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?), signature: decode_hex_exact("a signature", signature_hex)? })
            }
            Payer::Note(x) => {
                if trader_lamports >= 0 {
                    return Err("a shielded note pays into the dealer; use an account to receive a net payout".into());
                }
                let out = trader_lamports.unsigned_abs();
                self.from_note(env, x, out, salt, opening)?
            }
        };
        trade.execute(self, com, salt, fee, paid, Proof::ScoringDealer(Box::new(leg_proof)))?;
        d.state = after;
        d.trades = d.trades.saturating_add(1);
        d.fees_collected = d.fees_collected.saturating_add(fee_collected);
        Ok(json!({
            "dealer": hex::encode(address_of(&d.address)),
            "debit": debit.to_string(),
            "fee": dec(fee_collected),
            "netLamportsIntoDealer": gain.to_string(),
            "potential": d.state.potential().unwrap_or(0).to_string(),
            "inventory": numbers(&d.state.inventory),
            "view": d.view(env, self.batch.ledger()),
        }))
    }

    /// Verify a cross-market `PolytopeMarginCert` (+ optional `bands4.slbc` ZK proof) against live claims markets
    /// and record the verified collateral cover in place of separable `cover[m]`.
    #[allow(clippy::too_many_arguments)]
    fn polytope_cover(
        &mut self,
        env: &Env,
        m: &mut Markets,
        markets: &[Root],
        coef: &[Vec<i64>],
        prompt: bool,
        posted: u64,
        cert_hex: &str,
        bands_proof_hex: Option<&str>,
        bands_sets: Option<u64>,
        destinations: Option<&Destinations>,
        salt: Root,
        payer: &Payer,
        fee: u64,
    ) -> Result<Value, String> {
        if markets.is_empty() || markets.len() > portfolio::MOST_MARKETS || markets.len() != coef.len() {
            return Err("portfolio market count mismatch".into());
        }
        let replace = cover_slot(&m.polytope_covers, destinations.is_none() && env.is_told())?;
        let from = payer.account(env)?;
        let position = position(env, salt, coef, prompt, destinations)?;
        match (&position.destinations, payer) {
            (None, Payer::Account { .. }) => {}
            // A certified historical script may contain a spend that did
            // not name a refund wallet. Never admit another such deposit.
            (None, Payer::Note(_)) if env.is_told() => {}
            (Some([_, Destination::Account(k)]), Payer::Account { .. }) if *k == from => {}
            (Some([_, Destination::Note { pool, .. }]), Payer::Note(_)) if *pool == from => {}
            _ => return Err("polytope refund must be to the funding account or its authorized note address".into()),
        }
        if let Some(Destinations { claimant: Receiver::Account { signer_pubkey_hex }, .. }) = destinations {
            let pk = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
            let at = crate::markets::holding(&pk, 0);
            let account = vk_account(self.batch.ledger(), &at).map_err(|_| "missing polytope claimant account")?;
            if account.vk != wide(&vk_of(&VkDesc::Signer(pk))) {
                return Err("polytope claimant does not sign for the account".into());
            }
        }
        let mut terms = Vec::with_capacity(markets.len());
        let mut separable_collateral = 0u64;
        for (at, c) in markets.iter().zip(coef) {
            let h = m.claims.get(at).ok_or("no such market")?;
            let t = polytope_margin::Terms::of(&h.market.key).ok_or("market does not support polytope margin terms")?;
            let needed = c.iter().map(|n| n.min(&0).unsigned_abs()).max().unwrap_or(0);
            separable_collateral = separable_collateral
                .checked_add(needed.checked_mul(t.q()).ok_or("separable collateral overflow")?)
                .ok_or("separable collateral overflow")?;
            terms.push(t);
        }
        let cert_bytes = unhex("cert_hex", cert_hex)?;
        let cert = PolytopeMarginCert::from_bytes(&cert_bytes).ok_or("invalid PolytopeMarginCert bytes")?;
        let binding = portfolio::bands_binding(markets, &salt);
        let bands_proof = match (bands_proof_hex, bands_sets) {
            (Some(ph), Some(sets)) => Some(BandsCoverProof {
                sets,
                binding,
                proof: proof_of(ph)?,
            }),
            (None, None) => None,
            _ => return Err("bands_proof_hex and bands_sets must be provided together".into()),
        };
        let cover = CoverProof::Polytope { posted, cert, bands_proof };
        let verified_posted = portfolio::verify_coef_cover(&terms, coef, prompt, &cover, env.profile())?;
        let total = verified_posted.checked_add(fee).filter(|n| *n < LIMIT).ok_or("polytope collateral plus fee exceeds the ledger limit")?;
        let cover = Cover {
            owner: from,
            markets: markets.to_vec(),
            posted: verified_posted,
            separable_collateral,
            bands_sets,
            cert_digest: *blake3::hash(&cert_bytes).as_bytes(),
            position: position.digest(),
        };
        // Replaying a v1 deposit and restoring its original snapshot must
        // give exactly the same state and require the same opening.
        let position = position.destinations.is_some().then_some(position);
        let record = PolytopeCoverRecord { cover, position, settled: None, extra: 0, half: None };
        // A fresh keyless account per cover. Both payer paths authorize its address and
        // the full debit. Only the fee leaves the two accounts.
        let escrow = record.escrow();
        self.register(escrow.vk());
        let at = self.batch.create(escrow.vk(), None, escrow.commitment(), 0).map_err(why)?;
        let (com, paid) = match payer {
            Payer::Account { signer_pubkey_hex, signature_hex } => {
                let com = narrow(&vk_account(self.batch.ledger(), &from)?.commitment).ok_or("a commitment")?;
                (com, Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?), signature: decode_hex_exact("a signature", signature_hex)? })
            }
            Payer::Note(x) => self.from_note(env, x, total, salt, Opening { exits: vec![], keys: vec![from, at] })?,
        };
        let legs = vec![
            leg(from, com, -signed(total)?, (NATIVE, 0), Auth::Claimed),
            leg(at, escrow.commitment(), signed(verified_posted)?, (NATIVE, 0), Auth::Claimed),
        ];
        self.run(&Transaction { salt, legs, fee, ..Transaction::default() }, vec![paid, Proof::PolytopeCover(escrow)])?;
        let out = record.view(env, self.batch.ledger());
        if let Some(i) = replace {
            m.polytope_covers.remove(i);
        }
        m.polytope_covers.push(record);
        Ok(out)
    }

    /// The escrow, the resolved markets, signed account credits and at
    /// most one shield operation form one transaction with no closing fee.
    fn polytope_settle(&mut self, env: &Env, m: &mut Markets, escrow_hex: &str, receipts: &[Receipt], legacy: Option<&LegacyPosition>, only: Option<Share>) -> Result<Value, String> {
        let (i, release, plan) = settlement(env, m, self.batch.ledger(), escrow_hex, legacy, only)?;
        if receipts.len() != plan.accounts.len() {
            return Err("one signed receipt per polytope account credit".into());
        }
        let escrow = release.cover.escrow();
        let debit = plan.accounts.iter().map(|a| a.1).chain(plan.notes.iter().map(|n| n.amount)).try_fold(0u64, |s, n| s.checked_add(n)).ok_or("polytope debit overflow")?;
        let mut legs = vec![leg(escrow.address(), plan.after, -signed(debit)?, (NATIVE, 0), Auth::Claimed)];
        let mut proofs = vec![Proof::PolytopeSettle(Box::new(release.clone()))];
        for at in &release.cover.markets {
            let market = &m.claims.get(at).ok_or("no such market")?.market;
            let observed = market.leg(Move::Observe, self.slot())?;
            legs.push(leg(*at, commitment(market), 0, (NATIVE, 0), Auth::Claimed));
            proofs.push(Proof::Partition(Box::new(observed.leg)));
        }
        for (&(at, amount), receipt) in plan.accounts.iter().zip(receipts) {
            let pk = decode_hex_exact("signer_pubkey_hex", &receipt.signer_pubkey_hex)?;
            if crate::markets::holding(&pk, 0) != at {
                return Err("another recipient for polytope credit".into());
            }
            let com = narrow(&vk_account(self.batch.ledger(), &at)?.commitment).ok_or("an account commitment")?;
            legs.push(leg(at, com, signed(amount)?, (NATIVE, 0), Auth::Claimed));
            proofs.push(Proof::Signed { desc: VkDesc::Signer(pk), signature: decode_hex_exact("a receipt signature", &receipt.signature_hex)? });
        }
        let mut shielded = None;
        if let Some(pool) = plan.pool {
            if env.pool.as_ref().is_none_or(|p| p.notes != pool) {
                return Err("another pool for polytope notes".into());
            }
            let notes = self.state.notes.as_ref().ok_or("no shielded account")?;
            let made = notes.shield(plan.notes, 1, Opening { exits: vec![], keys: plan.keys }, self.slot())?;
            legs.push(leg(pool, made.after.commitment(), made.moved[0], (NATIVE, 0), Auth::Claimed));
            proofs.push(Proof::Shielded(Box::new(made.leg)));
            shielded = Some(made.after);
        }
        self.run(&Transaction { salt: plan.salt, legs, ..Transaction::default() }, proofs)?;
        if let Some(after) = shielded {
            let records = plan.records.iter().map(|r| ShieldedRecordWire {
                commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None,
            }).collect();
            self.notes_made(after, plan.records.iter().map(|r| r.cm), records);
        }
        let c = &mut m.polytope_covers[i];
        c.position = Some(release.position);
        match release.pays {
            Pays::First(side) => c.half = Some((plan.paid, side)),
            Pays::Both | Pays::Last { .. } => (c.settled, c.extra) = (Some(plan.paid), plan.extra),
        }
        let left = net(&vk_account(self.batch.ledger(), &escrow.address())?.port, NATIVE);
        // A share that went first leaves the other and whatever came beside it. A claim that goes last leaves direct credits behind.
        let emptied = left == 0 || matches!(release.pays, Pays::First(_) | Pays::Last { first: Side::Refund });
        if !c.backed(self.batch.ledger()) || !emptied {
            return Err("polytope escrow did not close".into());
        }
        Ok(c.view(env, self.batch.ledger()))
    }

    /// Notes of all of `of` for one payee, in one transaction.
    fn redeem_all(&mut self, m: &mut Markets, of: &[Redeems], to: &Taker, fee: u64) -> Result<Value, String> {
        if of.is_empty() || of.len() > portfolio::MOST_MARKETS {
            return Err("notes of no market, or of too many".into());
        }
        let left = of.iter().map(|x| records(&x.records)).collect::<Result<Vec<_>, _>>()?.concat();
        let payout = Payout { to: to.to()?, fee, salt: spend_salt(&left) };
        let gone = |x: &Redeems| {
            let k = &m.claims.get(&x.market).ok_or("no such market")?.market;
            let pays = k.state.outcome.as_ref().and_then(|o| k.key.pays(o)).ok_or("the market has no outcome")?;
            let worth = x.notes.iter().try_fold(0u64, |s, n| s.checked_add(n.amount.checked_mul(*pays.get(usize::from(n.leg))?)?));
            Ok::<_, String>(Part { market: x.market, gone: worth.ok_or("an amount, or no such leg")? })
        };
        let with = if of.len() == 1 { vec![] } else { of.iter().map(gone).collect::<Result<Vec<_>, _>>()? };
        let mut moves: Vec<Moving<'_>> = vec![];
        for x in of {
            let notes = x.notes.iter().map(|n| Ok(Redeemed { leg: n.leg, amount: n.amount, spend: spend(&n.spend_hex)? })).collect::<Result<_, String>>()?;
            moves.push((x.market, Move::Redeem { notes, payout, with: with.clone() }, &x.records));
        }
        self.leaves(m, moves, &payout, to)
    }

    /// Moves of markets that an account of the ledger or a shielded note pays for, in the transaction that `opening` opens with `salt`.
    #[allow(clippy::too_many_arguments)]
    fn paid_for(&mut self, env: &Env, m: &mut Markets, payer: &Payer, fee: u64, salt: Root, opening: Opening, moves: Vec<Moving<'_>>) -> Result<(), String> {
        let from = payer.account(env)?;
        let (mut legs, mut proofs, mut all) = (vec![], vec![], fee);
        for (at, action, told) in moves {
            let h = m.claims.get_mut(&at).ok_or("no such market")?;
            let made = h.market.leg(action, self.slot())?;
            all = u64::try_from(made.moved).ok().and_then(|n| all.checked_add(n)).ok_or("an amount")?;
            legs.push(leg(at, commitment(&made.after), made.moved, (NATIVE, 0), Auth::Claimed));
            h.take(at, made.after, told, &mut self.state.records);
            proofs.push(Proof::Partition(Box::new(made.leg)));
        }
        let out = Some(all).filter(|n| *n < LIMIT).ok_or("an amount")?;
        let (com, paid) = match payer {
            Payer::Account { signer_pubkey_hex, signature_hex } => {
                let com = narrow(&vk_account(self.batch.ledger(), &from)?.commitment).ok_or("a commitment")?;
                (com, Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?), signature: decode_hex_exact("a signature", signature_hex)? })
            }
            Payer::Note(x) => self.from_note(env, x, out, salt, opening)?,
        };
        legs.insert(0, leg(from, com, -signed(out)?, (NATIVE, 0), Auth::Claimed));
        proofs.insert(0, paid);
        self.run(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)
    }

    /// Resolve each batch of the halls whose window is over and that somebody waits for. Everybody who makes the batch makes the same.
    pub(crate) fn clear_claims(&mut self, m: &mut Markets) -> Result<usize, String> {
        let (slot, seq, mut n) = (self.slot(), self.state.seq, 0);
        for (at, h) in &mut m.claims {
            let Some(hall) = partition_hall::market(&h.market.key).filter(|_| h.market.state.outcome.is_none()) else { continue };
            let due: BTreeSet<u64> = h.market.opened().values().map(|t| t.batch).filter(|b| hall.window(*b).is_some_and(|(closes, dead)| closes <= slot && slot < dead)).collect();
            for b in due {
                let resolution = h.market.clearing(b)?;
                self.alone(*at, h, Move::Clear { resolution: resolution.clone() }, [b, u64::from_le_bytes(*b"ssq-legs"), at[0], at[1]], &[])?;
                h.cleared = Some((seq, resolution));
                n += 1;
            }
        }
        Ok(n)
    }

    /// Burn the legs that nobody would have, of the markets that have an outcome, where they are paid something: that stays in the account for good, and nobody has it. Everybody who makes the
    /// batch makes the same.
    pub(crate) fn burn_claims(&mut self, m: &mut Markets) -> Result<usize, String> {
        let mut n = 0;
        for (at, h) in &mut m.claims {
            let (Some(outcome), Some(hall)) = (h.market.state.outcome, &h.market.state.hall) else { continue };
            let pays = h.market.key.pays(&outcome).ok_or("the market's basis")?;
            let stranded: Vec<u16> = (0..).zip(hall.stranded.iter().zip(&pays)).filter(|(_, (n, p))| **n != 0 && **p != 0).map(|(i, _)| i).collect();
            for i in stranded {
                self.alone(*at, h, Move::Burn { leg: i }, [i.into(), u64::from_le_bytes(*b"ssq-burn"), at[0], at[1]], &[])?;
                n += 1;
            }
        }
        Ok(n)
    }

    /// End each market whose number is known by now, or whose time is over. Everybody who makes the batch makes the same.
    pub(crate) fn settle_claims(&mut self, env: &Env, m: &mut Markets) -> Result<usize, String> {
        let (slot, mut n) = (self.slot(), 0);
        for (at, h) in &mut m.claims {
            if h.finality.is_some() {
                continue;
            }
            let Some(action) = ends(env, h, slot) else { continue };
            self.alone(*at, h, action, [slot, u64::from_le_bytes(*b"ssq-ends"), at[0], at[1]], &[])?;
            h.shown.clear();
            n += 1;
        }
        Ok(n)
    }

    /// A move that no other account has a part in.
    fn alone(&mut self, at: Root, h: &mut Held, action: Move, salt: Root, told: &[ShieldedRecordWire]) -> Result<Value, String> {
        let made = h.market.leg(action, self.slot())?;
        let legs = vec![leg(at, commitment(&made.after), 0, (NATIVE, 0), Auth::Claimed)];
        h.take(at, made.after, told, &mut self.state.records);
        self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Partition(Box::new(made.leg))])?;
        Ok(Value::Null)
    }

    /// Moves of markets by which lamports leave, for one payee.
    fn leaves(&mut self, m: &mut Markets, moves: Vec<Moving<'_>>, p: &Payout, to: &Taker) -> Result<Value, String> {
        let (mut legs, mut proofs, mut exits, mut gone) = (vec![], vec![], vec![], 0u64);
        for (at, action, told) in moves {
            let h = m.claims.get_mut(&at).ok_or("no such market")?;
            let made = h.market.leg(action, self.slot())?;
            gone = gone.checked_add(made.moved.unsigned_abs()).ok_or("an amount")?;
            legs.push(leg(at, commitment(&made.after), made.moved, (NATIVE, 0), Auth::Claimed));
            h.take(at, made.after, told, &mut self.state.records);
            proofs.push(Proof::Partition(Box::new(made.leg)));
        }
        let n = gone.checked_sub(p.fee).filter(|n| *n != 0).ok_or("less than the fee")?;
        match (p.to, to) {
            (To::Here(k), Taker::Account { signer_pubkey_hex, signature_hex }) => {
                let com = narrow(&vk_account(self.batch.ledger(), &k)?.commitment).ok_or("a commitment")?;
                legs.push(leg(k, com, signed(n)?, (NATIVE, 0), Auth::Claimed));
                proofs.push(Proof::Signed { desc: VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?), signature: decode_hex_exact("a signature", signature_hex)? });
            }
            (To::Above(k), _) => exits.push(Crossing::value(k, n)),
            _ => return Err("an account without its signature".into()),
        }
        self.run(&Transaction { salt: p.salt, legs, exits, fee: p.fee, writes: vec![] }, proofs)?;
        Ok(json!({ "lamports": dec(n) }))
    }

    /// A shielded note pays `out` in the transaction that `opening` opens with `salt`: the shielded account's commitment, and what shows the leg.
    pub(crate) fn from_note(&mut self, env: &Env, x: &NotePays, out: u64, salt: Root, opening: Opening) -> Result<(Root, Proof), String> {
        let pool = env.pool.as_ref().ok_or("no shielded account")?;
        let s = spend(&x.spend_wire_hex)?;
        crate::book::recorded(x.change.as_ref(), &s.made[0])?;
        let there = self.state.notes.as_deref().ok_or("no shielded account")?;
        let tx = tx_of(&salt, &[], opening.keys.iter().copied());
        fresh(env, self, there, &s, out, &pay_binding(&there.scope(), &tx, out))?;
        let (made, nfs) = (s.made, s.nullifiers);
        let paid = there.paid(s, out, salt, opening, self.slot())?;
        let com = paid.after.commitment();
        self.notes_made(paid.after, made, x.change.iter().cloned().collect());
        self.spent(&pool.shielded, nfs);
        Ok((com, Proof::Shielded(Box::new(paid.leg))))
    }
}

impl Held {
    /// The lamports of burned legs, which its account has for good.
    fn burned(&self) -> u64 {
        self.market.state.hall.as_ref().map_or(0, |h| h.burned)
    }

    /// The market at `at` after a move. Of the records those count that are of its notes, and they go with the batch's.
    fn take(&mut self, at: Root, after: Market, told: &[ShieldedRecordWire], batch: &mut BatchNotes) {
        let old = self.market.leaves().len();
        for r in told {
            if let Some(i) = after.leaves()[old..].iter().position(|l| hex::encode(l) == r.commitment_hex.to_ascii_lowercase()) {
                batch.markets.push((at, ShieldedRecordWire { leaf_index: (old + i) as u64, sealed_hex: None, ..r.clone() }));
            }
        }
        self.market = after;
    }
}

// --- What a node tells of them ---

fn numbers(l: &[u64]) -> Vec<Value> {
    l.iter().map(|n| dec(*n)).collect()
}

/// The hall of a market: its batch, whose orders wait, what has come of whose order, and the last prices.
fn hall_view(h: &Held, slot: u64) -> Value {
    let Some((m, hall)) = partition_hall::market(&h.market.key).zip(h.market.state.hall.as_ref()) else { return Value::Null };
    let batch = slot.saturating_sub(m.start) / m.open;
    // Index the open orders only. The book's iteration order determines both response arrays.
    let open: HashMap<_, _> = h.market.opened().iter().filter_map(|(n, t)| {
        let (_, dead) = m.window(t.batch)?;
        (slot < dead).then_some((*n, (t, dead)))
    }).collect();
    let (mut waiting, mut ended) = (Vec::new(), Vec::new());
    for (n, x) in hall.book.entries() {
        if let Some(&(t, dead)) = open.get(n) {
            waiting.push(json!({ "deposit": hex::encode(n), "batch": dec(t.batch), "sell": t.sell, "basket": [t.basket.0, t.basket.1],
                "limit": dec(t.limit), "lots": dec(t.lots), "owner": hex::encode(t.owner), "late": dec(dead) }));
            if x.stage == Stage::Waiting {
                continue;
            }
        }
        let Ok(mut sums) = x.quote_leave(&m, slot) else { continue };
        let money = sums.remove(&NATIVE).unwrap_or(0);
        let legs = sums.into_iter().map(|(asset, amount)| json!({ "leg": asset - 1, "amount": dec(amount) })).collect();
        let mut row = json!({ "deposit": hex::encode(n), "batch": dec(x.deposit.batch), "owner": hex::encode(x.deposit.owner), "lamports": dec(money) });
        row["legs"] = Value::Array(legs);
        ended.push(row);
    }
    let last = h.cleared.as_ref().map(|(seq, r)| {
        json!({ "seq": dec(*seq), "batch": dec(r.batch), "prices": r.prices.iter().map(ToString::to_string).collect::<Vec<_>>(), "sets": r.sets.to_string(), "orders": r.listed.len() })
    });
    let mut view = json!({
        "most": dec(m.shape.max_quantity()), "batch": dec(batch), "closes": dec(m.window(batch).map_or(0, |w| w.0)),
        "waiting": null, "ended": null, "last": last,
    });
    view["waiting"] = Value::Array(waiting);
    view["ended"] = Value::Array(ended);
    view
}

/// What a market's hall is under, as its key has it.
fn hall_terms(x: &HallTerms) -> Value {
    json!({ "lot": dec(x.lot), "level": dec(x.level), "levels": x.levels, "start": dec(x.start), "open": dec(x.open), "clear": dec(x.clear) })
}

fn rule_bytes(k: &MarketKey) -> Vec<u8> {
    let mut b = vec![];
    k.rule.write(&mut b);
    b
}

pub fn view(env: &Env, ledger: &Ledger, m: &Markets, slot: u64) -> Value {
    let one = |(k, h): (&Root, &Held)| {
        let key = &h.market.key;
        let outcome = h.market.state.outcome;
        // The shape that the account's key has. On condition of another question a market's number is that of a leg, and the prices between them are in its rule ([`ClaimsConfig::key`]).
        let shape = match Shape::of(&key.basis).as_ref().unwrap_or(&h.of.shape) {
            Shape::Ranges { cuts } => json!({ "ranges": { "cuts": numbers(cuts) } }),
            Shape::Tranches { attach } => json!({ "tranches": { "attach": numbers(attach) } }),
            Shape::Loan { unit, owed } => json!({ "loan": { "unit": dec(*unit), "owed": numbers(owed) } }),
            Shape::Forecast { cells, width, degree } => json!({ "forecast": { "cells": cells, "width": dec(*width), "degree": degree } }),
            Shape::Curve { degree, knots, step } => json!({ "curve": { "degree": degree, "knots": numbers(knots), "step": dec(*step) } }),
        };
        // The finality account commits to the Ethereum checkpoint and the Base
        // height at opening. A later change of network pins cannot move either.
        // It reports an outcome but grants no permission to trade claims.
        let observation = h.finality.as_ref().map(|s| {
            use panzk_zkvm::solana_squared::l2_rollup_finality::leg;
            json!({
                "ethereumCheckpoint": hex::encode(leg::checkpoint(s)),
                "baseBlock": dec(s[4]),
                "pool": hex::encode(canonical_markets::BASE_WETH_USDC),
            })
        });
        json!({
            "proofMode": ProofMode::Unproved,
            "l1Proved": env.proved,
            "baseObservation": observation,
            "name": h.of.name, "reads": if h.of.rule_hex.is_some() { json!("rule") } else { json!(h.of.reads) }, "sets": dec(h.market.state.sets),
            "now": if h.of.rule_hex.is_some() { Value::Null } else { dec(h.of.reads.of(&m.clmm)) },
            "watch": outcomes::view(&h.of.watch, h.of.given.as_ref(), slot),
            // What a wallet makes the account's key of, and compares with the ledger's.
            "of": {
                "address": hex::encode(address_of(k)), "shape": shape, "legs": h.of.legs, "q": dec(key.q), "opens": dec(key.opens), "deadline": dec(key.deadline),
                "epochSlots": dec(key.epoch_slots), "rule": hex::encode(rule_bytes(key)), "hall": key.hall.as_ref().map(hall_terms),
                "profile": if env.profile() == BinZkProfile::Standard128 { "standard128" } else { "everyday80" },
            },
            "outcome": outcome.map(|o| json!({ "number": if let Outcome::Valid(x) = o { dec(x) } else { Value::Null }, "pays": numbers(&key.pays(&o).unwrap_or_default()) })),
            "notes": h.market.leaves().len(),
            "hall": hall_view(h, slot),
            "dealer": h.dealer.as_ref().map(|d| d.view(env, ledger)),
        })
    };
    Value::Array(m.claims.iter().map(one).collect())
}

/// Full `GET /claims` view: live claims markets (with keyless `ScoringDealer` Q62 hull quotes & NURBS density)
/// plus verified cross-market `PolytopeMarginCert` covers.
pub fn endpoint_view(env: &Env, ledger: &Ledger, m: &Markets, slot: u64) -> Value {
    json!({
        "l1Proved": env.proved,
        "slot": dec(slot),
        "claims": view(env, ledger, m, slot),
        "polytopeCovers": m.polytope_covers.iter().map(|c| c.view(env, ledger)).collect::<Vec<_>>(),
    })
}

/// Quote a trade against a claims market's keyless Q62 hull `ScoringDealer`.
pub fn quote_dealer(env: &Env, ledger: &Ledger, m: &Markets, address: &str, receive: &[u64], deliver: &[u64]) -> Result<Value, String> {
    let h = m.claims.get(&key_of(&decode_hex_exact("a market", address)?)).ok_or("no such market")?;
    if h.market.state.outcome.is_some() { return Err("the market already has an outcome".into()); }
    let d = h.dealer.as_ref().ok_or("this market has no keyless scoring dealer")?;
    let fill = quote_bearer_fill(&d.state, receive.to_vec(), deliver.to_vec())?;
    let (after, gain) = ScoringDealerLeg { key: d.key, before: d.state.clone(), action: DealerMove::Trade { fill: fill.clone() } }.step()?;
    Ok(json!({
        "dealer": hex::encode(address_of(&d.address)),
        "debit": fill.debit.to_string(),
        "fee": dec(fill.fee),
        "netLamportsIntoDealer": gain.to_string(),
        "potentialBefore": d.state.potential().unwrap_or(0).to_string(),
        "potentialAfter": after.potential().unwrap_or(0).to_string(),
        "inventoryAfter": numbers(&after.inventory),
        "current": d.view(env, ledger),
    }))
}

/// Solve a cross-market [`PolytopeMarginCert`] across live claims markets, optionally proving the full system and any compatible four-band commitment.
pub fn quote_portfolio_margin(
    env: &Env,
    m: &Markets,
    markets: &[Root],
    coef: &[Vec<i64>],
    prompt: bool,
    salt: Root,
    prove_bands: bool,
    destinations: Option<&Destinations>,
) -> Result<Value, String> {
    if markets.is_empty() || markets.len() > portfolio::MOST_MARKETS || markets.len() != coef.len() {
        return Err("portfolio market count mismatch".into());
    }
    let terms: Vec<polytope_margin::Terms> = markets
        .iter()
        .map(|at| {
            let h = m.claims.get(at).ok_or("no such market")?;
            polytope_margin::Terms::of(&h.market.key).ok_or("market does not support polytope margin terms")
        })
        .collect::<Result<_, _>>()?;
    let binding = portfolio::bands_binding(markets, &salt);
    let opening = position(env, salt, coef, prompt, destinations)?;
    let position = opening.digest();
    if prove_bands {
        use panzk_zkvm::solana_squared::venue_circuit::general::quote;
        let mut rng = XofRng::from_seed(env.seed(b"polytope-bands4", &[&binding]));
        let plan = portfolio::prove_coef_polytope_cover(&terms, coef, prompt, &binding, env.profile(), &mut rng)?;
        let CoverProof::Polytope { posted, cert, bands_proof } = plan.proof else { unreachable!() };
        let cert_hex = hex::encode(cert.to_bytes());
        let named: Vec<_> = markets.iter().copied().zip(terms).collect();
        let run = quote::statement(&env.inst, &named, &opening, posted, &cert)?;
        let proof = quote::prove(&run, env.seed(b"polytope-margin-system", &[&binding,&address_of(&position)]))?;
        Ok(json!({
            "marginProof": {
                "instance": hex::encode(address_of(&env.inst)),
                "facets": cert.weights.len(),
                "thresholds": cert.lits.len(),
                "proofHex": hex::encode(proof),
            },
            "posted": dec(posted),
            "separableCollateral": dec(plan.separable_collateral),
            "savings": dec(plan.separable_collateral.saturating_sub(posted)),
            "unit": dec(cert.unit),
            "certHex": cert_hex,
            "bindingHex": hex::encode(&binding),
            "positionHex": hex::encode(address_of(&position)),
            "bandsSets": bands_proof.as_ref().map(|b| dec(b.sets)),
            "bandsProofHex": bands_proof.as_ref().map(|b| hex::encode(b.proof.to_bytes())),
            "bands4Proven": bands_proof.is_some(),
        }))
    } else {
        let separable_collateral = terms
            .iter()
            .zip(coef)
            .try_fold(0u64, |acc, (t, c)| {
                let needed = c.iter().map(|n| n.min(&0).unsigned_abs()).max().unwrap_or(0);
                acc.checked_add(needed.checked_mul(t.q())?)
            })
            .ok_or("separable collateral overflow")?;
        let book = polytope_margin::Book::new(terms, coef.to_vec(), prompt).ok_or("invalid polytope book")?;
        let (posted, cert) = book.solve().map_err(|e| format!("polytope margin solve failed: {e}"))?;
        Ok(json!({
            "posted": dec(posted),
            "separableCollateral": dec(separable_collateral),
            "savings": dec(separable_collateral.saturating_sub(posted)),
            "unit": dec(cert.unit),
            "certHex": hex::encode(cert.to_bytes()),
            "bindingHex": hex::encode(&binding),
            "positionHex": hex::encode(address_of(&position)),
            "bandsSets": Value::Null,
            "bandsProofHex": Value::Null,
            "bands4Proven": false,
        }))
    }
}

/// What each leg of a set is paid at each of `at`.
pub fn pays(m: &Markets, address: &str, at: &[u64]) -> Result<Value, String> {
    let h = m.claims.get(&key_of(&decode_hex_exact("a market", address)?)).ok_or("no such market")?;
    let one = |x: &u64| Ok(numbers(&h.market.key.pays(&Outcome::Valid(*x)).ok_or("the market's basis")?));
    Ok(json!({ "pays": at.iter().take(256).map(one).collect::<Result<Vec<_>, String>>()? }))
}

/// What the order `t` would come to now in a market's hall, if nobody else came. Its limit is in the hall's levels.
pub fn fills(m: &Markets, address: &str, slot: u64, (basket, sell, limit, lots): (&[u8; 2], bool, u64, u64)) -> Result<Value, String> {
    let h = m.claims.get(&key_of(&decode_hex_exact("a market", address)?)).ok_or("no such market")?;
    let market = partition_hall::market(&h.market.key).filter(|_| h.market.state.outcome.is_none()).ok_or("a market whose legs are not traded")?;
    let batch = slot.saturating_sub(market.start) / market.open;
    let t = Ticket { batch, limit, lots, sell, basket: (basket[0], basket[1]), owner: [0; 32], salt: [0; 24] };
    would_fill(&market, t, h.market.opened().values().filter(|t| t.batch == batch).map(|t| Ok(*t)))
}

/// A market's notes as everybody sees them, by which a wallet finds its own. `records` are those that this node has, and `whole` whether they are all.
pub fn notes<'a>(m: &Markets, at: &Root, records: impl Iterator<Item = &'a ShieldedRecordWire>, whole: bool) -> Result<Value, String> {
    let h = m.claims.get(at).ok_or("no such market")?;
    let record = |r: &ShieldedRecordWire| json!({ "commitment": r.commitment_hex, "leafIndex": dec(r.leaf_index), "ciphertext": r.ciphertext_hex, "body": r.body_hex, "sealed": null });
    let (leaves, spent) = (h.market.leaves().iter().map(hex::encode), h.market.spent().iter().map(|x| hex::encode(x.0)));
    Ok(json!({
        "leaves": leaves.collect::<Vec<_>>(), "spent": spent.collect::<Vec<_>>(), "recordsWhole": whole,
        "records": records.map(record).collect::<Vec<_>>(),
        "key_hex": hex::encode(h.market.key.to_bytes()), "history_hex": hex::encode(h.market.to_bytes()),
    }))
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "claims_tests.rs"]
mod tests;

#[cfg(test)]
mod dealer_grid_tests {
    use super::*;

    #[test]
    fn forecast_and_loan_grids_cover_every_payout() {
        let loan = Basis::Waterfall { unit: 1, owed: vec![6] };
        let forecast = Basis::Spline { cells: 1, width: 4, degree: 1 };
        let points = finite_prices(&loan, 8).unwrap();
        assert_eq!(points, [0, 1, 2, 3, 6]);
        assert_eq!(finite_prices(&forecast, 8).unwrap(), [0,1,2,3,4]);
        for basis in [loan, forecast, Basis::Waterfall { unit: 17, owed: vec![0,2,13,13,57] }] {
            let prices = finite_prices(&basis,8).unwrap();
            for x in (0..=1000).chain([u64::MAX]) {
                let i = prices.partition_point(|&p| p <= x) - 1;
                assert_eq!(basis.pays(8, prices[i]), basis.pays(8, x));
            }
        }
        assert!(finite_prices(&Basis::Spline { cells: 1, width: 511, degree: 1 }, 8).is_none());
        assert!(finite_prices(&Basis::Waterfall { unit: 1, owed: vec![1_000_000_000_000] }, 100_000_000).is_none());
    }

    #[test]
    fn matrix_prices_separates_exact_q62_from_convex_hull_validity() {
        let half = Q62_ONE / 2;
        // Binary ranges + even failure row: 3 states give odd weight on the half-row,
        // so the exact convex combination is not a Q62 multiple (`exact == false`),
        // yet the rounded marginals sum to Q62_ONE within < 1 ULP (Dutch-book free).
        let with_failure = ScoringDealerState {
            b: 256,
            cash: 5_000_000,
            inventory: vec![0, 0],
            states: vec![vec![Q62_ONE, 0], vec![0, Q62_ONE], vec![half, half]],
            kappa_bps: 30,
            kappa_prime_bps: 15,
        };
        let (p, nums, exact) = matrix_prices(&with_failure).expect("valid 3-state matrix");
        assert!(!exact, "odd failure weight leaves a half-ULP remainder");
        assert_eq!(p.iter().map(|&v| u128::from(v)).sum::<u128>(), u128::from(Q62_ONE));
        assert_eq!(nums.iter().copied().sum::<u128>(), 1u128 << 124);
        for (&pj, &nj) in p.iter().zip(&nums) {
            assert!((u128::from(pj) << 62).abs_diff(nj) < u128::from(Q62_ONE));
        }

        // Pure 2-state simplex at equal inventory is exact in Q62.
        let exact_state = ScoringDealerState {
            states: vec![vec![Q62_ONE, 0], vec![0, Q62_ONE]],
            ..with_failure.clone()
        };
        let (p2, _, exact2) = matrix_prices(&exact_state).expect("valid 2-state matrix");
        assert!(exact2);
        assert_eq!(p2, vec![half, half]);

        // A payoff row that violates unit sum must be rejected (never Dutch-book free).
        let mut malformed = with_failure;
        malformed.states[0][0] -= 1;
        assert!(matrix_prices(&malformed).is_none());
    }
}
