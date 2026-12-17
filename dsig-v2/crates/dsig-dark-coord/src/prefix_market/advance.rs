//! Exact cost of a public advance schedule. No private inputs or signatures
//! are needed for pricing. The base ledger continues to pay the original
//! entitlements. Executing an advance would require separate authority to
//! offset payments, a funded sponsor and a shared consumption record.
//!
//! See docs/Coordination/Advance.lean, in particular homogeneous and exact.
//! This relies on identical, independent lane semantics; do not reuse it for
//! a program with cross-lane limits or different legs in different slots.

use super::{ASSETS, Accounts, Balance, Clear, Leg, OWNERS, Packed, Program, SLOTS, WORDS};

/// A maximizing *public hypothetical* outcome for one asset. It need not be
/// the same profile as the maximizing outcome of the other asset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scenario {
    Expiry,
    /// Repeat the six-bit profile in all 64 slots. Bit 2*i+b chooses
    /// selector b for owner i.
    Broadcast(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Quote {
    /// Additional cover **beyond** the amounts already in the book.
    /// Sums of three independent u64 demands fit in u128.
    pub cover: [u128; ASSETS],
    pub witness: [Scenario; ASSETS],
    /// For comparison, protect each holder's worst shortfall in isolation.
    pub separate: [u128; ASSETS],
}

/// The 64 public scenarios for a given program. No choice by an actual
/// wallet is observed by this table.
pub struct Schedule {
    timeout: Accounts,
    scenarios: [Accounts; SLOTS],
}

const _: () = assert!(SLOTS == (1 << (OWNERS * 2)) && SLOTS == u64::BITS as usize);

impl Program {
    /// Compile every single-slot profile into one ordinary word-parallel
    /// clearing pass. A resulting bit prices 64 copies of the same slot.
    pub fn advance_schedule(&self) -> Schedule {
        let live = self.plan(&mut Packed(&mut Clear), |wire| {
            let bit = 2 * (wire / WORDS) + wire % WORDS;
            // 0xaaaa..., 0xcccc..., 0xf0f0..., ... through the sixth plane.
            !(u64::MAX / (1 + (1u64 << (1 << bit))))
        });
        let mut scenarios = [[[0; ASSETS]; OWNERS]; SLOTS];
        for (
            &Leg {
                payer,
                payee,
                asset,
                ..
            },
            word,
        ) in self.legs.iter().zip(live)
        {
            for (profile, accounts) in scenarios.iter_mut().enumerate() {
                let owner = if word >> profile & 1 == 1 {
                    payee
                } else {
                    payer
                };
                accounts[owner as usize][asset as usize] += SLOTS as u64;
            }
        }
        Schedule {
            timeout: self.reservations(),
            scenarios,
        }
    }
}

/// What remains payable if a holder has already received its floor. A
/// shortfall is absorbed by the sponsor. Excess stays with this holder.
pub fn reconcile(floor: Balance, original: Balance) -> (Balance, Balance) {
    (
        std::array::from_fn(|i| original[i].saturating_sub(floor[i])),
        std::array::from_fn(|i| floor[i].saturating_sub(original[i])),
    )
}

/// Illustrate the least sponsor draw under separately consented loss limits.
/// `remaining` excludes floors already paid. The priority order protects
/// account 0 first, then 1, then 2. This is an accounting calculation on
/// opened amounts, not a release operation on the ledger.
pub fn waterfall(
    floors: Accounts,
    payouts: Accounts,
    limits: Accounts,
) -> (Accounts, [u128; ASSETS]) {
    let mut remaining = [[0; ASSETS]; OWNERS];
    let mut draw = [0u128; ASSETS];
    for i in 0..OWNERS {
        let (extra, deficit) = reconcile(floors[i], payouts[i]);
        remaining[i] = extra;
        for a in 0..ASSETS {
            draw[a] += u128::from(deficit[a]);
        }
    }
    for i in (0..OWNERS).rev() {
        for (a, need) in draw.iter_mut().enumerate() {
            let cut = u128::from(limits[i][a].min(remaining[i][a])).min(*need);
            remaining[i][a] -= cut as u64;
            *need -= cut;
        }
    }
    (remaining, draw)
}

impl Schedule {
    pub fn price(&self, floors: Accounts) -> Quote {
        self.with_loss_limits(floors, [[0; ASSETS]; OWNERS])
    }

    /// Maximal net draw if each owner explicitly subordinates at most
    /// `limits[i][a]` of its surplus. The 64-profile reduction follows from
    /// Coordination.Waterfall.budget_exact. The net draw may leak the outcome.
    pub fn with_loss_limits(&self, floors: Accounts, limits: Accounts) -> Quote {
        let mut cover = [0; ASSETS];
        let mut witness = [Scenario::Expiry; ASSETS];
        let mut peak = [[0; ASSETS]; OWNERS];
        let expiry = std::iter::once((Scenario::Expiry, &self.timeout));
        let posted = self
            .scenarios
            .iter()
            .enumerate()
            .map(|(i, a)| (Scenario::Broadcast(i as u8), a));
        for (scenario, pay) in expiry.chain(posted) {
            let (_, cost) = waterfall(floors, *pay, limits);
            for ((f, &p), maximum) in floors.iter().zip(pay).zip(&mut peak) {
                let (_, draw) = reconcile(*f, p);
                for (a, &d) in draw.iter().enumerate() {
                    maximum[a] = maximum[a].max(d);
                }
            }
            for a in 0..ASSETS {
                if cost[a] > cover[a] {
                    cover[a] = cost[a];
                    witness[a] = scenario;
                }
            }
        }
        let separate = std::array::from_fn(|a| peak.iter().map(|m| u128::from(m[a])).sum());
        Quote {
            cover,
            witness,
            separate,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Compare the packed price compiler with the actual clear payout
    // calculation for a wallet broadcasting one selector vector.
    fn actual(p: &Program, vector: [u64; 6]) -> Accounts {
        let mut words = [0u64; super::super::WIDTH];
        for (i, w) in vector.iter().enumerate() {
            words[(i / 2) * WORDS + i % 2] = *w;
        }
        let totals = p.totals(&mut Clear, &words);
        std::array::from_fn(|i| [totals[2 * i], totals[2 * i + 1]])
    }

    #[test]
    fn all_six_planes_match_the_clear_interpreter() {
        // Each payer has two optional instructions, prefix-ordered.
        let legs: [Leg; 6] = std::array::from_fn(|i| Leg {
            payer: (i / 2) as u8,
            payee: ((i / 2 + 1) % 3) as u8,
            asset: (i % 2) as u8,
            selector: (i % 2) as u8,
            clauses: [None, Some(0)],
        });
        let p = Program::compile([3; 32], &legs).unwrap();
        let schedule = p.advance_schedule();
        for mask in 0..64 {
            let input = std::array::from_fn(|i| 0u64.wrapping_sub((mask >> i & 1) as u64));
            assert_eq!(schedule.scenarios[mask], actual(&p, input));
        }
    }

    #[test]
    fn simultaneous_swap_protects_the_same_floors_at_half_the_separate_cost() {
        // Same three legs as the signed-approval exercise.
        let p = Program::compile(
            [1; 32],
            &[
                Leg {
                    payer: 0,
                    payee: 2,
                    asset: 0,
                    selector: 0,
                    clauses: [Some(0), Some(4)],
                },
                Leg {
                    payer: 0,
                    payee: 1,
                    asset: 0,
                    selector: 0,
                    clauses: [None, Some(4)],
                },
                Leg {
                    payer: 1,
                    payee: 0,
                    asset: 1,
                    selector: 0,
                    clauses: [None, Some(2)],
                },
            ],
        )
        .unwrap();
        let floors = [[64, 32], [32, 32], [32, 0]];
        let schedule = p.advance_schedule();
        let q = schedule.price(floors);
        assert_eq!(q.cover, [64, 32]);
        assert_eq!(q.separate, [128, 64]);
        let partial = [[32, 16], [16, 16], [16, 0]];
        let limited = schedule.with_loss_limits(floors, partial);
        assert_eq!(limited.cover, [32, 16]);
        let all = [[u64::MAX; ASSETS]; OWNERS];
        assert_eq!(schedule.with_loss_limits(floors, all).cover, [0, 0]);
        // Each slot is one of three outcomes. Check all 2,145 aggregate
        // histograms, including every possible combination of the two bits.
        let mut peak = [0u128; 2];
        let mut histories = 0;
        let prefix = |n: u32| ((1u128 << n) - 1) as u64;
        for gifts in 0..=64 {
            for trades in 0..=64 - gifts {
                let a = !prefix(gifts);
                let b = prefix(gifts + trades);
                let payouts = actual(&p, [a, 0, b, 0, 0, 0]);
                let (tail, used) = waterfall(floors, payouts, partial);
                let (junior, fixed) = waterfall(floors, payouts, all);
                assert_eq!(junior, [[0, 0]; 3]);
                assert_eq!(fixed, [0, 0]);
                for asset in 0..2 {
                    assert!(used[asset] <= limited.cover[asset]);
                    let mut sum = 0u128;
                    for i in 0..3 {
                        let net = floors[i][asset] + tail[i][asset];
                        assert!(net >= payouts[i][asset].saturating_sub(partial[i][asset]));
                        sum += u128::from(net);
                    }
                    assert_eq!(sum, [128u128, 64][asset] + used[asset]);
                    let mut draw = 0u128;
                    for (f, x) in floors.into_iter().zip(payouts) {
                        let (remaining, subsidy) = reconcile(f, x);
                        assert_eq!(f[asset] + remaining[asset], x[asset].max(f[asset]));
                        draw += u128::from(subsidy[asset]);
                    }
                    peak[asset] = peak[asset].max(draw);
                }
                histories += 1;
            }
        }
        assert_eq!(histories, 2145);
        assert_eq!(peak, q.cover);
    }

    #[test]
    fn an_irrevocable_gift_still_needs_cover_if_posting_can_expire() {
        let p = Program::compile(
            [2; 32],
            &[Leg {
                payer: 0,
                payee: 2,
                asset: 0,
                selector: 0,
                clauses: [Some(0), Some(0)],
            }],
        )
        .unwrap();
        let s = p.advance_schedule();
        assert!(s.scenarios.iter().all(|x| x[2][0] == 64));
        let q = s.price([[0, 0], [0, 0], [64, 0]]);
        assert_eq!(q.cover, [64, 0]);
        assert_eq!(q.witness[0], Scenario::Expiry);
    }
}
