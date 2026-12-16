//! Wallet-side comparison of authenticated offers against local costs
//! and a common account snapshot. No RPC or funds are touched here.
//! See Dreggference.RowService.Quotes for the corresponding economics.

use dsig_solana_wire::row_service::{fee_shares, SWEEP_REWARD, WRITER_BOND};

/// Estimate the cash requirement for one complete attempt, in lamports.
/// Counts are relative outcome weights, with one designated closer.
#[derive(Clone, Copy, Debug)]
pub struct Request {
    pub budget: u64,
    pub now: u64,
    /// Worst elapsed slots through the last packet, including handoff.
    pub min_slots: u64,
    pub rent: u64,
    pub setup: u64,
    pub per_slot: u64,
    pub upload: u64,
    pub finish: u64,
    pub lost: u64,
    pub sweep: u64,
    pub wins: u32,
    pub races: u32,
    pub expiries: u32,
}

/// A caller pairs each offer with its authenticated sponsor and writer.
/// Balances must be independently observed, net of unrelated commitments.
#[derive(Clone, Copy, Debug)]
pub struct Offer {
    pub total: u64,
    pub capital_bps: u16,
    pub upload_bps: u16,
    pub deadline: u64,
    pub reserve: u64,
    pub writer_float: u64,
    pub closer_float: u64,
}

impl Request {
    /// Conservative eligibility. The actual pot may contain an earlier
    /// bare spend. One additional lamport can reduce the residual by one.
    pub fn eligible(&self, q: &Offer) -> bool {
        let Some([capital, upload, close]) = fee_shares(q.total, q.capital_bps, q.upload_bps)
        else {
            return false;
        };
        let lifetime = q.deadline.saturating_sub(self.now);
        if self.min_slots == 0
            || lifetime <= self.min_slots
            || self.wins == 0
            || q.total > self.budget
            || q.reserve < self.rent
            || u128::from(q.writer_float) < u128::from(self.upload) + u128::from(WRITER_BOND)
            || q.closer_float < self.finish.max(self.lost)
            || self.sweep >= SWEEP_REWARD
        {
            return false;
        }
        let wins = u128::from(self.wins);
        let races = u128::from(self.races);
        let expiries = u128::from(self.expiries);
        let paid = wins + races;
        let n = paid + expiries;
        // One u64 product plus a u64 fits u128. Only the weighted
        // carrying cost can overflow. Its RHS is strictly below 2^98.
        let carry = u128::from(self.per_slot) * u128::from(lifetime) + u128::from(self.setup);
        let Some(cost) = n.checked_mul(carry) else {
            return false;
        };
        cost <= paid * u128::from(capital) + expiries * u128::from(WRITER_BOND - SWEEP_REWARD)
            && n * u128::from(self.upload) + expiries * u128::from(WRITER_BOND)
                <= paid * u128::from(upload)
            && wins * u128::from(self.finish) + (races + expiries) * u128::from(self.lost)
                <= wins * u128::from(close - 1)
    }

    /// Index into the original book so equal prices preserve input order.
    /// An empty result means that no quoted trade covers all requirements.
    pub fn choose(&self, book: &[Offer]) -> Option<usize> {
        book.iter()
            .enumerate()
            .filter(|(_, o)| self.eligible(o))
            .min_by_key(|(_, o)| o.total)
            .map(|(i, _)| i)
    }
}

/// Lowest price at which *every* representable pot at or above the
/// price covers the three named costs on success. This excludes races,
/// deadline risk and the cost of failure. See Fees.minimum_spec.
/// Binary search would be unsound because the residual can fall by one.
pub fn minimum_robust(a: u16, b: u16, costs: [u64; 3]) -> Option<u64> {
    let named = |cost: u64, rate: u16| -> Option<u128> {
        if cost == 0 {
            return Some(0);
        }
        Some((u128::from(cost) * 10_000 - 1).checked_div(u128::from(rate))? + 1)
    };
    let remaining = 10_000u128.checked_sub(u128::from(a) + u128::from(b))?;
    let closer = (u128::from(costs[2].saturating_sub(1)) * 10_000).checked_div(remaining)? + 1;
    let mut price = closer
        .max(named(costs[0], a)?)
        .max(named(costs[1], b)?)
        .min(1u128 << 64);
    // The two basis-point remainders give a proved finite search window.
    for _ in 0..9999 {
        let Some(s) = fee_shares((price - 1) as u64, a, b) else {
            break;
        };
        if s.iter().zip(costs).any(|(p, c)| *p < c) {
            break;
        }
        price -= 1;
    }
    price.try_into().ok()
}

/// One operator's local admission policy across jobs. Inputs are worst-case
/// charges, including any nonrecoverable state. No expected future winning
/// reward counts as cash. A separate payment layer must authenticate actual
/// advances, bound priors and persist the ticket BEFORE broadcast.
#[derive(Debug)]
pub struct RiskAccount {
    risk: u64,
    received: u128,
    sunk: u128,
    protected: u128,
    next: u64,
    pending: Option<Attempt>,
}

#[derive(Clone, Copy, Debug)]
pub struct Attempt {
    pub fee: u64,
    pub on_success: u64,
    pub on_failure: u64,
    pub margin: u64,
}

impl Attempt {
    fn cost(self, outcome: bool) -> u128 {
        u128::from(self.fee)
            + u128::from(if outcome {
                self.on_success
            } else {
                self.on_failure
            })
    }
    fn cap(self) -> u128 {
        self.cost(true).max(self.cost(false))
    }
}

impl RiskAccount {
    pub fn new(risk: u64) -> Self {
        Self {
            risk,
            received: 0,
            sunk: 0,
            protected: 0,
            next: 0,
            pending: None,
        }
    }
    /// Total exposure and reserved earnings, including an unresolved attempt.
    pub fn committed(&self) -> u128 {
        self.sunk + self.protected + self.pending.map_or(0, Attempt::cap)
    }

    /// One pending attempt at a time. Overflow and exhaustion fail closed.
    pub fn required(&self, terms: Attempt) -> Option<u128> {
        if self.pending.is_some() {
            return None;
        }
        let need = self
            .committed()
            .checked_add(terms.cap())?
            .checked_add(u128::from(terms.margin))?;
        Some(need.saturating_sub(self.received.checked_add(u128::from(self.risk))?))
    }

    /// Call only with an irrevocable advance uniquely allocated to this
    /// operator and serial. This method does not move or verify funds.
    pub fn issue(&mut self, serial: u64, terms: Attempt, advance: u64) -> bool {
        let Some(received) = self.received.checked_add(u128::from(advance)) else {
            return false;
        };
        if serial != self.next
            || serial == u64::MAX
            || received.checked_add(u128::from(self.risk)).is_none()
            || !self
                .required(terms)
                .is_some_and(|n| n <= u128::from(advance))
        {
            return false;
        }
        self.received = received;
        self.protected += u128::from(terms.margin);
        self.pending = Some(terms);
        self.next += 1;
        true
    }

    /// Resolve only against a final outcome. An unknown outcome keeps the
    /// hold. A duplicate confirmation cannot release a subsequent attempt.
    pub fn finish(&mut self, serial: u64, success: bool) -> bool {
        if serial.checked_add(1) != Some(self.next) {
            return false;
        }
        let Some(terms) = self.pending.take() else {
            return false;
        };
        self.sunk += terms.cost(success);
        true
    }
}

/// Bounded local dispatch for authenticated jobs. One head decision per
/// turn. Unfinished work may rejoin at the tail, ahead of fresh arrivals.
/// A turn must end even if no fee budget is available or RPC is pending.
/// This does not constrain validator inclusion or fairness of admission.
#[derive(Debug)]
pub struct ReadyQueue<T> {
    cap: usize,
    ready: std::collections::VecDeque<T>,
}

impl<T: Eq> ReadyQueue<T> {
    pub fn new(cap: usize) -> Self {
        Self {
            cap,
            ready: Default::default(),
        }
    }
    /// Caller must assign distinct stable IDs and handle a false return.
    pub fn admit(&mut self, job: T) -> bool {
        if self.ready.len() >= self.cap || self.ready.contains(&job) {
            return false;
        }
        self.ready.push_back(job);
        true
    }
    pub fn head(&self) -> Option<&T> {
        self.ready.front()
    }

    /// Call once per bounded scheduling opportunity, never wait on network IO here.
    pub fn advance(&mut self, requeue: bool) {
        if let Some(job) = self.ready.pop_front() {
            if requeue {
                self.ready.push_back(job)
            }
        }
    }

    /// Worst-case elapsed slots. Include separately the cost of one full
    /// local rotation and the assumed time to land each successful packet.
    pub fn horizon(&self, packets: u64, turn_slots: u64, landing_slots: u64) -> Option<u64> {
        if self.cap == 0 || packets == 0 {
            return None;
        }
        u64::try_from(self.cap)
            .ok()?
            .checked_mul(turn_slots)?
            .checked_add(landing_slots)?
            .checked_mul(packets)
    }
}

/// Inclusive interval of robust service quotes preserving a positive,
/// wallet-selected minimum payout. Costs must include the desired
/// allowance for retries, durable state and capital for each operator.
pub fn exit_range(
    a: u16, b: u16, costs: [u64; 3], gross: u64, min_net: u64,
) -> Option<std::ops::RangeInclusive<u64>> {
    let floor = minimum_robust(a, b, costs)?;
    let ceiling = gross.checked_sub(min_net.max(1))?;
    (floor <= ceiling).then_some(floor..=ceiling)
}

/// Lamports required *before* a leased legacy full withdrawal, independent
/// of profitability. Distinct fee payers, no reusable marker deposits, one
/// signer per transaction. Keep the payer rent exempt after every fee.
/// Rent debits on the final spend precede the atomic closer reimbursement.
/// Assumes the final closer payment covers the payer floor and that both
/// 8-byte nullifier markers are new. Stage rent is separate sponsor capital.
#[derive(Clone, Copy, Debug)]
pub struct ExitLiquidity {
    pub fee: u64,
    pub payer_floor: u64,
    pub marker_rent: u64,
}

/// A lost writer cannot finish this incomplete stage. After expiry a
/// sweep recovers stage capital. A fresh wallet attempt is a separate path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitPlan {
    Upload { writer: u64, then_closer: u64 },
    Finish { closer: u64 },
    WaitForSweep,
    Sweep { keeper: u64 },
}

impl ExitLiquidity {
    /// Remaining writer signatures, including init iff the bond is unpaid.
    pub fn writer(self, packets: u64, init: bool) -> Option<u64> {
        if packets == 0 {
            return (!init).then_some(0);
        }
        self.payer_floor
            .checked_add(self.fee.checked_mul(packets)?)?
            .checked_add(if init { WRITER_BOND } else { 0 })
    }

    /// Total balance needed by a fresh closer with this many signatures
    /// left, including settlement and any additional fee-only retries.
    pub fn closer(self, packets: u64) -> Option<u64> {
        if packets == 0 {
            return None;
        }
        self.marker_rent
            .checked_mul(2)?
            .max(self.payer_floor)
            .checked_add(self.fee.checked_mul(packets)?)
    }

    /// Sweep and permissionless recall in separate transactions. Only
    /// after a confirmed sweep can the keeper reuse its received reward.
    pub fn keeper(self) -> Option<u64> {
        self.payer_floor
            .checked_add(self.fee)?
            .checked_add(self.fee.saturating_sub(SWEEP_REWARD))
    }

    /// Conservative service balance before funding a fresh stage. Assumes
    /// a single sponsor supplies all service floats. Include init in uploads
    /// and the settling packet in turns. A departing closer consumes some
    /// of those turns and strands another payer floor. The alternative sweep
    /// here is for an incomplete upload, before any closer starts. For
    /// expiry during verification reserve another keeper separately.
    /// Sponsor packets include all planned funding, retries and recall.
    pub fn provision(
        self,
        line: u64,
        uploads: u64,
        turns: u64,
        departing: u64,
        sponsor_packets: u64,
    ) -> Option<u64> {
        if departing >= turns || line < self.payer_floor || sponsor_packets == 0 {
            return None;
        }
        let finish = self.closer(turns)?
            .checked_add(self.payer_floor.checked_mul(departing)?)?;
        line.checked_add(self.writer(uploads, true)?)?
            .checked_add(finish.max(self.keeper()?))?
            .checked_add(self.payer_floor)?
            .checked_add(self.fee.checked_mul(sponsor_packets)?)
    }

    /// Live bonded stage. The caller supplies a confirmed remaining upload
    /// count and an upper bound on the remaining verification packets.
    /// Availability of the writer means both signing key and payload.
    /// The finish path also requires a valid proof, inclusion and enough
    /// time before expiry. An open deadline alone does not guarantee those.
    pub fn plan(
        self,
        writes: u64,
        writer_available: bool,
        turns: u64,
        expired: bool,
    ) -> Option<ExitPlan> {
        if expired {
            return Some(ExitPlan::Sweep {
                keeper: self.keeper()?,
            });
        }
        if writes != 0 && !writer_available {
            return Some(ExitPlan::WaitForSweep);
        }
        let closer = self.closer(turns)?;
        if writes == 0 {
            Some(ExitPlan::Finish { closer })
        } else {
            Some(ExitPlan::Upload {
                writer: self.writer(writes, false)?,
                then_closer: closer,
            })
        }
    }
}
