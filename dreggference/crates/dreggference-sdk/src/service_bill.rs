//! Accounting for one asset and one purchase. Inputs require independent authentication.
//! This contract checks conservation and usage, never proof validity or finality.
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
use std::{collections::BTreeSet, fmt};

#[derive(Clone, Copy, Debug)]
pub struct LeaseUsage {
    pub terms: Pool5PayWordChannelTerms,
    /// Earned total, not the sum of cumulative vouchers.
    pub paid: u64,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub ticks: u64,
    pub unit_price: u64,
    pub reserved: u64,
    pub paid: u64,
    pub refunded: u64,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bill {
    recovered: u64,
    fees: u64,
    remaining: u64,
    verified_steps: u64,
    reserved: u64,
    change: u64,
    paid: u64,
    refunded: u64,
    workers: Vec<Line>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BillError {
    InvalidTerms,
    DuplicateLease,
    NonIntegralPayment,
    OverpaidLease,
    Overflow,
    Underfunded,
    UsageMismatch,
    BalanceMismatch,
}
impl fmt::Display for BillError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidTerms => "lease needs positive capacity and price",
            Self::DuplicateLease => "same funded lease counted twice",
            Self::NonIntegralPayment => "payment is not a whole number of steps",
            Self::OverpaidLease => "payment exceeds the reservation",
            Self::Overflow => "purchase arithmetic exceeds u64",
            Self::Underfunded => "reservation and fees exceed recovered funds",
            Self::UsageMismatch => "verified count differs from lease earnings",
            Self::BalanceMismatch => "remaining balance differs from paid work and fees",
        })
    }
}
impl std::error::Error for BillError {}
fn add(a: u64, b: u64) -> Result<u64, BillError> {
    a.checked_add(b).ok_or(BillError::Overflow)
}
impl Bill {
    pub fn recovered(&self) -> u64 {
        self.recovered
    }
    pub fn fees(&self) -> u64 {
        self.fees
    }
    pub fn remaining(&self) -> u64 {
        self.remaining
    }
    pub fn verified_steps(&self) -> u64 {
        self.verified_steps
    }
    pub fn reserved(&self) -> u64 {
        self.reserved
    }
    pub fn change(&self) -> u64 {
        self.change
    }
    pub fn paid(&self) -> u64 {
        self.paid
    }
    pub fn refunded(&self) -> u64 {
        self.refunded
    }
    pub fn workers(&self) -> &[Line] {
        &self.workers
    }

    /// Fees use the same asset and are outside lease reservations. An idle
    /// lease refunds its entire reservation. Empty purchases need zero steps.
    pub fn reconcile(
        recovered: u64,
        fees: u64,
        remaining: u64,
        verified_steps: u64,
        leases: &[LeaseUsage],
    ) -> Result<Self, BillError> {
        let mut seen = BTreeSet::new();
        let mut workers = Vec::with_capacity(leases.len());
        let (mut reserved, mut paid, mut refunded, mut ticks) = (0, 0, 0, 0);
        for lease in leases {
            let t = lease.terms;
            if t.unit_price == 0 || t.max_ticks == 0 {
                return Err(BillError::InvalidTerms);
            }
            if !seen.insert(t.app_tag()) {
                return Err(BillError::DuplicateLease);
            }
            let held = t
                .max_ticks
                .checked_mul(t.unit_price)
                .ok_or(BillError::Overflow)?;
            if lease.paid % t.unit_price != 0 {
                return Err(BillError::NonIntegralPayment);
            }
            let refund = held
                .checked_sub(lease.paid)
                .ok_or(BillError::OverpaidLease)?;
            let count = lease.paid / t.unit_price;
            reserved = add(reserved, held)?;
            paid = add(paid, lease.paid)?;
            refunded = add(refunded, refund)?;
            ticks = add(ticks, count)?;
            workers.push(Line {
                ticks: count,
                unit_price: t.unit_price,
                reserved: held,
                paid: lease.paid,
                refunded: refund,
            });
        }
        let change = recovered
            .checked_sub(add(reserved, fees)?)
            .ok_or(BillError::Underfunded)?;
        if ticks != verified_steps {
            return Err(BillError::UsageMismatch);
        }
        if add(change, refunded)? != remaining {
            return Err(BillError::BalanceMismatch);
        }
        Ok(Self {
            recovered,
            fees,
            remaining,
            verified_steps,
            reserved,
            change,
            paid,
            refunded,
            workers,
        })
    }
}

/// Largest integer represented exactly by every JSON number consumer.
pub const JSON_INTEGER_MAX: u64 = (1u64 << 53) - 1;
impl Bill {
    /// Export only accounting. Caller supplies separately checked metadata
    /// and signatures or evidence if its application requires them.
    /// Construction is restricted to reconcile; callers receive read-only totals.
    pub fn json_accounting(&self) -> Result<String, BillError> {
        let mut paid = 0;
        let mut reserved = 0;
        let mut refunded = 0;
        let mut ticks = 0;
        for row in &self.workers {
            if row.unit_price == 0 || row.reserved == 0 || row.reserved % row.unit_price != 0 {
                return Err(BillError::InvalidTerms);
            }
            if row.ticks.checked_mul(row.unit_price) != Some(row.paid)
                || row.paid.checked_add(row.refunded) != Some(row.reserved)
            {
                return Err(BillError::BalanceMismatch);
            }
            for value in [
                row.ticks,
                row.unit_price,
                row.reserved,
                row.paid,
                row.refunded,
            ] {
                if value > JSON_INTEGER_MAX {
                    return Err(BillError::Overflow);
                }
            }
            paid = add(paid, row.paid)?;
            reserved = add(reserved, row.reserved)?;
            refunded = add(refunded, row.refunded)?;
            ticks = add(ticks, row.ticks)?;
        }
        if (paid, reserved, refunded, ticks)
            != (self.paid, self.reserved, self.refunded, self.verified_steps)
            || self
                .change
                .checked_add(self.reserved)
                .and_then(|x| x.checked_add(self.fees))
                != Some(self.recovered)
            || self.change.checked_add(self.refunded) != Some(self.remaining)
        {
            return Err(BillError::BalanceMismatch);
        }
        for value in [
            self.recovered,
            self.fees,
            self.remaining,
            self.verified_steps,
            self.reserved,
            self.change,
            self.paid,
            self.refunded,
        ] {
            if value > JSON_INTEGER_MAX {
                return Err(BillError::Overflow);
            }
        }
        let workers=self.workers.iter().enumerate().map(|(i,r)|format!(
            "{{\"lease\":{},\"ticks\":{},\"unit_price\":{},\"reserved\":{},\"paid\":{},\"refunded\":{}}}",
            i+1,r.ticks,r.unit_price,r.reserved,r.paid,r.refunded)).collect::<Vec<_>>().join(",");
        Ok(format!("{{\"buyer\":{{\"recovered\":{},\"reserved\":{},\"change\":{},\"paid\":{},\"fees\":{},\"refunded\":{},\"remaining\":{}}},\"workers\":[{}],\"verified_steps\":{}}}",
            self.recovered,self.reserved,self.change,self.paid,self.fees,self.refunded,self.remaining,workers,self.verified_steps))
    }
}

#[cfg(test)]
mod identity_tests {
    use super::*;

    #[test]
    fn channel_tag_binds_capacity_price_and_seed_with_same_participants() {
        let a = Pool5PayWordChannelTerms::open_from_seed(&[1; 32], 2, 3, 500, [2; 32], [3; 32])
            .unwrap();
        let b = Pool5PayWordChannelTerms { max_ticks: 4, ..a };
        let c = Pool5PayWordChannelTerms { unit_price: 5, ..a };
        let d = Pool5PayWordChannelTerms::open_from_seed(&[4; 32], 2, 3, 500, [2; 32], [3; 32])
            .unwrap();
        let terms = [a, b, c, d];
        let tags = terms
            .map(|t| t.app_tag())
            .into_iter()
            .collect::<BTreeSet<_>>();
        assert_eq!(tags.len(), 4);
        let leases = terms.map(|terms| LeaseUsage { terms, paid: 0 });
        let bill = Bill::reconcile(34, 0, 34, 0, &leases).unwrap();
        assert_eq!(bill.workers().len(), 4);
        assert_eq!(bill.reserved(), 34);
        assert!(bill.json_accounting().is_ok());
        assert_eq!(
            Bill::reconcile(12, 0, 12, 0, &[leases[0], leases[0]]),
            Err(BillError::DuplicateLease)
        );
    }
}
