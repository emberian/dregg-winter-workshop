// SPDX-License-Identifier: AGPL-3.0-or-later
//! What one operator stands to lose on work it carries, and when it takes on more. No RPC or funds are touched here.
//! See Lean `Dreggference.RowService.Adversary` for what the policy promises.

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn holds_survive_stopping_and_exhaustion() {
        let packet = Attempt { fee: 5000, on_success: 0, on_failure: 0, margin: 0 };
        let mut risk = RiskAccount::new(145000);
        for i in 0..29 {
            assert!(risk.issue(i, packet, 0));
            assert_eq!(risk.committed(), u128::from(i + 1) * 5000);
            assert!(!risk.issue(i + 1, packet, 0));
            assert!(risk.finish(i, false));
            assert!(!risk.finish(i, false));
        }
        assert!(!risk.issue(29, packet, 0));
        assert_eq!(risk.required(packet), Some(5000));
        let mut safe = RiskAccount::new(0);
        let terminal = Attempt { on_success: 2926080, margin: 500, ..packet };
        assert_eq!(safe.required(terminal), Some(2931580));
        assert!(!safe.issue(0, terminal, 2931579));
        assert!(safe.issue(0, terminal, 2931580));
        assert!(!safe.finish(1, true));
        assert_eq!(safe.committed(), 2931580);
        assert!(safe.finish(0, true));
        assert!(!safe.issue(0, terminal, 2931580));
    }
}
