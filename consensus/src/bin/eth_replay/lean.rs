//! Native cryptographic observations projected into the compiled Lean decision.
//! This module does not duplicate its scalar acceptance predicate. Failed native
//! checks remain available for diagnostics; only Lean success authorizes advance.
use super::{Anchor, Check};

pub(super) struct Observation {
    pub previous: u64,
    /// 0: same-period finality; 1: handoff; 2: next-period finality.
    pub stage: u8,
    pub signature: u64,
    pub attested: u64,
    pub finalized: u64,
    pub participants: u64,
}

pub(super) fn authorize(
    pin: Anchor,
    observed: Observation,
    // Fulu, finalized opening, attested opening, BLS, next/projection.
    authentication: [Check<()>; 5],
) -> Check<()> {
    let facts = authentication.each_ref().map(|check| check.is_ok());
    match crate::decision::decide(
        pin.slot,
        pin.observed,
        observed.previous,
        observed.stage,
        observed.signature,
        observed.attested,
        observed.finalized,
        observed.participants,
        facts,
    ) {
        Err("authentication") => authentication
            .into_iter()
            .find_map(Result::err)
            .map_or(Err("authentication"), Err),
        decision => decision,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn observation() -> Observation {
        Observation {
            previous: 15_867_904,
            stage: 1,
            signature: 15_870_424,
            attested: 15_870_423,
            finalized: 15_870_336,
            participants: 512,
        }
    }

    #[test]
    fn every_failed_native_obligation_blocks_decision() {
        let pin = super::super::historical_mainnet();
        for i in 0..5 {
            let mut facts = [Ok(()); 5];
            facts[i] = Err("native obligation rejected");
            assert_eq!(
                authorize(pin, observation(), facts),
                Err("native obligation rejected")
            );
        }
    }

    #[test]
    fn crypto_facts_cannot_override_scalar_rejection() {
        let pin = super::super::historical_mainnet();
        let mut input = observation();
        input.participants = 341;
        assert_eq!(authorize(pin, input, [Ok(()); 5]), Err("quorum"));
        let mut input = observation();
        input.previous = pin.slot + 1;
        assert!(authorize(pin, input, [Ok(()); 5]).is_err());
        let mut input = observation();
        input.stage = 3;
        assert!(authorize(pin, input, [Ok(()); 5]).is_err());
    }
}
