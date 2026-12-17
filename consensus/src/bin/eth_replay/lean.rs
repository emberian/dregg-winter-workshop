//! Cryptographic observations projected into the compiled Lean decision.
//! This module does not duplicate its scalar acceptance predicate. Failed host
//! checks remain available for diagnostics; only Lean success authorizes advance.
use super::{Anchor, Check};
pub(super) use dreggference_eth_decision::Observation;

pub(super) fn authorize(
    pin: Anchor,
    observed: Observation,
    // Fulu, finalized opening, attested opening, BLS, next/projection.
    authentication: [Check<()>; 5],
) -> Check<()> {
    use dreggference_eth_decision::{decide, reason, Clock};
    let facts = authentication.each_ref().map(|check| check.is_ok());
    let clock = Clock {
        window: pin.network.window,
        fork_slot: pin.network.fork_slot,
    };
    match decide(clock, pin.slot, pin.observed, observed, facts) {
        0 => Ok(()),
        6 => authentication
            .into_iter()
            .find_map(Result::err)
            .map_or(Err("authentication"), Err),
        code => Err(reason(code)),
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
