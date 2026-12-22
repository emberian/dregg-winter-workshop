// SPDX-License-Identifier: AGPL-3.0-or-later
//! A clock beside a ledger's slots (Lean `Dsig.Crypto.PqSequentialBeacon`: `advance`, `clock_output`, `clock_rounds`).
//!
//! [`Action::Tick`](super::Action::Tick) is the proposer's: the kernel does not know how long a slot took, and a delay
//! counted in slots is as long as the proposer lets it be. A receiver that keeps a [`Clock`] takes a batch's slots only with
//! `rate` sequential hash steps for each. A batch's steps start from the clock's last output and the state the batch
//! starts from, so those of two batches are not made side by side; whoever could not foresee a state could not begin the steps
//! after it. Slots of batches nobody else touches can be foreseen, and their steps made ahead.
//!
//! The receiver replays the steps, a slot a chunk, on all its cores ([`dsig_dark_coord::pq_vdf`]).

use dsig_dark_coord::pq_vdf::{PqVdfCheckpointProof, TURBOSHAKE_PAD_BYTE, prove_streaming_checkpoints, verify_parallel_with_limit};
use dsig_field::keccak::TurboShake256;

use super::Digest;

const DOMAIN: &[u8] = b"solana-squared.clock/v1";

/// The clock's last output. A ledger's first is any 32 bytes its receivers agree on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clock(pub [u8; 32]);

/// What a ledger asks of its proposers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rate {
    pub steps_per_slot: u64,
    /// Steps a receiver replays for one batch, at most.
    pub limit: u64,
}

impl Clock {
    fn seed(&self, before: &Digest) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_PAD_BYTE);
        h.absorb(&self.0);
        h.absorb(before);
        h.digest32()
    }

    /// Make the steps of `slots` slots after the state `before`. `None` for no slots.
    pub fn prove(&self, before: &Digest, slots: u64, rate: &Rate) -> Result<Option<PqVdfCheckpointProof>, String> {
        if slots == 0 {
            return Ok(None);
        }
        let steps = slots.checked_mul(rate.steps_per_slot).filter(|t| *t <= rate.limit).ok_or("more steps than a receiver replays")?;
        let chunks = usize::try_from(slots).map_err(|e| e.to_string())?;
        prove_streaming_checkpoints(self.seed(before), DOMAIN, steps, chunks).map(Some).map_err(|e| format!("{e:?}"))
    }

    /// The clock after a batch that starts from the state `before` and takes `slots` slots.
    pub fn advance(&self, before: &Digest, slots: u64, rate: &Rate, proof: Option<&PqVdfCheckpointProof>) -> Result<Self, String> {
        let p = match (slots, proof) {
            (0, None) => return Ok(*self),
            (0, Some(_)) => return Err("steps of no slot".into()),
            (_, None) => return Err("slots without their steps".into()),
            (_, Some(p)) => p,
        };
        let steps = slots.checked_mul(rate.steps_per_slot).ok_or("more steps than a receiver replays")?;
        if p.input != self.seed(before) || p.num_chunks as u64 != slots || p.total_steps != steps {
            return Err("steps of another batch".into());
        }
        verify_parallel_with_limit(p, DOMAIN, rate.limit).map_err(|e| format!("{e:?}"))?;
        Ok(Clock(p.output))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slots_come_with_their_steps() {
        let rate = Rate { steps_per_slot: 64, limit: 1 << 12 };
        let (clock, a, b) = (Clock([0; 32]), [1; 50], [2; 50]);
        let p = clock.prove(&a, 5, &rate).unwrap();
        let next = clock.advance(&a, 5, &rate, p.as_ref()).unwrap();
        assert_ne!(next, clock);
        // Another state, another count, a faster rate, no steps, the clock already on.
        assert!(clock.advance(&b, 5, &rate, p.as_ref()).is_err());
        assert!(clock.advance(&a, 6, &rate, p.as_ref()).is_err());
        assert!(clock.advance(&a, 5, &Rate { steps_per_slot: 128, ..rate }, p.as_ref()).is_err());
        assert!(clock.advance(&a, 5, &rate, None).is_err());
        assert!(next.advance(&a, 5, &rate, p.as_ref()).is_err());
        assert!(clock.prove(&a, 65, &rate).is_err());
        let mut bad = p.clone().unwrap();
        bad.checkpoints[2][0] ^= 1;
        assert!(clock.advance(&a, 5, &rate, Some(&bad)).is_err());
        // A batch of no slots leaves it.
        assert_eq!(next.advance(&b, 0, &rate, None).unwrap(), next);
        // The next batch's steps begin where these end.
        let q = next.prove(&b, 1, &rate).unwrap();
        next.advance(&b, 1, &rate, q.as_ref()).unwrap();
        assert!(clock.advance(&b, 1, &rate, q.as_ref()).is_err());
    }
}
