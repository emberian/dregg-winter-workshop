// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Authenticate the serving actor against a selected, accepted funded offer.
//! This proves operator-key possession, not execution correctness. Generate a
//! fresh unpredictable nonce for each connection, send the challenge to the
//! actual serving actor, and verify before releasing a prompt or payment.
use super::LiveLease;
use crate::receipt_pq::ReceiptPqKey;
use dreggference_sdk::provider_market::{Acceptance, ReservationRequest, RESERVATION_DOMAIN};
use dreggference_wire::mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use dreggference_wire::receipt::sha256;

type Word = [u8; 32];
const DOMAIN: &[u8] = b"dreggference/serving-session/v1";

/// Buyer-created challenge. Its private fields retain the selected key and
/// exact lease binding; a response cannot substitute either.
pub struct SessionChallenge {
    statement: Word,
    operator_key: [u8; MLDSA44_PK_LEN],
    lease: Word,
    plan: Word,
    issued: u64,
    expires: u64,
}

/// Transportable operator signature. Parsing is not authentication.
pub struct SessionResponse {
    signature: [u8; MLDSA44_SIG_LEN],
}
impl SessionResponse {
    pub fn to_bytes(&self) -> &[u8; MLDSA44_SIG_LEN] {
        &self.signature
    }
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        Ok(Self {
            signature: bytes
                .try_into()
                .map_err(|_| "invalid serving signature length")?,
        })
    }
}

/// Locally verified session, deliberately without a public constructor.
pub struct VerifiedSession {
    lease: Word,
    plan: Word,
    issued: u64,
    expires: u64,
    statement: Word,
}

pub(crate) fn lease_binding(lease: &LiveLease) -> Word {
    sha256(&[
        DOMAIN,
        &lease.scope,
        &lease.asset,
        &lease.leaf,
        &lease.index.to_le_bytes(),
        &lease.terms.app_tag(),
    ])
}

impl SessionChallenge {
    /// Recheck the selected offer and its signed capacity acceptance against
    /// an independently admitted funded lease. accepted_at is the retained
    /// acceptance slot, not the reconnect slot: a live lease may reconnect
    /// after the original activation window closes.
    ///
    /// reservation.index selects a worker allocation in plan.leases; lease.index
    /// is the global Pool5 Merkle-tree position checked by the funding adapter.
    /// These are different namespaces and must not be compared for equality.
    /// The accepted leaf and terms connect the allocation to its funded output;
    /// lease_binding separately pins the admitted tree position into the session.
    pub fn for_lease(
        reservation: &ReservationRequest,
        acceptance: &Acceptance,
        lease: &LiveLease,
        accepted_at: u64,
        now: u64,
        nonce: Word,
    ) -> Result<Self, String> {
        let held = reservation
            .plan
            .reservation_digest(reservation.index, &reservation.reservation(), accepted_at)
            .map_err(|e| format!("invalid serving reservation: {e:?}"))?;
        let request = &reservation.plan.request;
        if nonce == [0; 32]
            || now < accepted_at
            || now < lease.observed_slot
            || now >= lease.terms.expiry_slot
            || lease.scope != request.scope
            || lease.asset != request.asset
            || lease.leaf != reservation.leaf
            || lease.terms != reservation.terms
        {
            return Err("serving session does not match live funded lease".into());
        }
        let operator_key = reservation.offer.attestation.pk;
        if !mldsa44_verify(&operator_key, &held, RESERVATION_DOMAIN, acceptance) {
            return Err("invalid operator capacity acceptance".into());
        }
        let lease_pin = lease_binding(lease);
        let expires = lease.terms.expiry_slot;
        let statement = sha256(&[
            DOMAIN,
            &request.id,
            &request.model_plan,
            &request.policy,
            &held,
            &lease_pin,
            &nonce,
            &now.to_le_bytes(),
            &expires.to_le_bytes(),
        ]);
        Ok(Self {
            statement,
            operator_key,
            lease: lease_pin,
            plan: request.model_plan,
            issued: now,
            expires,
        })
    }

    pub(crate) fn answer_for_worker(
        &self,
        key: &ReceiptPqKey,
        lease: Word,
    ) -> Result<SessionResponse, String> {
        if lease != self.lease {
            return Err("serving actor holds a different funded lease".into());
        }
        self.answer(key)
    }

    pub fn digest(&self) -> Word {
        self.statement
    }

    /// Invoke inside the serving actor using its own operator key.
    pub fn answer(&self, key: &ReceiptPqKey) -> Result<SessionResponse, String> {
        if key.pk() != &self.operator_key {
            return Err("serving actor is not the accepted operator".into());
        }
        let signature = key
            .sign_message(&self.statement, DOMAIN)
            .ok_or("operator session signing failed")?;
        Ok(SessionResponse { signature })
    }

    /// Consumes the challenge so one local challenge cannot verify twice.
    pub fn verify(self, response: &SessionResponse, now: u64) -> Result<VerifiedSession, String> {
        if now < self.issued
            || now >= self.expires
            || !mldsa44_verify(
                &self.operator_key,
                &self.statement,
                DOMAIN,
                &response.signature,
            )
        {
            return Err("invalid or expired serving session response".into());
        }
        Ok(VerifiedSession {
            lease: self.lease,
            plan: self.plan,
            issued: self.issued,
            expires: self.expires,
            statement: self.statement,
        })
    }
}
impl VerifiedSession {
    pub fn digest(&self) -> Word {
        self.statement
    }

    pub fn check_lease(&self, lease: &LiveLease, model_plan: Word, now: u64) -> Result<(), String> {
        if lease_binding(lease) != self.lease
            || model_plan != self.plan
            || now < self.issued
            || now < lease.observed_slot
            || now >= self.expires
        {
            return Err("serving authorization does not match current lease, plan or slot".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_sdk::provider_market::{Lease, Offer, Plan, Request};
    use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;

    #[test]
    fn selected_operator_serves_only_the_funded_lease_and_fresh_challenge() {
        let key = ReceiptPqKey::from_xi(&[81; 32]);
        let wrong = ReceiptPqKey::from_xi(&[82; 32]);
        let terms = Pool5PayWordChannelTerms::open_from_seed(&[3; 32], 3, 3, 500, [4; 32], [5; 32])
            .unwrap();
        let (live, _) =
            LiveLease::admit_confirmed([6; 32], [7; 32], 2, terms, [8; 32], [9; 24], |_, _, _| {
                Ok(402)
            })
            .unwrap();
        let request = Request {
            id: [10; 32],
            model_plan: [11; 32],
            policy: [12; 32],
            scope: [6; 32],
            asset: [7; 32],
            buyer: [5; 32],
            deadline: 500,
        };
        let offer = Offer {
            request,
            payee: [4; 32],
            unit_price: 3,
            capacity: 3,
            ready_at: 399,
            slots_per_tick: 1,
        }
        .sign(*key.pk(), |m, c| key.sign_message(m, c))
        .unwrap();
        let plan = Plan {
            request,
            leases: vec![Lease {
                key_hash: key.pk_hash(),
                payee: [4; 32],
                ticks: 3,
                unit_price: 3,
                reserved: 9,
                finish_by: 405,
            }],
            reserved: 9,
            switches: 0,
        };
        let mut reservation = ReservationRequest {
            plan,
            index: 0,
            operator: [13; 32],
            offer,
            terms,
            leaf: live.leaf,
            activate_before: 401,
        };
        let held = reservation
            .plan
            .reservation_digest(0, &reservation.reservation(), 400)
            .unwrap();
        let acceptance = key.sign_message(&held, RESERVATION_DOMAIN).unwrap();
        // Allocation zero can land anywhere in the global Pool5 tree.
        assert_eq!(reservation.index, 0);
        assert_eq!(live.index, 2);
        let challenge = |nonce| {
            SessionChallenge::for_lease(&reservation, &acceptance, &live, 400, 402, nonce).unwrap()
        };
        assert!(challenge([1; 32]).answer(&wrong).is_err());
        let first = challenge([1; 32]);
        let response = first.answer(&key).unwrap();
        assert!(challenge([2; 32]).verify(&response, 402).is_err());
        let verified = first.verify(&response, 402).unwrap();
        assert!(verified.check_lease(&live, request.model_plan, 403).is_ok());
        assert!(verified.check_lease(&live, [14; 32], 403).is_err());
        assert!(verified
            .check_lease(&live, request.model_plan, 500)
            .is_err());
        // A restarted actor uses the original operator key but a new challenge.
        let restarted = ReceiptPqKey::from_xi(&[81; 32]);
        let second = challenge([2; 32]);
        let response = second
            .answer_for_worker(&restarted, lease_binding(&live))
            .unwrap();
        assert!(second.verify(&response, 404).is_ok());
        assert!(challenge([3; 32]).answer_for_worker(&key, [0; 32]).is_err());
        assert!(SessionResponse::from_bytes(&[0; 4]).is_err());
        let (other_index, _) =
            LiveLease::admit_confirmed([6; 32], [7; 32], 3, terms, [8; 32], [9; 24], |_, _, _| {
                Ok(402)
            })
            .unwrap();
        assert!(verified
            .check_lease(&other_index, request.model_plan, 403)
            .is_err());
        assert!(challenge([6; 32])
            .answer_for_worker(&key, lease_binding(&other_index))
            .is_err());

        let expired = challenge([5; 32]);
        let expired_response = expired.answer(&key).unwrap();
        assert!(expired.verify(&expired_response, 500).is_err());

        let mut corrupt = acceptance;
        corrupt[0] ^= 1;
        assert!(
            SessionChallenge::for_lease(&reservation, &corrupt, &live, 400, 402, [4; 32]).is_err()
        );
        reservation.terms.unit_price += 1;
        assert!(
            SessionChallenge::for_lease(&reservation, &acceptance, &live, 400, 402, [4; 32])
                .is_err()
        );
    }
}
