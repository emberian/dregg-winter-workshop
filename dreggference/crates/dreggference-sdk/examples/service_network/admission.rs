//! Only verified asks and commitments cross the buyer's funding boundary.
//! The local launcher provides the roster over dedicated pipes before any
//! quote is requested. Each operator holds its own signing key.
use super::{
    config, escrow, model, model_plan, operator::Operator, sha256,
    stapled_prompt_digest_for_tokens, Result, SeedSource, StapledReplayModel, BOOK, CAP, QUOTE,
    TEMP,
};
use dreggference_sdk::provider_market::{
    pricing, Acceptance, BuyerPolicy, Lease, Market, MarketError, Plan, Request, Reservation,
    ReservationRequest, SignedOffer, WorkerPin,
};

use std::cell::OnceCell;
type Digest = [u8; 32];
const NOW: u64 = 400;
const POLICY: BuyerPolicy = BuyerPolicy {
    ticks: 10,
    cap: CAP,
    max_price: 2,
    incumbent: None,
    switch_cost: 0,
};

struct Winner {
    operator: Operator,
    pin: WorkerPin,
    offer: SignedOffer,
}

pub struct Award {
    pub plan: Plan,
    /// The bytes of the signed offers the tender drew.
    pub bid_bytes: usize,
    request: Request,
    selected: [Winner; 2],
    activated: OnceCell<Digest>,
}

// A partial award may be valid for the general market. This buyer needs
// all ten passes across two distinct leases and will not repurpose change.
fn check_budget(plan: &Plan, policy: &BuyerPolicy) -> std::result::Result<(), String> {
    plan.check_budget(policy).map_err(|e| e.to_string())?;
    let [first, second] = plan.leases.as_slice() else {
        return Err("two distinct leases required".into());
    };
    if first.ticks.checked_add(second.ticks) != Some(policy.ticks) {
        return Err("incomplete award".into());
    }
    Ok(())
}

// The settlement fixture indexes both payee custody (WORKERS[i]) and
// prefix handoff (43+i) by execution role. Relay order is free. A different
// role mapping must be refused before committing a general-market award.
fn check_roles(plan: &Plan, expected: [Digest; 2]) -> std::result::Result<(), String> {
    if plan.leases.iter().map(|l| l.payee).eq(expected) {
        Ok(())
    } else {
        Err("selected wallets do not match the funded execution roles".into())
    }
}

fn matches_opening(
    request: &Request,
    lease: Lease,
    pin: WorkerPin,
    operator: [u8; 32],
    opening: &escrow::Opening,
) -> bool {
    pin.key_hash == lease.key_hash
        && pin.payee == lease.payee
        && operator == pin.key_hash
        && opening.scope == request.scope
        && request.asset == QUOTE
        && opening
            .terms
            .channel_note(QUOTE, lease.reserved, &opening.secret, opening.salt)
            .commitment()
            == opening.leaf
}

pub(super) struct VerifiedHolds {
    digests: [Digest; 2],
    signed: Digest,
}
impl Award {
    pub fn reservation_pin(&self) -> std::result::Result<Digest, String> {
        self.activated
            .get()
            .copied()
            .ok_or_else(|| "missing funded operator activations".into())
    }

    pub(super) fn verify(
        &self,
        openings: [escrow::Opening; 2],
        now: u64,
    ) -> std::result::Result<VerifiedHolds, String> {
        if self.activated.get().is_some() || self.plan.request != self.request || now != NOW {
            return Err("unexpected tender or admission slot".into());
        }
        check_budget(&self.plan, &POLICY)?;
        self.plan
            .check_terms(&openings.map(|o| o.terms))
            .map_err(|e| e.to_string())?;
        let holds = [0, 1].map(|i| Reservation {
            operator: self.selected[i].operator.operator(),
            offer: &self.selected[i].offer,
            terms: openings[i].terms,
            leaf: openings[i].leaf,
            activate_before: NOW + 1,
        });
        // Validate the entire proposed spend before giving either provider
        // its own opening. Never send one provider the other one's secret.
        let mut hold_bytes = 0;
        for (i, hold) in holds.iter().enumerate() {
            if !matches_opening(
                &self.request,
                self.plan.leases[i],
                self.selected[i].pin,
                hold.operator,
                &openings[i],
            ) {
                return Err("route or funding leaf differs from the buyer's award".into());
            }
            hold_bytes += ReservationRequest::new(&self.plan, i, *hold)
                .and_then(|r| r.to_bytes())
                .map_err(|e| e.to_string())?
                .len();
        }
        let mut signatures = Vec::with_capacity(2);
        for (i, winner) in self.selected.iter().enumerate() {
            let reserve = |opening: &escrow::Opening| {
                winner
                    .operator
                    .reserve(&self.plan, i, holds[i], opening, now)
            };
            {
                let mut wrong = openings[i];
                wrong.salt[0] ^= 1;
                if reserve(&wrong).is_ok() {
                    return Err("operator accepted a mismatched private opening".into());
                }
            }
            let signature = reserve(&openings[i])?;
            if reserve(&openings[i])? != signature {
                return Err("reservation retry changed the acceptance".into());
            }
            signatures.push(signature);
        }
        self.plan
            .verify_reservations(&holds, &signatures, now)
            .map_err(|e| e.to_string())?;

        eprintln!(
            "Award confirmed by both operators. Holds {hold_bytes} B, openings {} B, acceptances {} B (payloads excluding retry and refusal checks)",
            openings.len() * (32 + 24), signatures.len() * std::mem::size_of::<Acceptance>()
        );
        let digest = |i: usize| {
            self.plan
                .reservation_digest(i, &holds[i], now)
                .map_err(|e| e.to_string())
        };
        let digests = [digest(0)?, digest(1)?];
        let signed = sha256(&[
            b"DRGNET/accepted-holds/v1",
            &digests[0],
            &signatures[0],
            &digests[1],
            &signatures[1],
        ]);
        println!("Both fixture operators accepted the proposed channel commitments before funding");
        Ok(VerifiedHolds { digests, signed })
    }
    /// Both held operators must sign the placement at this exact root
    /// before the local controller can begin work.
    pub(super) fn activate(
        &self,
        held: VerifiedHolds,
        escrow: &escrow::Escrow,
        slot: u64,
    ) -> std::result::Result<(), String> {
        if self.activated.get().is_some() || slot != NOW {
            return Err("expired or already activated reservations".into());
        }
        let pool = escrow.pool();
        let root = pool.current_root();
        let openings = [escrow.opening(0)?, escrow.opening(1)?];
        let mut activated = [[0; 32]; 2];
        for (i, winner) in self.selected.iter().enumerate() {
            let o = &openings[i];
            let path = pool.tree().opening(o.index).ok_or("missing funded path")?.0;
            let operator = &winner.operator;
            let mut swapped = *o;
            swapped.leaf = openings[1 - i].leaf;
            if operator.activate(&swapped, slot, root, &path).is_ok()
                || operator.activate(o, NOW + 1, root, &path).is_ok()
            {
                return Err("operator accepted swapped or expired activation".into());
            }
            let ack = operator.activate(o, slot, root, &path)?;
            let accepted = ack.verify(&winner.offer, held.digests[i], o, slot, root)?;
            if operator.activate(o, slot, root, &path)? != ack {
                return Err("activation retry changed the signed response".into());
            }
            activated[i] = sha256(&[b"DRGNET/accepted-activation/v1", &accepted, &ack.0]);
        }
        let pin = sha256(&[
            b"DRGNET/funded-lease-pair/v1",
            &self.request.id,
            &self.request.scope,
            &root,
            &slot.to_le_bytes(),
            &held.signed,
            &activated[0],
            &activated[1],
        ]);
        self.activated
            .set(pin)
            .map_err(|_| "duplicate activation".to_string())?;
        eprintln!("Both operators signed activation at slot {slot} before service");
        Ok(())
    }
}

pub fn award(model: &StapledReplayModel, scope: [u8; 32]) -> Result<Award> {
    let request = Request {
        id: Request::job_id(
            stapled_prompt_digest_for_tokens(model::prompt()),
            SeedSource::OsEntropy.draw(b"network/tender"),
        ),
        model_plan: model_plan(model, &config()),
        policy: sha256(&[b"allow-one-prefix-transfer/v1", &BOOK, &TEMP.to_le_bytes()]),
        scope,
        asset: QUOTE,
        buyer: escrow::buyer()?,
        deadline: 500,
    };
    let operators = [
        Operator::spawn(0)?,
        Operator::spawn(1)?,
        Operator::spawn(2)?,
    ];
    let pins = operators.each_ref().map(|op| op.pin());
    let expected = [escrow::worker(0)?, escrow::worker(1)?, [77; 32]];
    if pins.map(|p| p.payee) != expected {
        return Err("operator roster does not pay the expected wallets".into());
    }
    let mut bids = Vec::new();
    for (operator, pin) in operators.into_iter().zip(pins) {
        let offer = operator.quote(&request)?;
        bids.push(Winner {
            operator,
            pin,
            offer,
        });
    }
    // Relay ordering has no influence on the buyer's priority list.
    let frames: Vec<_> = bids.iter().rev().map(|bid| bid.offer.to_bytes()).collect();
    let wire: Vec<&[u8]> = frames.iter().map(|b| b.as_slice()).collect();
    // This local route charges no setup or transfer fee. The estimate
    // caps response bytes using the same per-pass limit as the auditor.
    let mut market = Market::default();
    let prepared = market.prepare_wire(&request, &POLICY, &pins, &wire, NOW)?;
    let forecast = pricing::preview_plan(&prepared, super::MAX_RESPONSE as u64)?;
    if forecast.total_quote > POLICY.cap
        || forecast.ticks != POLICY.ticks
        || forecast.finish_by >= request.deadline
    {
        return Err("forecast exceeds the approved quote or deadline".into());
    }
    check_roles(prepared.plan(), [expected[0], expected[1]])?;
    let plan = prepared.commit();
    eprintln!(
        "Estimated allocation of {} passes at {} quote, finish by slot {}, up to {} B of responses and {} B of SDK negotiation",
        forecast.ticks, forecast.total_quote, forecast.finish_by, forecast.response_bytes,
        forecast.negotiation_bytes
    );
    if market.award_wire(&request, &POLICY, &pins, &wire, NOW) != Err(MarketError::AlreadyAwarded) {
        return Err("tender was not single-use".into());
    }
    let mut take = |i: usize| -> Result<Winner> {
        let lease = plan.leases[i];
        let index = bids
            .iter()
            .position(|b| b.pin.key_hash == lease.key_hash && b.pin.payee == lease.payee)
            .ok_or("missing awarded operator")?;
        Ok(bids.swap_remove(index))
    };
    let selected = [take(0)?, take(1)?];
    let bid_bytes = wire.iter().map(|w| w.len()).sum::<usize>();
    println!(
        "{} signed offers ({} B) → two proposed leases, cap {}",
        wire.len(),
        bid_bytes,
        plan.reserved
    );
    eprintln!(
        "Three operator processes. Tender payloads {} B, signed offers {} B. Two leases for {} quote (cap {})",
        wire.len() * Request::LEN, bid_bytes, plan.reserved, POLICY.cap
    );
    Ok(Award {
        bid_bytes,
        plan,
        request,
        selected,
        activated: OnceCell::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;

    fn proposal() -> Plan {
        let request = Request {
            id: [1; 32],
            model_plan: [2; 32],
            policy: [3; 32],
            scope: [4; 32],
            asset: QUOTE,
            buyer: [5; 32],
            deadline: 500,
        };
        let leases = [0u8, 1].map(|i| Lease {
            key_hash: [10 + i; 32],
            payee: [20 + i; 32],
            ticks: 5,
            unit_price: 2,
            reserved: 10,
            finish_by: 405 + u64::from(i) * 5,
        });
        Plan {
            request,
            leases: leases.to_vec(),
            reserved: 20,
            switches: 1,
        }
    }

    #[test]
    fn reversed_execution_roles_are_not_relay_reordering() {
        let mut plan = proposal();
        let expected = [plan.leases[0].payee, plan.leases[1].payee];
        check_roles(&plan, expected).unwrap();
        plan.leases.swap(0, 1);
        plan.leases[0].finish_by = 405;
        plan.leases[1].finish_by = 410;
        check_budget(&plan, &POLICY).unwrap();
        assert!(check_roles(&plan, expected).is_err());
    }

    #[test]
    fn budget_requires_the_full_approved_purchase() {
        let mut plan = proposal();
        check_budget(&plan, &POLICY).unwrap();
        assert!(check_budget(&plan, &BuyerPolicy { cap: 19, ..POLICY }).is_err());
        assert!(check_budget(
            &plan,
            &BuyerPolicy {
                max_price: 1,
                ..POLICY
            }
        )
        .is_err());
        assert!(check_budget(&plan, &BuyerPolicy { ticks: 9, ..POLICY }).is_err());
        plan.reserved = 19;
        assert!(check_budget(&plan, &POLICY).is_err());
        plan.leases[1].ticks = 4;
        plan.leases[1].reserved = 8;
        plan.reserved = 18;
        assert!(check_budget(&plan, &POLICY).is_err());
        plan.leases[1].unit_price = u64::MAX;
        assert!(check_budget(
            &plan,
            &BuyerPolicy {
                max_price: u64::MAX,
                ..POLICY
            }
        )
        .is_err());
    }

    #[test]
    fn wrong_operator_or_opening_stops_before_reservation() {
        let plan = proposal();
        let lease = plan.leases[0];
        let pin = WorkerPin {
            key_hash: lease.key_hash,
            payee: lease.payee,
        };
        let terms = Pool5PayWordChannelTerms::open_from_seed(
            &[61; 32],
            lease.ticks.into(),
            lease.unit_price,
            plan.request.deadline,
            lease.payee,
            plan.request.buyer,
        )
        .unwrap();
        let secret = [62; 32];
        let salt = [63; 24];
        let leaf = terms
            .channel_note(QUOTE, lease.reserved, &secret, salt)
            .commitment();
        let mut opening = escrow::Opening {
            scope: plan.request.scope,
            leaf,
            secret,
            salt,
            terms,
            index: 4,
        };
        let accepts = |operator, opening: &escrow::Opening| {
            matches_opening(&plan.request, lease, pin, operator, opening)
        };
        assert!(accepts(pin.key_hash, &opening));
        assert!(!accepts(plan.leases[1].key_hash, &opening));
        opening.leaf[31] ^= 1;
        assert!(!accepts(pin.key_hash, &opening));
        opening.leaf = leaf;
        opening.scope[31] ^= 1;
        assert!(!accepts(pin.key_hash, &opening));
    }
}
