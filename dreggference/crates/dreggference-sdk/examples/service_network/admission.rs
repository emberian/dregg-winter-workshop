//! Local fixtures sign the same proposed holds as the registered queue.
//! The fixture has no live directory or persistent capacity allocator.
use super::*;
use dreggference_sdk::provider_market::{Reservation, RESERVATION_DOMAIN};

pub struct Award {
    pub plan: Plan,
    selected: Vec<SignedOffer>,
}

impl Award {
    pub fn verify(
        &self,
        terms: [Terms; 2],
        leaves: [[u8; 32]; 2],
        now: u64,
    ) -> std::result::Result<(), String> {
        let holds = [0usize, 1].map(|i| Reservation {
            operator: [90 + i as u8; 32],
            offer: &self.selected[i],
            terms: terms[i],
            leaf: leaves[i],
            activate_before: 401,
        });
        let mut signatures = Vec::new();
        for (i, r) in holds.iter().enumerate() {
            let key = ReceiptPqKey::from_xi(&[80 + i as u8; 32]);
            let digest = self
                .plan
                .reservation_digest(i, r, now)
                .map_err(|e| e.to_string())?;
            signatures.push(
                key.sign_message(&digest, RESERVATION_DOMAIN)
                    .ok_or("unsigned reservation")?,
            );
        }
        self.plan
            .verify_reservations(&holds, &signatures, now)
            .map_err(|e| e.to_string())?;
        // Keep an end-to-end negative control against the actual spend outputs.
        let mut changed = holds;
        changed[1].leaf[0] ^= 1;
        assert!(self
            .plan
            .verify_reservations(&changed, &signatures, now)
            .is_err());
        println!("Both fixture operators accepted the proposed channel commitments before funding");
        Ok(())
    }
}

pub fn award(model: &StapledReplayModel, scope: [u8; 32]) -> Result<Award> {
    let prompt = stapled_prompt_digest_for_tokens(model::prompt());
    let nonce = SeedSource::OsEntropy.draw(b"network/tender");
    let request = Request {
        id: sha256(&[b"job/v1", &prompt, &nonce]),
        model_plan: model_plan(model, &config()),
        policy: sha256(&[b"allow-one-prefix-transfer/v1", &BOOK, &TEMP.to_le_bytes()]),
        scope,
        asset: QUOTE,
        buyer: escrow::buyer()?,
        deadline: 500,
    };
    let mut pins = vec![];
    let mut offers = vec![];
    // Independent fixture identities, including an expensive third offer.
    for i in 0..3 {
        let payee = if i < 2 { escrow::worker(i)? } else { [77; 32] };
        let key = ReceiptPqKey::from_xi(&[80 + i as u8; 32]);
        pins.push(WorkerPin {
            key_hash: key.pk_hash(),
            payee,
        });
        let ask = Offer {
            request,
            payee,
            unit_price: if i == 2 { 3 } else { 2 },
            capacity: 5,
            ready_at: 400 + 5 * i as u64,
            slots_per_tick: 1,
        };
        let offer = ask.sign(*key.pk(), |m, c| key.sign_message(m, c))?;
        offers.push(SignedOffer::from_bytes(&offer.to_bytes())?);
    }
    offers.reverse();
    let policy = BuyerPolicy {
        ticks: 10,
        cap: CAP,
        max_price: 2,
        incumbent: None,
        switch_cost: 0,
    };
    let mut market = Market::default();
    let plan = market.award(&request, &policy, &pins, &offers, 400)?;
    assert!(market
        .award(&request, &policy, &pins, &offers, 400)
        .is_err());
    assert_eq!(plan.leases.len(), 2);
    assert_eq!(plan.reserved, CAP);
    for i in [0, 1] {
        assert_eq!(plan.leases[i].payee, escrow::worker(i)?);
    }
    println!(
        "{} signed offers ({} B) → two proposed leases, cap {}",
        offers.len(),
        offers.len() * SignedOffer::LEN,
        plan.reserved
    );
    let mut selected = Vec::new();
    for l in &plan.leases {
        let i = offers
            .iter()
            .position(|o| o.offer.payee == l.payee)
            .ok_or("missing awarded offer")?;
        selected.push(offers.remove(i));
    }
    Ok(Award { plan, selected })
}
