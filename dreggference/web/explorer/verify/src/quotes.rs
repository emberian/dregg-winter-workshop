//! Offline preview only. File signatures authenticate each ask, not the
//! roster, buyer-selected budget, or completeness of the exported set.
use super::{
    INPUT,
    provider_market::workshop::{self, HEADER, header},
    provider_market::{BuyerPolicy, MAX_BIDDERS, Market, SignedOffer, WorkerPin},
};
use dreggference_wire::{
    pool5::pool5_scope, pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS, receipt::sha256,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

thread_local! {
    static OUTPUT: RefCell<String> = const { RefCell::new(String::new()) };
}

#[unsafe(no_mangle)]
pub extern "C" fn verify_market_quotes() -> i32 {
    OUTPUT.with_borrow_mut(|output| {
        output.clear();
        let Some(text) = INPUT.with_borrow(|b| verify(b)) else {
            return -1;
        };
        *output = text;
        output.len() as i32
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn market_quote_output() -> *const u8 {
    OUTPUT.with_borrow(|output| output.as_ptr())
}

fn verify(bytes: &[u8]) -> Option<String> {
    let (b, offers) = bytes.split_first_chunk::<HEADER>()?;
    let policy = BuyerPolicy {
        ticks: u32::from_le_bytes(b[8..12].try_into().ok()?),
        cap: u64::from_le_bytes(b[12..20].try_into().ok()?),
        max_price: u64::from_le_bytes(b[20..28].try_into().ok()?),
        incumbent: None,
        switch_cost: 0,
    };
    if b.as_slice() != header(&policy)
        || !(1..=POOL5_PAYWORD_DEFAULT_MAX_STEPS).contains(&(policy.ticks as usize))
        || !(1..=workshop::EXPECTED_PROCEEDS).contains(&policy.cap)
        || !(1..=policy.cap / u64::from(policy.ticks)).contains(&policy.max_price)
        || offers.is_empty()
        || offers.len() > SignedOffer::LEN * MAX_BIDDERS
        || !offers.len().is_multiple_of(SignedOffer::LEN)
    {
        return None;
    }
    let tender = SignedOffer::from_bytes(&offers[..SignedOffer::LEN])
        .ok()?
        .offer
        .request;
    let tier = [
        SolanaSecurityTier::Everyday80,
        SolanaSecurityTier::Standard128,
    ]
    .into_iter()
    .find(|tier| tender.policy == workshop::policy_digest(tier.tag()))?;
    if tender.model_plan != workshop::BONSAI_PLAN
        || tender.scope != pool5_scope(&[1; 32], &[2; 32], &[3; 32])
        || tender.asset != [9; 32]
        || tender.deadline != 500
    {
        return None;
    }
    let mut seen = BTreeSet::new();
    let mut last = 0;
    let mut text = format!(
        "Workshop · {tier:?}\nSigned model plan {}\nBuyer limits · {} ticks · {} per tick · {} total\n",
        bs58::encode(tender.model_plan).into_string(),
        policy.ticks,
        policy.max_price,
        policy.cap
    );
    for (i, frame) in offers.chunks_exact(SignedOffer::LEN).enumerate() {
        let signed = SignedOffer::from_bytes(frame).ok()?;
        let offer = signed.offer;
        let pin = WorkerPin {
            key_hash: signed.attestation.pk_hash(sha256),
            payee: offer.payee,
        };
        if offer.ready_at != 20 || offer.slots_per_tick != 1 || !seen.insert(pin.key_hash) {
            return None;
        }
        // Same single-provider SDK selection as the buyer. Require every
        // signature, a common tender and a full lease at the stated limits.
        let plan = Market::default()
            .award(&tender, &policy, &[pin], &[signed], 20)
            .ok()?;
        plan.check_budget(&policy).ok()?;
        let [lease] = plan.leases.as_slice() else {
            return None;
        };
        if lease.ticks != policy.ticks || plan.reserved < last {
            return None;
        }
        last = plan.reserved;
        writeln!(
            text,
            "\n{}. {} per tick · {} total · capacity {}\nOperator {}\nPayee {}",
            i + 1,
            lease.unit_price,
            last,
            offer.capacity,
            bs58::encode(pin.key_hash).into_string(),
            bs58::encode(pin.payee).into_string()
        )
        .ok()?;
    }
    Some(text)
}
