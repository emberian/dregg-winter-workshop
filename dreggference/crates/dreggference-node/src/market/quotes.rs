//! Quote before creating an order. A quote never asks for a hold, opens a
//! channel or sends a prompt. A purchase always asks for fresh signatures.
use super::{
    close, directory, escrow, net, policy_digest, quote, workshop, BuyerPolicy, Request, Result,
};
use dreggference_sdk::{
    provider_market::{Plan, SignedOffer},
    service_bill::JSON_INTEGER_MAX,
};
use dreggference_wire::{pool5_payword::POOL5_PAYWORD_DEFAULT_MAX_STEPS, receipt::sha256};
use std::path::{Path, PathBuf};

pub(super) fn policy(ticks: u32, max_price: u64, budget: u64) -> Result<BuyerPolicy> {
    if budget > JSON_INTEGER_MAX || ticks == 0 || ticks as usize > POOL5_PAYWORD_DEFAULT_MAX_STEPS {
        return Err("invalid capacity or budget".into());
    }
    // A buyer ceiling does not increase what this auction pays. Funding
    // still has to decrypt, identify and check the actual unspent note.
    let cap = budget.min(workshop::EXPECTED_PROCEEDS);
    let max_price = max_price.min(cap / u64::from(ticks));
    if max_price == 0 {
        return Err("no positive price fits the full lease".into());
    }
    Ok(BuyerPolicy {
        ticks,
        cap,
        max_price,
        incumbent: None,
        switch_cost: 0,
    })
}

/// The tender of this network for a job. `deadline` is the slot the buyer
/// chose when it wrote the order. A reopened order passes the value retained
/// in its signed terms and never a new clock reading.
pub(super) fn request(
    id: [u8; 32],
    model_plan: [u8; 32],
    buyer: [u8; 32],
    deadline: u64,
) -> Request {
    Request {
        id,
        model_plan,
        policy: policy_digest(),
        scope: net().scope(),
        asset: quote(),
        buyer,
        deadline,
    }
}

pub(super) fn operator_pin() -> std::result::Result<Option<[u8; 32]>, String> {
    std::env::var_os("DREGG_OPERATOR_PIN")
        .map(|raw| {
            let text = raw.to_str().ok_or("invalid operator pin")?;
            let mut pin = [0; 32];
            if text.len() > 44
                || bs58::decode(text).onto(&mut pin[..]).ok() != Some(32)
                || pin == [0; 32]
            {
                return Err("invalid operator pin");
            }
            Ok(pin)
        })
        .transpose()
        .map_err(Into::into)
}
pub(super) fn discover(
    directory: &Path,
    tender: Request,
    policy: BuyerPolicy,
) -> Result<Vec<(PathBuf, Plan, SignedOffer)>> {
    let pinned = operator_pin()?;
    let mut ranked = directory::ranked_for(net(), directory, tender, policy, pinned)?;
    // The local ledger provisions the worker's wallet descriptor with the
    // order, so it can only pay a payee it knows. On a Pool5 network the
    // operator collects with its own wallet and the buyer needs none.
    if super::pool5::deployment().is_none() {
        ranked.retain(|(_, plan, _)| {
            let lease = plan.leases[0];
            escrow::worker_descriptor(lease.payee).is_ok()
        });
    }
    if ranked.is_empty() {
        return Err("no eligible bid matches the selected operator and payout".into());
    }
    Ok(ranked)
}

pub(super) fn run(args: &[String]) -> Result<()> {
    if !(5..=6).contains(&args.len()) {
        return Err("usage: quotes CAPACITY MAX_PRICE BUDGET DIRECTORY [OUTPUT.bids]".into());
    }
    let policy = policy(args[1].parse()?, args[2].parse()?, args[3].parse()?)?;
    // A read-only tender deliberately has no signing key or reservation authority.
    let tender = request(
        dreggference_sdk::dreggfi_router::draw_os_bytes()
            .map_err(|_| "quote entropy unavailable")?,
        super::registration()?.plan,
        escrow::buyer_root()?,
        net().schedule.deadline(net().now()?)?,
    );
    let bids = discover(Path::new(&args[4]), tender, policy)?;
    let mut bytes = workshop::header(&policy);
    let mut offers = Vec::with_capacity(bids.len());
    for (_, plan, bid) in bids {
        let lease = plan.leases[0];
        workshop::push_bid(&mut bytes, &bid);
        offers.push(serde_json::json!({
            "operator": bs58::encode(lease.key_hash).into_string(),
            "payee": bs58::encode(lease.payee).into_string(),
            "capacity": bid.offer.capacity, "unit_price": lease.unit_price,
            "reserved": lease.reserved, "finish_by": lease.finish_by,
        }));
    }
    if let Some(file) = args.get(5) {
        let path = Path::new(file);
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        close::retain(
            parent,
            path.file_name()
                .and_then(|s| s.to_str())
                .ok_or("invalid offer output")?,
            &bytes,
        )?;
    }
    let digest: String = sha256(&[&bytes])
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "kind": "market_quotes_v1", "unit": "verified_token", "ticks": policy.ticks,
            "spend_limit": policy.cap, "price_limit": policy.max_price, "offers": offers,
            "sha256": digest, "held": false, "tier": format!("{:?}", super::tier()),
        }))?
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn price_limit_tracks_actual_auction_capacity() {
        assert_eq!(policy(16, 9, 144).unwrap().max_price, 8);
        assert_eq!(policy(3, 8, 10).unwrap().max_price, 3);
        assert!(policy(3, 8, 2).is_err());
        assert!(policy(0, 8, 2).is_err());
    }
}
