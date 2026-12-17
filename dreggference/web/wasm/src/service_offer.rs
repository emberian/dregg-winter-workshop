//! The browser buyer's check of a signed service offer (`DRGOFFR1`) against the registry
//! accounts the page read from Solana: the same `dreggference_wire::service_offer` verifier the
//! native buyer runs.

use dreggference_wire::protocol::ProtocolConfig;
use dreggference_wire::service_offer::SignedServiceOffer;

use super::{pack, request, respond, Fields};

/// `dw_offer_subject(wire)`: `operator (32) || model_id (8, LE)`, the two values the page needs
/// to derive the registry addresses it reads. Nothing about the offer is accepted here.
///
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_offer_subject(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut fields = Fields(req);
        let wire = fields.next()?;
        fields.finish()?;
        let offer = SignedServiceOffer::from_bytes(wire).map_err(|e| format!("Unreadable offer: {e:?}"))?.offer;
        Ok(pack(&[&offer.operator, &offer.model_id.to_le_bytes()]))
    })
}

/// `dw_verify_offer(wire, program, genesis, config, identity, bond, model, endpoint, now)`:
/// the accepted offer as JSON (`SignedServiceOffer::describe_json`), or the reason it is refused.
/// `config` is the program's `ProtocolConfig` (its `min_operator_bond` is the least bond accepted);
/// the four accounts after it are the data the page read at the operator's registry addresses,
/// each owned by `program` (an absent or foreign account is passed as empty bytes).
///
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_verify_offer(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut fields = Fields(req);
        let wire = fields.next()?;
        let program = fields.array::<32>("program")?;
        let genesis = fields.array::<32>("genesis")?;
        let config = ProtocolConfig::unpack(fields.next()?).ok_or("Missing or unreadable registry config")?;
        let identity = fields.next()?;
        let bond = fields.next()?;
        let model = fields.next()?;
        let endpoint = fields.next()?;
        let now = fields.u64("now")?;
        fields.finish()?;
        let signed = SignedServiceOffer::verify_accounts(
            wire, program, genesis, config.min_operator_bond, identity, bond, model, endpoint, now,
        )
        .map_err(|e| format!("Offer refused by the registry: {e:?}"))?;
        Ok(signed.describe_json().into_bytes())
    })
}
