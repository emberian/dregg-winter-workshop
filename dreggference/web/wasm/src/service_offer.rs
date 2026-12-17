//! The browser buyer's check of a signed service offer (`DRGOFFR1`) against the registry
//! accounts the page read from Solana: the same `dreggference_wire::service_offer` verifier the
//! native buyer runs.

use dreggference_wire::protocol::ProtocolConfig;
use dreggference_wire::service_offer::{authority::SERVE, SignedServiceOffer};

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

/// `dw_verify_offer(wire, program, genesis, config, identity, bond, model, endpoint, serve_grant,
/// serve_root, now)`: the accepted offer as JSON (`SignedServiceOffer::describe_json`), or the
/// reason it is refused.
/// `config` is the program's `ProtocolConfig` (its `min_operator_bond` is the least bond accepted);
/// the four accounts after it are the data the page read at the operator's registry addresses,
/// each owned by `program` (an absent or foreign account is passed as empty bytes).
/// `serve_grant` is the Authmesh grant record the worker report carries and `serve_root` the pin of
/// the deployment's serving root the site was built with: the offer is accepted only if the grant
/// lets its signer serve its model (`SignedServiceOffer::serving_claim`), so the page checks the
/// operator's authority itself rather than trusting the gateway that relayed the report.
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
        let grant = dregg_authmesh::GrantRecord::from_bytes(fields.next()?)
            .map_err(|e| format!("Unreadable serving grant: {e:?}"))?;
        let serve_root = fields.array::<32>("serve root")?;
        let now = fields.u64("now")?;
        fields.finish()?;
        let signed = SignedServiceOffer::verify_accounts(
            wire, program, genesis, config.min_operator_bond, identity, bond, model, endpoint, now,
        )
        .map_err(|e| format!("Offer refused by the registry: {e:?}"))?;
        let claim = signed.serving_claim();
        grant
            .grant_to(&claim.host, &serve_root, &signed.mldsa44_pk, dregg_authmesh::Target::index(claim.target.0, claim.target.1), SERVE, &claim.message, now)
            .map_err(|e| format!("The serving root's grant does not let this operator serve the model: {e:?}"))?;
        Ok(signed.describe_json().into_bytes())
    })
}

/// `dw_escrow_code_hash(runtime, immutables)`: the code identity of an Ethereum inference escrow
/// (`service_offer::escrow_masked_code_hash`), keccak256 of `runtime` with each immutable range
/// zeroed. `immutables` is the ranges of the deployment's `escrowCode` as `start u32 LE ||
/// length u32 LE` pairs; a range past the end of `runtime` is refused.
///
/// # Safety
/// `ptr..ptr+len` must be readable linear memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn dw_escrow_code_hash(ptr: *const u8, len: usize) -> i32 {
    respond(unsafe { request(ptr, len) }, |req| {
        let mut fields = Fields(req);
        let runtime = fields.next()?;
        let packed = fields.next()?;
        fields.finish()?;
        if packed.len() % 8 != 0 {
            return Err("Unreadable immutable ranges".into());
        }
        let ranges: Vec<(u32, u32)> = packed
            .chunks_exact(8)
            .map(|c| (u32::from_le_bytes(c[..4].try_into().unwrap()), u32::from_le_bytes(c[4..].try_into().unwrap())))
            .collect();
        dreggference_wire::service_offer::escrow_masked_code_hash(runtime, &ranges)
            .map(|h| h.to_vec())
            .ok_or_else(|| "An immutable range lies outside the escrow code".into())
    })
}
