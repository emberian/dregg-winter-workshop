// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One in-memory PayWord tab, from the payer's first release through the worker's late claim.

use dreggference_sdk::pq_tab::{pq_tab_pda, TabPayees};
use dreggference_wire::protocol::{compute_payment_split, DEFAULT_TREASURY_BPS, NATIVE_SOL_MINT};
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{
    ix, ClaimPqTabArgs, TabEscrow, TabEscrowError, MIN_CLAIM_GRACE_SLOTS,
};
use dreggference_wire::tab_voucher::{keccak256_single_block, PAYWORD_INPUT_BYTES};
use serde_json::{json, Value};
use solana_address::Address;

use super::{bad_request, demo_seed, hex, refused};
use crate::channel::{PqTabPayer, PqTabTerms, PqTabWorker};

const MAX_TICKS: u32 = 8;
const PRICE: u64 = 1_000;
const ROYALTY_BPS: u16 = 1_000;

pub fn handle_run(body: &Value) -> (u16, Value) {
    let seed = match demo_seed(body) {
        Ok(seed) => seed,
        Err(response) => return response,
    };
    let ticks = match body.get("ticks").and_then(Value::as_u64) {
        Some(n) if (1..=u64::from(MAX_TICKS)).contains(&n) => n as u32,
        _ => return bad_request(format!("ticks must be an integer from 1 to {MAX_TICKS}")),
    };
    match run(seed, ticks) {
        Ok(report) => (200, report),
        Err(error) => refused(error),
    }
}

fn error(e: impl std::fmt::Debug) -> String {
    format!("PayWord demo failed at {e:?}")
}

fn keccak(block: &[u8; PAYWORD_INPUT_BYTES]) -> [u8; 32] {
    keccak256_single_block(block).expect("104 B PayWord input fits one block")
}

fn run(seed: u16, ticks: u32) -> Result<Value, String> {
    let derive = |tag: &[u8]| sha256(&[b"dreggfi-lab/tab/v1", &seed.to_le_bytes(), tag]);
    let program = Address::new_from_array(derive(b"program"));
    let owner = Address::new_from_array(derive(b"payer"));
    let operator = Address::new_from_array(derive(b"worker"));
    let terms = PqTabTerms {
        nonce: derive(b"nonce"),
        allowance_id: derive(b"allowance"),
        max_ticks: MAX_TICKS,
        unit_price: PRICE,
        expiry_slot: 200,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: derive(b"payer-root"),
        worker_ed448_id: derive(b"worker-id"),
        model_id: 1,
        payment_decimals: 9,
    };
    let mut payer = PqTabPayer::new(program, &owner, operator, terms, None, derive(b"payword"))
        .map_err(error)?;
    let deposit = payer
        .open_args()
        .validate(100, &NATIVE_SOL_MINT)
        .map_err(error)?;
    let (tab, bump) = pq_tab_pda(&program, &owner, &terms.nonce);
    let mut escrow = TabEscrow::opened(
        sha256,
        tab.as_array(),
        *owner.as_array(),
        *operator.as_array(),
        payer.open_args(),
        NATIVE_SOL_MINT,
        bump,
        0,
    );
    let mut account = [0; TabEscrow::LEN];
    escrow.pack(&mut account).ok_or("Could not encode tab")?;
    let mut worker = PqTabWorker::from_escrow(program, tab, operator, &account).map_err(error)?;
    let root = hex(&worker.escrow().pay_root[..6]);
    let mut steps = vec![json!({
        "role":"Payer", "action":"Open a tab for one worker",
        "detail":format!("The budget is {deposit} lamports for up to {MAX_TICKS} ticks at {PRICE} each. The worker checks the escrow terms and pins PayWord root {root}…")
    })];
    for _ in 0..ticks {
        for frame in payer.pay(PRICE).map_err(error)? {
            worker.verify_tick(&frame).map_err(error)?;
            let accrued = worker.verifier().accrued_payout().map_err(error)?;
            let preimage = hex(&frame.preimage[..6]);
            steps.push(json!({
                "role":"Worker", "action":format!("Verify tick {}", worker.highest_tick()),
                "detail":format!("The payer released {preimage}… It hashes back to the previous link. The latest voucher now covers {accrued} lamports before fees.")
            }));
        }
    }
    let unused = payer.remaining_budget();
    drop(payer);

    let start = escrow.expiry_slot + escrow.claim_grace_slots + 1;
    let end = start + MIN_CLAIM_GRACE_SLOTS;
    escrow.initiate_expiry(start).map_err(error)?;
    if escrow.finalize_expiry(start) != Err(TabEscrowError::ExpiryWindow) {
        return Err("The escrow did not enforce the final claim window".into());
    }
    steps.push(json!({
        "role":"Escrow", "action":"Keep claims open after the payer leaves",
        "detail":format!("Expiry starts at slot {start}. An immediate refund fails because the worker can still collect before slot {end}.")
    }));

    // Decode the actual instruction built from the worker's voucher, without sending it.
    let payees = TabPayees {
        worker: operator,
        treasury: Address::new_from_array(derive(b"treasury")),
        royalty: Address::new_from_array(derive(b"creator")),
    };
    let claims = worker.claim_ixs(&payees, None);
    let [claim] = claims.as_slice() else {
        return Err("Expected one cumulative claim".into());
    };
    if claim.accounts.iter().any(|a| a.is_signer) {
        return Err("Unexpected signature required on the claim".into());
    }
    let args = claim
        .data
        .strip_prefix(&[ix::CLAIM_PQ_TAB_TICKS])
        .and_then(ClaimPqTabArgs::decode)
        .ok_or("Invalid claim instruction")?;
    let gross = escrow.claim(&args, keccak).map_err(error)?;
    if escrow.settled_tick != ticks || gross != worker.verifier().accrued_payout().map_err(error)? {
        return Err("The escrow and worker disagree on the cumulative claim".into());
    }
    let split = compute_payment_split(gross, false, DEFAULT_TREASURY_BPS, ROYALTY_BPS)
        .ok_or("Invalid payout terms")?;
    steps.push(json!({
        "role":"Worker", "action":"Collect with one voucher",
        "detail":format!("Tick {ticks} alone claims {gross} lamports without the payer’s signature. The creator takes {}% and the treasury takes {}% of the remainder.", ROYALTY_BPS / 100, DEFAULT_TREASURY_BPS / 100)
    }));
    let settled = escrow;
    if escrow.claim(&args, keccak) != Err(TabEscrowError::StaleOrOutOfRange) || escrow != settled {
        return Err("The escrow did not reject the repeated claim cleanly".into());
    }
    let refund = escrow.finalize_expiry(end).map_err(error)?;
    if refund != unused
        || split.worker_payout + split.creator_royalty + split.treasury_payout + refund != deposit
    {
        return Err("Payouts and refund do not reconcile with the budget".into());
    }
    steps.push(json!({
        "role":"Escrow", "action":"Reject a second claim and calculate the refund",
        "detail":format!("Tick {ticks} is already settled. Replaying it changes nothing. At slot {end} the payer can recover {refund} unused lamports.")
    }));
    let metric =
        |label: &str, amount: u64| json!({"label":label, "value":format!("{amount} lamports")});
    Ok(json!({
        "title":"Collect after the payer goes offline",
        "tab": {
            "payword_id_hex": hex(&escrow.payword_id), "chain_id_hex": hex(&escrow.chain_id),
            "pay_root_hex": hex(&escrow.pay_root),
            "claim_instruction_hex": hex(&claim.data), "ticks": ticks, "max_ticks": MAX_TICKS,
            "unit_price": PRICE, "deposit": deposit, "gross": gross, "refund": refund,
            "worker": split.worker_payout, "royalty": split.creator_royalty, "treasury": split.treasury_payout,
        },
        "profile":"PayWord · DRGTAB01 · native SOL",
        "steps":steps,
        "metrics":[
            metric("Worker", split.worker_payout),
            metric("Creator royalty", split.creator_royalty),
            metric("Treasury", split.treasury_payout),
            metric("Payer refund", refund)
        ],
        "scope":"The node runs both PayWord sessions and the escrow rules in memory with sample fees, identities and slots. No inference runs, no wallet is funded and no transaction is sent."
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cumulative_claim_and_refund_through_router() {
        let (status, report) =
            super::super::route_waiting("POST", "/v1/lab/tab/run", br#"{"seed":7,"ticks":3}"#);
        assert_eq!(status, 200, "{report}");
        assert_eq!(report["steps"].as_array().unwrap().len(), 7);
        assert_eq!(report["tab"]["claim_instruction_hex"].as_str().unwrap().len(), 2 * (ClaimPqTabArgs::LEN + 1));
        for (i, value) in [2295, 300, 405, 5000].iter().enumerate() {
            assert_eq!(report["metrics"][i]["value"], format!("{value} lamports"));
        }
    }

    #[test]
    fn seed_changes_chain_and_ticks_exhaust_budget() {
        let first = run(0, 1).unwrap();
        assert_eq!(first, run(0, 1).unwrap());
        assert_ne!(first["steps"][1], run(u16::MAX, 1).unwrap()["steps"][1]);
        assert_eq!(first["metrics"][3]["value"], "7000 lamports");
        let (status, full) = handle_run(&json!({"seed":65535, "ticks":8}));
        assert_eq!(status, 200, "{full}");
        assert_eq!(full["metrics"][3]["value"], "0 lamports");
    }

    #[test]
    fn reject_invalid_input() {
        for ticks in [
            json!(0),
            json!(-1),
            json!(9),
            json!(2.5),
            json!("3"),
            Value::Null,
        ] {
            assert_eq!(handle_run(&json!({"seed":7,"ticks":ticks})).0, 400);
        }
        assert_eq!(handle_run(&json!({"seed":7})).0, 400);
        assert_eq!(handle_run(&json!({"seed":65536,"ticks":3})).0, 400);
    }
}
