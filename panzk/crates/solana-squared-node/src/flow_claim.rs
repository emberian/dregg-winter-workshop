// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the owner of an order of the flow curve sends once a batch cleared it: the proof that its two notes are what the rule makes of its escrow at that clearing (Lean `PanZk.Pool.FlowSelfSettle`).
//!
//! The batch records what it cleared at beside the escrow, for as long as it takes. `GET /state` has all of those that wait (`pendingFlowSettles`), and whoever made the order knows its own by the escrow's commitment. Nobody else
//! can settle it, for nobody was sent what opens it.

use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, KeeperFillCap};
use panzk_zkvm::solana_squared::flow_settle::{SelfTerms, prove_self_settle};
use panzk_zkvm::solana_squared::shielded_amm as amm;
use panzk_zkvm::solana_squared::shielded_note::flow_self_settle_binding;
use dsig_binfield::BinZkProfile;
use serde_json::{Value, json};

use crate::book::PoolEnv;
use crate::cli::fresh_secret;

fn num(v: &Value) -> Option<u64> {
    v.as_u64().or_else(|| v.as_str()?.parse().ok())
}

/// What the order with the escrow `escrow` cleared at, where `state`, the answer of `GET /state`, has it waiting.
pub fn cleared_at(state: &Value, escrow: &[u8; 32]) -> Option<FlowClear> {
    let cm = hex::encode(escrow);
    let of = state["pendingFlowSettles"].as_array()?.iter().find(|x| x["escrowCm"].as_str() == Some(&cm))?;
    let c = FlowClear { tick: num(&of["tick"])?.try_into().ok()?, price: num(&of["price"])?, size: num(&of["size"])?, k_buy: num(&of["kBuy"])?, k_sell: num(&of["kSell"])? };
    c.well_formed().then_some(c)
}

/// The commitment of the order's escrow.
pub fn escrow_of(pool: &PoolEnv, cap: &KeeperFillCap) -> [u8; 32] {
    cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(pool.shielded.asset)).commitment()
}

/// The body of `POST /flow-settle` for the order that `cap` opens, which cleared at `clear`, of the account with the scope `scope`. `payout` is the record that went with the order, by which its owner finds both notes.
pub fn settlement(pool: &PoolEnv, scope: &[u8; 32], cap: &KeeperFillCap, payout: &Value, clear: &FlowClear, profile: BinZkProfile) -> Result<Value, String> {
    let terms = SelfTerms { venue: amm::flow_venue(&pool.shielded), money: amm::note_asset(NATIVE), goods: amm::note_asset(pool.shielded.asset), clear: *clear };
    let (made, amounts, proof) = prove_self_settle(&terms, cap, &flow_self_settle_binding(scope), profile, fresh_secret()?)?;
    let record = |i: usize| {
        let mut r = payout.clone();
        r["commitment"] = json!(hex::encode(made[i + 1]));
        r["sealed"] = json!(hex::encode(amounts[i]));
        r
    };
    Ok(json!({ "escrowCm": hex::encode(made[0]), "moneyRecord": record(0), "goodsRecord": record(1), "proof": hex::encode(proof.to_bytes()) }))
}
