// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the owner of an order of the flow curve sends once a batch cleared it: the proof that its two notes are what the rule makes of its escrow at that clearing (Lean `PanZk.Pool.FlowSelfSettle`).
//!
//! Match the escrow commitment to the clearing in `GET /state` (`pendingFlowSettles`).
//! The owner keeps the opening unless they explicitly give a keeper a copy for collection.

use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, KeeperFillCap};
use panzk_zkvm::solana_squared::flow_settle::prove_self_job;
use panzk_zkvm::solana_squared::shielded_amm as amm;
use panzk_zkvm::solana_squared::shielded_note::{PROFILES, Spending, renew_binding, renew_notes};
use dreggference_wire::pool5::{SparsePool5Tree, pool5_nullifier};
use dsig_realcrypto::mlkem_diversified::Address as Payee;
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
    let index = PROFILES.iter().position(|p| *p == profile).ok_or("unknown owner proof profile")? as u8;
    settlement_body(pool, scope, cap, payout, clear, index | (u8::from(pool.shielded.on_l1()) << 7))
}

/// Staged closing-book input. Never selected by the node or the keeper.
#[cfg(test)]
pub(crate) fn machine_settlement(pool: &PoolEnv, scope: &[u8; 32], cap: &KeeperFillCap, payout: &Value, clear: &FlowClear) -> Result<Value, String> {
    if pool.shielded.on_l1() || pool.shielded.is_masp() || pool.shielded.out.is_none() {
        return Err("expected deferred two-asset notes".into());
    }
    settlement_body(pool, scope, cap, payout, clear, panzk_zkvm::solana_squared::flow_settle::MACHINE_SELF_PROFILE)
}

fn settlement_body(pool: &PoolEnv, scope: &[u8; 32], cap: &KeeperFillCap, payout: &Value, clear: &FlowClear, selector: u8) -> Result<Value, String> {
    if cap.venue_id != amm::flow_venue(&pool.shielded) || cap.funded(&pool.ladder).is_err()
        || payout["commitment"] != hex::encode(escrow_of(pool, cap)) || !payout["sealed"].is_null()
        || FlowClear::new(&pool.ladder, clear.tick, clear.k_buy, clear.k_sell) != Some(*clear)
    {
        return Err("the clearing or payout is for another order".into());
    }
    let job = cap.self_settle_job(selector, &fresh_secret()?, scope,
        &amm::note_asset(NATIVE), &amm::note_asset(pool.shielded.asset), clear);
    let (made, amounts, proof) = match selector {
        #[cfg(test)]
        panzk_zkvm::solana_squared::flow_settle::MACHINE_SELF_PROFILE => panzk_zkvm::solana_squared::flow_settle::prove_machine_self_job(&job)?,
        _ => prove_self_job(&job)?,
    };
    let record = |i: usize| {
        let mut r = payout.clone();
        r["commitment"] = json!(hex::encode(made[i + 1]));
        r["sealed"] = json!(hex::encode(amounts[i]));
        r
    };
    Ok(json!({ "escrowCm": hex::encode(made[0]), "moneyRecord": record(0), "goodsRecord": record(1), "proof": hex::encode(proof.to_bytes()) }))
}

/// Whether `state`, the answer of `GET /state`, says that the note `owned` at the place `at` was in an opened sum: no order of it is taken any more.
pub fn was_in_a_sum(state: &Value, scope: &[u8; 32], owned: &amm::Owned, at: u32) -> bool {
    let nf = hex::encode(pool5_nullifier(&owned.key, &owned.note.commitment(), u64::from(at), scope));
    state["openedNotes"].as_array().is_some_and(|all| all.iter().any(|n| n.as_str() == Some(&nf)))
}

/// What makes a new note of `owned`, which is of `asset`, to its owner's own address `to`: the spend, which a pool that asks for credentials takes one with, and the records of the new note and
/// of the rest, which is nothing.
pub fn renewal(scope: &[u8; 32], (owned, at): (&amm::Owned, u32), asset: u64, tree: &SparsePool5Tree, to: &Payee) -> Result<(Spending, [amm::NoteRecord; 2]), String> {
    let (note, record) = amm::pay_to(to, asset, owned.note.amount, &fresh_secret()?)?;
    let (rest, nothing) = amm::pay_to(to, asset, 0, &fresh_secret()?)?;
    let made = renew_notes(owned, owned.note.amount, (note.owner_root, note.salt), (rest.owner_root, rest.salt)).ok_or("a note that cannot be renewed")?;
    if made[0].commitment() != record.cm || made[1].commitment() != nothing.cm {
        return Err("the renewed note is not the one that its record is of".into());
    }
    let spending = Spending::new(*scope, renew_binding(scope), owned, at, tree, made, 0).ok_or("the note is not where the state has it")?;
    Ok((spending, [record, nothing]))
}
