// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed fixture roots test the reader, independently of the live keeper gate.
//! No simulated tip is evidence of which transaction actually ran.
use super::super::*;
use dreggference_wire::{pool5::POOL5_QUAD_DEPTH, pool_spend::quad_node_hash};
use dsig_solana_wire::ledger_run::ZERO;
use solana2_wallet::engine::{
    global_nullifiers::GlobalArchive,
    shielded_note::{ShieldedKey, pending_growing, pending_leaf},
};

// Reduce complete groups from the bottom up, independently of the wallet's
// sparse-tree path. The unfilled right edge is exactly what the view hashes.
fn frontier(leaves: &[Value]) -> [u8; 50] {
    let mut row: Vec<[u8; 32]> = leaves.iter().map(|l| un(l).try_into().unwrap()).collect();
    let mut left = vec![];
    for _ in 0..POOL5_QUAD_DEPTH {
        let (full, tail) = row.as_chunks::<4>();
        left.extend_from_slice(tail.as_flattened());
        row = full.iter().map(quad_node_hash).collect();
    }
    digest50(b"solana-squared.shielded-notes/v1", &[&(leaves.len() as u32).to_le_bytes(), &left])
}

#[test]
fn an_owner_receipt_uses_three_different_cursors() {
    me();
    let mut of = shielded();
    of["exit"] = Value::Null;
    let key = ShieldedKey { asset: 7, pool: un(&of["pool"]).try_into().unwrap(), slack: [4096; 2],
        floor: 1000, epoch_slots: 16, out: None };
    let mut order = swap(&of);
    order["submitFlowOrder"]["amount"] = json!("6000000000");
    let shown = review(&order)["shown"].clone();
    let signed = sign(&order, &shown).unwrap();
    let job = take_job().unwrap();
    let s = Job::from_bytes(spend_of(&job)).unwrap().spending;
    let cap = cap_of(&job);
    let cm = s.made.map(|n| n.commitment());
    let spent = [s.nullifier(), s.second_nullifier().unwrap()];
    let statement = [&s.root[..], spent.as_flattened(), cm.as_flattened()].concat();
    let before = of["leaves"].as_array().unwrap().len();
    let clear = FlowClear::new(&FlowLadder { base: 10_000, step: 1, size: 1 }, 5, GRAINS, GRAINS).unwrap();
    let pair = cap.mint(&clear, &note_asset(0), &note_asset(7)).unwrap();
    let (address, mut vault) = super::vault();
    vault.consumed_seq = 3;
    vault.epoch = 2;
    let mut network = pins();
    network["vault"] = json!(hex(&address));
    network["bridge"] = json!(hex(&super::PROGRAM));
    let mut archive = GlobalArchive::new();
    for nf in spent { archive.insert(&nf).unwrap(); }
    of["spent"] = json!(spent.map(|nf| hex(&nf)));
    of["leaves"].as_array_mut().unwrap().push(json!(hex(&cm[1])));
    // Only the approved inputs and change, an authenticated escrow, a
    // partial pair, and finally the full collection. All have valid roots.
    for (pending, outputs, want) in [(false, 0, "ambiguous"), (true, 0, "entitled"),
        (false, 1, "ambiguous"), (false, 2, "credited")] {
        let mut after = of.clone();
        for n in [pair.money, pair.goods].iter().take(outputs) {
            after["leaves"].as_array_mut().unwrap().push(json!(hex(&n.commitment())));
        }
        let base = frontier(after["leaves"].as_array().unwrap());
        let rows = pending.then(|| pending_leaf(&cm[0], &clear.to_bytes()));
        let growing = pending_growing(&base, rows.as_slice());
        let root = short(&digest50(b"solana-squared.shielded/v3", &[&growing, &[], &archive.commitment()]));
        let notes = [&growing[..], &[0u8; 2], &archive.verifier().to_bytes()].concat();
        let (mut anchor, mut p, opening) = opened_account([short(&[0xc5; 32]), short(&key.digest()), [5, 9, 0, 0], ZERO, root, ZERO]);
        anchor.instance = address;
        network["anchor"] = json!(hex(&anchor.to_bytes()));
        let mut previous = anchor;
        for (i, step) in p.walk.iter_mut().enumerate() {
            step.next.instance = address;
            step.next.prev_entry = previous.digest(&H);
            step.cert = certificate(&committee(10 + 10 * i as u8), &step.next.to_bytes(), &[0, 1, 3]);
            previous = step.next;
        }
        p.header.instance = address;
        vault.state_root.copy_from_slice(&p.header.post_state[..32]);
        let package = resampled(&p, &committee(30));
        let entries = if pending { json!([{ "escrowCm": hex(&cm[0]), "tick": 5, "size": "1",
            "price": "10005", "kBuy": "256", "kSell": "256" }]) } else { json!([]) };
        order["submitFlowOrder"]["of"] = after;
        let request = json!({ "readFlow": { "pins": network, "receipt": {
            "order": order["submitFlowOrder"], "shown": shown, "statement": hex(&statement),
            "before": before, "two": true, "fee": signed["clearingFee"], "reserve": ["0", "0"],
            "proof": { "account": { "address": of["account"], "opening": hex(&opening), "held": null },
                "package": hex(&package.to_bytes()), "notes": hex(&notes), "base": hex(&base), "entries": entries }
        }}});
        let read = |request: &Value, raw: &[u8]| call(request.to_string().as_bytes(), raw)
            .map(|v| serde_json::from_str::<Value>(&v.to_string()).unwrap());
        let raw = vault.to_bytes();
        let observed = read(&request, &raw).unwrap();
        assert_eq!(observed["state"], want);
        assert_eq!(observed["settlements"], "6");
        assert_eq!(observed["certifiedNext"], "42");
        assert_eq!(observed["consumed"], "3");
        if matches!(want, "entitled" | "credited") {
            assert_eq!(observed["money"]["amount"], pair.money.amount.to_string());
            assert_eq!(observed["goods"]["amount"], pair.goods.amount.to_string());
            assert_eq!(observed["debit"], "7000000000");
        }
        // A regular vault authenticates the header and inbox chain too.
        // It must refuse both a different root and another header at that root.
        use dsig_solana_wire::bridge_vault as v;
        let mut single = [0u8; v::VAULT_SPACE];
        let h = &p.header;
        single[..8].copy_from_slice(v::VAULT_SEED);
        single[v::V_STATE..v::V_LAST_BATCH].copy_from_slice(&h.post_state);
        single[v::V_LAST_BATCH..v::V_SEQ].copy_from_slice(&h.leaves(&H));
        single[v::V_SEQ..v::V_SEQ + 8].copy_from_slice(&(h.seq + 1).to_le_bytes());
        single[v::V_INBOX..v::V_INBOX_CHAIN].copy_from_slice(&h.inbox.to_le_bytes());
        single[v::V_INBOX_CHAIN..v::V_TAKEN].copy_from_slice(&h.inbox_chain);
        let regular = read(&request, &single).unwrap();
        assert_eq!(regular["state"], want);
        assert_eq!(regular["settlements"], "42");
        for at in [v::V_LAST_BATCH, v::V_STATE, v::V_INBOX_CHAIN] {
            single[at] ^= 1;
            assert!(read(&request, &single).is_err());
            single[at] ^= 1;
        }
        assert!(take_job().is_none());
        let mut wrong = vault;
        wrong.consumed_seq += 1;
        assert!(read(&request, &wrong.to_bytes()).is_err());
        let mut another = request;
        another["readFlow"]["pins"]["instance"] = json!(hex(&[42; 32]));
        assert!(read(&another, &raw).is_err());
    }
}
