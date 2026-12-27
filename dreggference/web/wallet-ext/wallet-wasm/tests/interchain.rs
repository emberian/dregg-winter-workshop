// SPDX-License-Identifier: AGPL-3.0-or-later
use dreggference_wire::interchain::{CrossChainCoReceiptTerms, SolanaOpenOrder};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::solana_fill::{SolanaFillLane, origin::{RESERVE, Reservation}};
use serde_json::json;
use solana2_wallet::json::{Bytes, Json, Value};

fn call(request: &[u8], blob: &[u8]) -> Result<Value, String> {
    let job = [&b"SSQXC001"[..], &(request.len() as u32).to_le_bytes(), request, blob].concat();
    let reply = solana2_prover::prove(&job);
    assert_eq!(reply, solana2_wallet::interchain::call(request, blob).map(|v| v.to_string().into_bytes()));
    Value::parse(&reply?).ok_or_else(|| "invalid worker reply".into())
}

#[test]
fn reserve_intent_checks_both_strict_deadlines() {
    let lane = SolanaFillLane { program: [1; 32], genesis: [2; 32], origin_pool: [3; 32], chain_id: 4,
        vault: [5; 20], target_pool: [6; 32], spine_scope: [7; 32] };
    let order = SolanaOpenOrder { salt: [8; 32] };
    let terms = CrossChainCoReceiptTerms {
        origin_chain_scope: dreggference_wire::interchain::solana_pool_scope(&lane.program, &lane.genesis, &lane.origin_pool),
        target_chain_scope: dreggference_wire::interchain::evm_pool_scope(lane.chain_id, &lane.vault, &lane.target_pool),
        origin_nullifier: [9; 32], sell_asset: NATIVE_SOL_MINT, sell_amount: 73,
        buy_asset: [0; 32], min_buy_amount: 19, receive_precommit: [10; 32],
        owner_root: [11; 32], target_proceeds_cm: [0; 32], expiry_timestamp: 100,
        drglink_bus_commit48: [12; 48], nonce: order.intent_nonce(lane.scope()).unwrap(),
    };
    let route = [&terms.encode()[..], &order.salt, &lane.genesis, &lane.origin_pool, &lane.chain_id.to_be_bytes(),
        &lane.vault, &lane.target_pool, &lane.spine_scope, &[13; 32]].concat();
    let ask = |timer: &str, delay: &str| {
        let request = json!({"reserveIntent":{"program":"01".repeat(32),"maker":"0e".repeat(32),"now":"1",
            "timer":timer,"maxClockSkew":"5","maxRelayDelay":delay}});
        call(request.to_string().as_bytes(), &route).map(|v| Bytes::read(&v).unwrap().0)
    };
    assert_eq!(ask("10", "17").unwrap_err(), "UnsafeRefundWindow");
    for (timer, delay) in [("10", "16"), ("0", "999")] {
        let ix = ask(timer, delay).unwrap();
        assert_eq!(ix[0], RESERVE);
        let r = Reservation::reserve(lane.program, [14; 32], &ix[1..], 1).unwrap();
        assert_eq!(r.rule.word().to_string(), timer);
        assert_eq!(r.terms.encode(), terms.encode());
    }
}

#[test]
fn sweep_terms_are_part_of_the_exit_only() {
    use dsig_solana_wire::bridge_vault::{Call, call_digest};
    let request = json!({"bindReturnSweep":{"outMint":"03".repeat(32), "minOut":"42",
        "stealthOutRecipient":"04".repeat(32), "stealthRefundRecipient":"05".repeat(32), "recovery":"06".repeat(32)}});
    let venue = [&[7u8;32][..], &[0,2], &[8;32], &[1], &[9;32], &[1], &[10,11]].concat();
    let bind = |bytes: &[u8]| call(request.to_string().as_bytes(), bytes).map(|v| Bytes::read(&v).unwrap().0);
    let bound = bind(&venue).unwrap();
    let parsed = Call::read_trampoline(&bound).unwrap();
    assert_eq!(parsed.data, [10,11]);
    assert_eq!(parsed.sweep.unwrap().min_out,42);
    assert!(Call::read(&bound).is_none());
    assert!(bind(&bound).is_err());
    for i in 0..136 {
        let mut other = bound.clone();
        other[venue.len()+i] ^= 1;
        assert_ne!(call_digest(&[8;32], &bound), call_digest(&[8;32], &other));
    }
}

#[test]
fn read_sweep_checks_both_inbox_links() {
    use dsig_solana_wire::{bridge_vault::*, keccak::HostKeccak256 as H, ledger_run::bytes};
    use solana2_wallet::{interchain::ReturnDeposits, json::hex};
    let terms = ReturnSweep { out_mint: [3; 32], min_out: 42, stealth_out_recipient: [4; 32], stealth_refund_recipient: [5; 32], recovery: [6; 32] };
    let venue = [&[7u8;32][..], &[0,2], &[8;32], &[1], &[9;32], &[1], &[10,11]].concat();
    let bound = terms.bind(&venue).unwrap();
    let hash = bytes(&call_digest(&[8; 32], &bound));
    let record = |seq, mint, amount, decimals, to, before| {
        let mut r = InboxRecordV3 { seq, posted_slot: 20, mint, amount, decimals, l2_recipient: to, kind: INBOX_KIND_DEPOSIT,
            refund_to: terms.recovery, payload_hash: inbox_payload_hash_v3(&H, &[]), chain: [0; 32] };
        r.chain = inbox_chain_link_v3(&H, &before, seq, 20, &mint, amount, &terms.recovery, &to, r.kind, decimals, &r.payload_hash);
        r
    };
    let out = record(1, terms.out_mint, 42, 6, terms.stealth_out_recipient, [0; 32]);
    let change = |n| record(2, [0; 32], n, 0, terms.stealth_refund_recipient, out.chain);
    let ask = |end: [u8; 32], data: &[u8]| {
        let req = json!({"readReturnSweep":{"from":"08".repeat(32),"callHash":hex(&hash),"paid":"100","call":hex(&bound),
            "first":"1","before":"00".repeat(32),"after":hex(&end)}});
        call(req.to_string().as_bytes(), data).map(|v| ReturnDeposits::read(&v).unwrap())
    };
    let data = |n| [out.header_to_bytes(), change(n).header_to_bytes()].concat();
    assert!(ask(out.chain, &out.header_to_bytes()).unwrap().change.is_none());
    let seen = ask(change(40).chain, &data(40)).unwrap();
    assert_eq!((seen.mint.0, seen.decimals, seen.recovery.0), (terms.out_mint, 6, terms.recovery));
    let (who, proceeds) = seen.proceeds;
    let (to, amount) = seen.change.unwrap();
    assert_eq!((who.0, proceeds.0, to.0, amount.0), (terms.stealth_out_recipient, 42, terms.stealth_refund_recipient, 40));
    assert!(ask(change(40).chain, &out.header_to_bytes()).is_err());
    for n in [0, 101] { assert!(ask(change(n).chain, &data(n)).is_err()); }
    let mut bad = data(40);
    bad[64] ^= 1;
    assert!(ask(change(40).chain, &bad).is_err());
}

#[test]
fn paired_shield_binds_and_opens_both_payments() {
    use solana2_wallet::{call, open, json::hex};
    let ask = |op: &str, input: serde_json::Value| {
        let r = call(json!({op:input}).to_string().as_bytes(), &[])?;
        serde_json::from_str::<serde_json::Value>(&r.to_string()).map_err(|e| e.to_string())
    };
    let pins = json!({"bridge":hex(&[97;32]),"vault":hex(&[8;32]),"chain":hex(&[11;50]),"instance":hex(&[10;32])});
    let request = |asset: &str, tokens: &str, change: &str| json!({"update":{"nonce":"0",
        "commitment":hex(&[&[1][..], &[0;49]].concat()),"lamports":change,"fee":"0",
        "what":{"shieldReturn":{"account":hex(&[5;32]),"asset":asset,"tokens":tokens}},
        "until":"4","salt":hex(&[1;32]),"signed":[]}});
    for (i, change) in ["0", "40"].into_iter().enumerate() {
        open(&mut [i as u8 + 7;32]);
        let req = request("7","42",change);
        let shown = ask("review", json!({"request":req,"pins":pins})).unwrap();
        assert!(shown["refused"].is_null(), "{shown}");
        let auth = |request| ask("authorize", json!({"request":request,"pins":pins,"shown":shown["shown"],"random":hex(&[7;32])}));
        assert!(auth(request("8","42",change)).is_err());
        assert!(auth(request("7","43",change)).is_err());
        let signed = auth(req).unwrap();
        let paid = signed["returned"].as_array().unwrap();
        assert_eq!(paid.len(), i+1);
        assert_eq!(paid[0][0], "7");
        let records: Vec<_> = paid.iter().map(|p| &p[1]["record"]).collect();
        let mine = ask("scan",json!({"records":records,"scope":hex(&[9;32])})).unwrap();
        assert_eq!(mine.as_array().unwrap().len(), i+1);
        assert_eq!(mine[0]["amount"],"42");
        if i == 1 {
            assert_eq!(mine[1]["amount"],"40");
            assert_ne!(mine[0]["commitment"], mine[1]["commitment"]);
        }
    }
}
