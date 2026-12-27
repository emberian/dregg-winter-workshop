// SPDX-License-Identifier: AGPL-3.0-or-later
use dreggference_wire::interchain::{CrossChainCoReceiptTerms, SolanaOpenOrder};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::solana_fill::{SolanaFillLane, origin::{RESERVE, Reservation}};
use serde_json::json;
use solana2_wallet::{call, json::{Bytes, Json}};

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
