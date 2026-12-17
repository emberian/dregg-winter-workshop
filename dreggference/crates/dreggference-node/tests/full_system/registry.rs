// SPDX-License-Identifier: AGPL-3.0-or-later
//! The operator roster as the program's registry supplies it, read over JSON-RPC exactly as a
//! node on a public cluster reads it: `worker_discovery::registered_operators`.

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::chain::{ChainClient, RpcChainClient};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_node::worker_discovery::registered_operators;
use dreggference_sdk::ix_request_unbond;
use solana_signer::Signer;

use super::cluster::{Deployment, OPERATOR_ED448_SEED};

#[test]
fn registry_roster_lists_the_bonded_identified_operator_until_it_unbonds() {
    let d = Deployment::boot();
    let rpc = RpcChainClient::new(d.rpc.url()).unwrap();
    let key_hash = ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(OPERATOR_ED448_SEED)).pk_hash();

    let roster = registered_operators(&rpc, &d.program_id, 1_000_000_000).unwrap();
    assert_eq!(roster.len(), 1, "one operator bonded and proved its identity at boot");
    assert_eq!(roster[0].operator, d.operator.pubkey().to_bytes());
    assert_eq!(roster[0].operator_id, d.operator_ed448_id);
    assert_eq!(roster[0].mldsa44_pk_hash, key_hash, "the receipt key hash a market pin names");
    assert_eq!(roster[0].bonded_amount, 50_000_000_000);

    // A floor one atom above the bond admits nobody, and a program with no identity accounts has
    // an empty roster rather than an error.
    assert!(registered_operators(&rpc, &d.program_id, 50_000_000_001).unwrap().is_empty());
    assert!(registered_operators(&rpc, &d.court_id, 0).unwrap().is_empty());

    // The roster follows the chain: once the operator asks to unbond it is no longer admitted.
    let unbond = ix_request_unbond(&d.program_id, &d.operator.pubkey(), 1);
    d.rpc.lock().chain.send_and_confirm(&[unbond], &d.operator, &[&d.operator]).unwrap();
    assert!(registered_operators(&rpc, &d.program_id, 0).unwrap().is_empty());
}
