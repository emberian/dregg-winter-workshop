// SPDX-License-Identifier: AGPL-3.0-or-later
//! A second operator enrols from nothing with `operator_enrolment::enrol` (bond, node identity
//! with its on-chain proof of possession, endpoint record) on the deployment's in-process VM.
//! A buyer then reads the registry over JSON-RPC and accepts that operator's signed `DRGOFFR1`
//! offer against it, with nothing about the operator known in advance; the same offer is refused
//! once the registry stops agreeing with it.

use std::time::{SystemTime, UNIX_EPOCH};

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::chain::{ChainClient, RpcChainClient};
use dreggference_node::market_authority::{pin, serve_grant};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_node::operator_enrolment::{enrol, Enrolment};
use dreggference_node::service_offer::{OfferRefusal, Registry};
use dreggference_node::worker_discovery::registered_operators;
use dreggference_sdk::ed448_slash::register_node_id_args;
use dreggference_sdk::operator_endpoint::{ix_publish_operator_endpoint, operator_endpoint_pda};
use dreggference_sdk::{dregg_mint_address, ix_request_unbond, token_2022_program_address};
use dreggference_wire::operator_endpoint::{kind, push_entry, OperatorEndpoint};
use dreggference_wire::service_offer::{OfferSigner, ServiceOffer, Settlement, SignedServiceOffer};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::cluster::{Deployment, MODEL_ID};
use crate::bonsai_column;

const SEED: [u8; 57] = [0x44; 57];
const BOND: u64 = 2_000_000_000;
const OFFER_URL: &[u8] = b"https://operator-two.example/v1/inference/offer";
const SESSION_URL: &[u8] = b"wss://operator-two.example/bonsai";

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs()
}

fn entries() -> Vec<u8> {
    let mut e = Vec::new();
    push_entry(&mut e, kind::OFFER, OFFER_URL).unwrap();
    push_entry(&mut e, kind::SESSION, SESSION_URL).unwrap();
    e
}

fn refused(why: &str) -> OfferRefusal {
    OfferRefusal::Refused(format!("offer refused by the registry: {why}"))
}

/// The deployment's serving root (the model registrar's principal).
fn serve_root() -> ReceiptPqKey {
    ReceiptPqKey::from_xi(&[0x52; 32])
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The report a ready worker serves at its offer URL: the offer, and the serving root's grant to
/// the offer's signer for the offer's model.
fn report(wire: &[u8]) -> Vec<u8> {
    let signed = SignedServiceOffer::from_bytes(wire).unwrap();
    let host = signed.offer.authority_host();
    let grant = serve_grant(&serve_root(), &host, &signed.mldsa44_pk, signed.offer.model_id, now() + 3600).unwrap();
    serde_json::json!({
        "version": 2, "status": "ready", "available": true, "observed_unix_s": now(),
        "offer": hex(wire), "serve_grant": hex(&grant.to_bytes()),
    })
        .to_string()
        .into_bytes()
}

#[test]
fn an_operator_enrols_from_nothing_and_its_signed_offer_checks_against_the_registry() {
    let d = Deployment::boot();
    let mut rpc = RpcChainClient::new(d.rpc.url()).unwrap();
    let genesis: Address = rpc.verify_not_mainnet().unwrap().parse().unwrap();
    let registry = Registry { program: d.program_id, genesis: genesis.to_bytes(), serve_root: pin(serve_root().pk()) };
    let operator = Keypair::new();
    let op = operator.pubkey();
    let signer = OfferSigner::from_ed448_seed(&SEED);
    let ed448 = Ed448SigningKey::from_seed(SEED);
    let key_hash = dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&ed448).pk_hash();
    let want = {
        let mut ledger = d.rpc.lock();
        ledger.chain.request_airdrop(&op, 10_000_000_000).unwrap();
        let dregg = ledger
            .chain
            .create_token_account(token_2022_program_address(), dregg_mint_address(), op, 3 * BOND)
            .unwrap();
        Enrolment {
            model_id: MODEL_ID,
            register_model: None,
            bond: BOND,
            dregg_account: Some(dregg),
            node: register_node_id_args(&op, &ed448, [0x45; 56], [0x46; 32], key_hash),
            endpoints: entries(),
        }
    };
    // The supervisor and the enrolment derive the same ML-DSA-44 key from the worker seed.
    assert_eq!(dreggference_wire::receipt::sha256(&[signer.pk()]), key_hash);

    let enrolled = enrol(&mut d.rpc.lock().chain, &d.program_id, &operator, &want, &mut |_| {}).unwrap();
    assert!(!enrolled.registered_model, "the deployment registered the model at boot");
    assert_eq!(enrolled.bonded, BOND);
    assert!(enrolled.identity_transactions >= 3, "register, proof-of-possession steps, finalize");
    assert!(enrolled.published_endpoint);
    let again = enrol(&mut d.rpc.lock().chain, &d.program_id, &operator, &want, &mut |_| {}).unwrap();
    assert_eq!(again, Default::default(), "a rerun on an enrolled operator sends nothing");

    // The roster the chain supplies now lists both operators.
    let roster = registered_operators(&rpc, &d.program_id, BOND).unwrap();
    let listed = roster.iter().find(|r| r.operator == op.to_bytes()).expect("enrolled operator listed");
    assert_eq!(listed.mldsa44_pk_hash, key_hash);
    assert_eq!(listed.bonded_amount, BOND);
    let record = OperatorEndpoint::unpack(
        &rpc.get_account_data(&operator_endpoint_pda(&d.program_id, &op).0).unwrap().unwrap(),
    )
    .unwrap();
    assert_eq!(record.first(kind::OFFER), Some(OFFER_URL));

    let issued = now();
    let offer = ServiceOffer {
        program_id: d.program_id.to_bytes(),
        cluster_genesis: genesis.to_bytes(),
        operator: op.to_bytes(),
        model_id: MODEL_ID,
        model_root: bonsai_column::ROOT,
        model_sha256: [0x36; 32],
        endpoints: {
            let mut e = Vec::new();
            push_entry(&mut e, kind::SESSION, SESSION_URL).unwrap();
            e
        },
        settlement: Settlement::SolanaPool5 { pool: [0x50; 32], asset: [0; 32] },
        payee_owner: [0x1e; 32],
        unit_price: 1,
        max_ticks: 16,
        ticks_per_token: 4,
        worker_ed448_pk: ed448.verifying_key().0,
        issued_unix_s: issued,
        expires_unix_s: issued + 60,
        quote: None,
    };
    let wire = signer.sign(offer.clone()).unwrap().to_bytes();
    let accepted = registry.accept_report(&rpc, &report(&wire), now()).unwrap();
    assert_eq!(accepted.offer, offer);
    // A buyer that knows only the deployment finds the same offer by walking the roster and
    // fetching from the offer URL each endpoint record names; the first operator serves none.
    let mut fetched = Vec::new();
    let found = registry
        .discover(
            &rpc,
            &mut |url| {
                fetched.push(url.to_owned());
                if url.as_bytes() == OFFER_URL { Ok(report(&wire)) } else { Err("no route".into()) }
            },
            &|o| o.unit_price == 1,
            now(),
        )
        .unwrap();
    assert_eq!(found.offer, offer);
    assert_eq!(fetched, [std::str::from_utf8(OFFER_URL).unwrap()], "the boot operator publishes no endpoint");
    let unavailable = br#"{"version":2,"status":"busy","available":false,"observed_unix_s":0}"#;
    assert_eq!(registry.accept_report(&rpc, unavailable, now()).unwrap_err(), OfferRefusal::Unavailable);

    // An offer for a session endpoint the record does not list is refused, as is one signed by
    // the first operator's worker key in this operator's name.
    let mut elsewhere = offer.clone();
    elsewhere.endpoints.clear();
    push_entry(&mut elsewhere.endpoints, kind::SESSION, b"wss://elsewhere.example/bonsai").unwrap();
    let wire_elsewhere = signer.sign(elsewhere).unwrap().to_bytes();
    assert_eq!(registry.accept_report(&rpc, &report(&wire_elsewhere), now()).unwrap_err(), refused("Endpoint"));
    let first = OfferSigner::from_ed448_seed(&super::cluster::OPERATOR_ED448_SEED);
    let wire_first = first.sign(offer.clone()).unwrap().to_bytes();
    assert_eq!(registry.accept_report(&rpc, &report(&wire_first), now()).unwrap_err(), refused("Identity"));

    // Closing the endpoint record withdraws the offer; republishing restores it.
    let close = ix_publish_operator_endpoint(&d.program_id, &op, &[]);
    d.rpc.lock().chain.send_and_confirm(&[close], &operator, &[&operator]).unwrap();
    assert_eq!(registry.accept_report(&rpc, &report(&wire), now()).unwrap_err(), refused("Endpoint"));
    let republish = ix_publish_operator_endpoint(&d.program_id, &op, &entries());
    d.rpc.lock().chain.send_and_confirm(&[republish], &operator, &[&operator]).unwrap();
    assert!(registry.accept_report(&rpc, &report(&wire), now()).is_ok());

    // Once the operator asks to unbond, its offer no longer passes.
    let unbond = ix_request_unbond(&d.program_id, &op, 1);
    d.rpc.lock().chain.send_and_confirm(&[unbond], &operator, &[&operator]).unwrap();
    assert_eq!(registry.accept_report(&rpc, &report(&wire), now()).unwrap_err(), refused("Bond"));
    // And an unbonding operator cannot publish a new endpoint record.
    let publish = ix_publish_operator_endpoint(&d.program_id, &op, &entries());
    assert!(d.rpc.lock().chain.send_and_confirm(&[publish], &operator, &[&operator]).is_err());
}
