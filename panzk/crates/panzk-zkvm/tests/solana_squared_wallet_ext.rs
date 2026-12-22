// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the browser wallet (`dreggference/web/wallet-ext`) signs is what a receiver of SolanaSquared
//! checks: its digests of a leg and of a handover, its ML-DSA-65 signatures under the wallet's context
//! and its reading of a batch header. `wallet-ext/check.mjs --write-vectors` writes the vectors.

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::{HEADER_BYTES, Header};
use panzk_zkvm::solana_squared::evidence::handover_tx;
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Keyset, check_signed};
use panzk_zkvm::solana_squared::{Delta, LegStatement};

fn vectors() -> BTreeMap<&'static str, Vec<u8>> {
    include_str!("../../../../dreggference/web/wallet-ext/vectors.txt")
        .lines()
        .map(|l| {
            let (name, hex) = l.split_once(' ').expect("a name and its bytes");
            (name, (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect())
        })
        .collect()
}

#[test]
fn the_browser_wallets_signatures_are_the_receivers() {
    let v = vectors();
    let d = |b: u8| [b; 50];
    let deltas = vec![Delta { asset: 0, delta: -5000 }, Delta { asset: 7, delta: 12 }];
    let leg = LegStatement { tx: d(1), key: d(2), nonce: 3, slot: 4, before: d(5), after: d(6), deltas }.digest();
    let handover = handover_tx(&d(8), &d(2), 9, &d(10));
    assert_eq!((leg.to_vec(), handover.to_vec()), (v["leg"].clone(), v["handover"].clone()));

    let mut keys = DeviceKeys::default();
    let device = keys.add(&v["public_key"]).expect("an ML-DSA-65 key");
    assert_eq!(device.to_vec(), v["device"]);
    let wallet = Keyset { need: 1, devices: vec![device] };
    let signed = |name: &str| vec![(0u8, v[name].clone())];
    check_signed(&keys, &wallet, &leg, &signed("leg_signature")).unwrap();
    check_signed(&keys, &wallet, &handover, &signed("handover_signature")).unwrap();
    assert!(check_signed(&keys, &wallet, &handover, &signed("leg_signature")).is_err());
}

#[test]
fn the_browser_wallet_reads_a_batch_header_as_l1_writes_it() {
    let v = vectors();
    let bytes: [u8; HEADER_BYTES] = v["header"].clone().try_into().unwrap();
    let h = Header::from_bytes(&bytes);
    assert_eq!((h.zoda.to_vec(), h.exits_total.to_le_bytes().to_vec()), (v["zoda"].clone(), v["exits_total"].clone()));
    let digest = dsig_field::keccak::keccak256(&[&b"SSQHEAD1"[..], &h.to_bytes()].concat());
    assert_eq!(digest.to_vec(), v["header_digest"]);
}
