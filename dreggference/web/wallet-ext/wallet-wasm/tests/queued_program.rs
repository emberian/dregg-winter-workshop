// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_solana_wire::bridge_vault as v;
use ed25519_dalek::{Signature, VerifyingKey};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use solana2_wallet::{call, json::hex, open};

fn ask(q: Value) -> Result<Value, String> {
    call(q.to_string().as_bytes(), &[]).map(|s| serde_json::from_str(&s.to_string()).unwrap())
}

fn raw(v: &Value) -> Vec<u8> {
    let h = v.as_str().unwrap();
    (0..h.len()).step_by(2).map(|i| u8::from_str_radix(&h[i..i+2], 16).unwrap()).collect()
}

#[test]
fn payer_signs_only_its_pinned_program_or_assign() {
    let bridge = [69; 32];
    let (vault, bump) = (0..=255u8).rev().find_map(|b| {
        let k: [u8; 32] = Sha256::new().chain_update(b"SSQVAULT").chain_update([1; 32]).chain_update([2; 32])
            .chain_update([b]).chain_update(bridge).chain_update(b"ProgramDerivedAddress").finalize().into();
        VerifyingKey::from_bytes(&k).is_err().then_some((k, b))
    }).unwrap();
    let mut data = [0; v::VAULT_V3_LEN];
    data[..8].copy_from_slice(v::VAULT_SEED);
    data[8..40].fill(1);
    data[40..72].fill(2);
    data[v::V3_BUMP] = bump;
    data[v::V3_LAG_SLOTS + 7] = 128;
    let program = [71; 32];
    let pins = json!({"bridge":hex(&bridge), "vault":hex(&vault), "solana":hex(&[33; 50])});
    for assign in [true, false] {
        open(&mut [if assign { 31 } else { 32 }; 32]);
        let payer: [u8; 32] = raw(&ask(json!("account")).unwrap()["publicKey"]).try_into().unwrap();
        let amount = if assign { 5_005_000 } else { 5_000_000 };
        let msg = if assign {
            [&[1,0,1,2][..], &payer, &[0;32], &[33;32], &[1,1,1,0,36,1,0,0,0], &program].concat()
        } else {
            [&[1,0,1,3][..], &payer, &[77;32], &program, &[33;32], &[1,2,2,1,0,1,9]].concat()
        };
        let request = |m: &[u8], a: &[u8]| json!({"custody":{"vault":hex(a),"blockhash":hex(&[18;32]),
            "operation":{"postProgram":{"amount":amount.to_string(),"program":hex(&program),"message":hex(m)}}}});
        let review = |r: &Value| ask(json!({"review":{"pins":pins,"request":r}})).unwrap();
        let r = request(&msg, &data);
        let checked = review(&r);
        assert_eq!(checked["refused"], Value::Null, "{checked}");
        assert!(checked["effects"].to_string().contains(if assign { "System Assign" } else { "Calls a program" }));
        let sign = |r: &Value| ask(json!({"authorize":{"pins":pins,"request":r,"shown":checked["shown"],"random":hex(&[34;32])}}));
        let tx = raw(&sign(&r).unwrap()["signedTransaction"]);
        VerifyingKey::from_bytes(&payer).unwrap().verify_strict(&tx[65..], &Signature::from_slice(&tx[1..65]).unwrap()).unwrap();
        assert_eq!(&tx[69..101], &payer);
        assert!(tx.ends_with(&v::encode_enqueue_v3(&[0;32], amount, &payer, &payer, v::INBOX_KIND_FORCED_PUBLIC_TX, 0, &msg)));
        let mut other = r.clone();
        other["custody"]["operation"]["postProgram"]["amount"] = json!("5000001");
        assert!(sign(&other).is_err());
        let mut closed = data;
        closed[v::V3_LAG_SLOTS + 7] = 0;
        assert!(!review(&request(&msg, &closed))["refused"].is_null());
        for at in [0, 4, if assign { 36 } else { 68 }, 4 + 32 * msg[3] as usize, msg.len() - 2] {
            let mut bad = msg.clone();
            bad[at] ^= 1;
            assert!(!review(&request(&bad, &data))["refused"].is_null(), "byte {at}");
        }
    }
}
