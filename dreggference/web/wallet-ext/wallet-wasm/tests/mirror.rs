// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recovery through the same JSON calls as the extension. A signed note
//! root, the server identity and a successful local scan are separate checks.
use dsig_realcrypto::pq_multikey_fmd::ServerDetectionKey;
use dsig_solana_wire::bridge_vault::{Handoff, two_thirds_rule};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{Value, json};
use solana2_wallet::engine::{operator::roster_root, shielded_note::sync};
use solana2_wallet::{call, json::hex, lock, open};

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|r| serde_json::from_str(&r.to_string()).unwrap())
}

fn raw(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2],16).unwrap()).collect()
}

#[test]
fn restore_and_reject_an_omitted_bit_or_insufficient_stake() {
    let vault = [19;32];
    let keys = [1,2,3,4].map(|i| SigningKey::from_bytes(&[i;32]));
    let members = keys.each_ref().map(|k| k.verifying_key().to_bytes());
    let stakes = [55u64,20,15,10];
    let anchor = Handoff { instance: vault, epoch: 0, prev_entry: [0;32], prev_closing_batch: [0;32],
        members_root: roster_root(&members,&stakes), committee_size: 4, fault_bound: 1, quorum: two_thirds_rule(4,1) };
    open(&mut [7;32]);
    let address = ask(json!({"mirrorAddress":{"nonce":"5","vault":hex(&vault),"epoch":"7","mirrors":3}})).unwrap();
    let mirrors = [0,1,2].map(|i| {
        let bytes = raw(&ask(json!({"mirrorCapability":{"index":i,"vault":hex(&vault),"epoch":"7","mirrors":3}})).unwrap());
        assert_eq!(bytes.len(),83);
        assert_eq!(&bytes[..8], &7u64.to_le_bytes());
        ServerDetectionKey::from_bytes(&bytes[8..]).unwrap()
    });
    lock();
    let note = ask(json!({"pay":{"address":address["address"],"note":{"asset":"0","amount":"1100"},"random":hex(&[17;32])}})).unwrap();
    let cm = raw(&note["commitment"]).try_into().unwrap();
    let e = sync::Entry::new(&cm, 0, &raw(&note["ciphertext"]), &raw(&note["body"]).try_into().unwrap(), None).unwrap();
    let entries = [e];
    let pin = sync::snapshot(&vault, 7, 5, &[cm], &[], &entries);
    let replies = mirrors.each_ref().map(|k| hex(&sync::pack(k, &sync::filter(k, pin, &entries))));
    let cert = |who: &[usize]| {
        let mut b = 10u64.to_le_bytes().to_vec();
        b.extend([4,who.len() as u8]);
        b.extend(members.as_flattened());
        b.push(1);
        for w in stakes { b.extend(w.to_le_bytes()); }
        for &i in who {
            b.push(i as u8);
            b.extend(keys[i].sign(&sync::witness(&pin,10)).to_bytes());
        }
        hex(&b)
    };
    let plan = json!({"mirrorPlan":{"anchor":hex(&anchor.to_bytes()),"now":"600","epoch":"7","seq":"5",
        "pin":hex(&pin),"certificate":cert(&[0,1]),"leaves":[hex(&cm)],"spent":[],"records":[note],"replies":replies}});
    open(&mut [7;32]);
    let got = ask(plan.clone()).unwrap();
    assert_eq!(got[0],json!([0]));
    assert_eq!(raw(&got[1]).len(),sync::WIDTH);
    let mut short = plan.clone();
    short["mirrorPlan"]["certificate"] = json!(cert(&[1,2,3]));
    assert!(ask(short).is_err());
    let mut old = plan.clone();
    old["mirrorPlan"]["now"] = json!("720");
    assert!(ask(old).is_err());
    let mut erased = plan.clone();
    let mut wrong = raw(&erased["mirrorPlan"]["replies"][1]);
    wrong[41] ^= 1;
    erased["mirrorPlan"]["replies"][1] = json!(hex(&wrong));
    assert!(ask(erased).is_err());
    let mut truncated = plan;
    truncated["mirrorPlan"]["records"] = json!([]);
    assert!(ask(truncated).is_err());
    let found = ask(json!({"scan":{"scope":hex(&[2;32]),"records":[note]}})).unwrap();
    assert_eq!(found[0]["amount"],"1100");
    lock();
}
