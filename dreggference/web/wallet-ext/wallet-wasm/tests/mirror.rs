// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recovery through the same JSON calls as the extension. A signed note
//! root, the server identity and a successful local scan are separate checks.
use dsig_realcrypto::pq_multikey_fmd::ServerDetectionKey;
use dsig_solana_wire::bridge_vault::{Handoff, two_thirds_rule};
use ed25519_dalek::{Signer, SigningKey};
use serde_json::{Value, json};
use solana2_wallet::engine::{operator::roster_root, shielded_note::sync};
use solana2_wallet::{call, json::hex, lock, open, take_job, engine as mirror_engine};
#[path = "../../names-wasm/src/mirror.rs"]
mod mirror;
mod codec {
    pub fn encode(b: impl AsRef<[u8]>) -> String { super::hex(b.as_ref()) }
    pub fn decode(s: &str) -> Result<Vec<u8>,std::num::ParseIntError> {
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2],16)).collect()
    }
}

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
    let cert = |pin: &[u8;32], who: &[usize]| {
        let mut b = 10u64.to_le_bytes().to_vec();
        b.extend([4,who.len() as u8]);
        b.extend(members.as_flattened());
        b.push(1);
        for w in stakes { b.extend(w.to_le_bytes()); }
        for &i in who {
            b.push(i as u8);
            b.extend(keys[i].sign(&sync::witness(pin,10)).to_bytes());
        }
        hex(&b)
    };
    let request = |pin: &[u8;32],who: &[usize]| json!({"mirrorKey":{"anchor":hex(&anchor.to_bytes()),
        "now":"600","epoch":"7","pin":hex(pin),"certificate":cert(pin,who)}});
    open(&mut [7;32]);
    let empty = sync::snapshot(&vault,7,4,&[],&[],&[]);
    ask(request(&empty,&[0,1])).unwrap();
    let grant = take_job().unwrap();
    let mirrors = [0,1,2].map(|i| {
        let (_,bytes) = mirror::dispatch(&json!({"capability":{"index":i,"mirrors":3}}),&grant).unwrap();
        assert_eq!(bytes.len(),83);
        assert_eq!(&bytes[..8], &7u64.to_le_bytes());
        ServerDetectionKey::from_bytes(&bytes[8..]).unwrap()
    });
    let replies = |root, entries: &[sync::Entry]| mirrors.each_ref().map(|k| hex(&sync::pack(k, &sync::filter(k, root, entries))));
    let (meta, rows) = mirror::dispatch(&json!({"plan":{"seq":"4","leaves":[],"spent":[],"records":[],"replies":replies(empty,&[])}}), &grant).unwrap();
    assert!(rows.is_empty());
    let address = ask(json!({"address":{"nonce":"5"}})).unwrap();
    let base = address["address"].as_str().unwrap();
    let full = base.to_owned()+meta["suffix"].as_str().unwrap();
    drop(grant);
    lock();
    let pay = |to: &str| json!({"pay":{"address":to,"note":{"asset":"0","amount":"1100"},"random":hex(&[17;32])}});
    let (note,_) = mirror::dispatch(&pay(&full),&[]).unwrap();
    let legacy = ask(pay(base)).unwrap();
    assert_eq!(legacy["commitment"],note["commitment"]);
    assert_eq!(legacy["body"],note["body"]);
    assert!(raw(&note["ciphertext"]).starts_with(&raw(&legacy["ciphertext"])));
    let cm = raw(&note["commitment"]).try_into().unwrap();
    let e = sync::Entry::new(&cm, 0, &raw(&note["ciphertext"]), &raw(&note["body"]).try_into().unwrap(), None).unwrap();
    let entries = [e];
    let pin = sync::snapshot(&vault, 7, 5, &[cm], &[], &entries);
    let plan = json!({"plan":{"seq":"5","leaves":[hex(&cm)],"spent":[],"records":[note],"replies":replies(pin,&entries)}});
    open(&mut [7;32]);
    assert!(ask(request(&pin,&[1,2,3])).is_err());
    let mut old = request(&pin,&[0,1]);
    old["mirrorKey"]["now"] = json!("720");
    assert!(ask(old).is_err());
    ask(request(&pin,&[0,1])).unwrap();
    let grant = take_job().unwrap();
    let (ok,rows) = mirror::dispatch(&plan,&grant).unwrap();
    assert_eq!(ok["indices"],json!([0]));
    assert_eq!(rows.len(),sync::WIDTH);
    let mut erased = plan.clone();
    let mut wrong = raw(&erased["plan"]["replies"][1]);
    wrong[41] ^= 1;
    erased["plan"]["replies"][1] = json!(hex(&wrong));
    assert!(mirror::dispatch(&erased,&grant).is_none());
    let mut truncated = plan;
    truncated["plan"]["records"] = json!([]);
    assert!(mirror::dispatch(&truncated,&grant).is_none());
    let found = ask(json!({"scan":{"scope":hex(&[2;32]),"records":[note]}})).unwrap();
    assert_eq!(found[0]["amount"],"1100");
    lock();
}
