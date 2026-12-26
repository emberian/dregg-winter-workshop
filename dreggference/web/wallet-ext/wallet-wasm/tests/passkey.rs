// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet that a passkey opens: the same one each time, with the keys that `panzk_passkey::prf_custody` makes, and none of another passkey's.

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_passkey::prf_custody::{FaceIdPrfCustody, PrfDirectoryEntry, seal_note_discovery_with_fixed_seed_for_testing};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use solana2_wallet::engine::step::{Signature, short, sig_ok};
use solana2_wallet::json::hex;
use solana2_wallet::{call, lock, open, open_prf};

const PRF: [u8; 32] = [42; 32];
const ID: &[u8] = b"a passkey";

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}
fn un(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap().as_bytes();
    s.chunks(2).map(|c| u8::from_str_radix(std::str::from_utf8(c).unwrap(), 16).unwrap()).collect()
}
fn with(prf: [u8; 32], id: &[u8]) {
    open_prf(&mut { prf }, id).unwrap();
}
fn one_time(vault: u8) -> Value {
    ask(json!({ "oneTimeKeyIn": { "vault": hex(&[vault; 32]) } })).unwrap()
}
/// All that others see of the wallet that is open.
fn seen() -> Vec<Value> {
    vec![ask(json!("account")).unwrap(), one_time(8), ask(json!({ "address": { "nonce": "0" } })).unwrap(), ask(json!("directory")).unwrap(), ask(json!("storeKey")).unwrap()]
}

#[test]
fn a_passkey_opens_one_wallet_and_another_passkey_another() {
    with(PRF, ID);
    let mine = seen();
    lock();
    assert!(ask(json!("account")).unwrap_err().contains("locked"));
    with([9; 32], b"another");
    let other = seen();
    assert!(mine.iter().zip(&other).all(|(a, b)| a != b));
    with(PRF, ID);
    assert_eq!(seen(), mine);
    // What is made of the secret alone is `prf_custody`'s, and the rest is of this passkey too.
    with(PRF, b"another");
    let near = seen();
    assert_eq!([&near[2], &near[3]], [&mine[2], &mine[3]]);
    assert!([0, 1, 4].iter().all(|&i| near[i] != mine[i]));
    // A seed of the same bytes is another wallet.
    open(&mut { PRF });
    assert_ne!(ask(json!("account")).unwrap(), mine[0]);
    assert!(ask(json!("directory")).unwrap_err().contains("of a seed"));
}

#[test]
fn what_is_no_answer_of_a_passkey_opens_nothing() {
    with(PRF, ID);
    let mine = seen();
    for (prf, id) in [([0; 32], ID), (PRF, &[][..]), (PRF, &[1; 1024])] {
        let mut b = prf;
        assert!(open_prf(&mut b, id).is_err());
        assert_eq!(b, [0; 32], "wiped all the same");
    }
    assert_eq!(seen(), mine, "and the wallet that is open stays");
}

#[test]
fn its_notes_and_its_directory_entry_are_those_of_prf_custody() {
    with(PRF, ID);
    let c = FaceIdPrfCustody::from_prf_secret(PRF).unwrap();
    assert_eq!(c.pk_prf(), pool5_pk_prf(c.sk_spend()));
    let w = Wallet::from_seed(c.nk_view(), &c.pk_prf());
    let a = w.address(&w.index(&7u64.to_le_bytes()));
    let got = ask(json!({ "address": { "nonce": "7" } })).unwrap();
    assert_eq!((un(&got["address"]), un(&got["ownerRoot"])), (a.0.to_vec(), a.owner_root().to_vec()));

    let d = ask(json!("directory")).unwrap();
    let entry = PrfDirectoryEntry { dir_id: un(&d["dirId"]).try_into().unwrap(), pk_prf: un(&d["pkPrf"]).try_into().unwrap(), ek_1024: un(&d["ek1024"]).try_into().unwrap() };
    entry.verify().unwrap();
    assert_eq!(entry, c.directory_entry());
    // Somebody who has the entry alone writes to the wallet, and nobody else reads it.
    let sealed = seal_note_discovery_with_fixed_seed_for_testing(&entry.ek_1024, &entry.dir_id, b"five for you", &[3; 32]).unwrap().encode().unwrap();
    let read = || ask(json!({ "discover": { "envelope": hex(&sealed) } })).unwrap();
    assert_eq!(un(&read()), b"five for you");
    with([9; 32], ID);
    assert_eq!(read(), Value::Null);
}

/// A passkey opens its wallet where nobody kept count of what was signed, so no two vaults share a one-time key.
#[test]
fn its_one_time_keys_are_a_vaults_own() {
    with(PRF, ID);
    assert!(ask(json!({ "oneTimeKeyIn": {} })).unwrap_err().contains("No network is pinned"));
    let (a, b) = (one_time(8), one_time(9));
    assert_ne!(a, b);
    assert_eq!(one_time(8), a);
    let update = json!({ "update": { "nonce": "0", "commitment": hex(&[&[1][..], &[0; 49]].concat()), "lamports": "5000", "fee": "7", "what": { "leave": { "to": hex(&[5; 32]) } }, "until": "4", "salt": hex(&[1; 32]), "signed": [] } });
    let word = |v: &[u8]| short(&[v, &[0; 18]].concat());
    for (vault, key, not) in [(8, &a, &b), (9, &b, &a)] {
        let pins = json!({ "bridge": hex(&[97; 32]), "vault": hex(&[vault; 32]), "chain": hex(&[11; 50]), "instance": hex(&[10; 32]) });
        let sign = |u: &Value| {
            let shown = ask(json!({ "review": { "request": u, "pins": pins } })).unwrap();
            ask(json!({ "authorize": { "request": u, "pins": pins, "shown": shown["shown"], "random": hex(&[1; 32]) } })).unwrap()
        };
        let s = sign(&update);
        assert_eq!(s["from"], ask(json!({ "accountAt": { "key": key } })).unwrap());
        let ok = |k: &Value| sig_ok(&word(&un(k)), 0, &word(&un(&s["uses"][0]["digest"])), &Signature::from_bytes(&un(&s["auth"][0])[..Signature::BYTES]).unwrap());
        assert!(ok(key) && !ok(not) && s["change"].is_null());
        // The passkey opened it on another device, which has no list: a payment may have been signed that no batch took, so the first key signs a change of key and nothing else.
        let mut elsewhere = update.clone();
        elsewhere["update"].as_object_mut().unwrap().remove("signed");
        let s = sign(&elsewhere);
        assert!(!s["change"].is_null() && s["uses"].as_array().unwrap().iter().all(|u| u["nonce"] != "0"));
    }
    // So it is with a wallet of a seed.
    open(&mut [7; 32]);
    assert!(one_time(8) != one_time(9) && one_time(8) != a);
}

#[test]
fn a_site_asks_its_passkeys_with_a_salt_of_its_own() {
    let salt = |rp: &str| un(&ask(json!({ "prfSalt": { "rp": rp } })).unwrap());
    assert_eq!(salt("wallet.example"), Sha256::digest(b"DRGPOOL5/PRF-MASTER/v1|wallet.example|0").to_vec());
    assert_eq!(salt("WALLET.EXAMPLE."), salt("wallet.example"));
    assert_ne!(salt("wallet.example"), salt("other.example"));
    for rp in ["0x7f.0.0.1", "0x7f000001"] {
        assert!(ask(json!({ "prfSalt": { "rp": rp } })).is_err());
    }
    let context = json!({ "checkPrfContext": { "rp": "wallet.example", "salt": hex(&salt("wallet.example")) } }).to_string();
    let mut data = [0; 37];
    data[..32].copy_from_slice(&Sha256::digest(b"wallet.example"));
    assert!(call(context.as_bytes(), &data).is_ok());
    data[0] ^= 1;
    assert!(call(context.as_bytes(), &data).is_err());
}
