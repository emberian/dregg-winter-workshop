// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use dsig_solana_wire::ledger_run::{ZERO, compress, home_of};
use solana2_wallet::engine::step::{PLAIN, Signature, chain, sig_ok, wide};

#[test]
fn a_portfolio_signs_only_its_bound_funding_and_exact_positive_receipts() {
    me();
    let vk = short(&un(&one_time()));
    let payer = home_of(&vk, None, &PLAIN, 0);
    let id = |n: u8| short(&[n; 32]);
    let key = |k| hex(&wide(&k)[..32]);
    let [a, b, claimant, salt, system, shape] = [2, 3, 4, 5, 6, 7].map(id);
    let scope = [
        salt, claimant, payer, a, [2, 0, 0, 0], [0, u64::MAX, 0, 0], [1, 0, 0, 0],
        b, [2, 0, 0, 0], [0, 0, 0, 0], [1, u64::MAX, 0, 0],
    ].iter().fold([0x4d5247504f533031, 2, 152, 0], |acc, x| compress(&acc, x));
    let terms = compress(&system, &scope);
    let mut bound = compress(&compress(&[23, 0, 0, 0], &compress(&ZERO, &shape)), &terms);
    for _ in 0..10 { bound = compress(&bound, &[19, 0, 0, 0]); }
    let escrow = home_of(&bound, None, &compress(&terms, &ZERO), 0);
    let markets = [key(a), key(b)];
    let fund = json!({"fund": {
        "escrow": key(escrow), "shape": key(shape), "system": key(system), "payer": key(payer),
        "claimant": key(claimant), "markets": markets, "coef": [["-1","0"],["0","-1"]]
    }});
    let make = |action: Value, nonce: u64, fee: u64, n: u64| json!({"update":{
        "nonce":nonce.to_string(), "signed":(0..nonce).map(|n| n.to_string()).collect::<Vec<_>>(),
        "commitment":hex(&wide(&PLAIN)), "what":{"margin":action}, "until":"22", "salt":key(salt),
        "fee":fee.to_string(), "maxFee":fee.to_string(), "lamports":n.to_string()
    }});
    let req = make(fund.clone(), 0, 5000, 152);
    let reviewed = review(&req);
    assert!(reviewed["refused"].is_null(), "{reviewed}");
    assert!(text_of(&reviewed).contains("Claimant"));
    for (path, val) in [
        ("/update/what/margin/fund/coef/0/0", json!("1")),
        ("/update/what/margin/fund/markets/0", json!(key(id(8)))),
        ("/update/what/margin/fund/claimant", json!(key(id(8)))),
        ("/update/what/margin/fund/system", json!(key(id(8)))),
        ("/update/what/margin/fund/shape", json!(key(id(8)))),
        ("/update/what/margin/fund/escrow", json!(key(id(8)))),
        ("/update/lamports", json!("151")), ("/update/salt", json!(key(id(9)))),
    ] {
        let mut bad = req.clone();
        *bad.pointer_mut(path).unwrap() = val;
        assert!(!review(&bad)["refused"].is_null(), "accepted {path}");
    }
    let receive = json!({"receive":{"escrow":key(escrow), "markets":markets}});
    let pickup = json!({"receive":{"escrow":key(escrow), "markets":null}});
    assert!(!review(&make(receive.clone(), 1, 1, 51))["refused"].is_null());
    assert!(!review(&make(pickup.clone(), 2, 0, 0))["refused"].is_null());
    for (nonce, request, keys, delta) in [
        (0, req, vec![escrow, payer], -5152i64),
        (1, make(receive, 1, 0, 51), vec![escrow, a, b, payer], 51),
        (2, make(pickup, 2, 0, 51), vec![escrow, payer], 51),
    ] {
        let r = review(&request);
        let mut wrong = request.clone();
        wrong["update"]["until"] = json!("23");
        assert!(sign(&wrong, &r["shown"]).is_err());
        let signed = sign(&request, &r["shown"]).unwrap();
        let tx = keys.iter().fold(compress(&ZERO, &compress(&salt, &ZERO)), |d, k| compress(&d, k));
        let digest = chain(&[tx, payer, PLAIN, [delta as u64, 0, 0, 0], PLAIN, vk, id(10), [1, nonce, 22, 0]]);
        assert_eq!(signed["tx"], key(tx));
        assert_eq!(signed["uses"][0]["digest"], key(digest));
        let raw = un(&signed["auth"][0]);
        assert_eq!(raw.len(), Signature::BYTES);
        assert!(sig_ok(&vk, nonce, &digest, &Signature::from_bytes(&raw).unwrap()));
    }
    let first = make(fund.clone(), 0, 5000, 152);
    let mut unknown = first.clone();
    unknown["update"]["signed"] = Value::Null;
    let only = review(&unknown);
    assert!(text_of(&only).contains("Key change only"));
    assert!(sign(&first, &only["shown"]).is_err());
    assert!(sign(&unknown, &review(&first)["shown"]).is_err());
    let rotate = make(fund, 800, 5000, 152);
    assert!(text_of(&review(&rotate)).contains("Key change only"));
    let signed = sign(&rotate, &review(&rotate)["shown"]).unwrap();
    assert!(!signed["change"].is_null());
    assert_eq!(signed["auth"], json!([]), "a new key needs its own quote");
}
