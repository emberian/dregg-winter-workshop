// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration tests for unified Multi-Asset Shielded Pool (MASP) support in `solana2-wallet`.

use serde_json::{Value, json};
use solana2_wallet::engine::shielded_note::{
    ConsolidateJob, Job, MASP_ASSET, erc20_asset, note_asset, renew_binding,
};
use solana2_wallet::intent::Pins;
use solana2_wallet::json::{Json as _, Value as WalletValue, hex};
use solana2_wallet::keys::Account;
use solana2_wallet::notes::NoteKeys;
use solana2_wallet::spend::Shielded;
use solana2_wallet::{call, open, take_job};

fn ask(v: Value) -> Result<Value, String> {
    call(v.to_string().as_bytes(), &[]).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

fn ask1(op: &str, v: Value) -> Result<Value, String> {
    ask(json!({ op: v }))
}

fn pins() -> Value {
    json!({
        "bridge": hex(&[97; 32]),
        "vault": hex(&[8; 32]),
        "chain": hex(&[11; 50]),
        "instance": hex(&[10; 32]),
    })
}

fn review(request: &Value) -> Value {
    ask1("review", json!({ "request": request, "pins": pins() })).unwrap()
}

fn sign(request: &Value, shown: &Value) -> Result<Value, String> {
    ask1(
        "authorize",
        json!({ "request": request, "pins": pins(), "shown": shown, "random": hex(&[1; 32]) }),
    )
}

#[test]
fn wallet_discovers_consolidates_renews_and_pays_four_assets_in_unified_masp() {
    open(&mut [0x37; 32]);
    let to = ask1("address", json!({ "nonce": "1" })).unwrap()["address"].clone();

    let asset_spl: u64 = 0x351D_0000_0000_00AA;
    let asset_erc20: u64 = erc20_asset(1, &[0xAB; 20]);
    let asset_right: u64 = (1u64 << 63) | 0x00CC;

    let mut records = Vec::new();
    for (i, (asset, amount)) in [
        (0u64, 500_000u64),
        (asset_spl, 300_000),
        (asset_spl, 400_000),
        (asset_erc20, 900_000),
        (asset_right, 1_200_000),
    ]
    .into_iter()
    .enumerate()
    {
        let rec = ask1(
            "pay",
            json!({
                "address": to,
                "note": { "asset": asset.to_string(), "amount": amount.to_string() },
                "random": hex(&[40 + i as u8; 32]),
            }),
        )
        .unwrap();
        records.push(rec);
    }

    let mut leaves: Vec<Value> = vec![json!(hex(&[1; 32])), json!(hex(&[2; 32]))];
    leaves.extend(records.iter().map(|r| r["commitment"].clone()));

    let masp_json = json!({
        "account": hex(&[0xc5; 32]),
        "asset": MASP_ASSET.to_string(),
        "pool": hex(&[0; 50]),
        "slack": ["0", "0"],
        "floor": "1",
        "epochSlots": "16",
        "exit": Value::Null,
        "profile": "everyday80",
        "leaves": leaves,
        "spent": [],
        "records": records,
        "recordsWhole": true,
    });

    // 1. Unified MASP holdings discovers ALL 5 notes across 4 distinct asset classes!
    let holdings = ask1("holdings", json!({ "of": masp_json, "pins": pins() })).unwrap();
    let arr = holdings.as_array().unwrap();
    assert_eq!(arr.len(), 5, "unified MASP wallet must discover SOL + SPL (x2) + ERC-20 + DRGRIGHT/v1");
    for (asset, amount) in [
        (0u64, 500_000u64),
        (asset_spl, 300_000),
        (asset_spl, 400_000),
        (asset_erc20, 900_000),
        (asset_right, 1_200_000),
    ] {
        assert!(
            arr.iter().any(|h| h["asset"] == asset.to_string() && h["amount"] == amount.to_string()),
            "missing holding asset={asset} amount={amount} in {holdings}"
        );
    }

    // 2. Legacy single-asset account (`asset: 7`) must NOT discover foreign SPL/ERC-20/DRGRIGHT notes.
    let mut legacy_json = masp_json.clone();
    legacy_json["asset"] = json!("7");
    let legacy_holdings = ask1("holdings", json!({ "of": legacy_json, "pins": pins() })).unwrap();
    assert_eq!(
        legacy_holdings.as_array().unwrap().len(),
        1,
        "legacy asset=7 pool must only expose native SOL among these 5 notes"
    );
    assert_eq!(legacy_holdings[0]["asset"], "0");

    // 3. ShieldedConsolidate merges the two SPL notes (300k + 400k -> 700k) inside the MASP account.
    let cons_req = json!({
        "shieldedConsolidate": {
            "of": masp_json,
            "asset": asset_spl.to_string(),
            "maxNotes": 2,
        }
    });
    let cr = review(&cons_req);
    assert_eq!(cr["refused"], Value::Null, "{cr}");
    let cs = sign(&cons_req, &cr["shown"]).unwrap();
    assert_eq!(cs["asset"], asset_spl.to_string());
    assert_eq!(cs["amount"], "700000");
    assert_eq!(cs["count"], json!(2));
    let cjob = ConsolidateJob::from_bytes(&take_job().expect("consolidate job")).unwrap();
    assert_eq!(cjob.consolidating.inputs.len(), 2);
    assert_eq!(cjob.consolidating.out_note().unwrap().asset_id, note_asset(asset_spl));

    // 4. ShieldedRenew renews the ERC-20 note inside the MASP account (by scanning its nullifier via `scan`).
    let scope_hex = ask1("noteScope", json!({ "of": masp_json, "pins": pins() })).unwrap();
    let scanned = ask1("scan", json!({ "records": [masp_json["records"][3]], "scope": scope_hex })).unwrap();
    // Leaf index of records[3] is 2 (prefix) + 3 = 5. Re-stamp leafIndex so `scan` computes the tree nullifier.
    let mut rec_erc = masp_json["records"][3].clone();
    rec_erc["leafIndex"] = json!("5");
    let scanned_erc = ask1("scan", json!({ "records": [rec_erc], "scope": scope_hex })).unwrap();
    let nf_erc = scanned_erc[0]["nullifier"].clone();
    assert!(scanned.as_array().unwrap().len() == 1);

    let renew_req = json!({
        "shieldedRenew": {
            "of": masp_json,
            "nullifier": nf_erc,
        }
    });
    let rr = review(&renew_req);
    assert_eq!(rr["refused"], Value::Null, "{rr}");
    let _rs = sign(&renew_req, &rr["shown"]).unwrap();
    let raw = take_job().expect("recursive renewal");
    assert_eq!(&raw[..8], b"SSQZKU11");
    let rjob = Job::from_bytes(&[b"SSQSPND1\0".as_slice(), &raw[8..]].concat()).unwrap();
    assert_eq!(rjob.spending.binding, renew_binding(&rjob.spending.scope));
    assert_eq!(rjob.spending.owned.note.asset_id, note_asset(asset_erc20));
    assert_eq!(rjob.spending.owned.note.amount, 900_000);

    // 5. Direct `Shielded::pay_asset` pays a `DRGRIGHT/v1` note in MASP and refuses foreign assets in legacy.
    let masp_struct = Shielded::read(&WalletValue::parse(masp_json.to_string().as_bytes()).unwrap()).unwrap();
    let legacy_struct = Shielded::read(&WalletValue::parse(legacy_json.to_string().as_bytes()).unwrap()).unwrap();
    let pins_struct = Pins::read(&WalletValue::parse(pins().to_string().as_bytes()).unwrap()).unwrap();
    let acct_json = ask(json!("account")).unwrap();
    let acct_struct = Account::read(&WalletValue::parse(acct_json.to_string().as_bytes()).unwrap()).unwrap();
    // Derive matching NoteKeys using the same wallet seed? Or pay directly via fresh NoteKeys.
    let keys = NoteKeys::new(&[0x11; 32], &[0x22; 32]);
    let addr = keys.at(0);
    let (n_right, r_right) = solana2_wallet::engine::shielded_note::pay_to(&addr, asset_right, 1_200_000, &[0x99; 32]).unwrap();
    let mut rec_val: Value = serde_json::from_str(&solana2_wallet::notes::Record::from(r_right).write().to_string()).unwrap();
    rec_val["leafIndex"] = json!("0");
    let direct_masp_json = json!({
        "account": hex(&[0xc5; 32]),
        "asset": MASP_ASSET.to_string(),
        "pool": hex(&[0; 50]),
        "slack": ["0", "0"],
        "floor": "1",
        "epochSlots": "16",
        "exit": Value::Null,
        "profile": "everyday80",
        "leaves": [hex(&n_right.commitment())],
        "spent": [],
        "records": [rec_val],
        "recordsWhole": true,
    });
    let direct_masp = Shielded::read(&WalletValue::parse(direct_masp_json.to_string().as_bytes()).unwrap()).unwrap();
    let plan = direct_masp
        .pay_asset(asset_right, 250_000, &[7; 4], "Pay DRGRIGHT", vec![], &pins_struct, &acct_struct, &keys)
        .unwrap();
    let (job_bytes, _public) = plan.job([0x42; 32]).expect("pay_asset job");
    let pjob = Job::from_bytes(&job_bytes).unwrap();
    assert_eq!(pjob.spending.out, 250_000);
    assert_eq!(pjob.spending.owned.note.asset_id, note_asset(asset_right));

    // Legacy pool (`asset = 7`) MUST refuse `pay_asset(asset_right, ...)`.
    let err = legacy_struct
        .pay_asset(asset_right, 100, &[7; 4], "Refused", vec![], &pins_struct, &acct_struct, &keys)
        .err()
        .expect("legacy pool must refuse foreign asset_right");
    assert!(err.contains("does not hold"), "{err}");
    // Keep `masp_struct` exercised too.
    assert!(masp_struct.holdings(&pins_struct, &keys).unwrap().is_empty());
}
