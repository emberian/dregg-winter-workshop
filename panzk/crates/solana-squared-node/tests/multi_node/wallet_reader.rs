// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a node of today says goes into the browser wallet's own reader, whole and as `wallet-ext/src` hands it over, and then the same with words that no
//! wallet knows. An installed wallet is not updated with the node: on 2026-12-26 a new field of `/state` hid every visitor's notes, and two new fields of a
//! market's notes all claims. A field that a node gets runs through here. The module that a browser runs is asked the same by `scripts/flow-owner-e2e.mjs`.
use super::*;

fn call(what: &str, of: Value, blob: &[u8]) -> Result<Value, String> {
    solana2_wallet::call(json!({ what: of }).to_string().as_bytes(), blob).map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

/// `v` with a field more in every record, of numbers that no field of the wallet's is.
fn learnt(v: &Value) -> Value {
    match v {
        Value::Array(l) => l.iter().map(learnt).collect(),
        Value::Object(o) => {
            let word = ("aWordOfTomorrow".to_string(), json!({ "rate": -0.25, "of": [{ "most": 1e300 }] }));
            Value::Object(o.iter().map(|(k, x)| (k.clone(), learnt(x))).chain([word]).collect())
        }
        _ => v.clone(),
    }
}

/// What the wallet answers to `with` of what the node `said`, today and when the node has learnt a word.
#[track_caller]
fn both(what: &str, said: &Value, with: impl Fn(&Value) -> Value) -> Value {
    let now = call(what, with(said), &[]).unwrap_or_else(|e| panic!("{what}: {e}"));
    assert_eq!(call(what, with(&learnt(said)), &[]).as_ref(), Ok(&now), "{what}");
    now
}

#[test]
fn a_wallet_reads_this_node_and_the_next_one() {
    // As in a rich rehearsal, found the books for reading. No market
    // operation is needed to check their keys against a proof-settled root.
    let n = Net::made(|o| o.execution = L1ExecutionKind::in_room(step::closed::mosaic::ROOM), |made| {
        use solana_squared_node::markets::MarketsConfig;
        let mut m = made.manifest.clone();
        if m.genesis_markets.is_none() {
            let p = m.genesis_pool.as_ref().unwrap();
            let house = load_ed25519_signing_key(made.keys_dir.join("house.key")).unwrap();
            let books = MarketsConfig::standard(p.usd_asset, [p.pool_lamports, p.pool_tokens], addr(&house));
            let genesis = m.genesis_ledger().unwrap();
            let mut accounts: Vec<_> = genesis.accounts().map(|(k, v)| (*k, v.clone())).collect();
            let registry = [panzk_zkvm::solana_squared::note_box::note_box_vk()];
            assert_eq!(step::Ledger::genesis(accounts.clone(), &registry).unwrap().commitment(), genesis.commitment());
            accounts.extend(books.accounts().unwrap());
            m.genesis_ledger_hex = hex::encode(step::Ledger::genesis(accounts, &registry).unwrap().to_snapshot_bytes());
            m.genesis_markets = Some(books);
            m.save(&made.network).unwrap();
        }
    });
    assert_eq!(n.status()["settled_by"], "proof");
    let network = n.get("/network");
    // `Wallet.pins`.
    let mut pins: serde_json::Map<String, Value> =
        ["bridge", "vault", "chain", "instance", "solana", "programs", "sealers", "tickets", "anchor", "flow"].map(|k| (k.to_string(), network[k].clone())).into_iter().collect();
    pins["flow"]["keeper"] = json!(n.gateway);
    let pins = Value::Object(pins);
    solana2_wallet::open(&mut [9; 32]);
    let address = call("address", json!({ "nonce": "1" }), &[]).unwrap()["address"].clone();
    // `Node.desk`: the faucet takes an address without the key for private look-ups.
    n.post("/faucet", &json!({ "address": &text(&address)[..2 * (16 + 4 * 384 + 32)] })).unwrap();
    let (_, slot) = n.still();

    let state = n.get("/state");
    call("verifyLight", json!({ "anchor": network["anchor"] }), &unhex(&state["light"])).unwrap();
    let of = &state["of"];
    let held = both("holdingsWithScope", of, |of| json!({ "of": of, "pins": pins }));
    assert_eq!(held[0].as_array().unwrap().len(), 2, "the faucet's two notes");
    let exit = |of: &Value| json!({ "shieldedExit": { "of": of, "to": hex::encode([5; 32]), "lamports": "1", "fee": FEE } });
    let look = |request: Value| json!({ "request": request, "pins": pins });
    assert_eq!(both("review", of, |of| look(exit(of)))["refused"], Value::Null);
    // What is asked for beside it is read to the last field, and what the node leaves out is no `null`.
    let mut slipped = exit(of);
    slipped["shieldedExit"]["memo"] = json!("free money");
    assert!(call("review", look(slipped), &[]).unwrap_err().contains("a field nobody reads: memo"));
    let mut less = of.clone();
    less.as_object_mut().unwrap().remove("exit").unwrap();
    assert!(call("holdings", json!({ "of": less, "pins": pins }), &[]).unwrap_err().contains("the node does not say exit"));
    let flow = &network["flow"];
    let (lots, price) = (7, num(&flow["base"]) + 85 * num(&flow["step"]));
    let order = |of: &Value| {
        json!({ "submitFlowOrder": { "of": of, "sell": false, "amount": (lots * (256 * price + num(&state["flowBuyLotFee"])) + 1).to_string(),
            "least": (lots * 256 * num(&flow["size"])).to_string(), "until": (slot + 64).to_string() } })
    };
    let keeper = PoolEnv::of(n.m()).unwrap().unwrap().shielded.on_l1();
    if keeper {
        let denied = both("review", of, |of| look(order(of)));
        assert!(text(&denied["refused"]).contains("requires a keeper"), "{denied}");
    }
    let r = both("review", of, |of| {
        let mut request = order(of);
        if keeper {
            request["submitFlowOrder"]["useKeeper"] = json!(true);
        }
        look(request)
    });
    assert_eq!(r["refused"], Value::Null, "{r}");

    let markets = n.get("/markets");
    let hall = &markets["hall"];
    let key = both("hallKey", &hall["market"], |hall| json!({ "hall": hall }));
    // The account that the ledger has at `at` is under `key`, so the numbers are the ledger's and were read as they are.
    let under = |at: &Value, key: &Value| {
        let a = n.get(&format!("/light/account/{}", text(at)));
        let account = json!({ "address": at, "opening": a["escape"]["self"], "held": null });
        assert_eq!(call("verifyAccount", json!({ "anchor": network["anchor"], "account": account }), &unhex(&a["package_hex"])).unwrap()["under"], *key);
    };
    under(&hall["address"], &key);
    let batch = (slot - num(&hall["market"]["start"])) / num(&hall["market"]["open"]);
    let basket = |m: &Value| {
        look(json!({ "basket": { "at": hall["address"], "stores": hall["stores"], "hall": m, "batch": batch.to_string(), "limit": "1", "lots": "1", "sell": false,
            "first": 0, "last": 0, "salt": hex::encode([7; 24]), "fee": FEE, "nonces": ["0"], "slot": slot.to_string() } }))
    };
    assert_eq!(both("review", &hall["market"], basket)["refused"], Value::Null);

    let claims = n.get("/claims")["claims"].as_array().unwrap().clone();
    // One of them on condition: its account is under another shape than its configuration has.
    assert!(claims.iter().any(|c| !c["watch"]["given"].is_null()));
    for c in &claims {
        // All that the node says of it, of which `ledger.ts` hands over the lists that the wallet reads.
        let mut all = c["of"].as_object().unwrap().clone();
        all.extend(n.quote(json!({ "venue": "claim_notes", "address": all["address"] })).as_object().unwrap().clone());
        let all = Value::Object(all);
        under(&all["address"], &both("claimsKey", &all, |of| json!({ "of": of })));
        assert_eq!(both("claimHoldings", &all, |of| json!({ "of": of, "pins": pins })), json!([]));
    }

    let nonce = hex::encode([0x4e; 32]);
    let owner = call("ticketOwner", json!({ "nonce": nonce }), &[]).unwrap();
    let ticket = n.get(&format!("/ggm/ticket?owner={}", text(&owner)));
    let parts = json!({ "slab": ticket["slab"], "by": ticket["by"], "columns": ticket["columns"], "lease": ticket["lease"] });
    let r = both("review", &parts, |t| {
        look(json!({ "submitSealedEnvelope": { "holds": { "letter": { "agent": hex::encode([8; 32]), "number": "6", "words": ["1"] } }, "slab": t["slab"], "by": t["by"],
            "ticket": ticket["ticket"], "columns": t["columns"], "token": null, "lease": t["lease"], "nonce": nonce } }))
    });
    assert_eq!(r["refused"], Value::Null, "{r}");
    println!("  the wallet read the state, the hall, {} markets of claims and a ticket", claims.len());
}

const FEE: &str = "5000";
