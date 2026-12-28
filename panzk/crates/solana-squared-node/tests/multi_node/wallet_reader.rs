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
    let n = Net::up(L1ExecutionKind::in_room(step::closed::mosaic::ROOM));
    assert_eq!(n.status()["settled_by"], "proof");
    let network = n.get("/network");
    // `Wallet.pins`.
    let mut pins: serde_json::Map<String, Value> =
        ["bridge", "vault", "chain", "instance", "solana", "programs", "sealers", "tickets", "anchor", "flow"].map(|k| (k.to_string(), network[k].clone())).into_iter().collect();
    // Of the market it takes these fields and names the node itself; what else a node says of it (`proofWindow`) the page reads, and the core is not told.
    pins["flow"] = ["epochKey", "base", "step", "size"].map(|k| (k.to_string(), network["flow"][k].clone())).into_iter().chain([("keeper".to_string(), json!(n.gateway))]).collect::<serde_json::Map<_, _>>().into();
    let pins = Value::Object(pins);
    solana2_wallet::open(&mut [9; 32]);
    let address = call("address", json!({ "nonce": "1" }), &[]).unwrap()["address"].clone();
    // `Node.desk`: the faucet takes an address without the key for private look-ups.
    n.post("/faucet", &json!({ "address": &text(&address)[..2 * (16 + 4 * 384 + 32)] })).unwrap();
    let (_, slot) = n.still();

    let state = n.get("/state");
    let package = solana_squared_node::net::state_light::decode(&state, |p| Ok(n.get(p))).unwrap();
    let legacy = n.get("/state?leaves=0&spent=0&records=0");
    assert_eq!(legacy["batches"], state["batches"]);
    assert!(package == unhex(&legacy["light"]), "a full cursor read must give the same package in hex");
    // This path is also available when the state was small enough to
    // carry its package inline. Check it against the very same header.
    {
        use sha2::{Digest, Sha256};
        let seq = num(&state["batches"]) - 1;
        let pin = json!({"batches":state["batches"], "light":format!("batch:{seq}:{:x}", Sha256::digest(&package))});
        let projected = solana_squared_node::net::state_light::decode(&pin, |path| {
            assert_eq!(path, format!("/light/batch/{seq}?package=1"));
            let reply = n.get(path);
            assert!(reply.get("availability_base64").is_some() && reply.get("data_hex").is_none());
            Ok(reply)
        }).unwrap();
        assert!(projected == package);
        let old = solana_squared_node::net::state_light::decode(&pin, |_| Ok(n.get(&format!("/light/batch/{seq}")))).unwrap();
        assert!(old == package);
    }
    call("verifyLight", json!({ "anchor": network["anchor"] }), &package).unwrap();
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

/// Check the browser's derived salt, cell order, terminal address and exact signed changes
/// against the native rights transaction on both sides of a trade.
#[test]
fn wallet_and_ledger_agree_on_one_time_dealer_orders() {
    use panzk_zkvm::solana_squared::step::{
        Auth, Moves, Signature, StepLeg, StepRightsBook, claims::Claim, rights_proof::{RightsTx, said}, sig_ok,
    };
    use dsig_solana_wire::claim_run::dg;
    let pins = json!({ "bridge": hex::encode([97; 32]), "vault": hex::encode([8; 32]),
        "chain": hex::encode([11; 50]), "instance": hex::encode([10; 32]) });
    let word = |v: &Value| dg(&hex::decode(v.as_str().unwrap()).unwrap());
    let issuer = [0x44; 32];
    let inst = dg(&[10; 32]);
    let mut commitment = [0; 50];
    commitment[0] = 1;
    solana2_wallet::open(&mut [7; 32]);
    let key = call("oneTimeKeyIn", json!({"vault": pins["vault"]}), &[]).unwrap();
    let holder = word(&call("accountAt", json!({"key": key}), &[]).unwrap());
    let leg = |key, n| StepLeg { key, commitment: [1, 0, 0, 0], moves: Moves::lamports(n), auth: Auth::Claimed };
    for (nonce, buy, units, cost, history) in [(0_u64, true, 8000, 14000, json!([])), (1, false, -8000, -13750, json!(["0"]))] {
        let dealer = json!({"issuer":hex::encode(issuer), "number":"91", "kind":"2", "buy":buy, "units":"8000"});
        let mut request = json!({"update": { "nonce":nonce.to_string(), "signed":history, "commitment":hex::encode(commitment),
            "lamports": if buy { "14000" } else { "13750" }, "fee":"5000", "maxFee":"5000", "until":"58",
            "what": {"dealer":dealer}, "salt":hex::encode([3;32]) }});
        let review = call("review", json!({"pins":pins, "request":request}), &[]).unwrap();
        let sign = |r: &Value| call("authorize", json!({"pins":pins, "request":r, "shown":review["shown"], "random":hex::encode([1;32])}), &[]);
        let signed = sign(&request).unwrap();
        let sig = Signature::from_bytes(&hex::decode(signed["auth"][0].as_str().unwrap()).unwrap()).unwrap();
        let mut rights = StepRightsBook::default();
        rights.issue(dg(&issuer), 2, holder, units).unwrap();
        let owner = leg(holder, -cost - 5000);
        let t = RightsTx::new(91, vec![leg(dg(&issuer), cost)], vec![owner.clone()], rights, 5000).unwrap();
        assert_eq!(word(&signed["tx"]), t.digest());
        let claim = Claim::Leg { tx:t.digest(), key:holder, commitment:owner.commitment, before:owner.commitment, moves:owner.moves, vk:word(&key), nonce, slot:1 };
        assert!(sig_ok(&word(&key), nonce, &said(&inst, &claim, 58).unwrap(), &sig));
        request["update"]["what"]["dealer"]["kind"] = json!("1");
        assert!(sign(&request).is_err());
    }
    solana2_wallet::lock();
}

/// A bid is a cash pair in the order hall, holder. An earlier offer changes
/// both the deposit index and the escrowed units in the new commitment.
#[test]
fn one_time_hall_bid_agrees_with_the_public_book() {
    use dsig_solana_wire::claim_run::dg;
    use panzk_zkvm::solana_squared::{
        venue_circuit::general::hall::{Action, BatchKey, Order, State, plan},
        step::{Moves, Signature, claims::Claim, closing::Place, rights_proof::said, sig_ok},
    };
    let pins = json!({ "bridge": hex::encode([97; 32]), "vault": hex::encode([8; 32]),
        "chain": hex::encode([11; 50]), "instance": hex::encode([10; 32]) });
    let word = |v: &Value| dg(&hex::decode(v.as_str().unwrap()).unwrap());
    let home = [0x44; 32];
    let inst = dg(&[10; 32]);
    let mut commitment = [0; 50];
    commitment[0] = 1;
    solana2_wallet::open(&mut [7; 32]);
    let key = call("oneTimeKeyIn", json!({"vault": pins["vault"]}), &[]).unwrap();
    let holder = word(&call("accountAt", json!({"key": key}), &[]).unwrap());
    let k = BatchKey { issuer: [17; 4], q: 100_000_000, lot: 1, closes: 500, deadline: 2000 };
    let place = Place { inst, slot: 5, key: dg(&home), nonce: 1, tx: [0; 4] };
    let offer = Action::Offer(Order { owner: [21; 4], mask: 3, lots: 2, limit: 5 });
    let before = plan(&k, &State::default(), &offer, place).unwrap().after;
    let bid = Action::Bid(Order { owner: holder, mask: 2, lots: 1, limit: 10_000_000 });
    let p = plan(&k, &before, &bid, place).unwrap();
    let mut request = json!({"update": { "nonce":"0", "signed":[], "commitment":hex::encode(commitment),
        "lamports":"10000000", "fee":"5000", "maxFee":"5000", "until":"58",
        "what":{"hallBid":{"hall":hex::encode(home), "mask":"2", "lots":"1", "limit":"10000000",
            "rows":[["21","21","21","21","1","3","2","5","0","2","2","0"]]}}, "salt":hex::encode([3;32]) }});
    let review = call("review", json!({"pins":pins, "request":request}), &[]).unwrap();
    let sign = |r: &Value| call("authorize", json!({"pins":pins, "request":r, "shown":review["shown"], "random":hex::encode([1;32])}), &[]);
    let signed = sign(&request).unwrap();
    assert_eq!(word(&signed["tx"]), p.place.tx);
    let sig = Signature::from_bytes(&hex::decode(signed["auth"][0].as_str().unwrap()).unwrap()).unwrap();
    let claim = Claim::Leg { tx:p.place.tx, key:holder, commitment:[1,0,0,0], before:[1,0,0,0],
        moves:Moves::lamports(-p.moves.lamports - 5000), vk:word(&key), nonce:0, slot:5 };
    assert!(sig_ok(&word(&key), 0, &said(&inst, &claim, 58).unwrap(), &sig));
    request["update"]["what"]["hallBid"]["mask"] = json!("1");
    assert!(sign(&request).is_err());
    solana2_wallet::lock();
}

/// Check the wallet's complete token withdrawal against the native ledger.
/// The eight-byte suffix is an expiry slot, never part of the holder nonce.
#[test]
fn one_time_spl_exit_binds_the_mint_amount_owner_and_expiry() {
    use dsig_solana_wire::{claim_run::dg, ledger_run::Crossing};
    use panzk_zkvm::solana_squared::step::{Auth, Moves, claims::Claim, l1_asset, sig_ok, tx_of};

    let pins = json!({ "bridge": hex::encode([97; 32]), "vault": hex::encode([8; 32]),
        "chain": hex::encode([11; 50]), "instance": hex::encode([10; 32]) });
    let word = |v: &Value| dg(&hex::decode(v.as_str().unwrap()).unwrap());
    let (mint, to, salt) = ([0x67; 32], [0x12; 32], [3; 32]);
    let mut commitment = [0; 50];
    commitment[0] = 1;
    solana2_wallet::open(&mut [7; 32]);
    let key = call("oneTimeKeyIn", json!({"vault": pins["vault"]}), &[]).unwrap();
    let holder = word(&call("accountAt", json!({"key": key}), &[]).unwrap());
    let mut request = json!({"update": {
        "nonce":"2", "signed":["0","1"], "commitment":hex::encode(commitment),
        "lamports":"0", "fee":"5000", "maxFee":"5000", "until":"58", "salt":hex::encode(salt),
        "what":{"tokensOut":{"to":hex::encode(to), "mint":hex::encode(mint), "decimals":"6", "amount":"200001"}}
    }});
    let review = call("review", json!({"pins":pins, "request":request}), &[]).unwrap();
    let sign = |r: &Value| call("authorize", json!({
        "pins":pins, "request":r, "shown":review["shown"], "random":hex::encode([1;32])
    }), &[]);
    let signed = sign(&request).unwrap();
    let auth = hex::decode(signed["auth"][0].as_str().unwrap()).unwrap();
    let Some(Auth::SignedUntil(sig, until)) = Auth::signed_from(&auth) else { panic!("expected one expiring leg") };
    assert_eq!((sig.nonce, until), (2, 58));
    let exit = |mint: [u8; 32], to: [u8; 32], amount, decimals| {
        let back = Crossing::token_back(dg(&to), amount, decimals, dg(&mint));
        tx_of(&dg(&salt), &[back], std::iter::once(holder))
    };
    let tx = exit(mint, to, 200_001, 6);
    assert_eq!(word(&signed["tx"]), tx);
    let check = |tx, nonce, slot| {
        let moves = Moves { lamports: -5000, asset: l1_asset(&dg(&mint), 6), amount: -200_001 };
        let leg = Claim::Leg { tx, key: holder, commitment: [1,0,0,0], before: [1,0,0,0], moves, vk: word(&key), nonce, slot };
        let digest = leg.digest(&word(&pins["instance"])).unwrap();
        sig_ok(&word(&key), nonce, &digest, &sig)
    };
    assert!(check(tx, 2, 58));
    assert!(!check(tx, 3, 58));
    assert!(!check(tx, 2, 59));
    assert!(!check(exit([0x66; 32], to, 200_001, 6), 2, 58));
    assert!(!check(exit(mint, [0x13; 32], 200_001, 6), 2, 58));
    assert!(!check(exit(mint, to, 200_000, 6), 2, 58));
    assert!(!check(exit(mint, to, 200_001, 5), 2, 58));
    request["update"]["what"]["tokensOut"]["amount"] = json!("200000");
    assert!(sign(&request).is_err());
    solana2_wallet::lock();
}
