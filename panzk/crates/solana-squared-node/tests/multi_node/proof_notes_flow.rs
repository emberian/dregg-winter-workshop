// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cross-family end-to-end regression for private `DRGPOOL5` notes, unbalanced
//! private `Flow` orders crossing a non-zero residual into `FissionedPool`,
//! `wallet-wasm` lenient `told` reading (`6763e444a1`) alongside strict `asked`
//! intent checks, and negative L1 proof enforcement on a proof-settled
//! `venues`-room network (`L1ExecutionKind::in_room("venues")`).
use super::*;
use dsig_solana_wire::bridge_vault::cert_message;
use dsig_solana_wire::keccak::HostKeccak256;
use panzk_zkvm::solana_squared::flow_keeper::FlowClear;
use panzk_zkvm::solana_squared::operator::Certificate;
use panzk_zkvm::solana_squared::shielded_note::{exit_binding, exit_notes, renew_binding, renew_notes};
use panzk_zkvm::solana_squared::step::Keys as StepKeys;
use solana_squared_node::cli::bootstrap_l1;
use solana_squared_node::core::execute_prover_job;
use solana_squared_node::l1_shown::Shown as L1Shown;
use solana_squared_node::note_history::{History, Told};
use solana_squared_node::wire::{PaidNote, ProverJob, ProverOutput, ShieldedRecordWire, encode_proving_tape};

const SOL: u64 = 1_000_000_000;
const FEE: u64 = 5_000;

fn wallet_call(what: &str, of: Value, blob: &[u8]) -> Result<Value, String> {
    solana2_wallet::call(json!({ what: of }).to_string().as_bytes(), blob)
        .map(|v| serde_json::from_str(&v.to_string()).unwrap())
}

/// Inject an unknown future field (with negative, fractional and exponent JSON
/// numbers) into every JSON object to verify `told` readers stay forward-compatible.
fn learnt(v: &Value) -> Value {
    match v {
        Value::Array(l) => l.iter().map(learnt).collect(),
        Value::Object(o) => {
            let extra = (
                "futureNodeWord".to_string(),
                json!({ "ratio": -0.125, "scale": 1e200, "tags": ["venues", "v2"] }),
            );
            Value::Object(o.iter().map(|(k, x)| (k.clone(), learnt(x))).chain([extra]).collect())
        }
        _ => v.clone(),
    }
}

#[track_caller]
fn wallet_both(what: &str, said: &Value, with: impl Fn(&Value) -> Value) -> Value {
    let now = wallet_call(what, with(said), &[]).unwrap_or_else(|e| panic!("{what}: {e}"));
    assert_eq!(wallet_call(what, with(&learnt(said)), &[]).as_ref(), Ok(&now), "{what} under learnt");
    now
}

fn wire_record(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire {
        commitment_hex: hex::encode(r.cm),
        leaf_index: 0,
        ciphertext_hex: hex::encode(&r.kem[..]),
        body_hex: hex::encode(r.body),
        sealed_hex: None,
    }
}

fn read_words_file(path: &Path) -> Vec<u64> {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert!(bytes.len().is_multiple_of(8), "{}: non-word length {}", path.display(), bytes.len());
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// Wait until the gateway serves a state whose batch count is at least `min_batches`
/// AND the L1 vault has settled at least `min_batches` batches.
fn wait_settled(n: &Net, min_batches: u64) -> Value {
    until("multi-producer batch settled on L1 and visible at gateway", || {
        let v = n.see();
        if v.seq < min_batches {
            return None;
        }
        let state = ask("GET", &format!("{}/state", n.gateway), None).ok()?;
        (num(&state["batches"]) >= min_batches).then_some(state)
    })
}

/// Verify `/light/notes` reconstructs the exact certified shielded account commitment.
fn check_light_notes(n: &Net, env: &PoolEnv) -> Told {
    let told: Told = serde_json::from_value(n.get("/light/notes")).expect("GET /light/notes parses as Told");
    let a = n.shown(&env.notes);
    let cm = step::narrow(&a.account.as_vk().unwrap().commitment).unwrap();
    // `/light/notes` and `/light/account` can sit 1 batch apart while a multi-producer
    // network keeps ticking; re-read until both observe the same batch height.
    let (told, cm) = if History::of(&told).and_then(|h| h.account(env, n.inst, &cm)).is_ok() {
        (told, cm)
    } else {
        until("light/notes matches certified shielded account commitment", || {
            let t: Told = serde_json::from_value(n.get("/light/notes")).ok()?;
            let acct = n.shown(&env.notes);
            let root = step::narrow(&acct.account.as_vk()?.commitment)?;
            History::of(&t).ok()?.account(env, n.inst, &root).ok()?;
            Some((t, root))
        })
    };
    let restored = History::of(&told).unwrap().account(env, n.inst, &cm).unwrap();
    assert_eq!(restored.commitment(), cm);
    told
}

fn pins_from_network(network: &Value, gateway: &str) -> Value {
    let mut pins: serde_json::Map<String, Value> = [
        "bridge", "vault", "chain", "instance", "solana", "programs", "sealers", "tickets", "anchor", "flow",
    ]
    .map(|k| (k.to_string(), network[k].clone()))
    .into_iter()
    .collect();
    // The fields of the market that `Wallet.pins` takes, and no other.
    pins["flow"] = ["epochKey", "base", "step", "size"].map(|k| (k.to_string(), network["flow"][k].clone())).into_iter().chain([("keeper".to_string(), json!(gateway))]).collect::<serde_json::Map<_, _>>().into();
    Value::Object(pins)
}

fn check_wallet_reader(n: &Net, network: &Value, pins: &Value, min_notes: usize) {
    let state = n.get("/state");
    assert!(state["of"]["proofMode"].is_string(), "state.of.proofMode must be present: {}", state["of"]["proofMode"]);
    assert!(state["openedNotes"].is_array(), "state.openedNotes must be present");
    let package = solana_squared_node::net::state_light::decode(&state, |p| Ok(n.get(p))).unwrap();
    wallet_call("verifyLight", json!({ "anchor": network["anchor"] }), &package)
        .expect("wallet-wasm verifyLight on venues proof network");

    let of = &state["of"];
    let held = wallet_both("holdingsWithScope", of, |of| json!({ "of": of, "pins": pins }));
    assert!(
        held[0].as_array().unwrap().len() >= min_notes,
        "wallet-wasm expected >= {min_notes} notes, got {}",
        held[0]
    );

    let look = |request: Value| json!({ "request": request, "pins": pins });
    let exit_req = |of: &Value| json!({ "shieldedExit": { "of": of, "to": hex::encode([0x5e; 32]), "lamports": "1", "fee": FEE.to_string() } });
    assert_eq!(wallet_both("review", of, |of| look(exit_req(of)))["refused"], Value::Null);

    // Strictness of `Asked`: unknown field in user intent MUST be refused.
    let mut slipped = exit_req(of);
    slipped["shieldedExit"]["memo"] = json!("unexpected user field");
    let err = wallet_call("review", look(slipped), &[]).unwrap_err();
    assert!(err.contains("a field nobody reads: memo"), "expected strict refusal, got: {err}");

    // Completeness of `Told`: dropping a required field (`exit`) MUST be refused by name.
    let mut missing = of.clone();
    missing.as_object_mut().unwrap().remove("exit").unwrap();
    let err = wallet_call("holdings", json!({ "of": missing, "pins": pins }), &[]).unwrap_err();
    assert!(err.contains("the node does not say exit"), "expected missing-field error, got: {err}");

    // Review `submitFlowOrder` on proof-settled `of`:
    // When `of.exit.legs == true` (keeper required), omitting `useKeeper` MUST refuse;
    // setting `useKeeper: true` MUST pass both verbatim and under `learnt(of)`.
    let flow = &network["flow"];
    let slot = num(&state["slot"]);
    let (lots, price) = (7u64, num(&flow["base"]) + 85 * num(&flow["step"]));
    let lot_fee = num(&state["flowBuyLotFee"]);
    let base_order = |of: &Value, use_keeper: Option<bool>| {
        let mut inner = json!({
            "of": of,
            "sell": false,
            "amount": (lots * (256 * price + lot_fee) + 1).to_string(),
            "least": (lots * 256 * num(&flow["size"])).to_string(),
            "until": (slot + 64).to_string(),
        });
        if let Some(k) = use_keeper {
            inner["useKeeper"] = json!(k);
        }
        json!({ "submitFlowOrder": inner })
    };
    let on_l1 = of["exit"]["legs"].as_bool() == Some(true);
    if on_l1 {
        let no_consent = wallet_call("review", look(base_order(of, None)), &[]);
        let refused_msg = match no_consent {
            Err(e) => e,
            Ok(v) => v["refused"].as_str().unwrap_or_default().to_string(),
        };
        assert!(
            refused_msg.contains("requires a keeper"),
            "proof vault with exit.legs=true must refuse submitFlowOrder without useKeeper consent, got: {refused_msg:?}"
        );
    }
    let reviewed = wallet_both("review", of, |of| look(base_order(of, on_l1.then_some(true))));
    assert_eq!(reviewed["refused"], Value::Null, "{reviewed}");

    // Check `/markets`: verify `wallet-wasm` parses `hall` cleanly with `learnt` and matches L1 account key.
    let markets = n.get("/markets");
    assert!(!markets.is_null() && !markets["hall"].is_null(), "/markets hall must be present on venues proof network");
    let hall = &markets["hall"];
    let key = wallet_both("hallKey", &hall["market"], |h| json!({ "hall": h }));
    let at = &hall["address"];
    let a = n.get(&format!("/light/account/{}", text(at)));
    let account = json!({ "address": at, "opening": a["escape"]["self"], "held": null });
    assert_eq!(
        wallet_call("verifyAccount", json!({ "anchor": network["anchor"], "account": account }), &unhex(&a["package_hex"]))
            .unwrap()["under"],
        key
    );
}

/// Real multi-producer + multi-member + prover + `wallet-wasm` reader E2E on a
/// proof-settled `venues`-room network (`L1ExecutionKind::in_room("venues")`):
/// 1. `wallet-wasm` reads live `/state`, `/markets`, and `/light/notes` (with `proofMode`,
///    `openedNotes`, and extra future fields) while keeping signed intents strict.
/// 2. A stranger opens a one-time-key account, deposits SOL on L1, and shields SOL into
///    a `DRGPOOL5` note.
/// 3. Buyer & seller submit **unbalanced** private `Flow` orders (169 buy lots vs 190 sell
///    lots), forcing a non-zero residual cross into `FissionedPool`.
/// 4. Every committee member replays and certifies the batch (zero
///    `"venue witnesses do not fit the batch"` errors), and the prover settles it on L1 by
///    real ZK proof.
/// 5. Both output notes are verified (self-settled when `!on_l1()`, exact `FlowClear`
///    amounts checked), a payout note is renewed, and a note is unshielded/exited to L1.
#[test]
fn venues_room_multi_producer_private_notes_unbalanced_flow_and_wallet_reader() {
    let begun = Instant::now();
    let n = Net::made(
        |o| {
            o.execution = L1ExecutionKind::in_room("venues");
            o.producers = vec![30, 25, 25, 20];
            o.seats = 5;
            o.slot_len = 1;
            o.slot_orders = true;
            o.provers = 1;
            o.explorer = false;
        },
        |made| {
            for path in &made.producers {
                let c = RoleConfig::load(path).unwrap();
                RoleConfig { poll_interval_ms: 50, ..c }.save(path).unwrap();
            }
            // Seed opening market books (same pattern as wallet_reader.rs) so live
            // `GET /markets` is non-null and verified by `wallet-wasm` (`hallKey` + `verifyAccount`).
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
        },
    );

    // Confirm multi-producer + multi-member + prover topology and proof settlement mode.
    let proc_names: Vec<&str> = n.of.processes.iter().map(|p| p.name.as_str()).collect();
    assert_eq!(
        proc_names.iter().filter(|p| p.starts_with("producer-") || **p == "sequencer").count(),
        4,
        "expected 4 producers: {proc_names:?}"
    );
    assert_eq!(
        proc_names.iter().filter(|p| p.starts_with("committee-")).count(),
        4,
        "expected 4 committee members: {proc_names:?}"
    );
    assert_eq!(
        proc_names.iter().filter(|p| p.starts_with("prover-")).count(),
        1,
        "expected 1 prover: {proc_names:?}"
    );
    assert_eq!(n.status()["settled_by"], "proof");

    let network = n.get("/network");
    assert_eq!(network["settledBy"], "proof");
    assert_eq!(network["notes"], true);
    assert!(!network["flow"].is_null(), "venues proof network must advertise flow");
    let env = PoolEnv::of(n.m()).unwrap().expect("genesis shielded pool");
    let usd = env.amm.asset;

    // Wait for genesis deposits to settle on L1 by real ZK proof.
    until("initial genesis deposits settle on venues proof L1", || {
        let v = n.see();
        (v.seq >= 1 && v.inbox == v.deposits_total_count).then_some(())
    });
    println!("  [{:.1?}] multi-producer venues network settled genesis on L1 (seq={})", begun.elapsed(), n.see().seq);

    // Step 1: Fund wallet-wasm address via faucet and test live reader on /state, /markets, /light/notes.
    solana2_wallet::open(&mut [0x3b; 32]);
    let wallet_addr = wallet_call("address", json!({ "nonce": "1" }), &[]).unwrap()["address"].clone();
    let pins = pins_from_network(&network, &n.gateway);
    n.post("/faucet", &json!({ "address": &text(&wallet_addr)[..2 * (16 + 4 * 384 + 32)] })).unwrap();
    let after_faucet_seq = num(&n.get("/state")["batches"]);
    wait_settled(&n, after_faucet_seq);
    check_wallet_reader(&n, &network, &pins, 2);
    check_light_notes(&n, &env);
    println!("  [{:.1?}] wallet-wasm read live venues /state, /markets & /light/notes cleanly", begun.elapsed());

    // Step 2: Stranger opens a one-time-key account, deposits SOL on L1, and shields SOL into DRGPOOL5 notes.
    let stranger_keys = StepKeys::new([0x5a; 32]);
    let stranger_vk = stranger_keys.vk();
    let stranger = home_of(&stranger_vk, None, &COMMITMENT, 0);
    let create_reply = n
        .post(
            "/submit",
            &serde_json::to_value(MempoolAction::CreateAccount {
                vk: stranger_vk,
                commitment: COMMITMENT,
                number: 0,
                signer_pubkey_hex: None,
            })
            .unwrap(),
        )
        .unwrap();
    wait_settled(&n, num(&create_reply["seq"]) + 1);
    let _ = n.shown(&stranger);

    let deposit_amount = 3 * SOL;
    n.l1.deposit(deposit_amount, &solana_key(&address_of(&stranger)), None).unwrap();
    until("stranger deposit absorbed and settled on L1", || {
        let acct = ask("GET", &format!("{}/light/account/{}", n.gateway, hex_of(&stranger)), None).ok()?;
        let lamports = num(&acct["lamports"]);
        (lamports >= deposit_amount && n.see().inbox == n.see().deposits_total_count).then_some(())
    });

    let buyer_sk = [0x61; 32];
    let buyer = Notes { sk: buyer_sk, wallet: Wallet::from_seed(&[0x62; 32], &pool5_pk_prf(&buyer_sk)) };
    let shield_amount = 2 * SOL;
    let (shielded_note, shield_rec) = amm::pay_to(&buyer.payee(1), NATIVE, shield_amount, &[0x63; 32]).unwrap();
    let a = n.shown(&stranger);
    let last_slot = num(&n.get("/state")["slot"]) + 500;
    let tx = tx_of(&amm::shield_salt(&[shielded_note], a.nonce), &[], [stranger, env.notes].into_iter());
    let msg = n.leg(
        &tx,
        &stranger,
        &a,
        &stranger_vk,
        &COMMITMENT,
        Moves::lamports(-((shield_amount + FEE) as i64)),
        a.nonce,
        last_slot,
    );
    let sig = stranger_keys.sign(a.nonce, &msg).expect("one-time sign shield");
    let shield_reply = n
        .post(
            "/submit",
            &serde_json::to_value(MempoolAction::Shield {
                from: stranger,
                from_new_commitment: COMMITMENT,
                notes: vec![PaidNote {
                    asset: NATIVE,
                    amount: shielded_note.amount,
                    owner_hex: hex::encode(shielded_note.owner_root),
                    salt_hex: hex::encode(shielded_note.salt),
                }],
                records: vec![wire_record(&shield_rec)],
                fee: FEE,
                auth_hex: hex::encode(sig.to_bytes_until(last_slot)),
                signer_pubkey_hex: None,
            })
            .unwrap(),
        )
        .unwrap();
    let shield_seq = num(&shield_reply["seq"]);
    let s_after_shield = wait_settled(&n, shield_seq + 1);
    assert_eq!(n.shown(&stranger).lamports, deposit_amount - shield_amount - FEE);
    let (buyer_notes, _) = buyer.find(&s_after_shield);
    assert_eq!(
        buyer_notes.iter().map(|m| m.1.note.amount).collect::<Vec<_>>(),
        [shield_amount],
        "stranger's shielded DRGPOOL5 note must be discovered"
    );
    println!("  [{:.1?}] stranger shielded {} lamports into DRGPOOL5 (settled seq={})", begun.elapsed(), shield_amount, n.see().seq);

    // Step 3: Fund seller via faucet and submit UNBALANCED private Flow orders
    // (1 SOL buy at tick 80 = 169 lots vs 200M token sell at tick 50 = 190 lots -> 21-lot residual into FissionedPool!).
    let seller_sk = [0x71; 32];
    let seller = Notes { sk: seller_sk, wallet: Wallet::from_seed(&[0x72; 32], &pool5_pk_prf(&seller_sk)) };
    n.post("/faucet", &json!({ "address": hex::encode(seller.payee(1).0) })).unwrap();
    let pre_trade_batches = num(&n.get("/state")["batches"]);
    let s_pre = wait_settled(&n, pre_trade_batches);
    let pool_before_sol = num(&s_pre["pool"]["lamports"]);
    let pool_before_tok = num(&s_pre["pool"]["tokens"]);

    let (buyer_mine, tree) = buyer.find(&s_pre);
    let buyer_pre_cms: std::collections::BTreeSet<[u8; 32]> = buyer_mine.iter().map(|m| m.1.note.commitment()).collect();
    let buyer_in = buyer_mine
        .into_iter()
        .find(|m| m.1.note.asset_id == amm::note_asset(NATIVE) && m.1.note.amount == shield_amount)
        .expect("buyer shielded SOL note");
    let (seller_mine, _) = seller.find(&s_pre);
    let seller_pre_cms: std::collections::BTreeSet<[u8; 32]> = seller_mine.iter().map(|m| m.1.note.commitment()).collect();
    let seller_in = seller_mine
        .into_iter()
        .find(|m| m.1.note.asset_id == amm::note_asset(usd) && m.1.note.amount >= 200_000_000)
        .expect("seller USD note");

    let flow = &network["flow"];
    let ladder = FlowLadder { base: num(&flow["base"]), step: num(&flow["step"]), size: num(&flow["size"]) };
    let epoch_key = FlowEpochKey::from_bytes(&unhex(&flow["epochKey"])).unwrap();
    let order_until = num(&s_pre["slot"]) + 1_000;
    let (buy_body, buy_change_note, buy_cap) = wallet_swap_with_crowd(n.m(), &epoch_key, &ladder, &buyer.wallet, &buyer_in, &tree, FlowSide::Buy, SOL, 80, [2, 3], order_until, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    let (sell_body, _sell_change_note, sell_cap) = wallet_swap_with_crowd(n.m(), &epoch_key, &ladder, &seller.wallet, &seller_in, &tree, FlowSide::Sell, 200_000_000, 50, [2, 3], order_until, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow);
    assert_ne!(
        buy_cap.spec.lot_qty, sell_cap.spec.lot_qty,
        "test must submit strictly unbalanced orders to force a FissionedPool residual"
    );

    let first_reply = n.post("/swap", &buy_body).unwrap();
    assert_eq!(first_reply["waits"], true, "single private order must wait: {first_reply}");
    let _second_reply = n.post("/swap", &sell_body).unwrap();

    // Wait for clearing, committee certification, and REAL L1 ZK-proof settlement past the cleared batch!
    let s_cleared = until("unbalanced Flow batch clears and settles on L1 by ZK proof", || {
        let s = ask("GET", &format!("{}/state", n.gateway), None).ok()?;
        let cleared = s.get("cleared").filter(|c| !c.is_null())?;
        if cleared["filled"].as_u64() != Some(2) {
            return None;
        }
        let cleared_seq = num(&cleared["seq"]);
        (n.see().seq > cleared_seq).then_some(s)
    });
    let cleared = &s_cleared["cleared"];
    let cleared_seq = num(&cleared["seq"]);
    let flow = &cleared["flow"];
    // The buyer paid for all admitted lots once, including unfilled lots.
    // Both the advertised rate and the settled leg must agree with spend change.
    assert!(env.shielded.on_l1());
    let rate = panzk_zkvm::solana_squared::flow_keeper::CLEARING_FEE;
    let due = buy_cap.spec.lot_qty.checked_mul(rate).unwrap();
    assert!(due > 0);
    assert_eq!(num(&s_pre["flowBuyLotFee"]), rate);
    assert_eq!(num(&flow["clearingFee"]), due);
    assert_eq!(num(&flow["settlerFee"]), due);
    assert_eq!(buyer_in.1.note.amount - buy_cap.amount - buy_change_note.amount, due);
    let tick = num(&flow["tick"]) as u8;
    let crossed_in = num(&flow["crossedIn"]);
    let crossed_out = num(&flow["crossedOut"]);
    assert!(
        crossed_in > 0 || crossed_out > 0,
        "unbalanced Flow orders must cross a non-zero residual into FissionedPool: {flow}"
    );
    assert_eq!(flow["ladder"], false, "venues proof room crosses residual against FissionedPool: {flow}");
    assert!(num(&flow["gave"]) > 0 && num(&flow["paid"]) > 0, "FissionedPool fill must be non-zero: {flow}");
    assert_ne!(num(&s_cleared["pool"]["lamports"]), pool_before_sol, "FissionedPool SOL reserve must move");
    assert_ne!(num(&s_cleared["pool"]["tokens"]), pool_before_tok, "FissionedPool token reserve must move");
    println!(
        "  [{:.1?}] unbalanced Flow cleared batch {} (buy_lots={}, sell_lots={}, crossed=[{}, {}]) and settled on L1 (l1_seq={})",
        begun.elapsed(),
        cleared_seq,
        buy_cap.spec.lot_qty,
        sell_cap.spec.lot_qty,
        crossed_in,
        crossed_out,
        n.see().seq
    );

    // Step 4: Verify ZERO K1 halt errors in EVERY node log and that every committee member serves the certified batch!
    for p in &n.of.processes {
        let log_path = n.of.dir.join("logs").join(format!("{}.log", p.name));
        let log = std::fs::read_to_string(&log_path).unwrap_or_default();
        assert!(
            !log.contains("venue witnesses do not fit the batch"),
            "{} hit K1 halt error in {}:\n{}",
            p.name,
            log_path.display(),
            log.lines().filter(|l| l.contains("venue witnesses")).collect::<Vec<_>>().join("\n")
        );
    }
    for member in 0..n.m().members.len() {
        let served = n.served(member, cleared_seq);
        assert_eq!(served.header.seq, cleared_seq);
        assert!(
            served.cert.signatures.len() >= 3,
            "member {member} served batch {cleared_seq} with only {} sigs",
            served.cert.signatures.len()
        );
    }

    // Re-check wallet-wasm reader & /light/notes AFTER Flow clearing (now with cleared.flow.proofMode & sealed payout memos).
    check_wallet_reader(&n, &network, &pins, 2);
    check_light_notes(&n, &env);

    // Step 5: Self-settle if deferred clearing (!on_l1), verify BOTH output notes for buyer & seller,
    // renew a payout note, and unshield/exit a note to L1!
    let mut s_post = s_cleared;
    if !env.shielded.on_l1() {
        use solana_squared_node::flow_claim::{cleared_at, escrow_of, settlement};
        let scope = amm::scope(&n.inst, &env.notes);
        for (cap, body) in [(&buy_cap, &buy_body), (&sell_cap, &sell_body)] {
            let clear = cleared_at(&s_post, &escrow_of(&env, cap)).expect("cleared escrow waits for self-settlement");
            let settle_body = settlement(&env, &scope, cap, &body["payout"], &clear, n.m().bin_profile()).unwrap();
            n.post("/flow-settle", &settle_body).unwrap();
            assert!(
                n.post("/flow-settle", &settle_body).is_err(),
                "duplicate FlowSelfSettle must be refused"
            );
            let batches = num(&n.get("/state")["batches"]);
            s_post = wait_settled(&n, batches);
        }
    }

    let (buyer_after, tree_after) = buyer.find(&s_post);
    let (seller_after, _) = seller.find(&s_post);
    assert!(
        buyer_after.iter().any(|m| m.1.note.commitment() == buy_change_note.commitment()),
        "buyer change note must be present"
    );
    // Reconstruct the exact settled FlowClear (handling marginal rationing when tick hits a limit tick)
    // and verify ALL FOUR payout/refund notes (commitments + exact amounts) for both buyer and seller!
    let clear_price = ladder.price(tick).expect("valid clearing tick price");
    assert!((50..=80).contains(&tick), "expected clearing tick in [50, 80], got {tick}");
    let (buy_lots, sell_lots) = (buy_cap.spec.lot_qty, sell_cap.spec.lot_qty);
    let total_buy_grains = if tick < 80 { buy_lots * 256 } else { sell_lots * 256 + crossed_in };
    let total_sell_grains = if tick > 50 { sell_lots * 256 } else { buy_lots * 256 + crossed_out };
    assert_eq!(total_buy_grains % buy_lots, 0, "buy grains divisible by buy_lots");
    assert_eq!(total_sell_grains % sell_lots, 0, "sell grains divisible by sell_lots");
    let clear = FlowClear {
        tick,
        price: clear_price,
        size: ladder.size,
        k_buy: total_buy_grains / buy_lots,
        k_sell: total_sell_grains / sell_lots,
    };
    let (money_id, goods_id) = (amm::note_asset(NATIVE), amm::note_asset(usd));
    let expected_buy = buy_cap.mint(&clear, &money_id, &goods_id).expect("expected buyer FlowClear mint");
    let expected_sell = sell_cap.mint(&clear, &money_id, &goods_id).expect("expected seller FlowClear mint");

    let buyer_new: Vec<_> = buyer_after.iter().filter(|m| !buyer_pre_cms.contains(&m.1.note.commitment())).copied().collect();
    let seller_new: Vec<_> = seller_after.iter().filter(|m| !seller_pre_cms.contains(&m.1.note.commitment())).copied().collect();
    let find_exact = |notes: &[(u32, Owned)], want: &DrgPool5Note, label: &str| -> (u32, Owned) {
        let found = notes
            .iter()
            .find(|m| m.1.note.commitment() == want.commitment())
            .copied()
            .unwrap_or_else(|| panic!("{label}: missing expected commitment {} in {} new notes", hex::encode(want.commitment()), notes.len()));
        assert_eq!(found.1.note.amount, want.amount, "{label}: amount mismatch");
        found
    };
    let buyer_goods = find_exact(&buyer_new, &expected_buy.goods, "buyer goods payout");
    if expected_buy.money.amount > 0 {
        let _ = find_exact(&buyer_new, &expected_buy.money, "buyer SOL price-improvement refund");
    }
    let seller_sol = find_exact(&seller_new, &expected_sell.money, "seller SOL payout");
    if expected_sell.goods.amount > 0 {
        let _ = find_exact(&seller_new, &expected_sell.goods, "seller goods refund");
    }
    assert!(buyer_goods.1.note.amount > 0 && seller_sol.1.note.amount > 0);
    println!(
        "  [{:.1?}] verified exact FlowClear payout notes (tick={}, k_buy={}, k_sell={}, buyer_goods={}, buyer_sol_refund={}, seller_sol={}, seller_goods_refund={})",
        begun.elapsed(),
        clear.tick,
        clear.k_buy,
        clear.k_sell,
        buyer_goods.1.note.amount,
        expected_buy.money.amount,
        seller_sol.1.note.amount,
        expected_sell.goods.amount,
    );

    // Spend/renew buyer's newly received goods payout note and settle on L1.
    let inst_scope = amm::scope(&n.inst, &env.notes);
    let profile = n.m().bin_profile();
    let (renewed_note, renewed_rec) = amm::pay_to(&buyer.payee(5), usd, buyer_goods.1.note.amount, &[0x81; 32]).unwrap();
    let (none, rest) = amm::pay_to(&buyer.payee(5), usd, 0, &[0x82; 32]).unwrap();
    let renew_made = renew_notes(&buyer_goods.1, buyer_goods.1.note.amount, (renewed_note.owner_root, renewed_note.salt), (none.owner_root, none.salt)).unwrap();
    let renew_spend = Spending::new(inst_scope, renew_binding(&inst_scope), &buyer_goods.1, buyer_goods.0, &tree_after, renew_made, 0)
        .unwrap()
        .prove_for(profile, [0x83; 32], env.shielded.on_l1())
        .unwrap();
    n.post("/renew", &json!({ "spend": hex::encode(renew_spend.to_bytes()), "kept": record(&renewed_rec), "rest": record(&rest) })).unwrap();
    let renew_batches = num(&n.get("/state")["batches"]);
    let s_renewed = wait_settled(&n, renew_batches);
    let (buyer_after_renew, tree_exit) = buyer.find(&s_renewed);
    assert!(
        buyer_after_renew.iter().any(|m| m.1.note.commitment() == renewed_note.commitment()),
        "renewed goods note must appear in settled state"
    );

    // Unshield/exit 30_000_000 lamports from buyer's unspent SOL change note to a fresh L1 Solana address.
    let exit_note = buyer_after_renew
        .iter()
        .find(|m| m.1.note.commitment() == buy_change_note.commitment())
        .copied()
        .expect("buyer unspent SOL change note for exit");
    let (exit_dest, exit_lamports) = (addr(&user(0x95)), 30_000_000u64);
    n.l1.airdrop_rpc(&exit_dest, RENT).unwrap();
    let was = n.balances(&[exit_dest]);
    let left_amt = exit_note.1.note.amount - exit_lamports - FEE;
    let (exit_change_note, exit_change_rec) = amm::pay_to(&buyer.payee(6), NATIVE, left_amt, &[0x91; 32]).unwrap();
    let exit_made = exit_notes(&exit_note.1, exit_lamports + FEE, (exit_change_note.owner_root, exit_change_note.salt)).unwrap();
    let exit_spend = Spending::new(
        inst_scope,
        exit_binding(&inst_scope, &key_of(&exit_dest), exit_lamports, FEE),
        &exit_note.1,
        exit_note.0,
        &tree_exit,
        exit_made,
        exit_lamports + FEE,
    )
    .unwrap()
    .prove_for(profile, [0x92; 32], env.shielded.on_l1())
    .unwrap();
    let exit_reply = n
        .post(
            "/exit",
            &json!({
                "to": hex::encode(exit_dest),
                "lamports": exit_lamports.to_string(),
                "fee": FEE.to_string(),
                "spend": hex::encode(exit_spend.to_bytes()),
                "change": record(&exit_change_rec),
            }),
        )
        .unwrap();
    assert_eq!(num(&exit_reply["lamports"]), exit_lamports);
    let after_exit_batches = num(&n.get("/state")["batches"]);
    wait_settled(&n, after_exit_batches);

    // Locate the exact batch carrying our exit (immune to interleaved Samasika idle batches) and claim/verify payout on L1.
    let exit_seq = (0..after_exit_batches)
        .rev()
        .find(|&seq| {
            let s = n.served(0, seq);
            flows_of(&s.data).is_some_and(|(_, xs)| xs.iter().any(|x| x.recipient == exit_dest && x.amount == exit_lamports))
        })
        .expect("exit batch found in published data");
    n.paid_out(exit_seq, &[(exit_dest, exit_lamports)], &was);
    assert_eq!(n.balances(&[exit_dest]), [was[0] + exit_lamports], "L1 balance must increase by exited lamports");
    assert!(!n.see().frozen);
    assert_eq!(n.status()["settled_by"], "proof");
    println!(
        "  [{:.1?}] GREEN: multi-producer venues proof E2E complete (exit batch {}, l1_seq={})",
        begun.elapsed(),
        exit_seq,
        n.see().seq
    );
}

/// Negative & positive control test on a real LiteSVM `venues`-room proof-settled vault:
/// 1. Skipping the ZK proof (a valid 3-of-4 certificate and seven accounts) MUST fail on L1.
/// 2. Corrupting the real `venues` ZK proof (1-bit flip) or passing an empty proof MUST fail on L1.
/// 3. Submitting the exact same batch with the intact `venues` ZK proof MUST succeed and advance L1.
#[test]
fn venues_room_l1_refuses_skipped_or_corrupted_proof() {
    let dir = tempfile::Builder::new().prefix("solana-squared-venues-neg-").tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        execution: L1ExecutionKind::in_room("venues"),
        pool: false,
        max_seqs: 4,
        max_rounds: 1,
        ticket_bits: 1,
        slot_len: 1,
        ..KeygenOptions::new(dir.path())
    })
    .unwrap();
    let manifest = &made.manifest;
    let program = std::fs::read(vault_program()).unwrap();
    let l1 = bootstrap_l1(manifest, &program, &made.keys_dir).unwrap();
    l1.warp_slots(manifest.slot_len).unwrap();

    let mut env = Env::new(manifest, None, &dir.path().join("env")).unwrap();
    let genesis = DeskState::genesis(&env, manifest).unwrap();
    let stranger_keys = StepKeys::new([0x4c; 32]);
    let item = MempoolAction::CreateAccount {
        vk: stranger_keys.vk(),
        commitment: COMMITMENT,
        number: 0,
        signer_pubkey_hex: None,
    };
    let public = PublicPart {
        slot: genesis.tip.slot + 1,
        inbox: genesis.ledger.inbox,
        deposits: vec![],
        items: vec![item.into()],
        prices: [1, 1, 1_000],
        ..PublicPart::default()
    };
    let assembled = assemble(&mut env, &genesis, &public, &[], true).unwrap();
    let committee: Vec<SigningKey> = (0..4)
        .map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap())
        .collect();
    let msg = cert_message(&assembled.header.digest(&HostKeccak256));
    let cert = Certificate {
        members: committee.iter().map(addr).collect(),
        stakes: vec![],
        signatures: [0usize, 1, 2].into_iter().map(|i| (i as u32, committee[i].sign(&msg).to_bytes())).collect(),
    };

    let L1ExecutionKind::L1ZkProof { room, .. } = &manifest.execution;
    let ProverOutput::L1TransparentSpan { proof_words, .. } = execute_prover_job(
        &ProverJob::L1TransparentSpan {
            job_id: 1,
            first_seq: 0,
            last_seq: 0,
            room_name: room.clone(),
            tape_wire_hex: hex::encode(encode_proving_tape(&assembled.tape)),
        },
        manifest.bin_profile(),
        0,
        false,
    )
    .expect("venues room proof generation") else {
        unreachable!()
    };
    let vk_words = read_words_file(&dir.path().join("l1-key.words"));
    let book_words = read_words_file(&dir.path().join("l1-circuits.words"));
    let shown = L1Shown::of(&env, &assembled.tape.claims, &assembled.proofs).unwrap();

    let before = l1.observe_vault().unwrap();
    assert_eq!(before.seq, 0);
    assert_eq!(before.state, assembled.header.prev_state);

    // Negative #1: skipping the proof (valid 3-of-4 committee cert alone) MUST be refused by L1.
    // Send the former seven-account instruction directly. The node has no such action.
    {
        use dsig_solana_wire::bridge_vault::{BATCH_SEED, DEPOSIT_SEED, SETTLE};
        use solana_address::Address as Pubkey;
        use solana_instruction::{AccountMeta, Instruction as L1Instruction};
        use solana_keypair::Keypair;
        use solana_signer::Signer as _;
        use solana_squared_node::config::load_secret_32;
        use solana_squared_node::l1::{L1Rpc as _, Unlanded};
        let reads = |address| AccountMeta::new_readonly(address, false);
        let h = &assembled.header;
        let payer = Keypair::new_from_array(load_secret_32(made.keys_dir.join("payer.key")).unwrap());
        let vault = Pubkey::new_from_array(h.instance);
        let program_id = Pubkey::new_from_array(l1.program_id);
        let record = |seed: &[u8], i: u64| Pubkey::find_program_address(&[seed, vault.as_ref(), &i.to_le_bytes()], &program_id).0;
        let system = Pubkey::default();
        let last = if h.inbox == 0 { system } else { record(DEPOSIT_SEED, h.inbox - 1) };
        let signed = cert.signatures.iter().map(|(i, sig)| (cert.members[*i as usize], *sig, msg.to_vec())).collect::<Vec<_>>();
        let signature = solana_squared_node::l1::ed25519_ix(&signed).unwrap();
        let ix = L1Instruction {
            program_id,
            accounts: vec![
                AccountMeta::new(payer.pubkey(), true), AccountMeta::new(vault, false), AccountMeta::new(record(BATCH_SEED, h.seq), false),
                reads(last), reads(record(DEPOSIT_SEED, h.inbox)), reads(Pubkey::from_str_const("Sysvar1nstructions1111111111111111111111111")), reads(system),
            ],
            data: [&[SETTLE][..], &h.to_bytes(), &[0], cert.members.as_flattened()].concat(),
        };
        // The full roster and three signatures exceed the legacy packet limit.
        // Use the same transaction version as a proof settlement of this size.
        use solana_message::{VersionedMessage, v1};
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(1_400_000).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&payer.pubkey(), &[signature, ix], l1.rpc.latest_blockhash().unwrap(), config).unwrap();
        let tx = solana_transaction::versioned::VersionedTransaction::try_new(VersionedMessage::V1(m), &[&payer]).unwrap();
        let answer = l1.rpc.submit(&tx);
        assert!(matches!(&answer, Err(Unlanded::Refused(e)) if e.contains("InvalidInstructionData")), "{answer:?}");
    }
    assert_eq!(l1.observe_vault().unwrap().seq, 0);
    assert_eq!(l1.observe_vault().unwrap().state, assembled.header.prev_state);

    // Negative #2: corrupting the real venues ZK proof (flipping 1 bit in proof_words) MUST fail L1 settlement.
    let mut bent = proof_words.clone();
    let mid = bent.len() / 2;
    bent[mid] ^= 1;
    let corrupted = l1.execute_action(&L1Action::SettleTrustlessProof {
        header: assembled.header,
        cert: cert.clone().into(),
        between: vec![],
        vk_words: vk_words.clone(),
        book_words: book_words.clone(),
        proof_words: bent,
        deposits: assembled.tape.deposits.clone(),
        exits: assembled.tape.exits.clone(),
        shown: shown.clone(),
        keep: false,
    });
    assert!(corrupted.is_err(), "corrupted venues ZK proof MUST fail L1 settlement");
    let _ = l1.execute_action(&L1Action::Tidy);
    assert_eq!(l1.observe_vault().unwrap().seq, 0);
    assert_eq!(l1.observe_vault().unwrap().state, assembled.header.prev_state);

    // Negative #3: empty proof MUST fail L1 settlement.
    let empty = l1.execute_action(&L1Action::SettleTrustlessProof {
        header: assembled.header,
        cert: cert.clone().into(),
        between: vec![],
        vk_words: vk_words.clone(),
        book_words: book_words.clone(),
        proof_words: vec![],
        deposits: assembled.tape.deposits.clone(),
        exits: assembled.tape.exits.clone(),
        shown: shown.clone(),
        keep: false,
    });
    assert!(empty.is_err(), "empty venues ZK proof MUST fail L1 settlement");
    let _ = l1.execute_action(&L1Action::Tidy);
    assert_eq!(l1.observe_vault().unwrap().seq, 0);

    // Positive control: the exact same batch with intact `proof_words` settles cleanly on L1!
    l1.execute_action(&L1Action::SettleTrustlessProof {
        header: assembled.header,
        cert: cert.into(),
        between: vec![],
        vk_words,
        book_words,
        proof_words,
        deposits: assembled.tape.deposits.clone(),
        exits: assembled.tape.exits.clone(),
        shown,
        keep: false,
    })
    .expect("intact venues ZK proof must settle on L1");
    let after = l1.observe_vault().unwrap();
    assert_eq!(after.seq, 1);
    assert_eq!(after.state, assembled.header.post_state);
}
