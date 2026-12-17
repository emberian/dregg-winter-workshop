// SPDX-License-Identifier: AGPL-3.0-or-later
//! The paid market journey settled on a Pool5 pool on chain, as separate `market-node`
//! processes against the compiled core program and verifier in an in-process VM, reached only
//! through its JSON-RPC endpoint (`full_system/rpc_bridge.rs`). The network description selects
//! `market.ledger = {"solana_pool5": {}}`: the pool, its scope, its asset (native SOL) and the
//! clock are the chain's, and no role writes or reads a shared ledger directory.
//!
//! 1. **Deployment.** The protocol config, one bonded operator whose `OperatorNodeIdentity` pins
//!    the receipt key of its offer directory's `worker.key`, both depth-12 keys and the pool.
//! 2. **Two purchases.** The operator listens on iroh with no funding peer. Each buyer order
//!    deposits its channel from the buyer's own account (opcode 97), from its own wallet secret,
//!    and the operator admits the lease by reading the pool, its vault and the channel's nullifier.
//!    The buyer pays 3 ticks of 3 lamports and replays every signed step.
//! 3. **Retained earnings.** After each purchase the worker collects its 3 ticks into the pool
//!    under a retained exit ticket (`118`), approved by the operator's receipt key and paid by
//!    its account. The channel's nullifier frees the operator for the next order.
//!    Between the two, a third order is funded and never served; once the
//!    slot passes its channel's expiry the buyer refunds it (`102` in refund
//!    mode), and the operator's unactivated hold has lapsed.
//! 4. **Onward purchase.** The first ticket's release (`119`) pays a seller 5 of the 9 lamports
//!    under a buyer's spending grant capped at 6, which the operator's purchase book admits; one
//!    past the cap is refused and signs nothing.
//! 5. **Withdrawal.** The second ticket's release pays all 9 lamports out of the pool's vault to a
//!    Solana account.
#![cfg(unix)]

#[path = "fi_journey.rs"]
mod fi_journey;
#[path = "full_system/pool5_deployment.rs"]
mod pool5_deployment;
#[path = "full_system/rpc_bridge.rs"]
mod rpc_bridge;

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::time::Duration;

use dreggference_node::market_authority::{pin, present, spend_grant, Purchase};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::coreceipt_flash::{pool5_asset_vault_pda, pool5_nullifier_pda};
use dreggference_sdk::pool5_ledger::{outstanding_tickets, pool5_ledger_pda};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::service_offer::authority::host_id;
use fi_journey::{base, field, grant_tool, last_word, text, wait_file, wait_within, Held, NODE};
use pool5_deployment::{deploy, Deployed, SOL};
use rpc_bridge::GENESIS;
use serde_json::{json, Value};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

const PRICE: u64 = 3;
const TICKS: u64 = 3;
const NOW_UNIX_S: u64 = 1_800_000_000;

fn private(path: &Path, bytes: &[u8]) {
    fs::write(path, bytes).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
}

fn keypair_file(path: &Path, key: &Keypair) {
    private(path, &serde_json::to_vec(&key.to_bytes().to_vec()).unwrap());
}

struct Roles {
    description: PathBuf,
    env: Vec<(&'static str, String)>,
    /// The operator's log, shown when a command fails.
    log: PathBuf,
}

impl Roles {
    fn run(&self, args: &[&str], extra: &[(&str, &Path)]) -> (Value, String) {
        let mut command = base(NODE);
        command
            .args(args)
            .env("DREGG_NETWORK", &self.description)
            .envs(self.env.iter().map(|(k, v)| (*k, v.as_str())));
        for (k, v) in extra {
            command.env(k, v);
        }
        let mut child = command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let (mut out, mut err) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
        let reader = std::thread::spawn(move || {
            let mut s = String::new();
            std::io::Read::read_to_string(&mut out, &mut s).unwrap();
            s
        });
        let errors = std::thread::spawn(move || {
            let mut s = String::new();
            let _ = std::io::Read::read_to_string(&mut err, &mut s);
            s
        });
        let status = wait_within(&mut child, Duration::from_secs(1800), args[0]);
        let (stdout, stderr) = (reader.join().unwrap(), errors.join().unwrap());
        assert!(
            status.success(),
            "market-node {} failed: {stderr}\noperator log:\n{}",
            args.join(" "),
            fs::read_to_string(&self.log).unwrap_or_default()
        );
        let value = serde_json::from_str(stdout.trim()).unwrap_or(Value::Null);
        (value, stderr)
    }
}

fn buyer_command(roles: &Roles, args: &[&str]) -> std::process::Command {
    let mut command = base(NODE);
    command
        .args(args)
        .env("DREGG_NETWORK", &roles.description)
        .envs(roles.env.iter().map(|(k, v)| (*k, v.as_str())));
    command
}

/// The channel expiry an order's grant commits to.
fn expiry_of(order: &Path) -> u64 {
    let grant: Value = serde_json::from_slice(&fs::read(order.join("grant.json")).unwrap()).unwrap();
    grant["request"]["expiry_slot"].as_str().unwrap().parse().unwrap()
}

fn lamports(d: &Deployed, at: &Address) -> u64 {
    d.rpc.lock().chain.svm.get_account(at).map_or(0, |a| a.lamports)
}

fn tickets(d: &Deployed) -> u32 {
    let ledger = d.rpc.lock().chain.svm.get_account(&pool5_ledger_pda(&d.program, &d.pool_id));
    outstanding_tickets(ledger.as_ref().map(|a| a.data.as_slice())).unwrap()
}

#[test]
#[ignore = "depth-12 proofs: two retained collections, a refund and three ticket releases"]
fn market_settles_on_pool5_deposit_retain_onward_and_withdraw() {
    let tmp = tempfile::tempdir().unwrap();
    let run = tmp.path().canonicalize().unwrap().join("run");
    let offer = run.join("offer");
    fs::create_dir_all(&offer).unwrap();
    let local: Value =
        serde_json::from_slice(&fs::read(fi_journey::LOCAL).unwrap()).unwrap();
    let seed = local["market"]["model"]["synthetic"]["seed"].as_u64().unwrap();

    // The serving root and the operator's worker key, made before the deployment pins it.
    let root = run.join("serve-root.key");
    fs::write(&root, [0x52; 32]).unwrap();
    let serve_root = field(&grant_tool(&["show", "--key", text(&root)]), "pin");
    let worker_key = offer.join("worker.key");
    grant_tool(&["worker-key", "--out", text(&worker_key)]);
    let worker_seed: [u8; 57] = fs::read(&worker_key).unwrap().try_into().unwrap();

    // 1. Deployment.
    let buyer_payer = Keypair::new();
    let withdraw_to = Keypair::new();
    let d = deploy(worker_seed, [0x61; 32], |chain, _| {
        use dreggference_node::chain::ChainClient;
        chain.request_airdrop(&buyer_payer.pubkey(), 10 * SOL).unwrap();
        chain.request_airdrop(&withdraw_to.pubkey(), SOL).unwrap();
    });
    let expires = (NOW_UNIX_S + 365 * 86_400).to_string();
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
    assert!(now < NOW_UNIX_S + 365 * 86_400, "the serving grant outlives the test");
    grant_tool(&[
        "serve", "--root-key", text(&root), "--worker-key", text(&worker_key), "--program",
        &hex::encode(d.program.to_bytes()), "--genesis", &hex::encode(GENESIS), "--model-id", "1", "--expires",
        &expires, "--out", text(&offer.join("serve.grant")),
    ]);
    let terms = json!({
        "operator": hex::encode(d.operator.pubkey().to_bytes()), "model_id": 1,
        "model_root": "04".repeat(32), "model_sha256": "05".repeat(32),
    });
    fs::write(offer.join("offer.json"), serde_json::to_vec(&terms).unwrap()).unwrap();
    for (name, value) in [("buyer.prf", [0x42; 32]), ("worker.prf", [0x43; 32])] {
        let mut secret = value;
        secret[31] = 7;
        private(&run.join(name), &secret);
    }
    keypair_file(&run.join("buyer.json"), &buyer_payer);
    keypair_file(&run.join("operator.json"), &d.operator);
    let description = run.join("network.json");
    let network = json!({
        "schema": "dreggfi-network/1",
        "network": "pool5-test",
        "solana": {
            "rpc": d.rpc.url(),
            "genesis": Address::new_from_array(GENESIS).to_string(),
            "program": d.program.to_string(),
            "verifier": d.verifier.to_string(),
            "pool_id": hex::encode(d.pool_id),
            "payword_vk": d.payword_vk.to_string(),
            "spend_vk": d.spend_vk.to_string(),
        },
        "authority": { "serve_root": serve_root },
        "market": {
            "ledger": { "solana_pool5": {} },
            "clock": { "solana": { "refresh_ms": 100 } },
            "schedule": { "activation_slots": 1, "slots_per_tick": 1, "horizon_slots": 480, "skew_slots": 0 },
            "roster": { "file": text(&run.join("directory")) },
            "model": { "synthetic": { "seed": seed } },
        },
    });
    fs::write(&description, serde_json::to_vec_pretty(&network).unwrap()).unwrap();

    // 2. The operator serves two jobs with no funding peer.
    let state = run.join("operator");
    let operator_env = Roles {
        description: description.clone(),
        log: run.join("operator.log"),
        env: vec![
            ("DREGG_LISTEN", "127.0.0.1:0".into()),
            ("DREGG_OPERATOR_OFFER", text(&offer).into()),
            ("DREGG_WORKER_PRF", text(&run.join("worker.prf")).into()),
            ("DREGG_OPERATOR_PAYER", text(&run.join("operator.json")).into()),
        ],
    };
    let mut operator = {
        let mut command = base(NODE);
        command
            .args(["operator", "-", text(&state), "-", &PRICE.to_string(), "4", "2"])
            .env("DREGG_NETWORK", &description)
            .envs(operator_env.env.iter().map(|(k, v)| (*k, v.as_str())))
            .stdout(Stdio::null())
            .stderr(fs::File::create(run.join("operator.log")).unwrap());
        Held(command.spawn().unwrap())
    };
    wait_file(&state.join("provider"), &mut operator.0, Duration::from_secs(300));
    fs::write(run.join("directory"), fs::read(state.join("provider")).unwrap()).unwrap();
    let operator_log = || fs::read_to_string(run.join("operator.log")).unwrap_or_default();

    let buyer = Roles {
        description: description.clone(),
        log: run.join("operator.log"),
        env: vec![
            ("DREGG_BUYER_PRF", text(&run.join("buyer.prf")).into()),
            ("DREGG_BUYER_PAYER", text(&run.join("buyer.json")).into()),
        ],
    };
    let vault = pool5_asset_vault_pda(&d.program, &d.pool_id, &NATIVE_SOL_MINT).0;
    let mut leaves = Vec::new();
    for order in ["first", "second"] {
        let funds = lamports(&d, &buyer_payer.pubkey());
        let held = lamports(&d, &vault);
        let order_dir = run.join(order);
        let (result, log) = buyer.run(
            &["buy", "-", text(&order_dir), "3,4", &TICKS.to_string(), &TICKS.to_string(), "4", "12", "-"],
            &[],
        );
        assert_eq!(result["funding"], "pool5_deposit", "{result}\noperator:\n{}", operator_log());
        assert_eq!(result["tokens"].as_array().unwrap().len(), TICKS as usize, "{result}");
        let leaf = last_word(&log, "Channel leaf");
        // The deposit moved the reservation into the vault, from the buyer's
        // account; the first one also paid the vault's rent.
        let added = lamports(&d, &vault) - held;
        assert!(if held == 0 { added > PRICE * TICKS } else { added == PRICE * TICKS }, "{added}");
        assert!(funds - lamports(&d, &buyer_payer.pubkey()) >= PRICE * TICKS);
        assert!(order_dir.join("deposit.signature").exists() && order_dir.join("grant.json").exists());

        // 3. The worker keeps its earnings under a retained exit ticket.
        let (retained, _) = operator_env.run(&["retain", text(&state), &leaf], &[]);
        assert_eq!(retained["amount"], PRICE * TICKS, "{retained}");
        assert_eq!(retained["ticks"], TICKS, "{retained}");
        leaves.push(leaf);
        if order == "first" {
            // An order funded but never served is refunded once its channel
            // expires: the whole reservation returns to the buyer's wallet as
            // a shielded note, and the operator's unactivated hold lapses.
            let unserved = run.join("unserved");
            buyer.run(
                &["prepare-buy", "-", text(&unserved), "3,4", &TICKS.to_string(), &TICKS.to_string(), "4", "12", "-"],
                &[],
            );
            let early = buyer_command(&buyer, &["refund", text(&unserved)]).output().unwrap();
            assert!(!early.status.success(), "a live channel is not refunded");
            let expiry = expiry_of(&unserved);
            d.rpc.lock().chain.warp_to_slot(expiry + 1);
            let (refunded, _) = buyer.run(&["refund", text(&unserved)], &[]);
            assert_eq!(refunded["refunded"], PRICE * TICKS, "{refunded}");
        }
    }
    assert_eq!(tickets(&d), 2);
    let status = wait_within(&mut operator.0, Duration::from_secs(120), "operator after two jobs");
    assert!(status.success(), "operator: {}", operator_log());
    let grant_json: Value =
        serde_json::from_slice(&fs::read(run.join("first/grant.json")).unwrap()).unwrap();
    assert_eq!(grant_json["request"]["amount"], (PRICE * TICKS).to_string());

    // 4. The first ticket buys onward under a buyer's spending grant capped at 6.
    let principal = ReceiptPqKey::from_xi(&[0x71; 32]);
    let agent = ReceiptPqKey::from_xi(&[0x72; 32]);
    let host = host_id(&d.program.to_bytes(), &GENESIS);
    let grant = spend_grant(&principal, &host, agent.pk(), Some(7), 6, NOW_UNIX_S + 600).unwrap();
    let onward = |amount: u64, file: &Path| {
        let purchase = Purchase { offer: [0x33; 32], model_id: 7, order: [0x34; 32], amount };
        let tag = present(&agent, &grant, &host, &purchase).unwrap();
        let body = json!({
            "seller": hex::encode([0x5E; 32]), "amount": amount, "buyer": hex::encode(pin(principal.pk())),
            "agent": hex::encode(agent.pk()), "grant": hex::encode(grant.to_bytes()), "offer": hex::encode(purchase.offer),
            "model_id": 7, "order": hex::encode(purchase.order), "tag": hex::encode(tag), "now_unix_s": NOW_UNIX_S,
        });
        fs::write(file, serde_json::to_vec(&body).unwrap()).unwrap();
    };
    let over = run.join("onward-over.json");
    onward(7, &over);
    let mut refused = base(NODE);
    let refused = refused
        .args(["release", text(&state), &leaves[0], "onward", text(&over)])
        .env("DREGG_NETWORK", &description)
        .envs(operator_env.env.iter().map(|(k, v)| (*k, v.as_str())))
        .output()
        .unwrap();
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("refused"), "{}", String::from_utf8_lossy(&refused.stderr));
    assert_eq!(tickets(&d), 2, "a refused purchase releases nothing");
    let within = run.join("onward.json");
    onward(5, &within);
    let (bought, _) = operator_env.run(&["release", text(&state), &leaves[0], "onward", text(&within)], &[]);
    assert_eq!((bought["paid"].as_u64(), bought["change"].as_u64(), bought["cap_left"].as_u64()), (Some(5), Some(4), Some(1)), "{bought}");
    assert_eq!(tickets(&d), 1);

    // 5. The second ticket withdraws all 9 lamports to a Solana account.
    let before = (lamports(&d, &withdraw_to.pubkey()), lamports(&d, &vault));
    let (withdrawn, _) = operator_env.run(
        &["release", text(&state), &leaves[1], "withdraw", &withdraw_to.pubkey().to_string(), &(PRICE * TICKS).to_string()],
        &[],
    );
    assert_eq!(withdrawn["withdrawn"], PRICE * TICKS, "{withdrawn}");
    assert_eq!(lamports(&d, &withdraw_to.pubkey()) - before.0, PRICE * TICKS);
    assert_eq!(before.1 - lamports(&d, &vault), PRICE * TICKS);
    assert_eq!(tickets(&d), 0);
    // Each channel is closed by its collection.
    for order in ["first", "second"] {
        let grant: dreggference_node::inference_funding::wallet::Grant =
            serde_json::from_slice(&fs::read(run.join(order).join("grant.json")).unwrap()).unwrap();
        let terms = grant.request.terms(grant.opening.commitment).unwrap();
        let nf = dreggference_wire::pool5::pool5_nullifier(
            &terms.channel_key(&grant.request.channel_secret.0),
            &grant.opening.commitment.0,
            grant.opening.index,
            &d.scope,
        );
        assert!(lamports(&d, &pool5_nullifier_pda(&d.program, &d.pool_id, &nf).0) > 0);
    }
}
