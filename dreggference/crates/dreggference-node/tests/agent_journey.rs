// SPDX-License-Identifier: AGPL-3.0-or-later
//! A `CommonsMind` agent buys its thought from a named market operator as an open run, on the
//! local stack of `fi_journey.rs`, every role its own process.
//!
//! 1. **Principals and grants.** The network's serving root grants the operator `SERVE` on model
//!    1 (`fi_journey::provision`); the operator's bids are `DRGOFFR1` offers signed by its
//!    worker key, and the buyer takes one only with that grant. `market-grant key` makes the
//!    buyer's and the agent's principal keys. The buyer grants its agent `PURCHASE` on model 1
//!    (whose weights the agent's constitution pins), at most 9 quote units in all, with
//!    `market-grant spend`; it also issues a second grant capped at 8.
//! 2. **The episode.** Mail arrives with its gas, the host seals it and reads a beacon. The
//!    keeper derives the episode (canonical prompt, beacon seed, prompt tokens) and the order to
//!    place: the lease every receipt must name and both draw nonces of each of two steps.
//! 3. **Funding.** `prepare-buy` funds a 3-tick lease of 9 units for the episode's prompt from
//!    the operator the roster pins.
//! 4. **Over the cap.** The keeper's order under the 8-unit grant (`DREGG_OPEN_RUN`): the
//!    operator admits the purchase with `PurchaseBook::admit` before it opens a job, refuses 9
//!    against a cap of 8, and the buyer gets no token.
//! 5. **The thought.** The same order under the 9-unit grant: the operator admits it, its worker
//!    commits to the server nonces the episode fixed and signs one receipt per token under the
//!    episode's lease, and the buyer verifies each step with its own weights before paying.
//! 6. **Back into the episode.** The keeper reads the order's receipts
//!    ([`BoughtThought::from_order`]), checks them against the episode, and the host, holding
//!    the weights, recomputes them and accepts the step: the bought tokens are now the end of
//!    the agent's cortex. The receipts are byte for byte the ones the operator's key signs for
//!    the episode in process. The operator's book holds 9 spent under the grant, none under
//!    the refused one.
//!
//! `agent_buys_its_thought_behind_a_relay` runs the same journey with every endpoint reachable
//! only through number 0's public relays (`DREGG_REACH`, as `fi_journey_relay.rs`).
//!
//! `agent_buys_its_thought_on_pool5` runs it on a Pool5 pool on chain (the compiled programs in
//! an in-process VM behind its JSON-RPC endpoint, as `market_pool5.rs`), where the agent pays
//! from its own notes: the buyer deposits a note to itself (`97`) and pays the agent exactly
//! the grant's cap of 9 by a private spend (`98`); the agent's order funds its channel by
//! spending that note (`98`), with its own wallet as the buyer's (`DREGG_BUYER_PRF`,
//! `DREGG_BUYER_NOTE`). The operator listens on iroh with no funding peer and admits the lease
//! by reading the pool.
//!
//! `agent_buys_its_thought_on_a_deployment` runs the buyer's side of the Pool5 journey against a
//! deployment that is already up and an operator that runs elsewhere: `AGENT_NETWORK` is the
//! network description (a Pool5 market with the synthetic model; with a registry roster the
//! buyer finds the operator by its on-chain endpoint record), `AGENT_RUN` a directory whose
//! `wallets/` holds `principal.prf`, `principal.json`, `agent.prf` and `agent.json` (owner-only
//! wallet secrets and funded fee accounts), and `AGENT_OPERATOR_PK` the operator's receipt key
//! (`market-grant show --worker-key`), which the agent's host admits receipts under. The order,
//! its receipts and every command's output (`logs/`) stay in `AGENT_RUN`. The operator's log
//! and purchase book are on its own host.
#![cfg(unix)]

#[path = "fi_journey.rs"]
mod fi_journey;
#[path = "full_system/pool5_deployment.rs"]
mod pool5_deployment;
#[path = "relay/mod.rs"]
mod relay;
#[path = "full_system/rpc_bridge.rs"]
mod rpc_bridge;

use dregg_authmesh::GrantRecord;
use dreggference_node::{
    market_authority::PurchaseBook,
    open_agent::{
        floor_page, keeper::OpenRunFile, BoughtThought, OpenAgent, OpenHost, OpenModel,
        OpenWorker,
    },
    paid_service::PaidModel,
    receipt_pq::ReceiptPqKey,
};
use dreggference_wire::tab_voucher::vault::UserVault;
use fi_journey::{base, field, grant_tool, provision, text, wait_file, Held, Role, Stack, LOCAL, NODE};
use panzk_zkvm::{
    bushel_host::PrincipalId,
    commons_mind::{
        constitution_digest, sealed_inbox_root, CognitionSubstrate, CommonsMindSpec,
        CommonsMindState, ConstitutionMode, HostInboxAnchor, KeylessVaultTreasury,
        NotaryAccessStructure, VerifiedBeacon, WakeupKind,
    },
    prefix_umem::{BitPrefix, PrefixRadixUmem, UmemRegionSlot},
};
use panzk_zktls::threshold_notary::NotaryCommittee;
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::Path, time::Duration};

const BOND: [u8; 32] = [0x99; 32];
const KEEPER: PrincipalId = 777;
const THOUGHT: usize = 2;

/// An agent whose constitution pins `weights` at temperature 1.0, with 1000 in its keyless
/// vault, as `open_agent`'s own tests make it.
fn genesis(weights: &OpenModel, constitution: &[u32], cortex: &[u32]) -> OpenAgent {
    let (settle, owner, nonce) = ([0xA1; 32], [0xB2; 32], [0xC3; 32]);
    let spec = CommonsMindSpec {
        bushel_id: 9,
        instance_id: 1,
        constitution_digest: constitution_digest(constitution),
        constitution_mode: ConstitutionMode::Immutable,
        initial_substrate: CognitionSubstrate::OpenWeights,
        floor_prefix: BitPrefix::from_bits([false]),
        extension_prefix: BitPrefix::from_bits([true]),
        max_epoch_spend: 9,
        floor_reserve: 990,
        min_mail_gas: 1,
        dormancy_eras: 8,
        min_lease_bond: 10,
        notary_committee: NotaryCommittee::new(2, vec![[1; 50], [2; 50], [3; 50]]).unwrap(),
        frontier_access: NotaryAccessStructure::TeeAndCommittee {
            min_tees_of_m: (2, 3),
            committee_t_of_n: (2, 3),
        },
        successor_reaffirmations_k: 3,
        deprecation_window_eras: 2,
        min_worker_bond: 100,
        treasury: KeylessVaultTreasury {
            settle_dom: settle,
            vault_owner_pda: owner,
            vault_nonce: nonce,
            asset_mint: [0; 32],
            asset_decimals: 9,
        },
        open_weights: weights.pin(65_536, 3, 6),
        tool_plan: None,
    };
    spec.validate().unwrap();
    let vault = UserVault::opened(owner, nonce, [0; 32], 9, settle, 1000, [0, 0]).unwrap();
    let tree = PrefixRadixUmem::branch(
        floor_page(cortex, 10),
        PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
            carrier_digest: [0x22; 50],
        }),
    );
    OpenAgent {
        state: CommonsMindState::new(&spec, tree.root(), 0, vault.free_balance, 0),
        spec,
        vault,
        tree,
        constitution: constitution.to_vec(),
        cortex: cortex.to_vec(),
        floor_log_words: 10,
    }
}

/// `market-grant key`: a fresh principal key at `path`; returns its pin and public key (hex).
fn principal(path: &Path) -> (String, String) {
    let out = grant_tool(&["key", "--out", text(path)]);
    (field(&out, "pin"), field(&out, "public_key"))
}

/// Where the journey runs: the local stack of `local.json`, a Pool5 pool in the in-process VM,
/// or a deployment that is already up (`AGENT_NETWORK`), whose operator runs elsewhere.
#[derive(Clone, Copy, PartialEq)]
enum Network {
    Local,
    Pool5,
    Deployed,
}

/// The running network: its processes, the program and genesis an Authmesh grant names, the
/// environment every buyer process takes, and the funding of the agent's order.
struct Running {
    _stack: Option<Stack>,
    _operator: Option<Held>,
    /// Keeps the VM and its JSON-RPC endpoint serving.
    _deployed: Option<pool5_deployment::Deployed>,
    program: String,
    genesis: String,
    env: Vec<(&'static str, String)>,
}

fn private(path: &Path, bytes: &[u8]) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, bytes).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
}

/// The Pool5 deployment, the network description naming it and the operator, serving model 1
/// from the offer directory `provision` made, with no funding peer.
fn pool5(run: &Path, owner: &Path, seed: u64) -> Running {
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
    use solana_signer::Signer;
    let offer = owner.join("offer");
    let worker: [u8; 57] = fs::read(offer.join("worker.key")).unwrap().try_into().unwrap();
    let fees = [solana_keypair::Keypair::new(), solana_keypair::Keypair::new()];
    let deployed = pool5_deployment::deploy(worker, [0x62; 32], |chain, _| {
        use dreggference_node::chain::ChainClient;
        for key in &fees {
            chain.request_airdrop(&key.pubkey(), 10 * pool5_deployment::SOL).unwrap();
        }
    });
    let (program, genesis) = (hex::encode(deployed.program.to_bytes()), hex::encode(rpc_bridge::GENESIS));
    // The serving grant and offer name this deployment and the enrolled operator.
    let expires = (std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs() + 3600).to_string();
    fs::remove_file(offer.join("serve.grant")).unwrap();
    grant_tool(&[
        "serve", "--root-key", text(&owner.join("serve-root.key")), "--worker-key", text(&offer.join("worker.key")),
        "--program", &program, "--genesis", &genesis, "--model-id", "1", "--expires", &expires,
        "--out", text(&offer.join("serve.grant")),
    ]);
    let terms = serde_json::json!({
        "operator": hex::encode(deployed.operator.pubkey().to_bytes()), "model_id": 1,
        "model_root": "04".repeat(32), "model_sha256": "05".repeat(32),
    });
    fs::write(offer.join("offer.json"), serde_json::to_vec(&terms).unwrap()).unwrap();
    assert_eq!(
        deployed.operator_key.pk(),
        dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(worker)).pk()
    );
    fs::create_dir_all(run.join("logs")).unwrap();
    let keys = run.join("wallets");
    fs::create_dir_all(&keys).unwrap();
    for (name, byte) in [("worker.prf", 0x43), ("principal.prf", 0x42), ("agent.prf", 0x44)] {
        private(&keys.join(name), &[byte; 32]);
    }
    for (name, key) in [("principal.json", &fees[0]), ("agent.json", &fees[1])] {
        private(&keys.join(name), &serde_json::to_vec(&key.to_bytes().to_vec()).unwrap());
    }
    let description = run.join("network.json");
    let network = serde_json::json!({
        "schema": "dreggfi-network/1",
        "network": "pool5-agent",
        "solana": {
            "rpc": deployed.rpc.url(),
            "genesis": solana_address::Address::new_from_array(rpc_bridge::GENESIS).to_string(),
            "program": deployed.program.to_string(),
            "verifier": deployed.verifier.to_string(),
            "pool_id": hex::encode(deployed.pool_id),
            "payword_vk": deployed.payword_vk.to_string(),
            "spend_vk": deployed.spend_vk.to_string(),
        },
        "authority": { "serve_root": std::env::var("SERVE_ROOT").unwrap() },
        "market": {
            "ledger": { "solana_pool5": {} },
            "clock": { "solana": { "refresh_ms": 100 } },
            "schedule": { "activation_slots": 1, "slots_per_tick": 1, "horizon_slots": 480, "skew_slots": 0 },
            "roster": { "file": text(&run.join("directory")) },
            "model": { "synthetic": { "seed": seed } },
        },
    });
    fs::write(&description, serde_json::to_vec_pretty(&network).unwrap()).unwrap();
    let state = run.join("operator");
    let mut operator = Held(
        base(NODE)
            .args(["operator", "-", text(&state), "-", "3", "4", "2"])
            .env("DREGG_NETWORK", &description)
            .env("DREGG_LISTEN", "127.0.0.1:0")
            .env("DREGG_OPERATOR_OFFER", &offer)
            .env("DREGG_WORKER_PRF", keys.join("worker.prf"))
            .stdout(std::process::Stdio::null())
            .stderr(fs::File::create(run.join("logs/operator.log")).unwrap())
            .spawn()
            .unwrap(),
    );
    wait_file(&state.join("provider"), &mut operator.0, Duration::from_secs(300));
    fs::write(run.join("directory"), fs::read(state.join("provider")).unwrap()).unwrap();
    Running {
        _stack: None,
        _operator: Some(operator),
        _deployed: Some(deployed),
        program,
        genesis,
        env: vec![("DREGG_NETWORK", text(&description).to_owned())],
    }
}

/// The owner root of the wallet whose PRF secret is the file `secret`.
fn owner_root(secret: &Path) -> String {
    let prf: [u8; 32] = fs::read(secret).unwrap().try_into().unwrap();
    let wallet = dreggference_sdk::dreggfi_router::DreggFiClientWallet::from_webauthn_prf(prf, None).unwrap();
    hex::encode(wallet.descriptor().owner_root)
}

/// The deployment `AGENT_NETWORK` describes: nothing is started here.
fn deployed(description: &Path, network: &Value) -> Running {
    let solana = |name: &str| network["solana"][name].as_str().unwrap().to_owned();
    Running {
        _stack: None,
        _operator: None,
        _deployed: None,
        program: solana("program"),
        genesis: solana("genesis"),
        env: vec![("DREGG_NETWORK", text(description).to_owned())],
    }
}

pub fn agent_buys_its_thought_as_an_open_run() {
    agent_buys_its_thought_on(Network::Local)
}

fn agent_buys_its_thought_on(network: Network) {
    let tmp = tempfile::tempdir().unwrap();
    let env_path = |name: &str| std::path::PathBuf::from(std::env::var_os(name).unwrap_or_else(|| panic!("{name} is not set")));
    let (run, described) = match network {
        Network::Deployed => (env_path("AGENT_RUN").canonicalize().unwrap(), env_path("AGENT_NETWORK")),
        _ => (tmp.path().canonicalize().unwrap().join("run"), Path::new(LOCAL).to_owned()),
    };
    let description: Value = serde_json::from_slice(&fs::read(&described).unwrap()).unwrap();
    // On a deployment each command's output is kept in `AGENT_RUN/logs`, numbered in order.
    let kept = std::cell::Cell::new(0);
    let keep = |name: &str, output: fi_journey::Output| {
        if network == Network::Deployed {
            let n = kept.get() + 1;
            kept.set(n);
            let logs = run.join("logs");
            fs::create_dir_all(&logs).unwrap();
            fs::write(logs.join(format!("{n:02}-{name}.out")), &output.stdout).unwrap();
            fs::write(logs.join(format!("{n:02}-{name}.err")), &output.stderr).unwrap();
        }
        output
    };
    let market = &description["market"];
    let seed = market["model"]["synthetic"]["seed"].as_u64().unwrap();
    let scope = |name: &str| market["scope"][name].as_str().unwrap().to_owned();
    // The owner's serving root and the operator's offer, worker key and serving grant (model 1).
    // On a deployment the operator has its own; the buyer knows its receipt key only.
    let owner = tmp.path().canonicalize().unwrap().join("owner");
    let operator_key = (network != Network::Deployed).then(|| provision(&owner));
    let operator_pk: dreggference_node::market_authority::PublicKey = match &operator_key {
        Some(key) => *key.pk(),
        None => hex::decode(std::env::var("AGENT_OPERATOR_PK").expect("AGENT_OPERATOR_PK is not set").trim())
            .unwrap()
            .try_into()
            .expect("AGENT_OPERATOR_PK: an ML-DSA-44 public key in hex"),
    };

    let running = match network {
        Network::Local => {
            let mut stack = Stack::up(Path::new(LOCAL), &run);
            if let Err(code) = stack.wait_line("up local ", Duration::from_secs(300)) {
                panic!(
                    "the stack ended with {code:?}: {:?}\n{}",
                    stack.lines(),
                    stack.errors.lock().unwrap()
                );
            }
            let provider = fs::read_to_string(run.join("operator/provider")).unwrap();
            fs::write(run.join("directory"), &provider).unwrap();
            Running {
                _stack: Some(stack),
                _operator: None,
                _deployed: None,
                program: scope("program"),
                genesis: scope("genesis"),
                env: vec![],
            }
        }
        Network::Pool5 => pool5(&run, &owner, seed),
        Network::Deployed => deployed(&described, &description),
    };

    // The agent thinks with the weights the market sells: its constitution pins them.
    let paid = PaidModel::synthetic(seed).unwrap();
    let registration = paid.registration();
    let weights = OpenModel::new(paid.into_weights()).unwrap();
    let mut agent = genesis(&weights, &[7, 8, 21], &[1, 2]);
    let pinned = &agent.spec.open_weights;
    assert_eq!((pinned.plan, pinned.model), (registration.plan, registration.commitment));
    // The registry model the operator's offers name, which the agent's grant is scoped to.
    let model_id = "1";

    // 1. Principals and grants.
    let keys = run.join("keys");
    fs::create_dir(&keys).unwrap();
    let (buyer_pin, _) = principal(&keys.join("buyer.key"));
    let (_, agent_pk) = principal(&keys.join("agent.key"));
    let expires = (std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
        + 3600)
        .to_string();
    let spend = |cap: &str, out: &Path| -> GrantRecord {
        grant_tool(&[
            "spend", "--buyer-key", text(&keys.join("buyer.key")), "--agent", &agent_pk,
            "--program", &running.program, "--genesis", &running.genesis,
            "--model-id", model_id, "--cap", cap, "--expires", &expires, "--out", text(out),
        ]);
        GrantRecord::from_bytes(&fs::read(out).unwrap()).unwrap()
    };
    let grant = spend("9", &keys.join("agent.grant"));
    let short = spend("8", &keys.join("short.grant"));
    let buyer: [u8; 32] = hex::decode(&buyer_pin).unwrap().try_into().unwrap();

    // 2. The episode the keeper buys a thought for.
    agent.state.fund_mail_gas(3).unwrap();
    let mail = vec![vec![9u32, 10, 11], vec![40]];
    let inbox = HostInboxAnchor {
        sealed_inbox_root: sealed_inbox_root(&mail),
        seal_slot: 10,
        beacon: Some(VerifiedBeacon {
            slot: 11,
            value: [0x88; 32],
        }),
    };
    let episode = agent.episode(&inbox, &mail).unwrap();
    let order = agent.open_run(&episode, THOUGHT);

    // 3. Funding: a 3-tick lease at 3 units for the episode's prompt. On Pool5 the agent pays
    // from its own wallet: the buyer pays it exactly the grant's cap of 9 privately, from a
    // note the buyer deposited to itself.
    fs::create_dir(run.join("buyer")).unwrap();
    let mut funding: Vec<(&'static str, String)> = running.env.clone();
    if network != Network::Local {
        let wallets = run.join("wallets");
        let principal = Role {
            run: &run,
            dir: wallets.clone(),
            env: running
                .env
                .iter()
                .cloned()
                .chain([
                    ("DREGG_BUYER_PRF", text(&wallets.join("principal.prf")).to_owned()),
                    ("DREGG_BUYER_PAYER", text(&wallets.join("principal.json")).to_owned()),
                ])
                .collect(),
        };
        keep(
            "principal-deposit",
            principal.ok(&["deposit", &owner_root(&wallets.join("principal.prf")), "20", text(&wallets.join("principal.note"))], None),
        );
        let paid = keep(
            "principal-pays-agent",
            principal.ok(
                &["pay", text(&wallets.join("principal.note")), &owner_root(&wallets.join("agent.prf")), "9",
                    text(&wallets.join("agent.note")), text(&wallets.join("principal.change"))],
                None,
            ),
        )
        .json();
        assert_eq!((paid["paid"].as_u64(), paid["change"].as_u64()), (Some(9), Some(11)), "{paid}");
        funding.extend([
            ("DREGG_BUYER_PRF", text(&wallets.join("agent.prf")).to_owned()),
            ("DREGG_BUYER_NOTE", text(&wallets.join("agent.note")).to_owned()),
            ("DREGG_BUYER_PAYER", text(&wallets.join("agent.json")).to_owned()),
        ]);
    }
    let role = |open: Option<&Path>| Role {
        run: &run,
        dir: run.join("buyer"),
        env: [("DREGG_BUYER_HEAD", text(&keys.join("head")).to_owned())]
            .into_iter()
            .chain(funding.iter().cloned())
            .chain(open.map(|p| ("DREGG_OPEN_RUN", text(p).to_owned())))
            .collect(),
    };
    let csv = order.prompt_csv();
    let steps = THOUGHT.to_string();
    keep(
        "prepare-buy",
        role(None).ok(&["prepare-buy", "-", "order", &csv, &steps, "3", "6", "12", "-"], None),
    );

    // 4. The order under a grant capped below the lease is refused before any job opens.
    let refused_file = run.join("short.open-run");
    order
        .file(short.clone(), buyer, &keys.join("agent.key"))
        .write(&refused_file)
        .unwrap();
    let refused = keep("resume-buy-over-cap", role(Some(&refused_file)).run(&["resume-buy", "-", "order"], None));
    assert!(!refused.status.success() && refused.stdout.is_empty());
    // The operator logs why after it has answered. On a deployment its log is on its own host.
    let reason = "purchase of 9 refused: 0 of the grant's 8 already spent";
    let deadline = std::time::Instant::now() + Duration::from_secs(30);
    while network != Network::Deployed {
        let log = fs::read_to_string(run.join("logs/operator.log")).unwrap();
        if log.contains(reason) {
            break;
        }
        assert!(std::time::Instant::now() < deadline, "{log}\n{}", refused.stderr);
        std::thread::sleep(Duration::from_millis(100));
    }

    // 5. The thought, under the 9-unit grant.
    let open_file = run.join("agent.open-run");
    let file = order.file(grant.clone(), buyer, &keys.join("agent.key"));
    file.write(&open_file).unwrap();
    assert_eq!(OpenRunFile::read(&open_file).unwrap(), file);
    let bought = keep("resume-buy", role(Some(&open_file)).ok(&["resume-buy", "-", "order"], None));
    let result = bought.json();
    assert_eq!(result["profile"], "signed-replay", "{result}");
    assert_eq!(result["prompt"], serde_json::json!(order.tokens));
    let tokens: Vec<u32> = serde_json::from_value(result["tokens"].clone()).unwrap();
    assert_eq!(tokens.len(), THOUGHT, "{result}");
    assert!(
        bought.stderr.contains("Verified step 2 of 2"),
        "{}",
        bought.stderr
    );
    // A cold buyer process recovers the same tokens from the retained controller.
    let recovered = keep("recover-result", role(None).ok(&["recover-result", "-", "order"], None)).json();
    assert_eq!(recovered["tokens"], result["tokens"], "{recovered}");

    // 6. The keeper reads the receipts back into the episode; the host recomputes and accepts.
    let order_dir = run.join("buyer/order");
    let thought = BoughtThought::from_order(&order_dir, &operator_pk, THOUGHT).unwrap();
    let stranger = ReceiptPqKey::from_xi(&[9; 32]);
    assert!(BoughtThought::from_order(&order_dir, stranger.pk(), THOUGHT).is_err());
    if let Some(operator_key) = &operator_key {
        let in_process = OpenWorker {
            weights: &weights,
            key: operator_key,
        }
        .think(
            &agent.spec,
            &episode.canonical,
            &episode.seed,
            &episode.prompt,
            THOUGHT,
        )
        .unwrap();
        assert_eq!(in_process, (tokens.clone(), thought.receipts.clone()));
    }

    let workers = BTreeMap::from([(BOND, (operator_pk, 100))]);
    let host = OpenHost {
        workers: &workers,
        weights: Some(&weights),
    };
    let gas = WakeupKind::ExternalMail { mail_gas_escrow: 3 };
    let step = agent
        .keeper_step(&thought, BOND, KEEPER, &inbox, &mail, gas, 0, THOUGHT, None)
        .unwrap();
    agent.apply(&host, inbox, &step).unwrap();
    assert_eq!(agent.cortex, [&[1, 2][..], &tokens[..]].concat());
    assert_eq!(agent.state.episode_seq(), 1);

    // The operator's book: 9 admitted under the grant, nothing under the refused one.
    if network != Network::Deployed {
        let book: PurchaseBook =
            bincode::deserialize(&fs::read(run.join("operator/purchases.bin")).unwrap()).unwrap();
        let tip = |record: &GrantRecord| record.tip(record.root().unwrap());
        assert_eq!(book.spent(&tip(&grant)), 9);
        assert_eq!(book.spent(&tip(&short)), 0);
    }

    if network != Network::Local {
        // The agent's whole allowance funded the channel: it holds no change.
        let change: Value =
            serde_json::from_slice(&fs::read(run.join("buyer/order/change.note")).unwrap()).unwrap();
        assert_eq!(change["amount"], 0, "{change}");
        let grant_file: Value =
            serde_json::from_slice(&fs::read(run.join("buyer/order/grant.json")).unwrap()).unwrap();
        assert_eq!(grant_file["request"]["amount"], "9");
    }
    if network == Network::Deployed {
        println!("{}", serde_json::json!({"order": text(&order_dir), "prompt": order.tokens, "tokens": tokens, "cortex": agent.cortex}));
    }
    if let Some(mut stack) = running._stack {
        assert_eq!(stack.stop(), Some(0), "{}", stack.errors.lock().unwrap());
    }
}

#[test]
fn agent_buys_its_thought_on_the_local_stack() {
    agent_buys_its_thought_as_an_open_run();
}

#[test]
#[ignore = "two depth-12 spend proofs: the buyer's payment to the agent and the agent's funding"]
fn agent_buys_its_thought_on_pool5() {
    agent_buys_its_thought_on(Network::Pool5);
}

#[test]
#[ignore = "needs a deployment that is up: AGENT_NETWORK, AGENT_RUN, AGENT_OPERATOR_PK"]
fn agent_buys_its_thought_on_a_deployment() {
    agent_buys_its_thought_on(Network::Deployed);
}

#[test]
fn agent_buys_its_thought_behind_a_relay() {
    // Every process the journey starts inherits the variable. Run this test on its own.
    std::env::set_var("DREGG_REACH", relay::reach());
    agent_buys_its_thought_as_an_open_run();
}
