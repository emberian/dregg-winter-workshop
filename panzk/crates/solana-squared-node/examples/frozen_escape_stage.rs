// SPDX-License-Identifier: AGPL-3.0-or-later
//! Staged localnet frozen-vault harness for `dreggference/web/scripts/frozen-escape-journey.mjs`.
//!
//! Runs a real in-process LiteSVM Solana JSON-RPC server (`LiteSvmRpcServer`) with real
//! `vault_node.so`, `escape_item.so` (`SolanaLift.Shown.EscapeBridged`), `dsig_solana_sbf.so`,
//! and an initialized bridged SPL Token mint (`USDC`, 6 decimals), plus an HTTP server serving:
//! - `/network`, `/status`, `/state` (shut off once producers stop)
//! - `/light/account/<hex>`, `/light/notes` (surviving light client, shut off by `/control/stop-all-nodes`)
//! - `/control/fund-and-freeze`, `/control/prepare-zoda-recovery`, `/control/start-light`, `/control/stop-all-nodes`

use std::path::PathBuf;
use std::sync::{Arc, Mutex};

use bytes::Bytes;
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::claim_run::{bytes as root_bytes, dg};
use dsig_solana_wire::ledger_run::EMPTY_DATA;
use dsig_solana_wire::samasika::Tip;
use http_body_util::{BodyExt, Full};
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{Method, Request, Response, StatusCode};
use hyper_util::rt::TokioIo;
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::batch::{publish, stripes};
use panzk_zkvm::solana_squared::note_box::note_box_vk;
use panzk_zkvm::solana_squared::shielded_amm::Shielded;
use panzk_zkvm::solana_squared::shielded_note;
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::step::claims::vk_of;
use panzk_zkvm::solana_squared::step::{
    Auth, Batch, Keys as OneTimeKeys, Ledger, Moves, StepLeg, Transaction, home_of, l1_asset, seed_in, wide,
};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use solana_keypair::Keypair;
use solana_address::{Address as Pubkey, address};
use solana_signer::Signer;
use solana_squared_node::book::{PLAIN, PoolEnv};
use solana_squared_node::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use solana_squared_node::config::{BridgedMint, L1ExecutionKind, NetworkManifest};
use solana_squared_node::l1::{InMemoryLiteSvmL1, LiteSvmRpcServer, clean};
use solana_squared_node::exit_file;
use solana_squared_node::note_history::Told;
use solana_squared_node::ops::escape_door::link_account;
use solana_squared_node::vault_program;
use solana_squared_node::wire::ShieldedRecordWire;
use tokio::net::TcpListener;

type Address = [u8; 32];

const USDC_MINT: Address = [0x5C; 32];
const USDC_DEC: u8 = 6;
const TOKEN_PROGRAM_ID: Pubkey = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const ATA_PROGRAM_ID: Pubkey = address!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");

fn put_mint(l: &InMemoryLiteSvmL1, mint: &Address, decimals: u8, supply: u64) {
    let mut data = vec![0u8; 82];
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    data[44] = decimals;
    data[45] = 1;
    l.rpc.put(mint, &TOKEN_PROGRAM_ID.to_bytes(), data).unwrap();
}

fn token_account_data(mint: &Address, owner: &Address, amount: u64) -> Vec<u8> {
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint);
    data[32..64].copy_from_slice(owner);
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    data
}

fn ata_for(owner: &Pubkey, mint: &Address) -> Pubkey {
    Pubkey::find_program_address(&[owner.as_ref(), TOKEN_PROGRAM_ID.as_ref(), mint], &ATA_PROGRAM_ID).0
}

/// Exact mirror of `wallet-ext/src/vault.ts::backupOf`:
/// 72 lowercase hex digits in 12 hyphenated 6-char groups: `seed(32) || sha256("solana2-backup/v1" || seed)[..4]`.
fn recovery_code_of(seed: &[u8; 32]) -> String {
    let mut h = Sha256::new();
    h.update(b"solana2-backup/v1");
    h.update(seed);
    let check = h.finalize();
    let mut all = [0u8; 36];
    all[..32].copy_from_slice(seed);
    all[32..36].copy_from_slice(&check[..4]);
    let raw = hex::encode(all);
    raw.as_bytes()
        .chunks(6)
        .map(|c| std::str::from_utf8(c).unwrap())
        .collect::<Vec<_>>()
        .join("-")
}

fn build_ssqzoda1(
    genesis_bytes: &[u8],
    batch_tape: &[u8],
    ledger: &Ledger,
    told: Option<&Told>,
    primary_addr: &Address,
    vault_state: &Address,
    instance: &Address,
) -> Vec<u8> {
    let prev_state = Ledger::from_snapshot_bytes(genesis_bytes).unwrap().commitment();
    let mut full_data = batch_tape.to_vec();
    if let Some(t) = told {
        let mut trailer = vec![1u8];
        let told_bytes = serde_json::to_vec(t).unwrap();
        trailer.extend_from_slice(&(told_bytes.len() as u32).to_le_bytes());
        trailer.extend_from_slice(&told_bytes);
        trailer.extend_from_slice(&0u64.to_le_bytes());
        trailer.extend_from_slice(&0u64.to_le_bytes());
        trailer.extend_from_slice(&0u32.to_le_bytes());
        trailer.extend_from_slice(&0u32.to_le_bytes());
        let tlen = trailer.len() as u64;
        trailer.resize((trailer.len() + 16).next_multiple_of(32) - 16, 0);
        trailer.extend_from_slice(b"SSQEXIT1");
        trailer.extend_from_slice(&tlen.to_le_bytes());
        full_data.extend_from_slice(&trailer);
    }

    // As a producer publishes a batch: any half of the coded rows gives it back.
    let (zoda, coded) = publish(&full_data).unwrap();
    let rows = coded.plan().rows();
    let h = Header {
        instance: *instance,
        epoch: 0,
        seq: 0,
        prev_state,
        post_state: ledger.commitment(),
        zoda,
        inbox: ledger.inbox,
        inbox_chain: [0; 32],
        exits_root: [0; 32],
        exits_total: 0,
        tip: Tip::GENESIS,
        trail: [0; 32],
    };

    let mut out = Vec::new();
    out.extend_from_slice(b"SSQZODA1");
    out.extend_from_slice(vault_state);
    out.extend_from_slice(&ledger.inbox.to_le_bytes());
    out.extend_from_slice(primary_addr);
    out.extend_from_slice(&(genesis_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(genesis_bytes);
    out.extend_from_slice(&h.to_bytes());
    let packed = stripes::pack(&coded, 0..rows).unwrap();
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&(packed.len() as u32).to_le_bytes());
    out.extend_from_slice(&packed);
    out
}

struct StageState {
    manifest: NetworkManifest,
    manifest_path: PathBuf,
    payer_path: PathBuf,
    l1: InMemoryLiteSvmL1,
    ledger: Ledger,
    told: Option<Told>,
    frozen: bool,
    producers_on: bool,
    light_on: bool,
    zoda_path: PathBuf,
    rec_code: String,
    rec_seed: [u8; 32],
    rec_dest: Pubkey,
    rec_expected_tokens: u64,
}

fn json_resp(status: StatusCode, val: Value) -> Response<Full<Bytes>> {
    Response::builder()
        .status(status)
        .header("content-type", "application/json")
        .header("access-control-allow-origin", "*")
        .header("access-control-allow-headers", "content-type")
        .header("access-control-allow-methods", "GET, POST, OPTIONS")
        .body(Full::new(Bytes::from(val.to_string())))
        .unwrap()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = args
        .windows(2)
        .find(|w| w[0] == "--dir")
        .map(|w| PathBuf::from(&w[1]))
        .unwrap_or_else(|| PathBuf::from("."));
    std::fs::create_dir_all(&dir).unwrap();

    let net_dir = dir.join("net");
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: true,
        pool_of_bridged: true,
        custody: true,
        bridged_mints: vec![BridgedMint::of(&USDC_MINT, USDC_DEC)],
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(&net_dir)
    })
    .expect("generate staged custody config");

    let m = &mut made.manifest;
    // The pool is of the bridged token, and its notes are under the key that shows a spend to Solana.
    m.genesis_pool.as_mut().unwrap().shown_to_l1 = true;
    let pool = PoolEnv::of(m).unwrap().unwrap();
    let mut accounts: Vec<_> = m.genesis_ledger().unwrap().accounts().map(|(k, a)| (*k, a.clone())).collect();
    let Some((_, Account::Vk(notes))) = accounts.iter_mut().find(|(k, _)| *k == pool.notes) else { panic!("no account of private notes") };
    notes.vk = wide(&vk_of(&VkDesc::Shielded(pool.shielded)));
    let genesis = Ledger::genesis_of(accounts, &[note_box_vk()], &[], &[(dg(&USDC_MINT), USDC_DEC)]).unwrap();
    m.genesis_ledger_hex = hex::encode(genesis.to_snapshot_bytes());
    let escape_circuit = solana_squared_node::l1::way_out::escape_pins(m).unwrap().circuit_id();
    let p = m.custody.as_mut().unwrap();
    p.batch_circuit = [1; 32];
    p.escape_circuit = escape_circuit;
    p.escape_verifier = Some([0x5E; 32]);

    let l1 = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN))
        .expect("bootstrap custody vault");
    if std::env::var_os("DSIG_SOLANA_SBF_SO").is_none() {
        let pins = solana_squared_node::l1::way_out::escape_pins(m).unwrap();
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let cand = [
            root.join(".lb/sbf/dsig_solana_sbf.so"),
            root.join("dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"),
            std::path::PathBuf::from("/home/ember/mdpool/dww-integ/sbf/current/dsig_solana_sbf.so"),
        ];
        if let Some(so) = cand.iter().find(|p| p.exists()) {
            l1.rpc.add_program(&pins.verifier, &std::fs::read(so).unwrap()).unwrap();
        }
    }
    // Set up here and by no network's opening yet (`seal_circuits` seals the keys of spends alone): the key that checks a note on its way out is sealed by the network's sealer. Where it is not, the
    // first to leave with a note seals it, which is three thousand transactions and sixteen SOL of rent.
    let (key, digest) = panzk_zkvm::solana_squared::frozen_escape::note_key();
    l1.seal_circuit(&solana_squared_node::l1::way_out::escape_pins(m).unwrap().verifier, key, digest).expect("seal the key of a note's exit");
    put_mint(&l1, &USDC_MINT, USDC_DEC, 100_000_000_000);
    let payer = l1.payer_keypair().unwrap().pubkey();
    let payer_ata = ata_for(&payer, &USDC_MINT);
    l1.rpc
        .put(&payer_ata.to_bytes(), &TOKEN_PROGRAM_ID.to_bytes(), token_account_data(&USDC_MINT, &payer.to_bytes(), 50_000_000_000))
        .unwrap();

    let payer_path = dir.join("payer.json");
    std::fs::write(&payer_path, serde_json::to_string(&l1.payer_keypair().unwrap().to_bytes().to_vec()).unwrap()).unwrap();

    let rpc_handle = LiteSvmRpcServer::spawn(&l1, "127.0.0.1:0").expect("spawn LiteSVM RPC");
    m.l1_rpc_url = rpc_handle.url.clone();

    let manifest_path = dir.join("network.toml");
    m.save(&manifest_path).unwrap();

    let ledger = m.genesis_ledger().unwrap();
    let rec_seed = [0x42u8; 32];
    let rec_code = recovery_code_of(&rec_seed);
    let rec_dest = Keypair::new().pubkey();

    let state = Arc::new(Mutex::new(StageState {
        manifest: m.clone(),
        manifest_path,
        payer_path,
        l1,
        ledger,
        told: None,
        frozen: false,
        producers_on: true,
        light_on: true,
        zoda_path: dir.join("recovery.zoda"),
        rec_code,
        rec_seed,
        rec_dest,
        rec_expected_tokens: 5_000_000,
    }));

    // The RPC server above has a runtime of its own, so this one begins after it.
    tokio::runtime::Runtime::new().unwrap().block_on(serve(state, rpc_handle));
}

async fn serve(state: Arc<Mutex<StageState>>, rpc_handle: solana_squared_node::l1::RpcServerHandle) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let http_addr = listener.local_addr().unwrap();
    let base_url = format!("http://{http_addr}");
    {
        let mut s = state.lock().unwrap();
        s.manifest.light_client_url = base_url.clone();
        s.manifest.save(&s.manifest_path).unwrap();
    }

    println!(
        "{}",
        json!({
            "rpcUrl": rpc_handle.url,
            "lightUrl": base_url,
            "controlUrl": format!("{base_url}/control"),
        })
    );

    let _keep_rpc = rpc_handle;
    loop {
        let Ok((stream, _)) = listener.accept().await else { continue };
        let st = Arc::clone(&state);
        tokio::spawn(async move {
            let svc = service_fn(move |req: Request<hyper::body::Incoming>| {
                let st = Arc::clone(&st);
                async move {
                    if req.method() == Method::OPTIONS {
                        return Ok::<_, hyper::Error>(json_resp(StatusCode::NO_CONTENT, json!({})));
                    }
                    let path = req.uri().path().to_string();
                    let method = req.method().clone();
                    let body = req.into_body().collect().await.map(|b| b.to_bytes()).unwrap_or_default();

                    let resp = {
                        let mut s = st.lock().unwrap();
                        if method == Method::GET && path == "/network" {
                            if !s.light_on {
                                json_resp(StatusCode::SERVICE_UNAVAILABLE, json!({ "error": "all nodes stopped" }))
                            } else {
                                match s.manifest.cipherclerk_network_json() {
                                    Ok(v) => json_resp(StatusCode::OK, json!({ "ok": v })),
                                    Err(e) => json_resp(StatusCode::INTERNAL_SERVER_ERROR, json!({ "error": e })),
                                }
                            }
                        } else if method == Method::GET && path == "/status" {
                            if !s.producers_on {
                                json_resp(StatusCode::SERVICE_UNAVAILABLE, json!({ "error": "producers stopped" }))
                            } else {
                                let head = s.l1.head().unwrap();
                                json_resp(
                                    StatusCode::OK,
                                    json!({ "ok": {
                                        "role": "producer", "epoch": head.epoch, "certified_seq": null, "l1_slot": head.slot, "shows_settled": false, "settled_by": "proof",
                                        "vault": {
                                            "seq": head.batch, "inbox": head.consumed, "deposits_waiting": head.total - head.consumed, "frozen": s.frozen, "staked": 0, "bonded": 0,
                                            "convicted": false, "wind_slots_left": null, "held_lamports": head.reserve.to_string(), "owed_lamports": null, "solvent": null,
                                        },
                                        "producers": null, "sealed": null,
                                    } }),
                                )
                            }
                        } else if method == Method::GET && path == "/state" && s.producers_on {
                            json_resp(
                                StatusCode::OK,
                                json!({ "ok": {
                                    "batches": "0", "slot": s.ledger.slot.to_string(), "commitment": hex::encode(s.ledger.commitment()), "light": "",
                                    "of": null, "pool": null, "window": [], "cleared": null,
                                } }),
                            )
                        } else if method == Method::GET && path == "/light/notes" {
                            if !s.light_on {
                                json_resp(StatusCode::SERVICE_UNAVAILABLE, json!({ "error": "light client stopped" }))
                            } else if let Some(t) = &s.told {
                                json_resp(StatusCode::OK, json!({ "ok": t.json() }))
                            } else {
                                json_resp(StatusCode::NOT_FOUND, json!({ "error": "no notes history" }))
                            }
                        } else if method == Method::GET && path.starts_with("/light/account/") {
                            if !s.light_on {
                                json_resp(StatusCode::SERVICE_UNAVAILABLE, json!({ "error": "light client stopped" }))
                            } else {
                                let addr_hex = &path["/light/account/".len()..];
                                match hex::decode(addr_hex).ok().and_then(|b| <[u8; 32]>::try_from(b).ok()) {
                                    Some(addr) => {
                                        let key = dg(&addr);
                                        if let (Some(acc), Some(opening)) = (s.ledger.get(&key), s.ledger.escape(&key, 0)) {
                                            let lamports = match acc {
                                                Account::Svm { lamports, .. } | Account::Mint { lamports, .. } => *lamports,
                                                Account::Vk(v) => v.port.iter().find(|(a, _)| *a == 0).map_or(0, |(_, amt)| (*amt).max(0) as u64),
                                            };
                                            let asset_id = l1_asset(&dg(&USDC_MINT), USDC_DEC);
                                            let tok_amt = match acc {
                                                Account::Svm { token: Some((a, amt)), .. } if *a == asset_id => *amt,
                                                Account::Vk(v) => v.port.iter().find(|(a, _)| *a == asset_id).map_or(0, |(_, amt)| (*amt).max(0) as u64),
                                                _ => 0,
                                            };
                                            let bridged = if tok_amt > 0 {
                                                s.ledger.bridge_opening(&dg(&USDC_MINT), USDC_DEC).map(|bo| {
                                                    json!({
                                                        "mint_hex": hex::encode(USDC_MINT),
                                                        "decimals": USDC_DEC,
                                                        "asset": asset_id.to_string(),
                                                        "amount": tok_amt.to_string(),
                                                        "bridge_opening_hex": hex::encode(bo),
                                                    })
                                                })
                                            } else {
                                                None
                                            };
                                            let bridge_openings: Vec<Value> = s
                                                .ledger
                                                .bridge_opening(&dg(&USDC_MINT), USDC_DEC)
                                                .into_iter()
                                                .map(|bo| {
                                                    json!({
                                                        "mint_hex": hex::encode(USDC_MINT),
                                                        "decimals": USDC_DEC,
                                                        "asset": asset_id.to_string(),
                                                        "bridge_opening_hex": hex::encode(bo),
                                                    })
                                                })
                                                .collect();
                                            let nonce = acc.as_vk().map(|v| v.nonce.to_string());
                                            json_resp(
                                                StatusCode::OK,
                                                json!({
                                                    "ok": {
                                                        "seq": "1",
                                                        "lamports": lamports.to_string(),
                                                        "nonce": nonce,
                                                        "account_hex": hex::encode(addr),
                                                        "opening_hex": hex::encode(s.ledger.open(&key).to_bytes()),
                                                        "package_hex": "",
                                                        "owner_hex": null,
                                                        "data_hex": null,
                                                        "number": null,
                                                        "escape": { "self": hex::encode(opening) },
                                                        "bridged": bridged,
                                                        "bridge_openings": bridge_openings,
                                                    }
                                                }),
                                            )
                                        } else {
                                            json_resp(StatusCode::NOT_FOUND, json!({ "error": "account not found" }))
                                        }
                                    }
                                    None => json_resp(StatusCode::BAD_REQUEST, json!({ "error": "invalid address hex" })),
                                }
                            }
                        } else if method == Method::POST && path == "/control/fund-and-freeze" {
                            let req_v: Value = serde_json::from_slice(&body).unwrap_or_default();
                            let sol_addr_str = req_v["solanaAddress"].as_str().unwrap_or_default();
                            let l2_hex = req_v["l2AddressHex"].as_str().unwrap_or_default();
                            let note_addr_hex = req_v["noteAddressHex"].as_str().unwrap_or_default();
                            let sol_pk: Pubkey = sol_addr_str.parse().unwrap();
                            let l2_bytes: Address = hex::decode(l2_hex).unwrap().try_into().unwrap();
                            let asset_id = l1_asset(&dg(&USDC_MINT), USDC_DEC);
                            let payer = s.l1.payer_keypair().unwrap().pubkey();
                            let payer_ata = ata_for(&payer, &USDC_MINT).to_bytes();

                            // Fund user's L1 Solana address so browser can pay L1 fees + VK/stage rent directly!
                            s.l1.airdrop(&sol_pk.to_bytes(), 25_000_000_000).unwrap();

                            let acct_sol = 2_500_000_000u64;
                            let acct_tok = 7_500_000u64;
                            let link_seed = [0x77u8; 32];
                            let (_, link_root, _) = link_account(&s.l1.vault_address, &link_seed);
                            let link_sol = 500_000_000u64;
                            let link_tok = 2_500_000u64;

                            let rec_once: [u8; 32] = {
                                use sha2::Sha512;
                                let mut h = Sha512::new();
                                h.update(b"solana2-wallet/v1/");
                                h.update(b"one-time");
                                h.update(&s.rec_seed);
                                h.finalize()[..32].try_into().unwrap()
                            };
                            let rec_otk = OneTimeKeys::new(seed_in("one-time", &s.l1.vault_address, &rec_once));
                            let rec_l2 = home_of(&rec_otk.vk(), None, &PLAIN, 0);
                            let rec_sol = 1_500_000_000u64;
                            let rec_tok = s.rec_expected_tokens;

                            // Build Shielded note state for passkey's diversified receive address (SOL + bridged USDC)
                            let mut notes_count = 0u64;
                            let pool = PoolEnv::of(&s.manifest).unwrap();
                            let mut genesis = s.manifest.genesis_ledger().unwrap();
                            let inst = s.manifest.step_chain().unwrap().instance();
                            if let (Some(pool), Ok(addr_bytes)) = (&pool, hex::decode(note_addr_hex)) {
                                if let Some(recv) = shielded_note::sync::base_address(&addr_bytes) {
                                    let mut sh = Shielded::new(pool.shielded, inst, pool.notes, 0);
                                    let (n_sol, rec_s) = shielded_note::pay_to(&recv, 0, 1_000_000_000, &[0x11; 32]).unwrap();
                                    let (n_tok, rec_t) = shielded_note::pay_to(&recv, asset_id, 3_000_000, &[0x22; 32]).unwrap();
                                    let cms = vec![n_sol.commitment(), n_tok.commitment()];
                                    sh = sh.extend_history(&cms, vec![], &[], 0).unwrap();
                                    let root_now = sh.note_root();
                                    sh = sh.extend_history(&[], vec![root_now], &[], 0).unwrap();
                                    let records: Vec<_> = [rec_s, rec_t]
                                        .into_iter()
                                        .enumerate()
                                        .map(|(i, r)| ShieldedRecordWire {
                                            commitment_hex: hex::encode(r.cm),
                                            leaf_index: i as u64,
                                            ciphertext_hex: hex::encode(r.kem.as_ref()),
                                            body_hex: hex::encode(r.body),
                                            sealed_hex: None,
                                        })
                                        .collect();
                                    let told: Told = serde_json::from_value(json!({
                                        "seq": 1, "epoch": 0, "anchors": [hex::encode(root_now)],
                                        "leaves": cms.iter().map(hex::encode).collect::<Vec<_>>(), "spent": [], "records": records,
                                    })).unwrap();
                                    // Rebuild genesis with notes account commitment initialized to `sh.commitment()`
                                    let mut accs: Vec<_> = genesis.accounts().map(|(k, a)| (*k, a.clone())).collect();
                                    for (k, a) in &mut accs {
                                        if *k == pool.notes {
                                            if let Account::Vk(v) = a {
                                                v.commitment = wide(&sh.commitment());
                                                v.port.clear();
                                            }
                                        }
                                    }
                                    genesis = Ledger::genesis_of(accs, &[note_box_vk()], &[], &[(dg(&USDC_MINT), USDC_DEC)]).unwrap();
                                    s.told = Some(told);
                                    notes_count = 2;
                                }
                            }
                            let genesis_bytes = genesis.to_snapshot_bytes();

                            let passkey_vk_hex = req_v["oneTimeVkHex"].as_str();
                            let passkey_vk = passkey_vk_hex
                                .and_then(|h| hex::decode(h).ok())
                                .and_then(|b| <[u8; 32]>::try_from(b).ok())
                                .map(|b| dg(&b));

                            // Deposits of SOL and tokens go through the vault's own program, and the batch takes them in. Tokens stay with an account that is made and go back from
                            // any other address, so a payer's account pays the link and the recovery-code wallet inside the ledger, as whoever sends a link does. Neither has been opened:
                            // the passkey's account is made here, and these two are not (`Unmade`).
                            let mut b = Batch::new(inst, &genesis);
                            if let Some(vk) = passkey_vk {
                                b.register(vk).unwrap();
                                let home = b.create(vk, None, PLAIN, 0).unwrap();
                                assert_eq!(hex::encode(root_bytes(&home)), l2_hex, "the wallet names the account of its own key");
                            }
                            let sender = OneTimeKeys::new(seed_in("one-time", &s.l1.vault_address, &[0x55; 32]));
                            b.register(sender.vk()).unwrap();
                            let from = b.create(sender.vk(), None, PLAIN, 0).unwrap();
                            let mut deposit = |b: &mut Batch, to_root, sol_amt: u64, tok_amt: u64| {
                                let to_bytes = *root_bytes(&to_root);
                                s.l1.enqueue(clean::Kind::Deposit, to_bytes, sol_amt, None, &[], None).unwrap();
                                b.deposit(to_root, sol_amt).unwrap();
                                s.l1.enqueue(clean::Kind::Deposit, to_bytes, tok_amt, None, &[], Some((USDC_MINT, payer_ata))).unwrap();
                                assert!(b.tokens(to_root, tok_amt, to_root, dg(&USDC_MINT), USDC_DEC).unwrap(), "the tokens stay with an account that is made");
                            };
                            deposit(&mut b, dg(&l2_bytes), acct_sol, acct_tok);
                            deposit(&mut b, from, link_sol + rec_sol, link_tok + rec_tok);
                            if let Some(pool) = &pool {
                                deposit(&mut b, pool.notes, 3_000_000_000, 10_000_000);
                            }
                            let holds = |lamports, amount| Account::Svm { lamports, token: Some((asset_id, amount)), data: wide(&EMPTY_DATA) };
                            let moves = Moves { lamports: -((link_sol + rec_sol) as i64), asset: asset_id, amount: -((link_tok + rec_tok) as i64) };
                            let mut pays = Transaction {
                                salt: [0x55; 4],
                                writes: vec![(link_root, holds(link_sol, link_tok)), (rec_l2, holds(rec_sol, rec_tok))],
                                legs: vec![StepLeg { key: from, commitment: PLAIN, moves, auth: Auth::Claimed }],
                                ..Transaction::default()
                            };
                            let says = b.leg_digest(&pays.digest(), &from, &PLAIN, &moves).unwrap();
                            pays.legs[0].auth = Auth::Signed(sender.sign(0, &says).unwrap());
                            b.transaction(&pays).unwrap();

                            let tape = b.proving_tape().published();
                            let final_ledger = b.ledger().clone();
                            s.l1.settle_unproved(&s.manifest, *root_bytes(&final_ledger.root()), final_ledger.inbox).unwrap();
                            s.l1.warp_slots(s.manifest.wind_slots + 10).unwrap();
                            s.ledger = final_ledger;
                            s.frozen = true;
                            s.producers_on = false;

                            let head = s.l1.head().unwrap();
                            for k in [dg(&l2_bytes), link_root, rec_l2] {
                                let shown = s.ledger.escape(&k, 0).unwrap();
                                let mut r = dsig_solana_wire::claim_run::Reader(&shown[1..]);
                                let rec = dsig_solana_wire::wind_out::account(&wide(&dg(&head.state)), head.consumed, &mut r).expect("what the frozen vault settled opens to the account");
                                assert!(rec[0] == k && r.0.is_empty(), "and to it alone");
                            }
                            let zoda = build_ssqzoda1(
                                &genesis_bytes,
                                &tape,
                                &s.ledger,
                                s.told.as_ref(),
                                root_bytes(&rec_l2),
                                &head.state,
                                root_bytes(&inst),
                            );
                            std::fs::write(&s.zoda_path, zoda).unwrap();
                            // What a follower leaves of the network, in its own words.
                            exit_file::keep(s.zoda_path.parent().unwrap(), &exit_file::bytes(head.batch, &s.ledger, s.told.as_ref())).unwrap();

                            let dst = Keypair::new().pubkey();
                            let dst_ata = ata_for(&dst, &USDC_MINT);
                            json_resp(
                                StatusCode::OK,
                                json!({
                                    "destination": dst.to_string(),
                                    "destinationAta": dst_ata.to_string(),
                                    "linkSeed": hex::encode(link_seed),
                                    "exitFilePath": s.zoda_path.with_file_name(exit_file::NAME).to_string_lossy(),
                                    "sol": acct_sol + link_sol,
                                    "expectedTotalSol": acct_sol + link_sol + if notes_count == 2 { 1_000_000_000 } else { 0 },
                                    "tokens": acct_tok + link_tok,
                                    "expectedTotalTokens": acct_tok + link_tok + if notes_count == 2 { 3_000_000 } else { 0 },
                                    "notesCount": notes_count,
                                    "manifestPath": s.manifest_path.to_string_lossy(),
                                    "payerKeyPath": s.payer_path.to_string_lossy(),
                                }),
                            )
                        } else if method == Method::POST && path == "/control/prepare-zoda-recovery" {
                            let dst = s.rec_dest;
                            let dst_ata = ata_for(&dst, &USDC_MINT);
                            // Also fund the recovery wallet's Solana key on L1 so it can pay fees directly!
                            let mut wide = [0u8; 64];
                            {
                                use sha2::Sha512;
                                let mut h = Sha512::new();
                                h.update(b"solana2-wallet/v1/");
                                h.update(b"ed25519");
                                h.update(&s.rec_seed);
                                wide.copy_from_slice(&h.finalize());
                            }
                            let rec_kp = Keypair::new_from_array(wide[..32].try_into().unwrap());
                            s.l1.airdrop(&rec_kp.pubkey().to_bytes(), 5_000_000_000).unwrap();
                            json_resp(
                                StatusCode::OK,
                                json!({
                                    "recoveryCode": s.rec_code,
                                    "zodaFilePath": s.zoda_path.to_string_lossy(),
                                    "destination": dst.to_string(),
                                    "destinationAta": dst_ata.to_string(),
                                    "expectedTotalSol": 1_500_000_000u64,
                                    "expectedTotalTokens": s.rec_expected_tokens,
                                }),
                            )
                        } else if method == Method::POST && path == "/control/start-light" {
                            s.light_on = true;
                            json_resp(StatusCode::OK, json!({ "ok": true }))
                        } else if method == Method::POST && path == "/control/stop-all-nodes" {
                            s.producers_on = false;
                            s.light_on = false;
                            json_resp(StatusCode::OK, json!({ "ok": true }))
                        } else {
                            json_resp(StatusCode::NOT_FOUND, json!({ "error": if s.light_on { "no such thing here" } else { "all nodes stopped" } }))
                        }
                    };
                    Ok::<_, hyper::Error>(resp)
                }
            });
            let _ = http1::Builder::new().serve_connection(TokioIo::new(stream), svc).await;
        });
    }
}
