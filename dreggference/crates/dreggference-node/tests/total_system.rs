// SPDX-License-Identifier: AGPL-3.0-or-later
//! Multi-process system tests over real TCP, driving the `dreggference-node` binary:
//!
//! 1. One zero-committee `query --client-tier browser` client (0 B raw weights, 0 TEEs, 0
//!    custodians) against one untrusted `serve` worker process over real `DRGBIN01` TCP on real
//!    Bonsai-27B `PTQ1_0` tiles, paid in `DTIK0001` ticks from a `DRGTAB01` escrow session file
//!    — verifying exact `X * W` recovery, resumption of the session file by a second process,
//!    pre-decrypt cheat rejection (`0 sk reads`, `0 ticks released`), and rejection of removed
//!    legacy shard-quorum / SmolLM2 subcommands.
//! 2. Unified confidential Ternary Bonsai 2.5 (`PTQ1_0` GGUF, `ChunkBuf(W=32)` GDN + GQA) CLI:
//!    `import-gguf`, `bonsai-reference`, and `bonsai-infer --in-process-dev --verify-fp32` agree
//!    token-for-token on a synthetic 2-layer `PTQ1_0` GGUF, and `bonsai-infer` fails closed
//!    without `--worker` + `--worker-pubkey` (or explicit `--in-process-dev`).
//! 3. (`--ignored`, needs `$DREGG_BONSAI_GGUF`) live Ternary Bonsai 2.5 `PTQ1_0` GGUF parity
//!    between `bonsai-infer --in-process-dev --verify-fp32` and `bonsai-reference`.

use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::{Arc, Mutex};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dreggference_node::channel::{PqTabPayer, PqTabTerms};
use dreggference_node::gguf_import::{
    w_matrix_root_from_ptq1_tiles, ImportManifest, GGML_TYPE_F32, GGML_TYPE_PTQ1_0,
};
use dreggference_node::inference::{Ptq1MatrixWorker, DEFAULT_DIM_K};
use dreggference_node::operator_keys::derive_operator_keys_from_keypair;
use dreggference_sdk::ed448_slash::{node_id_pda, register_node_id_args};
use dreggference_sdk::pq_tab::pq_tab_pda;
use dreggference_wire::ed448_slash::OperatorNodeIdentity;
use dreggference_wire::protocol::{ModelRecord, NATIVE_SOL_MINT};
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{TabEscrow, MIN_CLAIM_GRACE_SLOTS};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "bonsai_column/mod.rs"]
mod bonsai_column;

const BIN: &str = env!("CARGO_BIN_EXE_dreggference-node");

/// A daemon this test started; stopped through its own handle.
struct Daemon {
    child: Child,
    banner: String,
}

impl Daemon {
    fn spawn(args: &[&str]) -> Self {
        let mut child = Command::new(BIN)
            .args(args)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut banner = String::new();
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        stdout.read_line(&mut banner).unwrap();
        assert!(!banner.is_empty(), "daemon {args:?} exited without a banner");
        eprintln!("[daemon] {}", banner.trim_end());
        // Keep reading what the daemon logs after its banner: a closed pipe would kill it on its
        // next status line, as it would under a supervisor that stopped reading.
        std::thread::spawn(move || {
            for line in stdout.lines().map_while(Result::ok) {
                eprintln!("[daemon] {line}");
            }
        });
        Self { child, banner }
    }

    fn field(&self, name: &str) -> String {
        field(&self.banner, name)
    }
}

impl Drop for Daemon {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn field(text: &str, name: &str) -> String {
    text.split_whitespace()
        .find_map(|w| w.strip_prefix(&format!("{name}=")))
        .unwrap_or_else(|| panic!("no {name}= in {text}"))
        .to_string()
}

fn line(stdout: &str, prefix: &str) -> String {
    stdout
        .lines()
        .find(|l| l.starts_with(prefix))
        .unwrap_or_else(|| panic!("no {prefix} in {stdout}"))
        .to_string()
}

fn run(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().unwrap()
}

fn ok(args: &[&str]) -> String {
    let out = run(args);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(
        out.status.success(),
        "{args:?}\n{stdout}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    eprintln!("{}", stdout.trim_end());
    stdout
}

fn fails(args: &[&str]) -> String {
    let out = run(args);
    assert!(
        !out.status.success(),
        "{args:?} should fail\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    eprintln!("{}", err.trim_end());
    err
}

fn keypair_file(dir: &Path, name: &str) -> (String, Keypair) {
    let kp = Keypair::new();
    let path = dir.join(name);
    std::fs::write(&path, serde_json::to_vec(&kp.to_bytes().to_vec()).unwrap()).unwrap();
    (path.to_str().unwrap().to_string(), kp)
}

/// Account data served by [`chain_double`], keyed by base58 address.
type Accounts = Arc<Mutex<HashMap<String, Vec<u8>>>>;

/// A Solana JSON-RPC test double answering the two calls `serve` and `query` make here:
/// `getSlot` and `getAccountInfo` over `accounts`. Returns its URL.
fn chain_double(accounts: Accounts, owner: Address) -> String {
    let owner = owner.to_string();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    std::thread::spawn(move || {
        for conn in listener.incoming() {
            let Ok(conn) = conn else { break };
            let mut reader = BufReader::new(conn);
            let mut content_len = 0usize;
            loop {
                let mut header = String::new();
                if reader.read_line(&mut header).unwrap_or(0) == 0 || header == "\r\n" {
                    break;
                }
                if let Some(v) = header.to_ascii_lowercase().strip_prefix("content-length:") {
                    content_len = v.trim().parse().unwrap();
                }
            }
            let mut body = vec![0u8; content_len];
            if reader.read_exact(&mut body).is_err() {
                continue;
            }
            let req: serde_json::Value = serde_json::from_slice(&body).unwrap();
            let result = match req["method"].as_str().unwrap() {
                "getSlot" => serde_json::json!(100),
                "getAccountInfo" => {
                    let address = req["params"][0].as_str().unwrap();
                    let value = accounts.lock().unwrap().get(address).map(|data| {
                        serde_json::json!({
                            "data": [BASE64.encode(data), "base64"],
                            "executable": false,
                            "lamports": 1_000_000_000u64,
                            // Every account here is the escrow program's (escrows, model records).
                            "owner": owner,
                            "rentEpoch": 0,
                        })
                    });
                    serde_json::json!({ "context": { "slot": 100 }, "value": value })
                }
                other => panic!("unexpected RPC method {other}"),
            };
            let raw = serde_json::to_vec(&serde_json::json!({
                "jsonrpc": "2.0",
                "id": req["id"],
                "result": result,
            }))
            .unwrap();
            let mut conn = reader.into_inner();
            let _ = write!(
                conn,
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                raw.len()
            );
            let _ = conn.write_all(&raw);
        }
    });
    url
}

/// Open a lamport `DRGTAB01` escrow from a fresh payer to `worker`: write the payer session file
/// `open-tab` would write and put the account `OPEN_PQ_TAB` would create on the chain double.
fn open_tab(
    accounts: &Accounts,
    program: Address,
    worker: Address,
    payer: Address,
    session: &Path,
    salt: u8,
) {
    let terms = PqTabTerms {
        nonce: [salt; 32],
        allowance_id: [0x5A; 32],
        max_ticks: 1_000,
        unit_price: 1_000,
        expiry_slot: 1_000_000,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: [0x71; 32],
        worker_ed448_id: [0x72; 32],
        model_id: 1,
        payment_decimals: 9,
    };
    let payer_session = PqTabPayer::new(program, &payer, worker, terms, None, [salt.wrapping_add(1); 32])
        .and_then(|s| s.persist_to(session))
        .unwrap();
    let (tab, bump) = pq_tab_pda(&program, &payer, &terms.nonce);
    let escrow = TabEscrow::opened(
        sha256,
        tab.as_array(),
        *payer.as_array(),
        *worker.as_array(),
        payer_session.open_args(),
        NATIVE_SOL_MINT,
        bump,
        0,
    );
    let mut data = vec![0u8; TabEscrow::LEN];
    escrow.pack(&mut data).unwrap();
    accounts.lock().unwrap().insert(tab.to_string(), data);
}

/// The `ModelRecord` a registrar would publish for these `K x 128` PTQ1_0 weights.
fn register_admissible_model(accounts: &Accounts, program: &Address, model_id: u64, weights: &[u8]) {
    let worker = Ptq1MatrixWorker::new_with_k(1, DEFAULT_DIM_K as u32, 128)
        .unwrap()
        .with_weight_tiles(weights.to_vec())
        .unwrap();
    let record = ModelRecord {
        model_id,
        registrar: [0x5E; 32],
        ptq1_merkle_root: worker.weight_root().unwrap(),
        dim_m: 1,
        dim_k: DEFAULT_DIM_K as u32,
        dim_n: 128,
        dim_r: 128,
        num_layers: 1,
        block_admissible_flag: 1,
        creator_royalty_pubkey: [0; 32],
        royalty_bps: 0,
        bump: 0,
        // The court's Dispute58 W root of these tiles: what sketches must be built from.
        w_mat_root: w_matrix_root_from_ptq1_tiles(weights, DEFAULT_DIM_K, 128).unwrap().0,
        h_mat_root: [0; 32],
        case_a_len: 0,
        scale_mode: 0,
        scale_shift_s: 0,
    };
    let mut data = vec![0u8; ModelRecord::LEN];
    record.pack(&mut data).unwrap();
    let (pda, _) = dreggference_sdk::model_pda(program, model_id);
    accounts.lock().unwrap().insert(pda.to_string(), data);
}

/// The verified identity `register-node-id` leaves on chain for the keys `serve
/// --derive-operator-keys` derives from `operator`. A payer pins its receipts' ML-DSA-44 key.
fn register_node_identity(accounts: &Accounts, program: &Address, operator: &Keypair) {
    let keys = derive_operator_keys_from_keypair(operator);
    let args = register_node_id_args(
        &operator.pubkey(),
        &keys.ed448,
        keys.x448_public_key().0,
        keys.pq_root,
        keys.mldsa44_pk_hash(),
    );
    let (pda, bump) = node_id_pda(program, &operator.pubkey());
    let identity = OperatorNodeIdentity {
        operator: operator.pubkey().to_bytes(),
        operator_id: keys.operator_id().0,
        ed448_pk: args.ed448_pk,
        x448_pk: args.x448_pk,
        pq_root: args.pq_root,
        verified: 1,
        bump,
        mldsa44_pk_hash: args.mldsa44_pk_hash,
        prev_operator_id: [0; 32],
        prev_ed448_pk: [0; 57],
        prev_pq_root: [0; 32],
        prev_mldsa44_pk_hash: [0; 32],
        rotated_at_slot: 0,
        prev_valid_until_slot: 0,
        generation: 0,
    };
    let mut data = vec![0u8; OperatorNodeIdentity::LEN];
    identity.pack(&mut data).unwrap();
    accounts.lock().unwrap().insert(pda.to_string(), data);
}

#[test]
fn single_worker_process_and_zero_committee_stream_client_decrypt_and_reject_cheat() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let path = |n: &str| d.join(n).to_str().unwrap().to_string();
    let weights = bonsai_column::packed_weights();
    std::fs::write(path("w.ptq1"), &weights).unwrap();
    let (worker_kp, worker_key) = keypair_file(d, "worker.json");
    let program_id = Address::new_unique();
    let program = program_id.to_string();
    let accounts = Accounts::default();
    let rpc = chain_double(accounts.clone(), program_id);
    // `serve` refuses weights without an admissible on-chain model record committing to them.
    register_admissible_model(&accounts, &program_id, 1, &weights);
    register_node_identity(&accounts, &program_id, &worker_key);

    ok(&[
        "export-sketch",
        "--weights",
        &path("w.ptq1"),
        "--dim-n",
        "128",
        "--max-rows",
        "2",
        "--out",
        &path("m.dsketch"),
    ]);

    let serve_args = |fee_and_keys: &[&str]| -> Vec<String> {
        [
            "--rpc-url",
            &rpc,
            "--program-id",
            &program,
            "serve",
            "--listen",
            "127.0.0.1:0",
            "--weights",
            &path("w.ptq1"),
            "--dim-n",
            "128",
            "--max-rows",
            "2",
            "--keypair",
            &worker_kp,
        ]
        .iter()
        .chain(fee_and_keys)
        .map(|a| a.to_string())
        .collect()
    };
    // Without the Ed448 identity its receipts could carry no key a payer pins: a paid worker
    // refuses to start instead of doing work nobody pays for.
    let unpinned = serve_args(&[]);
    let err = fails(&unpinned.iter().map(String::as_str).collect::<Vec<_>>());
    assert!(err.contains("a paid worker signs receipts with the ML-DSA-44 key"), "{err}");

    let serve = |cheat: bool| {
        let journal = path(if cheat { "cheat.journal" } else { "worker.journal" });
        let mut args = serve_args(&["--derive-operator-keys", "--ed448-journal", &journal]);
        if cheat {
            args.extend(["--cheat-cell".to_string(), "1:7".to_string()]);
        }
        Daemon::spawn(&args.iter().map(String::as_str).collect::<Vec<_>>())
    };
    let worker = serve(false);

    let k = DEFAULT_DIM_K;
    let x: Vec<i8> = (0..2 * k).map(|i| ((i * 31 + i / 7) % 9) as i8 - 4).collect();
    std::fs::write(path("x.i8"), x.iter().map(|&v| v as u8).collect::<Vec<_>>()).unwrap();
    let w = Ptq1MatrixWorker::new_with_k(2, k as u32, 128)
        .unwrap()
        .with_weight_tiles(weights.clone())
        .unwrap()
        .decode_int_weights()
        .unwrap();
    let expected: Vec<i64> = (0..2)
        .flat_map(|r| {
            let (x, w) = (&x, &w);
            (0..128).map(move |c| {
                (0..k)
                    .map(|i| i64::from(x[r * k + i]) * i64::from(w[i * 128 + c]))
                    .sum::<i64>()
            })
        })
        .collect();

    let url = worker.field("url");
    let (sketch, input, out) = (path("m.dsketch"), path("x.i8"), path("y.i64"));

    // 1. Two prompts over persistent DRGBIN01 (0 B raw weights on client, 0 committees), each
    //    paid in PayWord ticks from the escrow session after its pre-decrypt check.
    let session = path("tab.session");
    // The escrow's payer signs the bind of every session `query` stages.
    let (payer_kp, payer_key) = keypair_file(d, "payer.json");
    open_tab(&accounts, program_id, worker_key.pubkey(), payer_key.pubkey(), Path::new(&session), 0x41);
    let stdout = ok(&[
        "--rpc-url",
        &rpc,
        "--program-id",
        &program,
        "query",
        "--worker",
        &url,
        "--tab-session",
        &session,
        "--keypair",
        &payer_kp,
        "--client-tier",
        "browser",
        "--dsketch",
        &sketch,
        "--input",
        &input,
        "--out",
        &out,
        "--prompts",
        "2",
    ]);
    assert!(stdout.contains("query OK [2/2]"), "{stdout}");
    assert!(stdout.contains("sk_reads=2"), "{stdout}");
    // The worker bills 1,000 lamports a prompt and a tick is 1,000 lamports.
    assert!(stdout.contains("accepted_fee=2000 paid_tick=2"), "{stdout}");
    let got: Vec<i64> = std::fs::read(&out)
        .unwrap()
        .chunks_exact(8)
        .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    assert_eq!(got, expected, "zero-committee StreamReinsPIRe must equal X * W");

    // 2. A second client process resumes the session file where the first stopped.
    let out_resumed = path("y_resumed.i64");
    let stdout_resumed = ok(&[
        "--rpc-url",
        &rpc,
        "--program-id",
        &program,
        "query",
        "--worker",
        &url,
        "--tab-session",
        &session,
        "--keypair",
        &payer_kp,
        "--client-tier",
        "browser",
        "--dsketch",
        &sketch,
        "--input",
        &input,
        "--out",
        &out_resumed,
        "--prompts",
        "1",
    ]);
    assert!(stdout_resumed.contains("query OK [1/1]"), "{stdout_resumed}");
    // Each 2-row prompt is billed per row (2 x 1,000): the third prompt brings the session to 6,000.
    assert!(stdout_resumed.contains("seq=3 accepted_fee=6000 paid_tick=6"), "{stdout_resumed}");
    let got_resumed: Vec<i64> = std::fs::read(&out_resumed)
        .unwrap()
        .chunks_exact(8)
        .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    assert_eq!(got_resumed, expected, "a resumed session must still recover X * W");

    // 3. A worker that flips one coefficient is refused pre-decrypt (0 sk reads, 0 ticks).
    let cheat = serve(true);
    let session_cheat = path("tab-cheat.session");
    open_tab(
        &accounts,
        program_id,
        worker_key.pubkey(),
        payer_key.pubkey(),
        Path::new(&session_cheat),
        0x43,
    );
    let err = fails(&[
        "--rpc-url",
        &rpc,
        "--program-id",
        &program,
        "query",
        "--worker",
        &cheat.field("url"),
        "--tab-session",
        &session_cheat,
        "--keypair",
        &payer_kp,
        "--client-tier",
        "browser",
        "--dsketch",
        &sketch,
        "--input",
        &input,
        "--prompts",
        "1",
    ]);
    assert!(
        // The worker extended one query of credit; the refused answer is never paid for.
        err.contains("ALERT: direct check REJECTED")
            && err.contains("0 sk reads, 0 ticks released, sketch retired"),
        "{err}"
    );

    // 4. Purged shard-quorum & SmolLM2 legacy subcommands must not appear in --help or be accepted.
    let help = run(&["--help"]);
    assert!(help.status.success());
    let help_text = format!(
        "{}{}",
        String::from_utf8_lossy(&help.stdout),
        String::from_utf8_lossy(&help.stderr)
    );
    assert!(help_text.contains("bonsai-infer") && help_text.contains("bonsai-reference"), "{help_text}");
    for removed in [
        "shard-serve",
        "quorum-query",
        "chat-export",
        "chat-serve",
        "chat-query",
        "chat-reference",
    ] {
        assert!(!help_text.contains(removed), "--help must not advertise removed '{removed}'");
        assert!(
            !dreggference_node::cli_total::handles(removed),
            "cli_total must not handle removed '{removed}'"
        );
        let _ = fails(&[removed]);
    }
}

// ---------------------------------------------------------------------------------------------
// Synthetic Ternary Bonsai 2.5 (PTQ1_0 GGUF) unified CLI end-to-end tests
// ---------------------------------------------------------------------------------------------

fn lcg(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state >> 16
}

fn f32_to_f16_pos(v: f32) -> u16 {
    let bits = v.to_bits();
    let exp = ((bits >> 23) & 0xff) as i32 - 127 + 15;
    let mant = (bits >> 13) & 0x03ff;
    if exp <= 0 {
        0x0001
    } else if exp >= 31 {
        0x7bff
    } else {
        ((exp as u16) << 10) | (mant as u16)
    }
}

fn put_gguf_string(v: &mut Vec<u8>, s: &str) {
    v.extend_from_slice(&(s.len() as u64).to_le_bytes());
    v.extend_from_slice(s.as_bytes());
}

fn put_kv_str(v: &mut Vec<u8>, k: &str, val: &str) {
    put_gguf_string(v, k);
    v.extend_from_slice(&8u32.to_le_bytes());
    put_gguf_string(v, val);
}

fn put_kv_u32(v: &mut Vec<u8>, k: &str, val: u32) {
    put_gguf_string(v, k);
    v.extend_from_slice(&4u32.to_le_bytes());
    v.extend_from_slice(&val.to_le_bytes());
}

fn put_kv_f32(v: &mut Vec<u8>, k: &str, val: f32) {
    put_gguf_string(v, k);
    v.extend_from_slice(&6u32.to_le_bytes());
    v.extend_from_slice(&val.to_le_bytes());
}

fn put_kv_bool(v: &mut Vec<u8>, k: &str, val: bool) {
    put_gguf_string(v, k);
    v.extend_from_slice(&7u32.to_le_bytes());
    v.push(u8::from(val));
}

fn synth_ptq1_bytes(k: usize, n: usize, scale: f32, seed: &mut u64) -> Vec<u8> {
    let kb = k / 128;
    let mut raw = Vec::with_capacity(n * kb * 28);
    for col in 0..n {
        let col_mult = 0.5 + ((col % 7) as f32) * 0.25;
        for _ in 0..kb {
            for b in 0..25 {
                let _ = b;
                raw.push((lcg(seed) % 243) as u8);
            }
            raw.push((lcg(seed) % 27) as u8);
            let jitter = 0.8 + 0.4 * ((lcg(seed) % 100) as f32 / 100.0);
            raw.extend_from_slice(&f32_to_f16_pos(scale * col_mult * jitter).to_le_bytes());
        }
    }
    raw
}

fn synth_f32_bytes(len: usize, lo: f32, hi: f32, seed: &mut u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(len * 4);
    for _ in 0..len {
        let u = (lcg(seed) % 10_000) as f32 / 10_000.0;
        out.extend_from_slice(&(lo + (hi - lo) * u).to_le_bytes());
    }
    out
}

/// Write a valid 2-layer (`1 GDN + 1 GQA`) Ternary Bonsai 2.5 `PTQ1_0` GGUF v3 fixture on disk.
fn write_synthetic_bonsai_gguf(path: &Path) {
    let d = 256usize;
    let inter = 512usize;
    let vocab = 128usize;
    let hblock = 128usize;
    let nk = 2usize;
    let nv = 2usize;
    let hd = 128usize;
    let ck = 4usize;
    let qkv_d = 2 * nk * hd + nv * hd; // 768
    let v_d = nv * hd; // 256
    let nh = 4usize;
    let nkv = 2usize;
    let ahd = 64usize;

    let mut seed = 0xB05A_2501u64;
    let signs_d: Vec<i8> = (0..d)
        .map(|i| if (i + lcg(&mut seed) as usize) % 2 == 0 { 1 } else { -1 })
        .collect();
    let signs_i: Vec<i8> = (0..inter)
        .map(|i| if (i + lcg(&mut seed) as usize) % 2 == 0 { 1 } else { -1 })
        .collect();

    let mut kv = Vec::new();
    let mut kv_count = 0u64;
    let mut add_kv = |f: &dyn Fn(&mut Vec<u8>)| {
        f(&mut kv);
        kv_count += 1;
    };
    add_kv(&|v| put_kv_str(v, "general.architecture", "qwen35"));
    add_kv(&|v| put_kv_str(v, "general.name", "Ternary-Bonsai-2.5-Synthetic-2L"));
    add_kv(&|v| put_kv_u32(v, "qwen35.block_count", 2));
    add_kv(&|v| put_kv_u32(v, "qwen35.embedding_length", d as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.feed_forward_length", inter as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.vocab_size", vocab as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.full_attention_interval", 2));
    add_kv(&|v| put_kv_u32(v, "qwen35.attention.head_count", nh as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.attention.head_count_kv", nkv as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.attention.key_length", ahd as u32));
    add_kv(&|v| put_kv_f32(v, "qwen35.attention.layer_norm_rms_epsilon", 1e-6));
    add_kv(&|v| put_kv_u32(v, "qwen35.rope.dimension_count", 16));
    add_kv(&|v| put_kv_f32(v, "qwen35.rope.freq_base", 1e7));
    add_kv(&|v| put_kv_u32(v, "qwen35.ssm.conv_kernel", ck as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.ssm.state_size", hd as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.ssm.group_count", nk as u32));
    add_kv(&|v| put_kv_u32(v, "qwen35.ssm.time_step_rank", nv as u32));
    add_kv(&|v| put_kv_u32(v, "prism.hadamard.version", 2));
    add_kv(&|v| put_kv_u32(v, "prism.hadamard.block_size", hblock as u32));
    add_kv(&|v| put_kv_str(v, "prism.hadamard.transform", "normalized-sylvester-walsh-hadamard"));
    add_kv(&|v| put_kv_str(v, "prism.hadamard.axis", "input-last-dimension"));
    add_kv(&|v| put_kv_str(v, "prism.hadamard.sign_mode", "explicit"));
    add_kv(&|v| put_kv_bool(v, "prism.hadamard.tied_output", true));

    // prism.hadamard.inverse_weight_names = ["token_embd.weight"]
    put_gguf_string(&mut kv, "prism.hadamard.inverse_weight_names");
    kv.extend_from_slice(&9u32.to_le_bytes());
    kv.extend_from_slice(&8u32.to_le_bytes());
    kv.extend_from_slice(&1u64.to_le_bytes());
    put_gguf_string(&mut kv, "token_embd.weight");
    kv_count += 1;

    // prism.hadamard.sign_widths = [d, inter]
    put_gguf_string(&mut kv, "prism.hadamard.sign_widths");
    kv.extend_from_slice(&9u32.to_le_bytes());
    kv.extend_from_slice(&4u32.to_le_bytes());
    kv.extend_from_slice(&2u64.to_le_bytes());
    kv.extend_from_slice(&(d as u32).to_le_bytes());
    kv.extend_from_slice(&(inter as u32).to_le_bytes());
    kv_count += 1;

    // prism.hadamard.sign_values
    put_gguf_string(&mut kv, "prism.hadamard.sign_values");
    kv.extend_from_slice(&9u32.to_le_bytes());
    kv.extend_from_slice(&1u32.to_le_bytes());
    kv.extend_from_slice(&((d + inter) as u64).to_le_bytes());
    for &s in signs_d.iter().chain(&signs_i) {
        kv.push(s as u8);
    }
    kv_count += 1;

    // tokenizer.ggml.tokens
    put_gguf_string(&mut kv, "tokenizer.ggml.tokens");
    kv.extend_from_slice(&9u32.to_le_bytes());
    kv.extend_from_slice(&8u32.to_le_bytes());
    kv.extend_from_slice(&(vocab as u64).to_le_bytes());
    for i in 0..vocab {
        put_gguf_string(&mut kv, &format!("t{i}"));
    }
    kv_count += 1;

    let mut tensors: Vec<(String, Vec<u64>, u32, Vec<u8>)> = Vec::new();
    let ones = |n: usize| -> Vec<u8> {
        let mut out = Vec::with_capacity(n * 4);
        for _ in 0..n {
            out.extend_from_slice(&1.0f32.to_le_bytes());
        }
        out
    };
    let const_f32 = |n: usize, val: f32| -> Vec<u8> {
        let mut out = Vec::with_capacity(n * 4);
        for _ in 0..n {
            out.extend_from_slice(&val.to_le_bytes());
        }
        out
    };

    // Embedding + final norm
    tensors.push((
        "token_embd.weight".into(),
        vec![d as u64, vocab as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, vocab, 0.06, &mut seed),
    ));
    tensors.push(("output_norm.weight".into(), vec![d as u64], GGML_TYPE_F32, ones(d)));

    // Layer 0: GDN
    tensors.push(("blk.0.attn_norm.weight".into(), vec![d as u64], GGML_TYPE_F32, ones(d)));
    tensors.push((
        "blk.0.attn_qkv.weight".into(),
        vec![d as u64, qkv_d as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, qkv_d, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.0.attn_gate.weight".into(),
        vec![d as u64, v_d as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, v_d, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.0.ssm_out.weight".into(),
        vec![v_d as u64, d as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(v_d, d, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.0.ssm_conv1d.weight".into(),
        vec![ck as u64, qkv_d as u64],
        GGML_TYPE_F32,
        synth_f32_bytes(qkv_d * ck, -0.3, 0.3, &mut seed),
    ));
    tensors.push(("blk.0.ssm_a".into(), vec![nv as u64], GGML_TYPE_F32, const_f32(nv, -0.4)));
    tensors.push(("blk.0.ssm_dt.bias".into(), vec![nv as u64], GGML_TYPE_F32, const_f32(nv, 0.1)));
    tensors.push((
        "blk.0.ssm_alpha.weight".into(),
        vec![d as u64, nv as u64],
        GGML_TYPE_F32,
        synth_f32_bytes(nv * d, -0.05, 0.05, &mut seed),
    ));
    tensors.push((
        "blk.0.ssm_beta.weight".into(),
        vec![d as u64, nv as u64],
        GGML_TYPE_F32,
        synth_f32_bytes(nv * d, -0.05, 0.05, &mut seed),
    ));
    tensors.push(("blk.0.ssm_norm.weight".into(), vec![hd as u64], GGML_TYPE_F32, ones(hd)));
    tensors.push(("blk.0.post_attention_norm.weight".into(), vec![d as u64], GGML_TYPE_F32, ones(d)));
    tensors.push((
        "blk.0.ffn_gate.weight".into(),
        vec![d as u64, inter as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, inter, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.0.ffn_up.weight".into(),
        vec![d as u64, inter as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, inter, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.0.ffn_down.weight".into(),
        vec![inter as u64, d as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(inter, d, 0.03, &mut seed),
    ));

    // Layer 1: Full GQA
    tensors.push(("blk.1.attn_norm.weight".into(), vec![d as u64], GGML_TYPE_F32, ones(d)));
    tensors.push((
        "blk.1.attn_q.weight".into(),
        vec![d as u64, (2 * nh * ahd) as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, 2 * nh * ahd, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.1.attn_k.weight".into(),
        vec![d as u64, (nkv * ahd) as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, nkv * ahd, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.1.attn_v.weight".into(),
        vec![d as u64, (nkv * ahd) as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, nkv * ahd, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.1.attn_output.weight".into(),
        vec![(nh * ahd) as u64, d as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(nh * ahd, d, 0.04, &mut seed),
    ));
    tensors.push(("blk.1.attn_q_norm.weight".into(), vec![ahd as u64], GGML_TYPE_F32, ones(ahd)));
    tensors.push(("blk.1.attn_k_norm.weight".into(), vec![ahd as u64], GGML_TYPE_F32, ones(ahd)));
    tensors.push(("blk.1.post_attention_norm.weight".into(), vec![d as u64], GGML_TYPE_F32, ones(d)));
    tensors.push((
        "blk.1.ffn_gate.weight".into(),
        vec![d as u64, inter as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, inter, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.1.ffn_up.weight".into(),
        vec![d as u64, inter as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(d, inter, 0.04, &mut seed),
    ));
    tensors.push((
        "blk.1.ffn_down.weight".into(),
        vec![inter as u64, d as u64],
        GGML_TYPE_PTQ1_0,
        synth_ptq1_bytes(inter, d, 0.03, &mut seed),
    ));

    let mut header = Vec::new();
    header.extend_from_slice(b"GGUF");
    header.extend_from_slice(&3u32.to_le_bytes());
    header.extend_from_slice(&(tensors.len() as u64).to_le_bytes());
    header.extend_from_slice(&kv_count.to_le_bytes());
    header.extend_from_slice(&kv);

    let mut data = Vec::new();
    for (name, dims, ty, bytes) in &tensors {
        put_gguf_string(&mut header, name);
        header.extend_from_slice(&(dims.len() as u32).to_le_bytes());
        for &dim in dims {
            header.extend_from_slice(&dim.to_le_bytes());
        }
        header.extend_from_slice(&ty.to_le_bytes());
        header.extend_from_slice(&(data.len() as u64).to_le_bytes());
        data.extend_from_slice(bytes);
        while data.len() % 32 != 0 {
            data.push(0);
        }
    }
    while header.len() % 32 != 0 {
        header.push(0);
    }
    header.extend_from_slice(&data);
    std::fs::write(path, header).unwrap();
}

#[test]
fn bonsai_infer_cli_matches_bonsai_reference_and_rejects_unpinned_worker() {
    let dir = tempfile::tempdir().unwrap();
    let gguf = dir.path().join("bonsai_2l.gguf");
    write_synthetic_bonsai_gguf(&gguf);
    let gguf_s = gguf.to_str().unwrap();

    // 1. Streaming GGUF v3 import produces per-column .ptq1 tiles + import.json manifest.
    let imported = dir.path().join("imported");
    let imp_out = ok(&[
        "import-gguf",
        "--gguf",
        gguf_s,
        "--out-dir",
        imported.to_str().unwrap(),
    ]);
    assert!(imp_out.contains("import-gguf OK"), "{imp_out}");
    let manifest = ImportManifest::load(&imported).unwrap();
    assert_eq!(manifest.matrices.len(), 13, "1 GDN (6) + 1 GQA (7) = 13 PTQ1_0 matrices");

    // 2. Default bonsai-infer without --worker/--worker-pubkey or --in-process-dev MUST fail closed.
    let err = fails(&["bonsai-infer", "--gguf", gguf_s]);
    assert!(err.contains("requires --worker"), "{err}");

    // 3. bonsai-infer (--in-process-dev --verify-fp32) matches bonsai-reference token-for-token.
    let reference = ok(&[
        "bonsai-reference",
        "--gguf",
        gguf_s,
        "--tokens",
        "1,2,3,4",
        "--max-new",
        "3",
    ]);
    let confidential = ok(&[
        "bonsai-infer",
        "--gguf",
        gguf_s,
        "--in-process-dev",
        "--tokens",
        "1,2,3,4",
        "--max-new",
        "3",
        "--verify-fp32",
    ]);
    assert!(confidential.contains("bonsai-infer OK"), "{confidential}");
    assert!(confidential.contains("exact_top1_parity=true"), "{confidential}");
    assert_eq!(
        line(&confidential, "generated_tokens="),
        line(&reference, "generated_tokens="),
        "confidential StreamReinsPIRe Bonsai CLI must match FP32 reference token-for-token"
    );
}

#[test]
#[ignore = "needs DREGG_BONSAI_GGUF=<path to Ternary-Bonsai-2.5 PTQ1_0 GGUF>"]
fn confidential_bonsai_gguf_equals_reference_token_for_token() {
    let gguf = PathBuf::from(std::env::var("DREGG_BONSAI_GGUF").expect("DREGG_BONSAI_GGUF"));
    let max_new = std::env::var("DREGG_BONSAI_MAX_NEW").unwrap_or_else(|_| "4".to_string());
    let gguf_s = gguf.to_str().unwrap();

    let reference = ok(&["bonsai-reference", "--gguf", gguf_s, "--max-new", &max_new]);
    let confidential = ok(&[
        "bonsai-infer",
        "--gguf",
        gguf_s,
        "--in-process-dev",
        "--max-new",
        &max_new,
        "--verify-fp32",
    ]);
    assert!(confidential.contains("exact_top1_parity=true"), "{confidential}");
    assert_eq!(
        line(&confidential, "generated_tokens="),
        line(&reference, "generated_tokens=")
    );
}
