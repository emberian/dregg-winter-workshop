// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Runnable `dreggference-node` CLI binary for localnet (`http://127.0.0.1:8899`) and
//! Solana Devnet (`https://api.devnet.solana.com`). Strictly blocks Solana Mainnet-Beta.

use std::env;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dark_pouw::stream_reinspire::{DirectStreamSketch, StreamParams};
use dark_pouw::xof::SeedSource;
use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::binwire::QueryBinReq;
use dreggference_node::cli_total;
use dreggference_node::chain::{derive_ata, load_keypair_file, ChainClient, RpcChainClient};
use dreggference_node::channel::{
    ChannelSessionError, ColumnWatcher, Evidence, KeygateSigner, LocalSigner, StateSigner,
    UserChannel,
};
use dreggference_node::http_node::{
    HttpWatcherClient, HttpWorkerClient, QueryRequest, SettleChannelRequest, WatcherHttpServer,
    WatcherServerConfig, WorkerEd448PersistentConfig, WorkerHttpServer, WorkerServerConfig,
    STREAM_CRS,
};
use dreggference_node::inference::{
    ClientTier, MobileEdgeSpecRunner, ModelSketchBundle, Ptq1MatrixWorker, SecurityTier,
    StageSettledVerifier, StreamReinsPireClient, ThinClientHint, PTJ1_K,
};
use dreggference_node::worker_ed448::DEFAULT_SIGNER_CACHE_CAPACITY;
use dreggference_sdk::channel::{
    ix_force_close_finalize, ix_force_close_init, ix_open_channel, ChannelKeys, ChannelToken,
};
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_init_config, ix_register_model,
    token_2022_program_address,
};
use dreggference_wire::channel::{Channel, DisputedReceipt, CHANNEL_DISC};
use dreggference_wire::protocol::{
    disc, InitConfigArgs, ModelRecord, OperatorBond, RegisterModelArgs, DEFAULT_SLASH_BPS,
    DEFAULT_TREASURY_BPS, NATIVE_SOL_MINT,
};
use ed25519_dalek::SigningKey;
use solana_address::Address;
use solana_signer::Signer;

fn print_usage() {
    eprintln!(
        r#"dreggference-node — Post-Quantum Confidential AI Inference Node (Localnet / Devnet)

USAGE:
  dreggference-node [--rpc-url <URL>] [--program-id <PUBKEY>] <SUBCOMMAND> [OPTIONS]

GLOBAL OPTIONS:
  --rpc-url <URL>        Solana JSON-RPC URL (default: $DREGG_RPC_URL or http://127.0.0.1:8899)
  --program-id <PUBKEY>  Deployed dreggference-program ID (or $DREGG_PROGRAM_ID)

ON-CHAIN ADMIN & CHANNELS:
  init-config            Initialize ProtocolConfig & OperatorRegistry PDAs
  register-model         Register a PTQ1_0 model (court widths K in {{5120, 6144, 10240, 17408}})
  bond                   Bond Token-2022 $DREGG stake into an OperatorBondVault PDA
  open-channel           Open a DRGCHN01 channel (SOL or Token-2022 $DREGG / SPL)
  force-close-channel    Force-close an open DRGCHN01 channel (init + finalize) and refund 100% rent/deposit
  status                 Inspect live ProtocolConfig, OperatorBonds, and DRGCHN01 channels

OFF-CHAIN PREPARATION:
  import-gguf            Transcode the PTQ1_0 projection tensors of a GGUF v3 file into column-tile .ptq1
                         files plus import.json (--gguf FILE --out-dir DIR [--layers A..B | A..=B]
                         [--compute-court-roots] [--security 80|128])
  export-sketch          Export compact signed DRGSKT02 zero-weight client verification bundle
                         (--weights FILE --dim-k K --dim-n N | --matrix K:N:FILE ... | --import-dir DIR --out model.sketch)
  prepare-matrix-hint WEIGHTS N FILE [--dim-k K] [--security 80|128] [--lwe-dim D]
                         Precompute reusable zero-weight TCH1 hint (Everyday80 D=1536 default)
  prepare-settled-verifier WEIGHTS N WORKER_PK FILE [--dim-k K]
                         Precompute zero-weight SSV1 pre-decrypt Settled verifier

NETWORKED BINARY (`DRGBIN01`) & HTTP/1.1 KEEP-ALIVE NODES:
  serve                  Run GPU worker (--listen HOST:PORT --weights FILE [--matrix K:N:FILE ...] --keypair KP
                         [--ed448-key FILE --ed448-journal FILE [--ed448-epoch N] [--ed448-pq-root HEX] [--ed448-cache-capacity N]])
  query                  Stream verified confidential queries (--worker URL --channel PDA ...)
                         Tiers: --client-tier laptop (mmap --weights) | mobile (--sketch + EdgeSovereignHead/SpecBatcher T=8)
                                | browser (--sketch only, 0 B weights, Watcher auto-slash on cheat).
                         Defaults to Everyday80 (--security 80), persistent DRGBIN01 binary framing,
                         wavefront ksk pre-staging, and b*-only compact downlink (0 B of Y_q5/Z_wrap).
  watcher                Run zero-leakage Bounty Watcher (--listen HOST:PORT --weights FILE [--matrix K:N:FILE ...])
"#
    );
    eprintln!("{}", cli_total::USAGE);
}

struct ArgParser {
    args: Vec<String>,
    idx: usize,
}

impl ArgParser {
    fn new(args: Vec<String>) -> Self {
        Self { args, idx: 0 }
    }
    fn peek(&self) -> Option<&str> {
        self.args.get(self.idx).map(String::as_str)
    }
    fn next(&mut self) -> Option<String> {
        if self.idx < self.args.len() {
            let s = self.args[self.idx].clone();
            self.idx += 1;
            Some(s)
        } else {
            None
        }
    }
    fn take_val(&mut self, flag: &str) -> Result<String, String> {
        self.next()
            .ok_or_else(|| format!("missing value for {flag}"))
    }
}

fn parse_addr(s: &str, name: &str) -> Result<Address, String> {
    s.parse::<Address>()
        .map_err(|e| format!("invalid {name} pubkey '{s}': {e}"))
}

fn parse_hex_fixed<const N: usize>(s: &str, name: &str) -> Result<[u8; N], String> {
    let clean = s.strip_prefix("0x").unwrap_or(s);
    if clean.len() != N * 2 {
        return Err(format!("{name} must be {} hex chars", N * 2));
    }
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&clean[2 * i..2 * i + 2], 16)
            .map_err(|e| format!("invalid hex in {name}: {e}"))?;
    }
    Ok(out)
}

fn hex_of(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn load_ed448_signing_key(path: &std::path::Path) -> Result<Ed448SigningKey, String> {
    let raw = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if raw.len() == 57 {
        let seed: [u8; 57] = raw.try_into().expect("57");
        return Ok(Ed448SigningKey::from_seed(seed));
    }
    if let Ok(s) = std::str::from_utf8(&raw) {
        let trimmed = s.trim();
        if let Ok(seed) = parse_hex_fixed::<57>(trimmed, "ed448-key") {
            return Ok(Ed448SigningKey::from_seed(seed));
        }
        if let Ok(bytes) = serde_json::from_str::<Vec<u8>>(trimmed) {
            if bytes.len() == 57 || bytes.len() == 114 {
                let seed: [u8; 57] = bytes[..57].try_into().expect("57");
                return Ok(Ed448SigningKey::from_seed(seed));
            }
        }
    }
    Err(format!(
        "{}: expected 57-byte Ed448 seed (57 raw bytes, 114 hex chars, or 57/114-byte JSON array)",
        path.display()
    ))
}

fn run() -> Result<(), String> {
    let raw: Vec<String> = env::args().skip(1).collect();
    if raw.is_empty() || raw.iter().any(|a| a == "-h" || a == "--help") {
        print_usage();
        return Ok(());
    }

    let mut rpc_url =
        env::var("DREGG_RPC_URL").unwrap_or_else(|_| "http://127.0.0.1:8899".to_string());
    let mut program_id_opt = env::var("DREGG_PROGRAM_ID").ok();

    let mut p = ArgParser::new(raw);
    while let Some(tok) = p.peek() {
        match tok {
            "--rpc-url" => {
                p.next();
                rpc_url = p.take_val("--rpc-url")?;
            }
            "--program-id" => {
                p.next();
                program_id_opt = Some(p.take_val("--program-id")?);
            }
            _ => break,
        }
    }

    let sub = p
        .next()
        .ok_or_else(|| "missing subcommand (run with --help)".to_string())?;

    if cli_total::handles(&sub) {
        let rest = std::iter::from_fn(|| p.next()).collect();
        return cli_total::run(&sub, &rpc_url, program_id_opt.as_deref(), rest);
    }

    // Offline preparation subcommands do not require RPC or --program-id.
    match sub.as_str() {
        "import-gguf" => return cmd_import_gguf(&mut p),
        "export-sketch" => return cmd_export_sketch(&mut p),
        "prepare-matrix-hint" => return cmd_prepare_matrix_hint(&mut p),
        "prepare-settled-verifier" => return cmd_prepare_settled_verifier(&mut p),
        _ => {}
    }

    let program_id = parse_addr(
        program_id_opt
            .as_deref()
            .ok_or("missing --program-id (or DREGG_PROGRAM_ID)")?,
        "program-id",
    )?;

    match sub.as_str() {
        "serve" => return cmd_serve(rpc_url, program_id, &mut p),
        "query" => return cmd_query(rpc_url, program_id, &mut p),
        "watcher" => return cmd_watcher(rpc_url, program_id, &mut p),
        _ => {}
    }

    let mut rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
    let genesis = rpc.verify_not_mainnet().map_err(|e| e.to_string())?;

    match sub.as_str() {
        "init-config" => cmd_init_config(&mut rpc, program_id, &mut p),
        "register-model" => cmd_register_model(&mut rpc, program_id, &mut p),
        "bond" => cmd_bond(&mut rpc, program_id, &mut p),
        "open-channel" => cmd_open_channel(&mut rpc, program_id, &mut p),
        "force-close-channel" => cmd_force_close_channel(&mut rpc, program_id, &mut p),
        "status" => cmd_status(&rpc, program_id, &genesis),
        other => Err(format!("unknown subcommand '{other}' (run with --help)")),
    }
}

fn parse_matrix_spec(spec: &str) -> Result<(u32, u32, PathBuf), String> {
    let mut parts = spec.splitn(3, ':');
    let k: u32 = parts
        .next()
        .ok_or("bad --matrix spec (expected K:N:PATH)")?
        .parse()
        .map_err(|_| "bad K in --matrix K:N:PATH")?;
    let n: u32 = parts
        .next()
        .ok_or("bad --matrix spec (expected K:N:PATH)")?
        .parse()
        .map_err(|_| "bad N in --matrix K:N:PATH")?;
    let path = PathBuf::from(
        parts
            .next()
            .ok_or("bad --matrix spec (expected K:N:PATH)")?,
    );
    Ok((k, n, path))
}

/// `A..B` (half-open) or `A..=B` (inclusive) block range.
fn parse_layer_range(s: &str) -> Result<std::ops::Range<u32>, String> {
    let bad = || format!("bad --layers '{s}' (expected A..B or A..=B)");
    let (a, b, inclusive) = match s.split_once("..=") {
        Some((a, b)) => (a, b, true),
        None => {
            let (a, b) = s.split_once("..").ok_or_else(bad)?;
            (a, b, false)
        }
    };
    let (a, b): (u32, u32) = (a.parse().map_err(|_| bad())?, b.parse().map_err(|_| bad())?);
    let end = if inclusive { b.checked_add(1).ok_or_else(bad)? } else { b };
    if a >= end {
        return Err(bad());
    }
    Ok(a..end)
}

fn cmd_import_gguf(p: &mut ArgParser) -> Result<(), String> {
    let (mut gguf, mut out_dir, mut layers) = (None, None, None);
    let mut opts = dreggference_node::gguf_import::ImportOptions::default();
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--gguf" => gguf = Some(PathBuf::from(p.take_val("--gguf")?)),
            "--out-dir" => out_dir = Some(PathBuf::from(p.take_val("--out-dir")?)),
            "--layers" => layers = Some(parse_layer_range(&p.take_val("--layers")?)?),
            "--compute-court-roots" => opts.compute_court_roots = true,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|_| "bad --security")?;
                opts.security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--allow-insecure-test-ring" => {
                let n: usize = p
                    .take_val("--allow-insecure-test-ring")?
                    .parse()
                    .map_err(|_| "bad --allow-insecure-test-ring")?;
                opts.stream_params_override = Some(StreamParams::insecure_test(n));
            }
            other => return Err(format!("unknown option for import-gguf: '{other}'")),
        }
    }
    let gguf = gguf.ok_or("missing --gguf <path>")?;
    let out_dir = out_dir.ok_or("missing --out-dir <dir>")?;
    let m = dreggference_node::gguf_import::import_gguf_with_options(&gguf, &out_dir, layers, opts)
        .map_err(|e| e.to_string())?;
    for x in &m.matrices {
        println!(
            "  [{}] {} K={} N={} mode={:?} col_scales={} max_step={:.6e} scale_rel_err max={:.4} mean={:.5} rms={:.5} root={}{}{}",
            x.matrix_idx,
            x.tensor,
            x.dim_k,
            x.dim_n,
            x.scale_mode,
            x.col_scales.len(),
            x.scale_step,
            x.max_scale_rel_err,
            x.mean_scale_rel_err,
            x.rms_scale_rel_err,
            x.weight_root,
            x.w_mat_root
                .as_deref()
                .map(|r| format!(" w_mat_root={r}"))
                .unwrap_or_default(),
            x.h_mat_root
                .as_deref()
                .map(|r| format!(" h_mat_root={r}"))
                .unwrap_or_default()
        );
    }
    println!(
        "import-gguf OK | arch={} hadamard_v={} block={} mtp={} court_roots={} matrices={} manifest_root={} out={}",
        m.architecture.as_deref().unwrap_or("?"),
        m.hadamard.as_ref().map(|h| h.version).unwrap_or(0),
        m.hadamard.as_ref().map(|h| h.block_size).unwrap_or(0),
        m.has_mtp,
        opts.compute_court_roots,
        m.matrices.len(),
        m.manifest_root,
        out_dir.display()
    );
    Ok(())
}

fn cmd_export_sketch(p: &mut ArgParser) -> Result<(), String> {
    let mut weights_path: Option<PathBuf> = None;
    let mut matrix_specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut out_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut dim_k: u32 = PTJ1_K as u32;
    let mut dim_n: u32 = 128;
    let mut max_rows: usize = 1;
    let mut security = SecurityTier::Everyday80;
    let mut sign_kp_path: Option<PathBuf> = None;
    let mut worker_pk_opt: Option<Address> = None;
    let mut test_ring_n: Option<usize> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--matrix" => matrix_specs.push(parse_matrix_spec(&p.take_val("--matrix")?)?),
            "--import-dir" => {
                let dir = PathBuf::from(p.take_val("--import-dir")?);
                let m = dreggference_node::gguf_import::ImportManifest::load(&dir).map_err(|e| e.to_string())?;
                matrix_specs.extend(m.matrix_specs(&dir));
            }
            "--out" => out_path = Some(PathBuf::from(p.take_val("--out")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|_| "bad --dim-k")?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|_| "bad --dim-n")?,
            "--max-rows" => max_rows = p.take_val("--max-rows")?.parse().map_err(|_| "bad --max-rows")?,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|_| "bad --security")?;
                security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--sign-keypair" => sign_kp_path = Some(PathBuf::from(p.take_val("--sign-keypair")?)),
            "--worker-pubkey" => {
                worker_pk_opt = Some(parse_addr(&p.take_val("--worker-pubkey")?, "worker-pubkey")?)
            }
            "--allow-insecure-test-ring" => {
                test_ring_n = Some(
                    p.take_val("--allow-insecure-test-ring")?
                        .parse()
                        .map_err(|_| "bad --allow-insecure-test-ring")?,
                );
            }
            other => return Err(format!("unknown option for export-sketch: '{other}'")),
        }
    }

    let out = out_path.ok_or("missing --out <model.sketch>")?;
    let mut workers = Vec::new();
    if let Some(wp) = weights_path {
        workers.push(
            Ptq1MatrixWorker::from_mmap(max_rows as u32, dim_k, dim_n, &wp)
                .map_err(|e| e.to_string())?,
        );
    }
    for (mk, mn, mp) in matrix_specs {
        workers.push(
            Ptq1MatrixWorker::from_mmap(max_rows as u32, mk, mn, &mp).map_err(|e| e.to_string())?,
        );
    }
    if workers.is_empty() {
        return Err("provide --weights <PTQ1> or at least one --matrix K:N:PATH".into());
    }
    let signer_sk = match sign_kp_path {
        Some(ref kp_path) => {
            let kp = load_keypair_file(kp_path).map_err(|e| e.to_string())?;
            let seed: [u8; 32] = kp.to_bytes()[..32].try_into().unwrap();
            Some(SigningKey::from_bytes(&seed))
        }
        None => None,
    };
    let worker_pk = worker_pk_opt.map(|a| a.to_bytes()).unwrap_or([0; 32]);
    let bundle = ModelSketchBundle::build(
        model_id,
        security,
        test_ring_n.map(StreamParams::insecure_test),
        &STREAM_CRS,
        max_rows,
        worker_pk,
        &workers,
        signer_sk.as_ref(),
    )
    .map_err(|e| e.to_string())?;
    let written = bundle.write_file(&out).map_err(|e| e.to_string())?;
    println!(
        "export-sketch OK | model_id={} matrices={} tier={} manifest_root={} signed={} bytes={} out={}",
        bundle.model_id,
        bundle.matrices.len(),
        security.name(),
        hex_of(&bundle.manifest_root),
        bundle.signer_pk != [0; 32],
        written,
        out.display()
    );
    Ok(())
}

fn cmd_prepare_matrix_hint(p: &mut ArgParser) -> Result<(), String> {
    let weights = std::fs::read(p.take_val("weights")?).map_err(|e| e.to_string())?;
    let cols: u32 = p
        .take_val("columns")?
        .parse()
        .map_err(|_| "invalid columns")?;
    let path = PathBuf::from(p.take_val("hint path")?);
    let mut dim_k: u32 = PTJ1_K as u32;
    let mut tier = SecurityTier::Everyday80;
    let mut lwe_dim_override: Option<usize> = None;
    let mut allow_insecure = false;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|_| "bad --dim-k")?,
            "--security" => {
                let bits: u32 = p
                    .take_val("--security")?
                    .parse()
                    .map_err(|_| "bad --security")?;
                tier = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--lwe-dim" => {
                lwe_dim_override = Some(
                    p.take_val("--lwe-dim")?
                        .parse()
                        .map_err(|_| "bad --lwe-dim")?,
                );
            }
            "--allow-insecure-test-dim" => allow_insecure = true,
            other => return Err(format!("unknown option '{other}'")),
        }
    }
    let lwe_dim = lwe_dim_override.unwrap_or_else(|| tier.thin_lwe_dim_q5());
    let worker = Ptq1MatrixWorker::new_with_k(1, dim_k, cols)
        .and_then(|w| w.with_weight_tiles(weights))
        .map_err(|e| e.to_string())?;
    let hint = ThinClientHint::precompute_with_policy(&worker, lwe_dim, allow_insecure)
        .map_err(|e| e.to_string())?;
    hint.write_file(&path).map_err(|e| e.to_string())?;
    println!(
        "prepare-matrix-hint OK | tier={} lwe_dim={lwe_dim} dims={dim_k}x{cols} path={}",
        tier.name(),
        path.display()
    );
    Ok(())
}

fn cmd_prepare_settled_verifier(p: &mut ArgParser) -> Result<(), String> {
    let weights = std::fs::read(p.take_val("weights")?).map_err(|e| e.to_string())?;
    let cols: u32 = p
        .take_val("columns")?
        .parse()
        .map_err(|_| "invalid columns")?;
    let worker_pk = parse_addr(&p.take_val("worker_pk")?, "worker_pk")?;
    let path = PathBuf::from(p.take_val("output path")?);
    let mut dim_k: u32 = PTJ1_K as u32;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|_| "bad --dim-k")?,
            other => return Err(format!("unknown option '{other}'")),
        }
    }
    let worker = Ptq1MatrixWorker::new_with_k(1, dim_k, cols)
        .and_then(|w| w.with_weight_tiles(weights))
        .map_err(|e| e.to_string())?;
    let v = StageSettledVerifier::precompute(0, worker_pk.to_bytes(), &worker)
        .map_err(|e| e.to_string())?;
    v.write_file(&path).map_err(|e| e.to_string())?;
    println!(
        "prepare-settled-verifier OK | dims={dim_k}x{cols} path={}",
        path.display()
    );
    Ok(())
}

fn cmd_init_config(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut dregg_mint = dregg_mint_address();
    let mut treasury: Option<Address> = None;
    let mut court: Option<Address> = None;
    let mut unbond_slots: u64 = 600;
    let mut challenge_window_slots: u64 = 10;
    let mut max_bond_cap: u64 = 100_000_000_000;
    let mut min_operator_bond: u64 = 1_000_000_000;
    let mut dregg_decimals: u8 = 6;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--dregg-mint" => dregg_mint = parse_addr(&p.take_val("--dregg-mint")?, "dregg-mint")?,
            "--treasury" => treasury = Some(parse_addr(&p.take_val("--treasury")?, "treasury")?),
            "--col-dispute-program" => {
                court = Some(parse_addr(
                    &p.take_val("--col-dispute-program")?,
                    "col-dispute-program",
                )?)
            }
            "--unbond-slots" => {
                unbond_slots = p.take_val("--unbond-slots")?.parse().map_err(|e| format!("{e}"))?
            }
            "--challenge-window-slots" => {
                challenge_window_slots = p
                    .take_val("--challenge-window-slots")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--max-bond-cap" => {
                max_bond_cap = p.take_val("--max-bond-cap")?.parse().map_err(|e| format!("{e}"))?
            }
            "--min-bond" => {
                min_operator_bond = p.take_val("--min-bond")?.parse().map_err(|e| format!("{e}"))?
            }
            "--dregg-decimals" => {
                dregg_decimals = p
                    .take_val("--dregg-decimals")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            other => return Err(format!("unknown flag for init-config: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let treasury_addr = treasury.unwrap_or_else(|| kp.pubkey());
    let ix = ix_init_config(
        &program_id,
        &kp.pubkey(),
        &InitConfigArgs {
            col_dispute_program_id: *court.ok_or("missing --col-dispute-program")?.as_array(),
            dregg_mint: *dregg_mint.as_array(),
            builder_treasury: *treasury_addr.as_array(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots,
            challenge_window_slots,
            max_bond_cap,
            min_operator_bond,
            dregg_decimals,
        },
    );
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!("init-config OK | sig={} slot={} cu={}", tx.signature, tx.slot, tx.compute_units);
    Ok(())
}

fn cmd_register_model(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut merkle_root: Option<[u8; 32]> = None;
    let mut dim_m: u32 = 1;
    let mut dim_k: u32 = 5120;
    let mut dim_n: u32 = 128;
    let mut num_layers: u32 = 1;
    let mut creator: Option<Address> = None;
    let mut royalty_bps: u16 = 0;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--merkle-root-hex" => {
                merkle_root = Some(parse_hex_fixed::<32>(
                    &p.take_val("--merkle-root-hex")?,
                    "merkle-root-hex",
                )?)
            }
            "--dim-m" => dim_m = p.take_val("--dim-m")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|e| format!("{e}"))?,
            "--num-layers" => {
                num_layers = p.take_val("--num-layers")?.parse().map_err(|e| format!("{e}"))?
            }
            "--creator" => creator = Some(parse_addr(&p.take_val("--creator")?, "creator")?),
            "--royalty-bps" => {
                royalty_bps = p.take_val("--royalty-bps")?.parse().map_err(|e| format!("{e}"))?
            }
            other => return Err(format!("unknown flag for register-model: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let creator_addr = creator.unwrap_or_else(|| kp.pubkey());
    let ix = ix_register_model(
        &program_id,
        &kp.pubkey(),
        &RegisterModelArgs {
            model_id,
            ptq1_merkle_root: merkle_root.ok_or("missing --merkle-root-hex")?,
            dim_m,
            dim_k,
            dim_n,
            dim_r: 128,
            num_layers,
            block_admissible_flag: 1,
            creator_royalty_pubkey: *creator_addr.as_array(),
            royalty_bps,
        },
    );
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!(
        "register-model OK | model_id={model_id} num_layers={num_layers} dims={dim_k}x{dim_n} sig={} slot={} cu={}",
        tx.signature, tx.slot, tx.compute_units
    );
    Ok(())
}

fn cmd_bond(rpc: &mut RpcChainClient, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut dregg_mint_opt: Option<Address> = None;
    let mut operator_ata_opt: Option<Address> = None;
    let mut amount: u64 = 10_000_000_000;
    let mut auto_compound = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--dregg-mint" => {
                dregg_mint_opt = Some(parse_addr(&p.take_val("--dregg-mint")?, "dregg-mint")?)
            }
            "--operator-ata" => {
                operator_ata_opt = Some(parse_addr(&p.take_val("--operator-ata")?, "operator-ata")?)
            }
            "--amount" => amount = p.take_val("--amount")?.parse().map_err(|e| format!("{e}"))?,
            "--auto-compound" => auto_compound = true,
            other => return Err(format!("unknown flag for bond: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    let dregg_mint = dregg_mint_opt.unwrap_or_else(|| Address::new_from_array(cfg.dregg_mint));
    let operator_ata = operator_ata_opt
        .unwrap_or_else(|| derive_ata(&kp.pubkey(), &dregg_mint, &token_2022_program_address()));
    let ix = ix_bond_operator(
        &program_id,
        &kp.pubkey(),
        &operator_ata,
        &dregg_mint,
        amount,
        auto_compound,
    );
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!(
        "bond OK | operator={} amount={amount} auto_compound={auto_compound} sig={} slot={} cu={}",
        kp.pubkey(),
        tx.signature,
        tx.slot,
        tx.compute_units
    );
    Ok(())
}

fn cmd_open_channel(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut owner_kp_path: Option<PathBuf> = None;
    let mut user_pk: Option<Address> = None;
    let mut worker_pk: Option<Address> = None;
    let mut model_id: u64 = 1;
    let mut deposit: u64 = 1_000_000;
    let mut payment_mint: Option<Address> = None;
    let mut owner_ata: Option<Address> = None;
    let mut token_program: Option<Address> = None;
    let mut decimals: u8 = 6;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => owner_kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--user" => user_pk = Some(parse_addr(&p.take_val("--user")?, "user")?),
            "--worker" => worker_pk = Some(parse_addr(&p.take_val("--worker")?, "worker")?),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--deposit" => deposit = p.take_val("--deposit")?.parse().map_err(|e| format!("{e}"))?,
            "--payment-mint" => {
                payment_mint = Some(parse_addr(&p.take_val("--payment-mint")?, "payment-mint")?)
            }
            "--owner-ata" => owner_ata = Some(parse_addr(&p.take_val("--owner-ata")?, "owner-ata")?),
            "--token-program" => {
                token_program = Some(parse_addr(&p.take_val("--token-program")?, "token-program")?)
            }
            "--decimals" => decimals = p.take_val("--decimals")?.parse().map_err(|e| format!("{e}"))?,
            other => return Err(format!("unknown flag for open-channel: {other}")),
        }
    }

    let owner_kp = load_keypair_file(owner_kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let user = user_pk.unwrap_or_else(|| owner_kp.pubkey());
    let worker = worker_pk.ok_or("missing --worker")?;
    let open_slot = rpc.get_slot().map_err(|e| e.to_string())?;
    let keys = ChannelKeys::new(
        program_id,
        user,
        worker,
        owner_kp.pubkey(),
        model_id,
        open_slot,
    );
    let token = payment_mint.map(|mint| {
        let tp = token_program.unwrap_or_else(token_2022_program_address);
        let ata = owner_ata.unwrap_or_else(|| derive_ata(&owner_kp.pubkey(), &mint, &tp));
        (
            ChannelToken {
                mint,
                token_program: tp,
            },
            ata,
            decimals,
        )
    });
    let ix = ix_open_channel(&keys, deposit, token);
    let tx = rpc
        .send_and_confirm(&[ix], &owner_kp, &[&owner_kp])
        .map_err(|e| e.to_string())?;
    println!(
        "open-channel OK | channel={} nonce={} open_slot={} deposit={} sig={} cu={}",
        keys.address(),
        hex_of(&keys.nonce),
        open_slot,
        deposit,
        tx.signature,
        tx.compute_units
    );
    Ok(())
}

fn cmd_force_close_channel(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut owner_kp_path: Option<PathBuf> = None;
    let mut user_pk: Option<Address> = None;
    let mut worker_pk: Option<Address> = None;
    let mut model_id: u64 = 1;
    let mut nonce_hex: Option<String> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => owner_kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--user" => user_pk = Some(parse_addr(&p.take_val("--user")?, "user")?),
            "--worker" => worker_pk = Some(parse_addr(&p.take_val("--worker")?, "worker")?),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--nonce" => nonce_hex = Some(p.take_val("--nonce")?),
            other => return Err(format!("unknown flag for force-close-channel: {other}")),
        }
    }

    let owner_kp = load_keypair_file(owner_kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let user = user_pk.unwrap_or_else(|| owner_kp.pubkey());
    let worker = worker_pk.ok_or("missing --worker")?;
    let nonce = parse_hex_fixed::<32>(nonce_hex.as_deref().ok_or("missing --nonce")?, "nonce")?;
    let keys = ChannelKeys {
        program: program_id,
        user,
        worker,
        owner: owner_kp.pubkey(),
        model_id,
        nonce,
    };
    let onchain = rpc
        .fetch_channel(&keys.address())
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("channel {} not found on chain", keys.address()))?;
    let init_tx = if onchain.status == 0 {
        let init_ix = ix_force_close_init(&keys, &owner_kp.pubkey(), None);
        Some(
            rpc.send_and_confirm(&[init_ix], &owner_kp, &[&owner_kp])
                .map_err(|e| e.to_string())?,
        )
    } else {
        None
    };
    let updated = rpc
        .fetch_channel(&keys.address())
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("channel {} disappeared before finalize", keys.address()))?;
    let min_open_close = dreggference_wire::channel::nonce_open_slot(&nonce)
        .saturating_add(dreggference_wire::channel::OPEN_WINDOW_SLOTS + 1);
    let target_slot = updated.close_deadline_slot.max(min_open_close);
    if rpc.get_slot().map_err(|e| e.to_string())? < target_slot {
        rpc.wait_for_slot(target_slot).map_err(|e| e.to_string())?;
    }
    let token = if updated.payment_mint == NATIVE_SOL_MINT {
        None
    } else {
        let mint = Address::new_from_array(updated.payment_mint);
        let tp = rpc
            .get_account_owner(&mint)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("mint {mint} missing"))?;
        let owner_ta = derive_ata(&owner_kp.pubkey(), &mint, &tp);
        Some((
            ChannelToken {
                mint,
                token_program: tp,
            },
            owner_ta,
        ))
    };
    let fin_ix = ix_force_close_finalize(&keys, token);
    let fin_tx = rpc
        .send_and_confirm(&[fin_ix], &owner_kp, &[&owner_kp])
        .map_err(|e| e.to_string())?;
    println!(
        "force-close-channel OK | channel={} init_sig={} init_cu={} finalize_sig={} finalize_cu={}",
        keys.address(),
        init_tx
            .as_ref()
            .map(|t| t.signature.as_str())
            .unwrap_or("already-closing"),
        init_tx.as_ref().map(|t| t.compute_units).unwrap_or(0),
        fin_tx.signature,
        fin_tx.compute_units,
    );
    Ok(())
}

fn cmd_serve(rpc_url: String, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut listen = "127.0.0.1:8080".to_string();
    let mut weights_path: Option<PathBuf> = None;
    let mut extra_specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut keypair_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut dim_k: u32 = PTJ1_K as u32;
    let mut dim_n: u32 = 128;
    let mut max_rows: u32 = 1;
    let mut security = SecurityTier::Everyday80;
    let mut fee: u64 = 1_000;
    let mut cheat_cell: Option<(usize, usize)> = None;
    let mut test_ring_n: Option<usize> = None;
    let mut ed448_key_path: Option<PathBuf> = None;
    let mut ed448_journal_path: Option<PathBuf> = None;
    let mut ed448_epoch: u64 = 0;
    let mut ed448_pq_root = [0u8; 32];
    let mut ed448_cache_capacity: usize = DEFAULT_SIGNER_CACHE_CAPACITY;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--listen" => listen = p.take_val("--listen")?,
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--matrix" => extra_specs.push(parse_matrix_spec(&p.take_val("--matrix")?)?),
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|e| format!("{e}"))?,
            "--max-rows" => max_rows = p.take_val("--max-rows")?.parse().map_err(|e| format!("{e}"))?,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|e| format!("{e}"))?;
                security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--fee" => fee = p.take_val("--fee")?.parse().map_err(|e| format!("{e}"))?,
            "--cheat-cell" => {
                let spec = p.take_val("--cheat-cell")?;
                let (r, c) = spec
                    .split_once(':')
                    .ok_or("--cheat-cell expects 'row:col'")?;
                cheat_cell = Some((
                    r.parse().map_err(|_| "bad cheat row")?,
                    c.parse().map_err(|_| "bad cheat col")?,
                ));
            }
            "--allow-insecure-test-ring" => {
                test_ring_n = Some(
                    p.take_val("--allow-insecure-test-ring")?
                        .parse()
                        .map_err(|_| "bad test ring")?,
                );
            }
            "--ed448-key" => ed448_key_path = Some(PathBuf::from(p.take_val("--ed448-key")?)),
            "--ed448-journal" => {
                ed448_journal_path = Some(PathBuf::from(p.take_val("--ed448-journal")?))
            }
            "--ed448-epoch" => {
                ed448_epoch = p
                    .take_val("--ed448-epoch")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--ed448-pq-root" => {
                ed448_pq_root = parse_hex_fixed::<32>(&p.take_val("--ed448-pq-root")?, "ed448-pq-root")?
            }
            "--ed448-cache-capacity" => {
                ed448_cache_capacity = p
                    .take_val("--ed448-cache-capacity")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            other => return Err(format!("unknown flag for serve: {other}")),
        }
    }

    let ed448_signer = match (ed448_key_path, ed448_journal_path) {
        (Some(_), None) => {
            return Err(
                "--ed448-key requires --ed448-journal for crash-persistent anti-equivocation journaling"
                    .into(),
            );
        }
        (None, Some(_)) => {
            return Err("--ed448-journal requires --ed448-key".into());
        }
        (Some(key_path), Some(journal_path)) => Some(WorkerEd448PersistentConfig {
            signing_key: load_ed448_signing_key(&key_path)?,
            epoch: ed448_epoch,
            pq_root: ed448_pq_root,
            journal_path,
            max_entries: ed448_cache_capacity,
        }),
        (None, None) => None,
    };

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let weights = Ptq1MatrixWorker::from_mmap(
        max_rows,
        dim_k,
        dim_n,
        &weights_path.ok_or("missing --weights")?,
    )
    .map_err(|e| e.to_string())?;
    let mut extra_matrices = Vec::with_capacity(extra_specs.len());
    for (mk, mn, mp) in extra_specs {
        extra_matrices.push(
            Ptq1MatrixWorker::from_mmap(max_rows, mk, mn, &mp).map_err(|e| e.to_string())?,
        );
    }
    let worker_pk = kp.pubkey();
    let num_layers = 1 + extra_matrices.len();
    let srv = WorkerHttpServer::start(
        &listen,
        WorkerServerConfig {
            program_id,
            model_id,
            worker_keypair: kp,
            weights,
            extra_matrices,
            security,
            stream_params_override: test_ring_n.map(StreamParams::insecure_test),
            fee_per_prompt: fee,
            rpc_url: Some(rpc_url),
            cheat_cell,
            ed448_signer,
        },
    )
    .map_err(|e| e.to_string())?;
    println!(
        "worker serving | url={} pubkey={} ed448_pubkey={} model_id={} layers={} dims={}x{} security={} root={} drgbin=true cheat={:?}",
        srv.base_url(),
        worker_pk,
        srv.ed448_verifying_key()
            .map(|vk| hex_of(vk.as_bytes()))
            .as_deref()
            .unwrap_or("disabled"),
        model_id,
        num_layers,
        dim_k,
        dim_n,
        security.name(),
        hex_of(&srv.manifest_root()),
        cheat_cell
    );
    loop {
        std::thread::sleep(std::time::Duration::from_secs(60));
    }
}

enum AnyStateSigner {
    Local(LocalSigner),
    Keygate(KeygateSigner),
}

impl StateSigner for AnyStateSigner {
    fn public_key(&self) -> [u8; 32] {
        match self {
            Self::Local(s) => s.public_key(),
            Self::Keygate(s) => s.public_key(),
        }
    }
    fn sign_state(
        &mut self,
        channel: &[u8; 32],
        state: &dreggference_wire::channel::ChannelState,
        delta_fee: u64,
    ) -> Result<[u8; 64], String> {
        match self {
            Self::Local(s) => s.sign_state(channel, state, delta_fee),
            Self::Keygate(s) => s.sign_state(channel, state, delta_fee),
        }
    }
}

fn cmd_query(rpc_url: String, _program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut worker_url: Option<String> = None;
    let mut watcher_url: Option<String> = None;
    let mut channel_addr: Option<Address> = None;
    let mut owner_addr: Option<Address> = None;
    let mut keypair_path: Option<PathBuf> = None;
    let mut keygate_sock: Option<PathBuf> = None;
    let mut mode = "stream".to_string();
    let mut transport = "bin".to_string();
    let mut client_tier_opt: Option<ClientTier> = None;
    let mut security = SecurityTier::Everyday80;
    let mut sketch_path: Option<PathBuf> = None;
    let mut hint_path: Option<PathBuf> = None;
    let mut verifier_path: Option<PathBuf> = None;
    let mut weights_path: Option<PathBuf> = None;
    let mut input_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut matrix_idx: u32 = 0;
    let mut prompts: usize = 1;
    let mut deposit_cap: Option<u64> = None;
    let mut max_fee: u64 = 100_000;
    let mut close_nonce_hex: Option<String> = None;
    let mut allow_insecure = false;
    let mut edge_head_vocab: Option<usize> = None;
    let mut spec_batch_enabled = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--worker" => worker_url = Some(p.take_val("--worker")?),
            "--watcher" => watcher_url = Some(p.take_val("--watcher")?),
            "--channel" => channel_addr = Some(parse_addr(&p.take_val("--channel")?, "channel")?),
            "--owner" => owner_addr = Some(parse_addr(&p.take_val("--owner")?, "owner")?),
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--keygate-sock" => keygate_sock = Some(PathBuf::from(p.take_val("--keygate-sock")?)),
            "--mode" => mode = p.take_val("--mode")?,
            "--transport" => transport = p.take_val("--transport")?,
            "--client-tier" => {
                client_tier_opt = Some(
                    ClientTier::parse(&p.take_val("--client-tier")?).map_err(|e| e.to_string())?,
                );
            }
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|e| format!("{e}"))?;
                security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--sketch" => sketch_path = Some(PathBuf::from(p.take_val("--sketch")?)),
            "--hint" => hint_path = Some(PathBuf::from(p.take_val("--hint")?)),
            "--settled-verifier" => {
                verifier_path = Some(PathBuf::from(p.take_val("--settled-verifier")?))
            }
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--matrix-idx" => {
                matrix_idx = p.take_val("--matrix-idx")?.parse().map_err(|e| format!("{e}"))?
            }
            "--input" => input_path = Some(PathBuf::from(p.take_val("--input")?)),
            "--out" => out_path = Some(PathBuf::from(p.take_val("--out")?)),
            "--prompts" => prompts = p.take_val("--prompts")?.parse().map_err(|e| format!("{e}"))?,
            "--deposit-cap" => {
                deposit_cap = Some(
                    p.take_val("--deposit-cap")?
                        .parse()
                        .map_err(|e| format!("{e}"))?,
                )
            }
            "--max-fee" => max_fee = p.take_val("--max-fee")?.parse().map_err(|e| format!("{e}"))?,
            "--close-nonce" => close_nonce_hex = Some(p.take_val("--close-nonce")?),
            "--allow-insecure-test-dim" => allow_insecure = true,
            "--spec-batch" => spec_batch_enabled = true,
            "--edge-head-vocab" => {
                edge_head_vocab = Some(
                    p.take_val("--edge-head-vocab")?
                        .parse()
                        .map_err(|e| format!("{e}"))?,
                );
                spec_batch_enabled = true;
            }
            other => return Err(format!("unknown flag for query: {other}")),
        }
    }

    let client_tier = client_tier_opt.unwrap_or_else(|| {
        if weights_path.is_some() {
            ClientTier::Laptop
        } else if spec_batch_enabled {
            ClientTier::Mobile
        } else {
            ClientTier::Browser
        }
    });

    // Enforce tier weight discipline: Mobile (Tier M) and Browser (Tier P) MUST run with 0 B raw weights!
    if matches!(client_tier, ClientTier::Mobile | ClientTier::Browser) && sketch_path.is_none() {
        return Err(format!(
            "--client-tier {} requires --sketch <model.sketch> (0 B raw trunk weights on client!)",
            client_tier.name()
        ));
    }

    let worker_client = HttpWorkerClient::new(worker_url.ok_or("missing --worker URL")?);
    let info = worker_client.info().map_err(|e| e.to_string())?;
    let worker_pk = parse_addr(&info.worker_pubkey, "worker_pubkey")?;
    let weight_root = parse_hex_fixed::<32>(&info.weight_root_hex, "weight_root")?;
    let channel_pk = channel_addr.ok_or("missing --channel PDA")?;

    let signer = if let Some(ref sock) = keygate_sock {
        AnyStateSigner::Keygate(KeygateSigner::connect(sock, channel_pk.as_array())?)
    } else {
        let kp = load_keypair_file(
            keypair_path
                .as_deref()
                .ok_or("missing --keypair or --keygate-sock")?,
        )
        .map_err(|e| e.to_string())?;
        let seed: [u8; 32] = kp.to_bytes()[..32].try_into().unwrap();
        AnyStateSigner::Local(LocalSigner(SigningKey::from_bytes(&seed)))
    };
    let user_pk = signer.public_key();

    let cap = if let Some(c) = deposit_cap {
        c
    } else {
        let rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
        rpc.fetch_channel(&channel_pk)
            .map_err(|e| e.to_string())?
            .map(|c| c.deposit_cap)
            .unwrap_or(10_000_000)
    };

    let sketch_bundle = match &sketch_path {
        Some(sp) => Some(ModelSketchBundle::load_file(sp, allow_insecure).map_err(|e| e.to_string())?),
        None => None,
    };
    if let Some(ref b) = sketch_bundle {
        if b.manifest_root != weight_root {
            return Err(format!(
                "sketch bundle manifest_root {} does not match worker root {}",
                hex_of(&b.manifest_root),
                info.weight_root_hex
            ));
        }
    }

    // Tier L (Laptop): POSIX mmap local weights with zero heap copy!
    let local_worker = if matches!(client_tier, ClientTier::Laptop) {
        match &weights_path {
            Some(wp) => Some(
                Ptq1MatrixWorker::from_mmap(1, info.dim_k, info.dim_n, wp)
                    .map_err(|e| e.to_string())?,
            ),
            None => None,
        }
    } else {
        None
    };

    let sketch_matrix = sketch_bundle
        .as_ref()
        .map(|b| {
            b.matrices
                .get(matrix_idx as usize)
                .ok_or_else(|| format!("matrix_idx {matrix_idx} not in sketch bundle"))
        })
        .transpose()?;

    let (eff_k, eff_n) = match sketch_matrix {
        Some(m) => (m.entry.dim_k, m.entry.dim_n),
        None => (info.dim_k, info.dim_n),
    };

    let verifier = if let Some(ref vp) = verifier_path {
        StageSettledVerifier::load_file(vp).map_err(|e| e.to_string())?
    } else if let Some(sm) = sketch_matrix {
        sm.settled_verifier.clone()
    } else if let Some(ref lw) = local_worker {
        StageSettledVerifier::precompute(matrix_idx as usize, worker_pk.to_bytes(), lw)
            .map_err(|e| e.to_string())?
    } else {
        return Err("provide --sketch <DRGSKT02>, --settled-verifier <SSV1>, or --weights <PTQ1>".into());
    };

    let input_bytes = match &input_path {
        Some(ip) => std::fs::read(ip).map_err(|e| format!("read --input: {e}"))?,
        None => (0..eff_k as usize)
            .map(|i| ((((i * 37) % 7) as i8) - 3) as u8)
            .collect(),
    };
    let k = eff_k as usize;
    if input_bytes.is_empty() || input_bytes.len() % k != 0 {
        return Err(format!(
            "input length {} must be a positive multiple of K={k}",
            input_bytes.len()
        ));
    }
    let m_rows = input_bytes.len() / k;
    let x_i8: Vec<i8> = input_bytes.iter().map(|&b| b as i8).collect();

    let mut user_ch = UserChannel::new(
        channel_pk.to_bytes(),
        worker_pk.to_bytes(),
        info.model_id,
        max_fee,
        signer,
    );

    let mut final_output: Vec<i64> = Vec::new();
    let use_bin = transport == "bin";

    match mode.as_str() {
        "stream" => {
            let (lp, mask, local_sketch) = if let Some(sm) = sketch_matrix {
                (sm.sketch.layer, sm.mask_public.clone(), None)
            } else {
                let sp_wire = worker_client
                    .stream_params_for_matrix(matrix_idx)
                    .map_err(|e| e.to_string())?;
                let (lp, mask) = sp_wire
                    .to_layer_and_mask(allow_insecure)
                    .map_err(|e| e.to_string())?;
                let lw = local_worker
                    .as_ref()
                    .ok_or("provide --sketch <DRGSKT02> (0 B weights) or --weights <PTQ1> (Tier L)")?;
                let iw = lw.to_int_weight("stream-layer").map_err(|e| e.to_string())?;
                let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::OsEntropy)
                    .map_err(|e| format!("{e:?}"))?;
                (lp, mask, Some(sketch))
            };
            // One sketch serves every prompt of this run and retires on its first failed check.
            let sketch: &DirectStreamSketch = match (&local_sketch, sketch_matrix) {
                (Some(s), _) => s,
                (None, Some(sm)) => &sm.sketch.sketch,
                (None, None) => unreachable!("a sketch is built or loaded above"),
            };

            let amp = lp.x_abs_max().min(127) as i8;
            let clamped_x: Vec<i8> = x_i8.iter().map(|&v| v.clamp(-amp, amp)).collect();

            for p_idx in 0..prompts {
                let seq = user_ch.next_seq();
                let client = StreamReinsPireClient::new(&lp.params, &lp.seed, m_rows)
                    .map_err(|e| e.to_string())?;
                let sid = format!("{}-{seq}", hex_of(&channel_pk.to_bytes()[..8]));

                // Wavefront ksk pre-staging ahead of query execution!
                if use_bin {
                    worker_client
                        .stage_ksk_bin(matrix_idx as u16, &sid, client.upload())
                        .map_err(|e| e.to_string())?;
                } else {
                    worker_client
                        .upload_ksk(&sid, client.upload())
                        .map_err(|e| e.to_string())?;
                }
                let (query, _q, pending) =
                    client.encrypt(&lp, &clamped_x).map_err(|e| e.to_string())?;

                let (attested, resp, wire_bytes) = if use_bin {
                    worker_client
                        .query_compact_bin(
                            matrix_idx as u16,
                            &QueryBinReq {
                                channel: channel_pk.to_bytes(),
                                user: user_pk,
                                deposit_cap: cap,
                                seq,
                                fee: info.fee_per_prompt,
                                m_rows: m_rows as u32,
                                session_id: Some(sid),
                                query: query.clone(),
                            },
                        )
                        .map_err(|e| e.to_string())?
                } else {
                    let qresp = worker_client
                        .query(&QueryRequest {
                            channel_hex: hex_of(channel_pk.as_array()),
                            user_hex: hex_of(&user_pk),
                            deposit_cap: cap,
                            seq,
                            fee: info.fee_per_prompt,
                            m_rows: m_rows as u32,
                            query_b64: BASE64.encode(&query),
                            session_id: Some(sid),
                            matrix_idx,
                        })
                        .map_err(|e| e.to_string())?;
                    let wb = serde_json::to_vec(&qresp).map(|v| v.len()).unwrap_or(0);
                    let (att, stream) = qresp.to_attested().map_err(|e| e.to_string())?;
                    let resp = stream.ok_or("worker did not return a StreamReinsPIRe response")?;
                    (att, resp, wb)
                };

                // 1. Pre-decrypt check + channel accounting strictly BEFORE decrypting & BEFORE signing!
                let ack = match user_ch.accept_stream(
                    &pending,
                    &query,
                    &lp,
                    &mask,
                    sketch,
                    client.upload(),
                    &attested,
                    &resp,
                ) {
                    Ok(a) => a,
                    Err(ChannelSessionError::CompactCheckFailed { row }) => {
                        return Err(format!(
                            "ALERT: direct check REJECTED row={row} seq={seq} (0 sk reads, 0 payment signed, sketch retired); \
                             the worker-signed receipt commits to y_root={}",
                            hex_of(&resp.y_root)
                        ));
                    }
                    Err(e) => return Err(format!("prompt {seq} rejected before decrypt: {e}")),
                };
                // 2. Both public relations hold: decrypt (consumes `pending`).
                let clear = client
                    .verify_and_decrypt(pending, &lp, &resp, &mask, sketch)
                    .map_err(|e| format!("StreamReinsPIRe reject: {e}"))?;

                // 3. Deliver signed ChannelState Acknowledgement to worker over persistent connection.
                let cosigned = if use_bin {
                    worker_client
                        .ack_bin(channel_pk.as_array(), &ack)
                        .map_err(|e| e.to_string())?
                } else {
                    worker_client
                        .ack(channel_pk.as_array(), &ack)
                        .map_err(|e| e.to_string())?
                };
                println!(
                    "query OK [{}/{}] | tier={} transport={} mode=StreamReinsPIRe({}) seq={} cum_fee={} downlink={}B tcp_conns={} sk_reads={}",
                    p_idx + 1,
                    prompts,
                    client_tier.name(),
                    transport,
                    security.name(),
                    cosigned.state.seq,
                    cosigned.state.cum_fee,
                    wire_bytes,
                    worker_client.tcp_connections_opened(),
                    client.sk_reads(),
                );
                final_output = clear;
            }

            // Tier M (Mobile): optional local EdgeSovereignHead + constant-shape SpecBatcher (T = 8)!
            if matches!(client_tier, ClientTier::Mobile) && spec_batch_enabled {
                let vocab = edge_head_vocab.unwrap_or(64);
                let hidden = ((eff_n as usize).max(1024) / 1024) * 1024;
                let runner = MobileEdgeSpecRunner::deterministic_for_dim(vocab, hidden)
                    .map_err(|e| e.to_string())?;
                let mut hidden_rows = vec![0.0f32; runner.batch_rows() * hidden];
                for r in 0..runner.batch_rows() {
                    for c in 0..hidden {
                        let v = final_output[c % final_output.len().max(1)];
                        hidden_rows[r * hidden + c] = (v as f32) * 1e-3;
                    }
                }
                let verified = runner.verify_spec_batch(1, &hidden_rows);
                println!(
                    "mobile EdgeSovereignHead + SpecBatcher OK | T={} vocab={} hidden={} emitted={:?} accepted={}",
                    runner.batch_rows(),
                    vocab,
                    hidden,
                    verified.emitted,
                    verified.accepted()
                );
            }
        }
        "tch1" => {
            let mut hint = if let Some(ref hp) = hint_path {
                ThinClientHint::load_file_with_policy(
                    hp,
                    eff_k,
                    eff_n,
                    weight_root,
                    allow_insecure,
                )
                .map_err(|e| e.to_string())?
            } else if let Some(ref lw) = local_worker {
                ThinClientHint::precompute_with_policy(
                    lw,
                    security.thin_lwe_dim_q5(),
                    allow_insecure,
                )
                .map_err(|e| e.to_string())?
            } else {
                return Err("tch1 mode requires --hint <TCH2> or --weights <PTQ1>".into());
            };

            for p_idx in 0..prompts {
                let seq = user_ch.next_seq();
                let (masked, handle) = hint
                    .mask_int8_rows(&x_i8, m_rows)
                    .map_err(|e| e.to_string())?;
                let attested = if use_bin {
                    worker_client
                        .query_full_bin(
                            matrix_idx as u16,
                            &QueryBinReq {
                                channel: channel_pk.to_bytes(),
                                user: user_pk,
                                deposit_cap: cap,
                                seq,
                                fee: info.fee_per_prompt,
                                m_rows: m_rows as u32,
                                session_id: None,
                                query: masked.public_b_i40.clone(),
                            },
                        )
                        .map_err(|e| e.to_string())?
                        .0
                } else {
                    worker_client
                        .query(&QueryRequest {
                            channel_hex: hex_of(channel_pk.as_array()),
                            user_hex: hex_of(&user_pk),
                            deposit_cap: cap,
                            seq,
                            fee: info.fee_per_prompt,
                            m_rows: m_rows as u32,
                            query_b64: BASE64.encode(&masked.public_b_i40),
                            session_id: None,
                            matrix_idx,
                        })
                        .map_err(|e| e.to_string())?
                        .to_attested()
                        .map_err(|e| e.to_string())?
                        .0
                };

                let ack = match user_ch.accept(&masked.public_b_i40, &verifier, &attested) {
                    Ok(a) => a,
                    Err(ChannelSessionError::Unsettled(ev)) => {
                        return handle_unsettled_evidence(
                            watcher_url.as_deref(),
                            &worker_pk,
                            &ev,
                            local_worker.as_ref(),
                        );
                    }
                    Err(e) => return Err(format!("prompt {seq} rejected before decrypt: {e}")),
                };
                let cert = verifier
                    .certify_output(&masked.public_b_i40, &attested.y_q5, &attested.z_wrap, m_rows)
                    .map_err(|r| format!("Settled cert failed on row {r}"))?;
                let clear = hint.unmask(&handle, &cert).map_err(|e| e.to_string())?;
                let cosigned = if use_bin {
                    worker_client
                        .ack_bin(channel_pk.as_array(), &ack)
                        .map_err(|e| e.to_string())?
                } else {
                    worker_client
                        .ack(channel_pk.as_array(), &ack)
                        .map_err(|e| e.to_string())?
                };
                println!(
                    "query OK [{}/{}] | tier={} transport={} mode=TCH1(D={}) seq={} cum_fee={}",
                    p_idx + 1,
                    prompts,
                    client_tier.name(),
                    transport,
                    hint.lwe_dim,
                    cosigned.state.seq,
                    cosigned.state.cum_fee,
                );
                final_output = clear;
            }
            if let Some(ref hp) = hint_path {
                hint.write_file(hp).map_err(|e| e.to_string())?;
            }
        }
        other => return Err(format!("unknown --mode '{other}' (stream|tch1)")),
    }

    if let Some(ref out) = out_path {
        let mut f = std::fs::File::create(out).map_err(|e| e.to_string())?;
        for &v in &final_output {
            f.write_all(&v.to_le_bytes()).map_err(|e| e.to_string())?;
        }
    }

    if let Some(nonce_hex) = close_nonce_hex {
        let owner = owner_addr.unwrap_or_else(|| Address::new_from_array(user_pk));
        let settle_rep = worker_client
            .settle(&SettleChannelRequest {
                channel_hex: hex_of(channel_pk.as_array()),
                user_hex: hex_of(&user_pk),
                owner_hex: hex_of(owner.as_array()),
                nonce_hex,
                close: true,
            })
            .map_err(|e| e.to_string())?;
        println!(
            "channel settled & closed | seq={} cum_fee={} sig={} cu={}",
            settle_rep.settled_seq,
            settle_rep.settled_cum_fee,
            settle_rep.signature,
            settle_rep.compute_units
        );
    }

    Ok(())
}

fn handle_unsettled_evidence(
    watcher_url: Option<&str>,
    worker_pk: &Address,
    ev: &Evidence,
    local_worker: Option<&Ptq1MatrixWorker>,
) -> Result<(), String> {
    let _ = DisputedReceipt::Flat {
        projection: *ev.receipt.projection(),
        fee: 0,
        aux_tag: [0; 32],
    };
    eprintln!(
        "ALERT: pre-decrypt Settled REJECTED row={} seq={} (0 sk reads, 0 payment signed!)",
        ev.row, ev.seq
    );
    if let Some(url) = watcher_url {
        let client = HttpWatcherClient::new(url);
        let rep = client
            .report_evidence(worker_pk.as_array(), ev, true)
            .map_err(|e| format!("watcher report failed: {e}"))?;
        println!(
            "watcher CONVICTED & SLASHED | row={} col={} claimed={} actual={} dispute_cu={:?} resolve_cu={:?} slash_cu={:?} dispute_sig={:?} resolve_sig={:?} slash_sig={:?} close_sig={:?}",
            rep.row,
            rep.col,
            rep.claimed,
            rep.actual,
            rep.dispute_cu,
            rep.resolve_cu,
            rep.slash_cu,
            rep.dispute_sig,
            rep.resolve_sig,
            rep.slash_sig,
            rep.close_sig
        );
        return Ok(());
    }
    if let Some(lw) = local_worker {
        let local_watcher =
            ColumnWatcher::new(lw.k_cols, lw.n_cols, lw.weight_tiles().to_vec())
                .map_err(|e| e.to_string())?;
        let conv = local_watcher
            .convict(worker_pk.as_array(), ev)
            .map_err(|e| format!("local watcher conviction failed: {e}"))?;
        println!(
            "local Tier-L watcher CONVICTED | row={} col={} claimed={} actual={} (pass --watcher URL for auto on-chain PTJ1 slash)",
            conv.row, conv.col, conv.claimed, conv.actual
        );
        return Ok(());
    }
    Err(format!(
        "response failed pre-decrypt Settled on row {} (pass --watcher URL to auto-slash)",
        ev.row
    ))
}

fn cmd_watcher(rpc_url: String, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut listen = "127.0.0.1:8081".to_string();
    let mut weights_path: Option<PathBuf> = None;
    let mut extra_specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut keypair_path: Option<PathBuf> = None;
    let mut court_id: Option<Address> = None;
    let mut model_id: u64 = 1;
    let mut dim_k: u32 = PTJ1_K as u32;
    let mut dim_n: u32 = 128;
    let mut watcher_ata: Option<Address> = None;
    let mut treasury_ata: Option<Address> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--listen" => listen = p.take_val("--listen")?,
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--matrix" => extra_specs.push(parse_matrix_spec(&p.take_val("--matrix")?)?),
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--col-dispute-program" => {
                court_id = Some(parse_addr(
                    &p.take_val("--col-dispute-program")?,
                    "col-dispute-program",
                )?)
            }
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|e| format!("{e}"))?,
            "--watcher-dregg" => {
                watcher_ata = Some(parse_addr(&p.take_val("--watcher-dregg")?, "watcher-dregg")?)
            }
            "--treasury-dregg" => {
                treasury_ata = Some(parse_addr(&p.take_val("--treasury-dregg")?, "treasury-dregg")?)
            }
            other => return Err(format!("unknown flag for watcher: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let tiles = std::fs::read(weights_path.ok_or("missing --weights")?)
        .map_err(|e| format!("read --weights: {e}"))?;
    let watcher = ColumnWatcher::new(dim_k, dim_n, tiles).map_err(|e| e.to_string())?;
    let mut extra_watchers = Vec::with_capacity(extra_specs.len());
    for (mk, mn, mp) in extra_specs {
        let mtiles = std::fs::read(&mp).map_err(|e| format!("read --matrix {}: {e}", mp.display()))?;
        extra_watchers.push(ColumnWatcher::new(mk, mn, mtiles).map_err(|e| e.to_string())?);
    }
    let root = watcher.weight_root();
    let court = match court_id {
        Some(c) => c,
        None => {
            let rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
            let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
            Address::new_from_array(cfg.col_dispute_program_id)
        }
    };
    let pubkey = kp.pubkey();
    let srv = WatcherHttpServer::start(
        &listen,
        WatcherServerConfig {
            program_id,
            court_id: court,
            model_id,
            watcher_keypair: kp,
            watcher,
            extra_watchers,
            rpc_url: Some(rpc_url),
            watcher_dregg_ata: watcher_ata,
            treasury_dregg_ata: treasury_ata,
        },
    )
    .map_err(|e| e.to_string())?;
    println!(
        "watcher listening | url={} pubkey={} court={} model_id={} dims={}x{} root={}",
        srv.base_url(),
        pubkey,
        court,
        model_id,
        dim_k,
        dim_n,
        hex_of(&root)
    );
    loop {
        std::thread::sleep(std::time::Duration::from_secs(60));
    }
}

fn cmd_status(rpc: &RpcChainClient, program_id: Address, genesis: &str) -> Result<(), String> {
    let slot = rpc.get_slot().map_err(|e| e.to_string())?;
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    let reg = rpc.fetch_registry(&program_id).map_err(|e| e.to_string())?;
    println!(
        "dreggference status | rpc={} genesis={} slot={slot} program={program_id}",
        rpc.rpc_url(),
        genesis
    );
    println!(
        "  config: col_dispute={} dregg_mint={} treasury_bps={} (0 in $DREGG) slash_bps={} active_ops={}",
        Address::new_from_array(cfg.col_dispute_program_id),
        Address::new_from_array(cfg.dregg_mint),
        cfg.treasury_bps,
        cfg.slash_bps,
        reg.count,
    );
    for acc in rpc
        .get_program_accounts(&program_id, &disc::MODEL)
        .unwrap_or_default()
    {
        if let Some(m) = ModelRecord::unpack(&acc.data) {
            println!(
                "  model #{}: layers={} dims={}x{} admissible={} royalty_bps={} root={}",
                m.model_id,
                m.num_layers,
                m.dim_k,
                m.dim_n,
                m.block_admissible_flag,
                m.royalty_bps,
                hex_of(&m.ptq1_merkle_root)
            );
        }
    }
    for acc in rpc
        .get_program_accounts(&program_id, &disc::OPERATOR)
        .unwrap_or_default()
    {
        if let Some(b) = OperatorBond::unpack(&acc.data) {
            println!(
                "  operator {}: bonded={} unbonding={} active={} slashed={} challenges={} weight={}",
                Address::new_from_array(b.operator),
                b.bonded_amount,
                b.unbonding_amount,
                b.active,
                b.slashed_count,
                b.active_challenges,
                b.reputation_weight,
            );
        }
    }
    for acc in rpc
        .get_program_accounts(&program_id, &CHANNEL_DISC)
        .unwrap_or_default()
    {
        if let Some(c) = Channel::unpack(&acc.data) {
            println!(
                "  channel {}: worker={} model={} mint={} deposit={} settled_seq={} settled_fee={} status={}",
                acc.address,
                Address::new_from_array(c.worker),
                c.model_id,
                if c.payment_mint == NATIVE_SOL_MINT {
                    "SOL".into()
                } else {
                    Address::new_from_array(c.payment_mint).to_string()
                },
                c.deposit_cap,
                c.settled_seq,
                c.settled_cum_fee,
                c.status,
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn serve_refuses_ed448_key_without_persistent_journal() {
        let mut p = ArgParser::new(vec![
            "--ed448-key".into(),
            "worker.ed448".into(),
        ]);
        let err = cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut p)
            .unwrap_err();
        assert_eq!(
            err,
            "--ed448-key requires --ed448-journal for crash-persistent anti-equivocation journaling"
        );

        let mut p2 = ArgParser::new(vec![
            "--ed448-journal".into(),
            "worker.journal".into(),
        ]);
        let err2 = cmd_serve("http://127.0.0.1:8899".into(), Address::new_unique(), &mut p2)
            .unwrap_err();
        assert_eq!(err2, "--ed448-journal requires --ed448-key");
    }

    #[test]
    fn load_ed448_signing_key_parses_raw_hex_and_json_formats() {
        let dir = tempfile::tempdir().unwrap();
        let seed = [0x3Au8; 57];
        let expected_vk = Ed448SigningKey::from_seed(seed).verifying_key();

        let raw_p = dir.path().join("raw.key");
        std::fs::write(&raw_p, seed).unwrap();
        assert_eq!(load_ed448_signing_key(&raw_p).unwrap().verifying_key(), expected_vk);

        let hex_p = dir.path().join("hex.key");
        std::fs::write(&hex_p, format!("0x{}\n", hex_of(&seed))).unwrap();
        assert_eq!(load_ed448_signing_key(&hex_p).unwrap().verifying_key(), expected_vk);

        let json57_p = dir.path().join("json57.key");
        std::fs::write(&json57_p, serde_json::to_vec(&seed.to_vec()).unwrap()).unwrap();
        assert_eq!(load_ed448_signing_key(&json57_p).unwrap().verifying_key(), expected_vk);

        let mut kp114 = seed.to_vec();
        kp114.extend_from_slice(expected_vk.as_bytes());
        let json114_p = dir.path().join("json114.key");
        std::fs::write(&json114_p, serde_json::to_vec(&kp114).unwrap()).unwrap();
        assert_eq!(load_ed448_signing_key(&json114_p).unwrap().verifying_key(), expected_vk);

        let bad_p = dir.path().join("bad.key");
        std::fs::write(&bad_p, b"not-a-valid-key").unwrap();
        assert!(load_ed448_signing_key(&bad_p).is_err());
    }
}
