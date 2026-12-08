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
use dreggference_node::channel::{PqTabPayer, PqTabSessionError, PqTabTerms, StreamAnswer};
use dreggference_node::http_node::{
    submit_tab_claim, HttpWorkerClient, QueryRequest, TabClaimRequest,
    WorkerEd448PersistentConfig, WorkerHttpServer, WorkerServerConfig, STREAM_CRS,
};
use dreggference_node::inference::{
    ClientTier, MobileEdgeSpecRunner, ModelSketchBundle, Ptq1MatrixWorker, SecurityTier,
    StreamReinsPireClient, DEFAULT_DIM_K,
};
use dreggference_node::worker_ed448::DEFAULT_SIGNER_CACHE_CAPACITY;
use dreggference_sdk::ed448_slash::{
    ix_finalize_node_id, ix_register_operator_node_id, ix_step_ed448, node_id_pda, pop_job_pda,
    register_node_id_args,
};
use dreggference_sdk::pq_tab::{ix_finalize_tab_expiry, ix_initiate_tab_expiry, tab_token, TabToken};
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_compute_unit_limit, ix_init_config, ix_register_model,
    token_2022_program_address,
};
use dreggference_wire::ed448_slash::{job_state, Ed448Job, OperatorNodeIdentity};
use dreggference_wire::tab_escrow::{TabEscrow, TabEscrowStatus, MIN_CLAIM_GRACE_SLOTS, PQ_TAB_DISC};
use dreggference_wire::tab_voucher::{TabTickVoucher, TAB_VOUCHER_WIRE_BYTES};
use dreggference_wire::protocol::{
    disc, InitConfigArgs, ModelRecord, OperatorBond, ProtocolConfig, RegisterModelArgs,
    DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
};
use ed25519_dalek::SigningKey;
use rand_core::{OsRng, RngCore};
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

ON-CHAIN ADMIN & DRGTAB01 ESCROWS:
  init-config            Initialize ProtocolConfig & OperatorRegistry PDAs
  register-model         Register a PTQ1_0 model (Dispute58 widths: K any multiple of 128 up to 32,640)
  bond                   Bond Token-2022 $DREGG stake into an OperatorBondVault PDA
  register-node-id       Register the bonded operator's Ed448 identity on chain and prove possession of it
                         (--keypair KP --ed448-key FILE --x448-pk HEX --ed448-pq-root HEX); a DRGTAB01
                         escrow can only be opened to an operator whose identity is verified
  open-tab               Open a post-quantum DRGTAB01 PayWord escrow (SOL, or Token-2022 $DREGG / SPL with
                         --mint) and write the payer session file (--keypair KP --worker PUBKEY --model-id ID
                         --max-ticks N --unit-price ATOMS --expiry-slots N [--claim-grace-slots N]
                         [--mint MINT [--payer-token ACCOUNT] --decimals D] [--payer-pq-root HEX]
                         --session-out FILE)
  expire-tab             Refund an expired escrow to its payer: INITIATE_TAB_EXPIRY, then FINALIZE_TAB_EXPIRY
                         once the public window has elapsed (--keypair KP --tab PDA [--payer-token ACCOUNT])
  claim-tab              Land a PayWord voucher as CLAIM_PQ_TAB_TICKS checkpoints; funds go to the escrow's
                         committed payees (--keypair KP --tab PDA --voucher HEX216 | --tick N --preimage HEX)
  status                 Inspect live ProtocolConfig, OperatorBonds, and DRGTAB01 escrows

OFF-CHAIN PREPARATION:
  import-gguf            Transcode the PTQ1_0 projection tensors of a GGUF v3 file into column-tile .ptq1
                         files plus import.json (--gguf FILE --out-dir DIR [--layers A..B | A..=B]
                         [--compute-court-roots] [--security 80|128])
  export-sketch          Export compact signed DRGSKT03 zero-weight client verification bundle
                         (--weights FILE --dim-k K --dim-n N | --matrix K:N:FILE ... | --import-dir DIR --out model.sketch)

NETWORKED BINARY (`DRGBIN01`) & HTTP/1.1 KEEP-ALIVE NODES:
  serve                  Run GPU worker (--listen HOST:PORT --weights FILE [--matrix K:N:FILE ...] --keypair KP
                         [--ed448-key FILE --ed448-journal FILE [--ed448-epoch N] [--ed448-pq-root HEX] [--ed448-cache-capacity N]])
  query                  Stream verified confidential queries, paying each verified answer in DTIK0001
                         PayWord ticks (--worker URL --tab-session FILE [--claim] ...)
                         Tiers: --client-tier laptop (mmap --weights) | mobile (--sketch + EdgeSovereignHead/SpecBatcher T=8)
                                | browser (--sketch only, 0 B weights).
                         Defaults to Everyday80 (--security 80), persistent DRGBIN01 binary framing,
                         wavefront ksk pre-staging, and b*-only compact downlink (0 B of Y).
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
        _ => {}
    }

    let mut rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
    let genesis = rpc.verify_not_mainnet().map_err(|e| e.to_string())?;

    match sub.as_str() {
        "init-config" => cmd_init_config(&mut rpc, program_id, &mut p),
        "register-model" => cmd_register_model(&mut rpc, program_id, &mut p),
        "bond" => cmd_bond(&mut rpc, program_id, &mut p),
        "register-node-id" => cmd_register_node_id(&mut rpc, program_id, &mut p),
        "open-tab" => cmd_open_tab(&mut rpc, program_id, &mut p),
        "expire-tab" => cmd_expire_tab(&mut rpc, program_id, &mut p),
        "claim-tab" => cmd_claim_tab(&mut rpc, program_id, &mut p),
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
    let mut dim_k: u32 = DEFAULT_DIM_K as u32;
    let mut dim_n: u32 = 128;
    let mut max_rows: usize = 1;
    let mut security = SecurityTier::Everyday80;
    let mut sign_kp_path: Option<PathBuf> = None;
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
    let bundle = ModelSketchBundle::build(
        model_id,
        security,
        test_ring_n.map(StreamParams::insecure_test),
        &STREAM_CRS,
        max_rows,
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

fn cmd_init_config(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut dregg_mint = dregg_mint_address();
    let mut treasury: Option<Address> = None;
    let mut court: Option<Address> = None;
    let mut unbond_slots: Option<u64> = None;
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
                unbond_slots = Some(p.take_val("--unbond-slots")?.parse().map_err(|e| format!("{e}"))?)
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
    // The program refuses an unbond delay shorter than the dispute and court windows it must cover.
    let min_unbond_slots = ProtocolConfig::min_required_unbond_slots(challenge_window_slots)
        .ok_or("--challenge-window-slots overflows")?;
    let unbond_slots = unbond_slots.unwrap_or(min_unbond_slots);
    if unbond_slots < min_unbond_slots {
        return Err(format!(
            "--unbond-slots {unbond_slots} is below the protocol minimum {min_unbond_slots} for --challenge-window-slots {challenge_window_slots}"
        ));
    }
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

/// The mint and token program of a token escrow, read from the chain (`None` for lamports).
fn escrow_token(rpc: &RpcChainClient, escrow: &TabEscrow) -> Result<Option<TabToken>, String> {
    if escrow.is_native_sol() {
        return Ok(None);
    }
    let mint = Address::new_from_array(escrow.payment_mint);
    let owner = rpc
        .get_account_owner(&mint)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("mint {mint} missing"))?;
    Ok(tab_token(escrow, &owner))
}

/// Most `STEP_ED448_FRAUD_SLASH` cranks one proof-of-possession verification may take.
const MAX_POP_STEPS: usize = 64;

fn cmd_register_node_id(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut ed448_key_path: Option<PathBuf> = None;
    let mut x448_hex: Option<String> = None;
    let mut pq_root_hex: Option<String> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--ed448-key" => ed448_key_path = Some(PathBuf::from(p.take_val("--ed448-key")?)),
            "--x448-pk" => x448_hex = Some(p.take_val("--x448-pk")?),
            "--ed448-pq-root" => pq_root_hex = Some(p.take_val("--ed448-pq-root")?),
            other => return Err(format!("unknown flag for register-node-id: {other}")),
        }
    }
    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let ed448_sk = load_ed448_signing_key(ed448_key_path.as_deref().ok_or("missing --ed448-key")?)?;
    let x448_pk = parse_hex_fixed::<56>(x448_hex.as_deref().ok_or("missing --x448-pk")?, "x448-pk")?;
    let pq_root =
        parse_hex_fixed::<32>(pq_root_hex.as_deref().ok_or("missing --ed448-pq-root")?, "ed448-pq-root")?;
    let operator = kp.pubkey();
    let mldsa44_pk_hash = dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&ed448_sk).pk_hash();
    let args = register_node_id_args(&operator, &ed448_sk, x448_pk, pq_root, mldsa44_pk_hash);
    // Registration and every proof-of-possession step run Ed448 field arithmetic on chain, far
    // past the default 200,000 CU of a transaction.
    let budget = ix_compute_unit_limit(1_400_000);
    let tx = rpc
        .send_and_confirm(
            &[budget.clone(), ix_register_operator_node_id(&program_id, &operator, &args)],
            &kp,
            &[&kp],
        )
        .map_err(|e| e.to_string())?;
    let mut cu = tx.compute_units;
    let job = pop_job_pda(&program_id, &operator);
    let mut state = job_state::RUNNING;
    for _ in 0..MAX_POP_STEPS {
        state = rpc
            .get_account_data(&job)
            .map_err(|e| e.to_string())?
            .and_then(|d| Ed448Job::read_header(&d))
            .ok_or_else(|| format!("proof-of-possession job {job} missing"))?
            .state;
        if state != job_state::RUNNING {
            break;
        }
        cu += rpc
            .send_and_confirm(
                &[budget.clone(), ix_step_ed448(&program_id, &operator, &job, None)],
                &kp,
                &[&kp],
            )
            .map_err(|e| e.to_string())?
            .compute_units;
    }
    if state == job_state::RUNNING {
        return Err(format!("proof of possession did not finish in {MAX_POP_STEPS} steps"));
    }
    let fin = rpc
        .send_and_confirm(
            &[budget, ix_finalize_node_id(&program_id, &operator, &operator)],
            &kp,
            &[&kp],
        )
        .map_err(|e| e.to_string())?;
    if state != job_state::ACCEPTED {
        return Err("the Ed448 proof of possession was rejected on chain".into());
    }
    let id = rpc
        .get_account_data(&node_id_pda(&program_id, &operator).0)
        .map_err(|e| e.to_string())?
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .ok_or("OperatorNodeIdentity missing after finalize")?;
    println!(
        "register-node-id OK | operator={operator} operator_id={} verified={} cu={} sig={}",
        hex_of(&id.operator_id),
        id.verified,
        cu + fin.compute_units,
        fin.signature
    );
    Ok(())
}

fn cmd_open_tab(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut worker_pk: Option<Address> = None;
    let mut model_id: u64 = 1;
    let mut max_ticks: Option<u32> = None;
    let mut unit_price: Option<u64> = None;
    let mut expiry_slots: Option<u64> = None;
    let mut claim_grace_slots: u64 = MIN_CLAIM_GRACE_SLOTS;
    let mut mint: Option<Address> = None;
    let mut payer_token: Option<Address> = None;
    let mut decimals: Option<u8> = None;
    let mut session_out: Option<PathBuf> = None;
    let mut payer_pq_root_hex: Option<String> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--worker" => worker_pk = Some(parse_addr(&p.take_val("--worker")?, "worker")?),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--max-ticks" => {
                max_ticks = Some(p.take_val("--max-ticks")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--unit-price" => {
                unit_price = Some(p.take_val("--unit-price")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--expiry-slots" => {
                expiry_slots =
                    Some(p.take_val("--expiry-slots")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--claim-grace-slots" => {
                claim_grace_slots =
                    p.take_val("--claim-grace-slots")?.parse().map_err(|e| format!("{e}"))?
            }
            "--mint" => mint = Some(parse_addr(&p.take_val("--mint")?, "mint")?),
            "--payer-token" => {
                payer_token = Some(parse_addr(&p.take_val("--payer-token")?, "payer-token")?)
            }
            "--decimals" => {
                decimals = Some(p.take_val("--decimals")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--session-out" => session_out = Some(PathBuf::from(p.take_val("--session-out")?)),
            "--payer-pq-root" => payer_pq_root_hex = Some(p.take_val("--payer-pq-root")?),
            other => return Err(format!("unknown flag for open-tab: {other}")),
        }
    }

    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let worker = worker_pk.ok_or("missing --worker")?;
    let session_out = session_out.ok_or("missing --session-out FILE")?;
    if session_out.exists() {
        return Err(format!(
            "{} exists: a session file holds the secret PayWord seed of a funded escrow and is never overwritten",
            session_out.display()
        ));
    }
    let token = match mint {
        None => {
            if payer_token.is_some() || decimals.is_some_and(|d| d != 9) {
                return Err("--payer-token / --decimals need --mint (a SOL escrow has 9 decimals)".into());
            }
            None
        }
        Some(mint) => {
            let token_program = rpc
                .get_account_owner(&mint)
                .map_err(|e| e.to_string())?
                .ok_or_else(|| format!("mint {mint} missing"))?;
            let ata = payer_token.unwrap_or_else(|| derive_ata(&kp.pubkey(), &mint, &token_program));
            Some((TabToken { mint, token_program }, ata))
        }
    };
    let payment_decimals = match (&token, decimals) {
        (None, _) => 9,
        (Some(_), Some(d)) => d,
        (Some(_), None) => return Err("a token escrow needs --decimals (the mint's decimals)".into()),
    };

    // The escrow commits to the worker's Ed448 operator identity registered on chain.
    let node_id = rpc
        .get_account_data(&node_id_pda(&program_id, &worker).0)
        .map_err(|e| e.to_string())?
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .ok_or_else(|| format!("worker {worker} has no OperatorNodeIdentity on chain"))?;
    if node_id.verified != 1 {
        return Err(format!("worker {worker} has not proven possession of its Ed448 identity"));
    }

    let now = rpc.get_slot().map_err(|e| e.to_string())?;
    let mut nonce = [0u8; 32];
    let mut allowance_id = [0u8; 32];
    let mut pay_seed = [0u8; 32];
    OsRng.fill_bytes(&mut nonce);
    OsRng.fill_bytes(&mut allowance_id);
    OsRng.fill_bytes(&mut pay_seed);
    // Without --payer-pq-root no post-quantum authority key is delegated allowances under this
    // escrow: the committed root is a fresh random value that no key signs for.
    let payer_pq_root = match payer_pq_root_hex {
        Some(h) => parse_hex_fixed::<32>(&h, "payer-pq-root")?,
        None => {
            let mut r = [0u8; 32];
            OsRng.fill_bytes(&mut r);
            r
        }
    };
    let terms = PqTabTerms {
        nonce,
        allowance_id,
        max_ticks: max_ticks.ok_or("missing --max-ticks")?,
        unit_price: unit_price.ok_or("missing --unit-price")?,
        expiry_slot: now
            .checked_add(expiry_slots.ok_or("missing --expiry-slots")?)
            .ok_or("--expiry-slots overflows")?,
        claim_grace_slots,
        payer_pq_root,
        worker_ed448_id: node_id.operator_id,
        model_id,
        payment_decimals,
    };
    // The session file (secret seed) is on disk before the escrow is funded.
    let session = PqTabPayer::new(program_id, &kp.pubkey(), worker, terms, token, pay_seed)
        .and_then(|s| s.persist_to(&session_out))
        .map_err(|e| e.to_string())?;
    let tx = rpc
        .send_and_confirm(&[session.open_ix().expect("payer-funded session")], &kp, &[&kp])
        .map_err(|e| format!("OPEN_PQ_TAB failed ({e}); {} holds an unfunded session", session_out.display()))?;
    println!(
        "open-tab OK | tab={} worker={} model={} mint={} max_ticks={} unit_price={} deposit={} expiry_slot={} session={} sig={} cu={}",
        session.tab(),
        worker,
        model_id,
        mint.map(|m| m.to_string()).unwrap_or_else(|| "SOL".into()),
        terms.max_ticks,
        terms.unit_price,
        u64::from(terms.max_ticks) * terms.unit_price,
        terms.expiry_slot,
        session_out.display(),
        tx.signature,
        tx.compute_units
    );
    Ok(())
}

fn cmd_expire_tab(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut tab_addr: Option<Address> = None;
    let mut payer_token: Option<Address> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--tab" => tab_addr = Some(parse_addr(&p.take_val("--tab")?, "tab")?),
            "--payer-token" => {
                payer_token = Some(parse_addr(&p.take_val("--payer-token")?, "payer-token")?)
            }
            other => return Err(format!("unknown flag for expire-tab: {other}")),
        }
    }
    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let tab = tab_addr.ok_or("missing --tab PDA")?;
    let fetch = |rpc: &RpcChainClient| {
        rpc.fetch_tab(&tab)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("escrow {tab} not found on chain"))
    };
    let mut escrow = fetch(rpc)?;
    let now = rpc.get_slot().map_err(|e| e.to_string())?;
    if escrow.status == TabEscrowStatus::Open as u8 {
        let deadline = escrow.expiry_slot.saturating_add(escrow.claim_grace_slots);
        if now <= deadline {
            return Err(format!(
                "escrow {tab} cannot expire yet: slot {now}, expiry may be initiated after slot {deadline}"
            ));
        }
        let tx = rpc
            .send_and_confirm(&[ix_initiate_tab_expiry(&program_id, &tab)], &kp, &[&kp])
            .map_err(|e| e.to_string())?;
        println!("expire-tab initiated | tab={tab} sig={} cu={}", tx.signature, tx.compute_units);
        escrow = fetch(rpc)?;
    }
    let earliest = escrow.expiry_initiated_slot.saturating_add(MIN_CLAIM_GRACE_SLOTS);
    if rpc.get_slot().map_err(|e| e.to_string())? < earliest {
        println!(
            "expire-tab pending | tab={tab} finalize is allowed from slot {earliest}; run expire-tab again then"
        );
        return Ok(());
    }
    let payer = Address::new_from_array(escrow.payer);
    let token = escrow_token(rpc, &escrow)?.map(|t| {
        let ata = payer_token.unwrap_or_else(|| derive_ata(&payer, &t.mint, &t.token_program));
        (t, ata)
    });
    let refund = escrow.remaining_deposit().map_err(|e| format!("{e:?}"))?;
    let tx = rpc
        .send_and_confirm(&[ix_finalize_tab_expiry(&program_id, &tab, &payer, token)], &kp, &[&kp])
        .map_err(|e| e.to_string())?;
    println!(
        "expire-tab OK | tab={tab} payer={payer} refunded={refund} settled_tick={} sig={} cu={}",
        escrow.settled_tick, tx.signature, tx.compute_units
    );
    Ok(())
}

fn cmd_claim_tab(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut kp_path: Option<PathBuf> = None;
    let mut tab_addr: Option<Address> = None;
    let mut tick: Option<u32> = None;
    let mut preimage_hex: Option<String> = None;
    let mut voucher_hex: Option<String> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => kp_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--tab" => tab_addr = Some(parse_addr(&p.take_val("--tab")?, "tab")?),
            "--tick" => tick = Some(p.take_val("--tick")?.parse().map_err(|e| format!("{e}"))?),
            "--preimage" => preimage_hex = Some(p.take_val("--preimage")?),
            "--voucher" => voucher_hex = Some(p.take_val("--voucher")?),
            other => return Err(format!("unknown flag for claim-tab: {other}")),
        }
    }
    let kp = load_keypair_file(kp_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let tab = tab_addr.ok_or("missing --tab PDA")?;
    let escrow = rpc
        .fetch_tab(&tab)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("escrow {tab} not found on chain"))?;
    let voucher = match voucher_hex {
        Some(hex) => {
            if tick.is_some() || preimage_hex.is_some() {
                return Err("--voucher already carries the tick and preimage".into());
            }
            let wire = parse_hex_fixed::<TAB_VOUCHER_WIRE_BYTES>(hex.trim(), "voucher")?;
            TabTickVoucher::from_wire_bytes(&wire).map_err(|e| format!("--voucher: {e}"))?
        }
        None => TabTickVoucher {
            tab_id: escrow.payword_id,
            allowance_id: escrow.allowance_id,
            tick: tick.ok_or("missing --tick (or --voucher HEX)")?,
            preimage: parse_hex_fixed::<32>(
                preimage_hex.as_deref().ok_or("missing --preimage (or --voucher HEX)")?,
                "preimage",
            )?,
        },
    };
    if voucher.tick <= escrow.settled_tick {
        println!("claim-tab: tick {} is already settled (settled_tick={})", voucher.tick, escrow.settled_tick);
        return Ok(());
    }
    let claim = submit_tab_claim(rpc, &program_id, &kp, &tab, &voucher).map_err(|e| e.to_string())?;
    for sig in &claim.signatures {
        println!("claim-tab checkpoint OK | tab={tab} sig={sig}");
    }
    println!(
        "claim-tab OK | tab={tab} settled_tick={} claimed_ticks={} gross_payout={} checkpoints={} cu={}",
        claim.settled_tick,
        claim.claimed_ticks,
        claim.payout,
        claim.signatures.len(),
        claim.compute_units
    );
    Ok(())
}

fn cmd_serve(rpc_url: String, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut listen = "127.0.0.1:8080".to_string();
    let mut weights_path: Option<PathBuf> = None;
    let mut extra_specs: Vec<(u32, u32, PathBuf)> = Vec::new();
    let mut keypair_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut dim_k: u32 = DEFAULT_DIM_K as u32;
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

fn cmd_query(rpc_url: String, _program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut worker_url: Option<String> = None;
    let mut session_path: Option<PathBuf> = None;
    let mut claim_after = false;
    let mut transport = "bin".to_string();
    let mut client_tier_opt: Option<ClientTier> = None;
    let mut security = SecurityTier::Everyday80;
    let mut sketch_path: Option<PathBuf> = None;
    let mut weights_path: Option<PathBuf> = None;
    let mut input_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut matrix_idx: u32 = 0;
    let mut prompts: usize = 1;
    let mut max_fee: u64 = 100_000;
    let mut allow_insecure = false;
    let mut edge_head_vocab: Option<usize> = None;
    let mut spec_batch_enabled = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--worker" => worker_url = Some(p.take_val("--worker")?),
            "--tab-session" => session_path = Some(PathBuf::from(p.take_val("--tab-session")?)),
            "--claim" => claim_after = true,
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
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
            "--matrix-idx" => {
                matrix_idx = p.take_val("--matrix-idx")?.parse().map_err(|e| format!("{e}"))?
            }
            "--input" => input_path = Some(PathBuf::from(p.take_val("--input")?)),
            "--out" => out_path = Some(PathBuf::from(p.take_val("--out")?)),
            "--prompts" => prompts = p.take_val("--prompts")?.parse().map_err(|e| format!("{e}"))?,
            "--max-fee" => max_fee = p.take_val("--max-fee")?.parse().map_err(|e| format!("{e}"))?,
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
    let mut payer = PqTabPayer::resume(session_path.ok_or("missing --tab-session FILE (written by open-tab)")?)
        .map_err(|e| e.to_string())?;
    if payer.worker() != worker_pk {
        return Err(format!(
            "session escrow {} pays worker {}, but {} answers at this URL",
            payer.tab(),
            payer.worker(),
            worker_pk
        ));
    }
    let tab_pk = payer.tab();
    // The worker reads the escrow from the chain and verifies its ticks from here on.
    worker_client
        .register_tab(tab_pk.as_array())
        .map_err(|e| format!("worker refused escrow {tab_pk}: {e}"))?;
    let rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;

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

    let mut final_output: Vec<i64> = Vec::new();
    let use_bin = transport == "bin";

    {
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
                .ok_or("provide --sketch <DRGSKT03> (0 B weights) or --weights <PTQ1> (Tier L)")?;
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
            let seq = payer.next_seq();
            let min_slot = rpc.get_slot().map_err(|e| e.to_string())?;
            let client = StreamReinsPireClient::new(&lp.params, &lp.seed, m_rows)
                .map_err(|e| e.to_string())?;
            let sid = format!("{}-{seq}", hex_of(&tab_pk.to_bytes()[..8]));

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
            let (query, stream_query, pending) =
                client.encrypt(&lp, &clamped_x).map_err(|e| e.to_string())?;

            let (receipt, resp, wire_bytes) = if use_bin {
                worker_client
                    .query_compact_bin(
                        matrix_idx as u16,
                        &QueryBinReq {
                            tab: tab_pk.to_bytes(),
                            seq,
                            fee: info.fee_per_prompt,
                            min_slot,
                            m_rows: m_rows as u32,
                            session_id: Some(sid),
                            query: query.clone(),
                        },
                    )
                    .map_err(|e| e.to_string())?
            } else {
                let qresp = worker_client
                    .query(&QueryRequest {
                        tab_hex: hex_of(tab_pk.as_array()),
                        seq,
                        fee: info.fee_per_prompt,
                        min_slot,
                        m_rows: m_rows as u32,
                        query_b64: BASE64.encode(&query),
                        session_id: sid,
                        matrix_idx,
                    })
                    .map_err(|e| e.to_string())?;
                let wb = serde_json::to_vec(&qresp).map(|v| v.len()).unwrap_or(0);
                let (receipt, resp) = qresp.to_signed().map_err(|e| e.to_string())?;
                (receipt, resp, wb)
            };

            // 1. Pre-decrypt check strictly before any secret is read and before any tick is released.
            let ticks = match payer.accept_stream(&StreamAnswer {
                pending: &pending,
                query: &stream_query,
                lp: &lp,
                mask: &mask,
                sketch,
                ksk: client.upload(),
                min_slot,
                max_fee,
                receipt: &receipt,
                resp: &resp,
            }) {
                Ok(t) => t,
                Err(PqTabSessionError::CompactCheckFailed { row }) => {
                    return Err(format!(
                        "ALERT: direct check REJECTED row={row} seq={seq} (0 sk reads, 0 ticks released, sketch retired); \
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

            // 3. Pay for the verified answer: release the PayWord ticks to the worker.
            let mut paid_tick = payer.released_ticks();
            for tick in &ticks {
                paid_tick = if use_bin {
                    worker_client.pay_tab_tick_bin(tick).map_err(|e| e.to_string())?.highest_tick
                } else {
                    worker_client.pay_tab_tick(tick).map_err(|e| e.to_string())?.highest_tick
                };
            }
            println!(
                "query OK [{}/{}] | tier={} transport={} mode=StreamReinsPIRe({}) seq={} accepted_fee={} paid_tick={} downlink={}B tcp_conns={} sk_reads={}",
                p_idx + 1,
                prompts,
                client_tier.name(),
                transport,
                security.name(),
                seq,
                payer.accepted_fee(),
                paid_tick,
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

    if let Some(ref out) = out_path {
        let mut f = std::fs::File::create(out).map_err(|e| e.to_string())?;
        for &v in &final_output {
            f.write_all(&v.to_le_bytes()).map_err(|e| e.to_string())?;
        }
    }

    if claim_after {
        let rep = worker_client
            .claim_tab(&TabClaimRequest {
                tab_hex: hex_of(tab_pk.as_array()),
            })
            .map_err(|e| e.to_string())?;
        println!(
            "tab claimed | tab={tab_pk} settled_tick={} claimed_ticks={} payout={} checkpoints={} cu={}",
            rep.settled_tick,
            rep.claimed_ticks,
            rep.payout,
            rep.signatures.len(),
            rep.compute_units
        );
    }

    Ok(())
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
        .get_program_accounts(&program_id, &PQ_TAB_DISC)
        .unwrap_or_default()
    {
        if let Some(t) = TabEscrow::unpack(&acc.data) {
            println!(
                "  tab {}: payer={} worker={} model={} mint={} unit_price={} settled_tick={}/{} expiry_slot={} status={}",
                acc.address,
                Address::new_from_array(t.payer),
                Address::new_from_array(t.worker),
                t.model_id,
                if t.is_native_sol() {
                    "SOL".into()
                } else {
                    Address::new_from_array(t.payment_mint).to_string()
                },
                t.unit_price,
                t.settled_tick,
                t.max_ticks,
                t.expiry_slot,
                if t.status == TabEscrowStatus::Open as u8 { "open" } else { "expiring" },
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
