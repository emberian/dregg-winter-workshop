// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Runnable `dreggference-node` CLI binary for localnet (`http://127.0.0.1:8899`) and
//! Solana Devnet (`https://api.devnet.solana.com`). Strictly blocks Solana Mainnet-Beta.

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

use dreggference_node::admissibility::ModelAdmissibilityGate;
use dreggference_node::chain::{derive_ata, load_keypair_file, ChainClient, RpcChainClient};
use dreggference_node::custodian::CustodyNotice;
use dreggference_node::custodian::{
    CustodianNode, DirShareBus, ErasureAttestationShare, InMemoryShareBus, PeerShareBus,
    WorkerResultPacket,
};
use dreggference_node::inference::{InferenceBackend, MockEchoWorker, Ptq1MatrixWorker};
use dreggference_node::peer_net::{HttpPeerBus, PeerHttpServer};
use dreggference_node::user::{PaymentSource, UserClient};
use dreggference_node::worker::WorkerNode;
use dreggference_node::NodeError;
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_init_config, ix_register_model,
    token_2022_program_address,
};
use dreggference_wire::protocol::{
    disc, InitConfigArgs, JobMode, JobStatus, PromptJob, RegisterModelArgs, DEFAULT_CUSTODIAN_BPS,
    DEFAULT_GPU_BPS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, NATIVE_SOL_MINT,
};
use solana_address::Address;
use solana_signer::Signer;

fn print_usage() {
    eprintln!(
        r#"dreggference-node — Permissionless Confidential AI Pool CLI (Localnet / Devnet)

USAGE:
  dreggference-node [--rpc-url <URL>] --program-id <PUBKEY> <SUBCOMMAND> [OPTIONS]

GLOBAL OPTIONS:
  --rpc-url <URL>        Solana JSON-RPC URL (default: $DREGG_RPC_URL or http://127.0.0.1:8899)
                         Supports localnet and https://api.devnet.solana.com (mainnet forbidden).
  --program-id <PUBKEY>  Deployed dreggference-program ID (or $DREGG_PROGRAM_ID)

SUBCOMMANDS:
  init-config            Initialize ProtocolConfig & OperatorRegistry PDAs
  register-model         Register a PTQ1_0 model with creator royalty settings
  bond                   Bond Token-2022 $DREGG stake into an OperatorBondVault PDA
  user submit            Read private input from --prompt-file PATH or stdin. Use --peer-urls
                         for the committee mesh. --challenge-erasure verifies the full receipt.
                         --masked-matrix WEIGHTS PUBLIC_DIR OUTPUT runs owner-masked PTQ1 rows.
  user close-job         Reclaim terminal job and token-vault rent (--job-id ID --keypair KEY)
  user cancel-expired    Refund the expired escrow (--job-id ID --keypair KEY; SPL accepts --token-program and --payment-ata)
  user decrypt           Fetch and decrypt an existing diagnostic response
  custodian              Run an assigned custody engine and response signer (--state-dir DIR)
  prepare-matrix-hint WEIGHTS N FILE [--lwe-dim D]   Precompute a reusable thin-client U = S*W hint (0 B weights online).
                         Pass --masked-matrix-hint FILE PUBLIC_DIR OUTPUT to user submit.
  prepare-custodian-probes WEIGHTS M N FILE   Precompute 0-weight Freivalds custodian probes (CPV1, TAU=17).
                         Pass --custodian-probes FILE --matrix-dir PUBLIC_DIR to custodian.
  worker                 Multiply masked rows with --backend ptq1-matrix --model-path WEIGHTS
                         --matrix-dir PUBLIC_DIR --matrix-rows M --matrix-cols N
                         Use --backend mock-echo --allow-mock-echo for a diagnostic commitment.
  status                 Inspect live ProtocolConfig, active custodians, and PromptJobs
"#
    );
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

fn parse_hex32(s: &str, name: &str) -> Result<[u8; 32], String> {
    let trimmed = s.strip_prefix("0x").unwrap_or(s);
    if trimmed.len() != 64 {
        return Err(format!(
            "{name} must be 64 hex chars (32 bytes), got {}",
            trimmed.len()
        ));
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&trimmed[2 * i..2 * i + 2], 16)
            .map_err(|e| format!("invalid hex in {name}: {e}"))?;
    }
    Ok(out)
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
    if sub == "prepare-matrix-hint" {
        let weights = std::fs::read(p.take_val("weights")?).map_err(|e| e.to_string())?;
        let cols = p
            .take_val("columns")?
            .parse()
            .map_err(|_| "invalid columns")?;
        let path = PathBuf::from(p.take_val("thin-client hint path")?);
        let mut lwe_dim = dreggference_node::inference::DEFAULT_THIN_LWE_DIM;
        let mut allow_insecure_test_dim = false;
        while let Some(flag) = p.next() {
            match flag.as_str() {
                "--lwe-dim" => {
                    lwe_dim = p
                        .take_val("--lwe-dim")?
                        .parse()
                        .map_err(|_| "invalid --lwe-dim")?;
                }
                "--allow-insecure-test-dim" => allow_insecure_test_dim = true,
                other => return Err(format!("unexpected hint option '{other}'")),
            }
        }
        let worker = Ptq1MatrixWorker::new(1, cols)
            .and_then(|w| w.with_weight_tiles(weights))
            .map_err(|e| e.to_string())?;
        return dreggference_node::inference::ThinClientHint::precompute_with_policy(
            &worker,
            lwe_dim,
            allow_insecure_test_dim,
        )
        .and_then(|hint| hint.write_file(&path))
        .map_err(|e| e.to_string());
    }
    if sub == "wan-bench" {
        let weights = std::fs::read(p.take_val("weights")?).map_err(|e| e.to_string())?;
        let cols: u32 = p
            .take_val("columns")?
            .parse()
            .map_err(|_| "invalid columns")?;
        let mut rtt_ms: u64 = 50;
        let mut delay_tolerant = false;
        while let Some(flag) = p.next() {
            match flag.as_str() {
                "--rtt-ms" => {
                    rtt_ms = p
                        .take_val("--rtt-ms")?
                        .parse()
                        .map_err(|_| "invalid --rtt-ms")?;
                }
                "--delay-tolerant" => delay_tolerant = true,
                other => return Err(format!("unexpected wan-bench option '{other}'")),
            }
        }
        if delay_tolerant {
            let mut engine = dreggference_node::wan_pipeline::DelayTolerantEngine::new(
                weights,
                cols,
                std::time::Duration::from_millis(rtt_ms),
            )
            .map_err(|e| e.to_string())?;
            let row = vec![0u8; 5 * dreggference_node::inference::PTJ1_K];
            let now = std::time::Instant::now();
            for tid in 0..2u32 {
                engine.submit_continuation(dreggference_node::wan_pipeline::ContinuationCapsule {
                    job_id: 100 + tid as u64,
                    tenant_id: tid,
                    round: 0,
                    max_rounds: 2,
                    token_rows: 1,
                    ready_at: now,
                    public_b_i40: row.clone(),
                    precomp_mask_id: None,
                    context_tokens: vec![10, 20, 30, 40, 50, 60],
                });
            }
            let m = engine
                .run_work_conserving(None, 0, &row)
                .map_err(|e| e.to_string())?;
            println!(
                "Delay-tolerant {}ms RTT | wall={}ms | util={:.2}% | idle={}ms | T0={} conts (max_preempt={:.2}ms) | T1_spec={} | T2_folds={} | T3_tiles={} ({} batches)",
                m.link_rtt_ms,
                m.wall_time.as_millis(),
                m.worker_utilization_pct,
                m.idle_time.as_millis(),
                m.tier0_continuations_completed,
                m.tier0_max_preempt_latency_ms,
                m.tier1_speculative_branches,
                m.tier2_proof_fold_steps,
                m.tier3_tile_slices_executed,
                m.tier3_batch_jobs_completed,
            );
            return Ok(());
        }
        let s = dreggference_node::wan_pipeline::run_wan_latency_benchmark(weights, cols, rtt_ms)
            .map_err(|e| e.to_string())?;
        println!(
            "WAN {}ms benchmark | single={:.1} tok/s | cohort+lookahead={:.1} tok/s ({:.1}x) | gpu_util={:.1}% | lookahead={:.2} tok/RTT",
            s.wan_rtt_ms,
            s.single_stream_tok_per_sec,
            s.batched_lookahead_tok_per_sec,
            s.throughput_speedup,
            s.batched_lookahead_gpu_util_pct,
            s.lookahead_tokens_per_rtt,
        );
        return Ok(());
    }
    if sub == "prepare-custodian-probes" {
        let weights = std::fs::read(p.take_val("weights")?).map_err(|e| e.to_string())?;
        let rows = p.take_val("rows")?.parse().map_err(|_| "invalid rows")?;
        let cols = p
            .take_val("columns")?
            .parse()
            .map_err(|_| "invalid columns")?;
        let path = PathBuf::from(p.take_val("custodian probes path")?);
        if p.next().is_some() {
            return Err("unexpected custodian-probes arguments".into());
        }
        let worker = Ptq1MatrixWorker::new(rows, cols)
            .and_then(|w| w.with_weight_tiles(weights))
            .map_err(|e| e.to_string())?;
        return dreggference_node::inference::CustodianProbeVerifier::precompute(&worker)
            .and_then(|pv| pv.write_file(&path))
            .map_err(|e| e.to_string());
    }
    let program_id = parse_addr(
        program_id_opt
            .as_deref()
            .ok_or("missing --program-id (or DREGG_PROGRAM_ID)")?,
        "program-id",
    )?;

    let mut rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
    let genesis = rpc.verify_not_mainnet().map_err(|e| e.to_string())?;

    match sub.as_str() {
        "init-config" => cmd_init_config(&mut rpc, program_id, &mut p),
        "register-model" => cmd_register_model(&mut rpc, program_id, &mut p),
        "bond" => cmd_bond(&mut rpc, program_id, &mut p),
        "user" => {
            let action = p.next().ok_or("expected 'user submit' or 'user decrypt'")?;
            match action.as_str() {
                "submit" => cmd_user_submit(&mut rpc, program_id, &mut p),
                "cancel-expired" => cmd_user_recover(&mut rpc, program_id, &mut p, false),
                "close-job" => cmd_user_recover(&mut rpc, program_id, &mut p, true),
                "decrypt" => cmd_user_decrypt(&mut rpc, program_id, &mut p),
                other => Err(format!("unknown user subcommand '{other}'")),
            }
        }
        "custodian" => cmd_custodian(&mut rpc, program_id, &mut p),
        "worker" => cmd_worker(&mut rpc, program_id, &mut p),
        "status" => cmd_status(&rpc, program_id, &genesis),
        other => Err(format!("unknown subcommand '{other}' (run with --help)")),
    }
}

fn cmd_init_config(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut dregg_mint = dregg_mint_address();
    let mut treasury: Option<Address> = None;
    let mut unbond_slots: u64 = 600;
    let mut challenge_window_slots: u64 = 10;
    let mut erasure_window_slots: u64 = 30;
    let mut max_bond_cap: u64 = 100_000_000_000;
    let mut min_operator_bond: u64 = 1_000_000_000;
    let mut dregg_decimals: u8 = 6;
    let mut court = None;
    let mut batch_verifier = None;
    let mut darkfba = None;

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
            "--batch-sumcheck-program" => {
                batch_verifier = Some(parse_addr(
                    &p.take_val("--batch-sumcheck-program")?,
                    "batch-sumcheck-program",
                )?)
            }
            "--darkfba-program" => {
                darkfba = Some(parse_addr(
                    &p.take_val("--darkfba-program")?,
                    "darkfba-program",
                )?)
            }
            "--unbond-slots" => {
                unbond_slots = p
                    .take_val("--unbond-slots")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--challenge-window-slots" => {
                challenge_window_slots = p
                    .take_val("--challenge-window-slots")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--erasure-window-slots" => {
                erasure_window_slots = p
                    .take_val("--erasure-window-slots")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--max-bond-cap" => {
                max_bond_cap = p
                    .take_val("--max-bond-cap")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--min-bond" => {
                min_operator_bond = p
                    .take_val("--min-bond")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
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
            batch_sumcheck_program_id: *batch_verifier
                .ok_or("missing --batch-sumcheck-program")?
                .as_array(),
            darkfba_program_id: *darkfba.ok_or("missing --darkfba-program")?.as_array(),
            dregg_mint: *dregg_mint.as_array(),
            builder_treasury: *treasury_addr.as_array(),
            gpu_bps: DEFAULT_GPU_BPS,
            custodian_bps: DEFAULT_CUSTODIAN_BPS,
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots,
            challenge_window_slots,
            erasure_window_slots,
            max_bond_cap,
            min_operator_bond,
            dregg_decimals,
        },
    );
    let tx = rpc
        .send_and_confirm(&[ix], &kp, &[&kp])
        .map_err(|e| e.to_string())?;
    println!(
        "init-config OK | sig={} slot={} cu={}",
        tx.signature, tx.slot, tx.compute_units
    );
    Ok(())
}

fn cmd_register_model(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut merkle_root = [0xABu8; 32];
    let mut batch_sumcheck_root = [0u8; 32];
    let mut dim_m: u32 = 128;
    let mut dim_k: u32 = 5120;
    let mut dim_n: u32 = 128;
    let mut dim_r: u32 = 128;
    let mut creator: Option<Address> = None;
    let mut royalty_bps: u16 = 0;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => {
                model_id = p
                    .take_val("--model-id")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--merkle-root-hex" => {
                merkle_root = parse_hex32(&p.take_val("--merkle-root-hex")?, "merkle-root-hex")?
            }
            "--batch-sumcheck-root-hex" => {
                batch_sumcheck_root = parse_hex32(
                    &p.take_val("--batch-sumcheck-root-hex")?,
                    "batch-sumcheck-root-hex",
                )?
            }
            "--dim-m" => dim_m = p.take_val("--dim-m")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-r" => dim_r = p.take_val("--dim-r")?.parse().map_err(|e| format!("{e}"))?,
            "--creator" => creator = Some(parse_addr(&p.take_val("--creator")?, "creator")?),
            "--royalty-bps" => {
                royalty_bps = p
                    .take_val("--royalty-bps")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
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
            ptq1_merkle_root: merkle_root,
            batch_sumcheck_weight_root: batch_sumcheck_root,
            dim_m,
            dim_k,
            dim_n,
            dim_r,
            block_admissible_flag: 1,
            creator_royalty_pubkey: *creator_addr.as_array(),
            royalty_bps,
        },
    );
    let tx = rpc
        .send_and_confirm(&[ix], &kp, &[&kp])
        .map_err(|e| e.to_string())?;
    println!(
        "register-model OK | model_id={model_id} sig={} slot={} cu={}",
        tx.signature, tx.slot, tx.compute_units
    );
    Ok(())
}

fn cmd_bond(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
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
            "--amount" => {
                amount = p
                    .take_val("--amount")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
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
    let tx = rpc
        .send_and_confirm(&[ix], &kp, &[&kp])
        .map_err(|e| e.to_string())?;
    println!(
        "bond OK | operator={} amount={amount} auto_compound={auto_compound} sig={} slot={} cu={}",
        kp.pubkey(),
        tx.signature,
        tx.slot,
        tx.compute_units
    );
    Ok(())
}

fn cmd_user_submit(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut mode = JobMode::Optimistic;
    let mut precomputed_hint = false;
    let mut allow_insecure_test_dim = false;
    let mut matrix_files: Option<(PathBuf, PathBuf, PathBuf)> = None;
    let mut prompt_file = PathBuf::from("-");
    let mut peer_urls: Vec<String> = Vec::new();
    let mut peer_dir = PathBuf::from(".dreggference-peers");
    let mut lamports: Option<u64> = None;
    let mut payment_mint: Option<Address> = None;
    let mut payment_ata: Option<Address> = None;
    let mut token_program: Option<Address> = None;
    let mut token_amount: Option<u64> = None;
    let mut decimals: u8 = 6;
    let mut workers = Vec::new();
    let mut wait = false;
    let mut poll_ms: u64 = 500;
    let mut timeout_secs: u64 = 60;
    let mut settle = false;
    let mut challenge_erasure = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => {
                model_id = p
                    .take_val("--model-id")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--mode" => {
                mode = match p.take_val("--mode")?.as_str() {
                    "optimistic" => JobMode::Optimistic,
                    "eager-pq-vfhe" | "eager" => JobMode::EagerPqVfhe,
                    "zero-custodian" | "direct" => JobMode::ZeroCustodian,
                    other => {
                        return Err(format!(
                            "invalid --mode '{other}' (optimistic|eager-pq-vfhe|zero-custodian)"
                        ))
                    }
                };
            }
            "--allow-insecure-test-dim" => allow_insecure_test_dim = true,
            "--known-worker" => workers.push(parse_addr(&p.take_val(&flag)?, &flag)?.to_bytes()),
            option @ ("--masked-matrix" | "--masked-matrix-hint") => {
                precomputed_hint = option == "--masked-matrix-hint";
                matrix_files = Some((
                    p.take_val("packed weights")?.into(),
                    p.take_val("public matrix directory")?.into(),
                    p.take_val("private output file")?.into(),
                ));
            }
            "--prompt-file" => prompt_file = PathBuf::from(p.take_val("--prompt-file")?),
            "--peer-urls" => {
                peer_urls = p
                    .take_val("--peer-urls")?
                    .split(',')
                    .map(str::to_owned)
                    .collect()
            }
            "--peer-dir" => peer_dir = PathBuf::from(p.take_val("--peer-dir")?),
            "--lamports" => {
                lamports = Some(
                    p.take_val("--lamports")?
                        .parse()
                        .map_err(|e| format!("{e}"))?,
                )
            }
            "--payment-mint" => {
                payment_mint = Some(parse_addr(&p.take_val("--payment-mint")?, "payment-mint")?)
            }
            "--payment-ata" => {
                payment_ata = Some(parse_addr(&p.take_val("--payment-ata")?, "payment-ata")?)
            }
            "--token-program" => {
                token_program = Some(parse_addr(
                    &p.take_val("--token-program")?,
                    "token-program",
                )?)
            }
            "--amount" => {
                token_amount = Some(p.take_val("--amount")?.parse().map_err(|e| format!("{e}"))?)
            }
            "--decimals" => {
                decimals = p
                    .take_val("--decimals")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--wait" => wait = true,
            "--poll-ms" => {
                poll_ms = p
                    .take_val("--poll-ms")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--timeout-secs" => {
                timeout_secs = p
                    .take_val("--timeout-secs")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--settle" => settle = true,
            "--challenge-erasure" => challenge_erasure = true,
            other => return Err(format!("unknown flag for user submit: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    if workers.is_empty() && mode != JobMode::ZeroCustodian {
        return Err("provide --known-worker PUBKEY for the paid worker roster".into());
    }
    if challenge_erasure && mode != JobMode::Optimistic {
        return Err("erasure challenges require optimistic mode".into());
    }
    if mode == JobMode::EagerPqVfhe && (lamports.unwrap_or(0) != 0 || token_amount.unwrap_or(0) != 0) {
        return Err("eager proof diagnostics require zero escrow".into());
    }
    wait |= settle || challenge_erasure;
    let prompt = if prompt_file == std::path::Path::new("-") {
        use std::io::Read;
        let mut bytes = Vec::new();
        std::io::stdin()
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        bytes
    } else {
        std::fs::read(prompt_file).map_err(|e| e.to_string())?
    };
    let bus = if peer_urls.is_empty() {
        AnyPeerBus::Dir(DirShareBus::new(peer_dir).map_err(|e| e.to_string())?)
    } else {
        AnyPeerBus::Http(HttpPeerBus::new(InMemoryShareBus::new(), peer_urls))
    };

    if mode == JobMode::EagerPqVfhe {
        lamports = Some(0);
        token_amount = Some(0);
        println!("Running the unfunded proof diagnostic");
    }
    let payment = if let Some(mint) = payment_mint {
        let tp = token_program.unwrap_or_else(token_2022_program_address);
        let ata = payment_ata.unwrap_or_else(|| derive_ata(&kp.pubkey(), &mint, &tp));
        PaymentSource::Token {
            user_token_account: ata,
            mint,
            token_program: tp,
            amount: token_amount.unwrap_or(1_000_000),
            decimals,
        }
    } else {
        PaymentSource::NativeSol {
            lamports: lamports.unwrap_or(10_000_000),
        }
    };

    let mut client = UserClient::new(rpc, program_id);
    let mut recovery = None;
    let mut submitted = if let Some((hint_or_weights, dir, out)) = matrix_files {
        if !matches!(mode, JobMode::Optimistic | JobMode::ZeroCustodian) {
            return Err("matrix jobs require optimistic or zero-custodian mode".into());
        }
        let model = client
            .chain
            .fetch_model(&program_id, model_id)
            .map_err(|e| e.to_string())?;
        if model.dim_k != dreggference_node::inference::PTJ1_K as u32
            || prompt.len() != model.dim_m as usize * dreggference_node::inference::PTJ1_K
        {
            return Err(
                "thin-client masked matrix input requires M * 5120 signed int8 bytes".into(),
            );
        }
        use dreggference_node::inference::{ThinClientHint, DEFAULT_THIN_LWE_DIM};
        let mut hint = if precomputed_hint {
            ThinClientHint::load_file_with_policy(
                &hint_or_weights,
                model.dim_n,
                model.ptq1_merkle_root,
                allow_insecure_test_dim,
            )
        } else {
            let worker = Ptq1MatrixWorker::new(model.dim_m, model.dim_n)
                .and_then(|w| w.with_weight_tiles(std::fs::read(&hint_or_weights)?))
                .map_err(|e| e.to_string())?;
            ThinClientHint::precompute_with_policy(
                &worker,
                DEFAULT_THIN_LWE_DIM,
                allow_insecure_test_dim,
            )
        }
        .map_err(|e| e.to_string())?;
        let x_i8: Vec<i8> = prompt.iter().map(|&b| b as i8).collect();
        let (rows, handle) = hint
            .mask_int8_rows(&x_i8, model.dim_m as usize)
            .map_err(|e| e.to_string())?;
        if precomputed_hint {
            hint.write_file(&hint_or_weights)
                .map_err(|e| e.to_string())?;
        }
        wait = true;
        let job = if mode == JobMode::ZeroCustodian {
            client
                .submit_zero_custodian_matrix(&kp, model_id, payment, &rows, &dir)
                .map_err(|e| e.to_string())?
        } else {
            client
                .submit_masked_matrix(&kp, model_id, payment, &rows, &dir)
                .map_err(|e| e.to_string())?
        };
        recovery = Some((hint, handle, dir, out, model.ptq1_merkle_root));
        job
    } else {
        if mode == JobMode::ZeroCustodian {
            return Err("zero-custodian mode requires --masked-matrix or --masked-matrix-hint".into());
        }
        client
            .submit_encrypted_prompt(&kp, model_id, mode, payment, &prompt)
            .map_err(|e| e.to_string())?
    };
    println!(
        "submit-prompt OK | job_id={} mode={:?} sig={} slot={} cu={}",
        submitted.job_id,
        mode,
        submitted.receipt.signature,
        submitted.receipt.slot,
        submitted.receipt.compute_units
    );

    if let Some(sealed) = &submitted.sealed_prompt {
        if sealed.ciphertext.len() + 36 > dreggference_wire::protocol::MAX_INLINE_PAYLOAD {
            let dir = keypair_path.as_ref().unwrap().with_extension("ciphertexts");
            std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
            dreggference_node::inference::store_matrix_blob(
                &dir,
                &sealed.commitment(),
                &sealed.ciphertext,
            )
            .map_err(|e| e.to_string())?;
            println!("Detached prompt ciphertext stored in {}", dir.display());
        }
    }
    let mut custody = if mode == JobMode::ZeroCustodian {
        None
    } else {
        let mut c = client
            .ingest_private_episode(
                &kp,
                &mut submitted,
                &prompt,
                &workers,
                &bus,
                Duration::from_secs(timeout_secs),
            )
            .map_err(|e| e.to_string())?;
        client
            .retire_completed_episode(
                &kp,
                &mut submitted,
                &mut c,
                &bus,
                Duration::from_secs(timeout_secs),
            )
            .map_err(|e| e.to_string())?;
        Some(c)
    };
    if wait {
        let resp = if let Some((hint, handle, dir, out, model_root)) = recovery {
            let start = std::time::Instant::now();
            let job = loop {
                let job = client
                    .chain
                    .fetch_job(&program_id, submitted.job_id)
                    .map_err(|e| e.to_string())?
                    .ok_or("job missing")?;
                if job.response_is_cid == 1 && job.response_len == 32 {
                    break job;
                }
                if start.elapsed() > Duration::from_secs(timeout_secs) {
                    return Err("timed out waiting for matrix output".into());
                }
                std::thread::sleep(Duration::from_millis(poll_ms));
            };
            let root: [u8; 32] = job.response_data[..32].try_into().unwrap();
            let bytes = std::fs::read(dir.join(bs58::encode(root).into_string()))
                .map_err(|e| e.to_string())?;
            if bytes.len() % 8 != 0 {
                return Err("incomplete matrix output".into());
            }
            let vals = bytes
                .chunks_exact(8)
                .map(|v| u64::from_le_bytes(v.try_into().unwrap()))
                .collect::<Vec<_>>();
            let cert = dreggference_node::inference::SettledOutputCert::from_onchain_job(
                &job,
                model_root,
                handle.n_cols,
                &vals,
            )
            .map_err(|e| e.to_string())?;
            let clear = hint.unmask(&handle, &cert).map_err(|e| e.to_string())?;
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(out)
                .map_err(|e| e.to_string())?;
            for value in &clear {
                use std::io::Write;
                file.write_all(&value.to_le_bytes())
                    .map_err(|e| e.to_string())?;
            }
            dreggference_node::user::DecryptedResponse {
                job_id: job.job_id,
                completion: format!("recovered {} exact integer matrix values (0 B owner weights)", clear.len()).into_bytes(),
                settled_root: job.settled_root,
                gpu_worker: Address::new_from_array(job.gpu_worker),
                status: JobStatus::Responded,
            }
        } else {
            client
                .poll_and_decrypt_response(
                    &kp,
                    submitted.job_id,
                    Duration::from_millis(poll_ms),
                    Duration::from_secs(timeout_secs),
                )
                .map_err(|e| e.to_string())?
        };
        println!(
            "response DECRYPTED | job_id={} gpu_worker={} text={}",
            resp.job_id,
            resp.gpu_worker,
            String::from_utf8_lossy(&resp.completion)
        );

        if challenge_erasure {
            let chal = client
                .request_erasure_challenge(&kp, submitted.job_id)
                .map_err(|e| e.to_string())?;
            let receipt = custody
                .as_mut()
                .ok_or("erasure challenge requires optimistic custody session")?
                .settlement_receipt(&bus, resp.settled_root)
                .map_err(|e| e.to_string())?;
            let relay =
                CustodianNode::new(kp.insecure_clone(), program_id, InMemoryShareBus::new());
            let txs = relay
                .submit_attested_erasure_receipt(client.chain, submitted.job_id, &receipt)
                .map_err(|e| e.to_string())?;
            println!("erasure receipt accepted in {} transactions", txs.len());
            println!(
                "challenge-erasure OK | job_id={} sig={} slot={} cu={}",
                submitted.job_id, chal.signature, chal.slot, chal.compute_units
            );
        }

        if settle {
            let cfg = client
                .chain
                .fetch_config(&program_id)
                .map_err(|e| e.to_string())?;
            let started = std::time::Instant::now();
            loop {
                let job = client
                    .chain
                    .fetch_job(&program_id, submitted.job_id)
                    .map_err(|e| e.to_string())?
                    .ok_or("job disappeared")?;
                if started.elapsed() > Duration::from_secs(timeout_secs) {
                    return Err(format!("timed out waiting for job {} to settle", submitted.job_id));
                }
                let cur_slot = client.chain.get_slot().map_err(|e| e.to_string())?;
                let ready = match mode {
                    JobMode::Optimistic | JobMode::ZeroCustodian => {
                        job.status == JobStatus::Responded as u8
                            && cur_slot
                                >= job.response_slot.saturating_add(cfg.challenge_window_slots)
                    }
                    JobMode::EagerPqVfhe => {
                        job.status == JobStatus::Responded as u8 && job.vfhe_verified == 1
                    }
                };
                if ready {
                    if job.payment_mint == NATIVE_SOL_MINT {
                        let stx = client
                            .settle_sol_job(&kp, &job)
                            .map_err(|e| e.to_string())?;
                        println!(
                            "settle-job OK | job_id={} sig={} slot={} cu={}",
                            job.job_id, stx.signature, stx.slot, stx.compute_units
                        );
                    } else {
                        let payouts = client
                            .chain
                            .resolve_token_payouts(&program_id, &job)
                            .map_err(|e| e.to_string())?;
                        let stx = client
                            .settle_token_job(
                                &kp,
                                &job,
                                &payouts.gpu,
                                &payouts.custodians,
                                &payouts.treasury,
                                &payouts.creator,
                                &payouts.token_program,
                            )
                            .map_err(|e| e.to_string())?;
                        println!(
                            "settle-job OK | job_id={} sig={} slot={} cu={}",
                            job.job_id, stx.signature, stx.slot, stx.compute_units
                        );
                    }
                    break;
                }
                std::thread::sleep(Duration::from_millis(poll_ms));
            }
        }
    }
    if mode == JobMode::Optimistic && !challenge_erasure && !settle {
        let cfg = client
            .chain
            .fetch_config(&program_id)
            .map_err(|e| e.to_string())?;
        let start = std::time::Instant::now();
        loop {
            if start.elapsed() >= Duration::from_secs(timeout_secs) {
                return Err("timed out waiting for settlement or challenge".into());
            }
            let job = client
                .chain
                .fetch_job(&program_id, submitted.job_id)
                .map_err(|e| e.to_string())?
                .ok_or("job missing")?;
            let slot = client.chain.get_slot().map_err(|e| e.to_string())?;
            match JobStatus::from_u8(job.status) {
                Some(JobStatus::Open)
                    if slot
                        <= job
                            .submit_slot
                            .saturating_add(dreggference_wire::protocol::JOB_EXPIRY_SLOTS) => {}
                Some(JobStatus::Responded)
                    if job.erasure_resolved == 0
                        && slot < job.response_slot.saturating_add(cfg.challenge_window_slots) => {}
                Some(JobStatus::Challenged)
                    if slot
                        < job
                            .erasure_challenge_slot
                            .saturating_add(cfg.erasure_window_slots) =>
                {
                    let receipt = custody
                        .as_mut()
                        .ok_or("erasure challenge requires optimistic custody session")?
                        .settlement_receipt(&bus, job.settled_root)
                        .map_err(|e| e.to_string())?;
                    let relay = CustodianNode::new(
                        kp.insecure_clone(),
                        program_id,
                        InMemoryShareBus::new(),
                    );
                    relay
                        .submit_attested_erasure_receipt(client.chain, job.job_id, &receipt)
                        .map_err(|e| e.to_string())?;
                    break;
                }
                _ => break,
            }
            std::thread::sleep(Duration::from_millis(poll_ms));
        }
    }
    if let Some(c) = custody {
        c.shutdown().map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn cmd_user_recover(
    rpc: &mut RpcChainClient,
    program: Address,
    p: &mut ArgParser,
    close: bool,
) -> Result<(), String> {
    let mut key = None;
    let mut id = None;
    let mut program_token = token_2022_program_address();
    let mut destination = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => key = Some(PathBuf::from(p.take_val(&flag)?)),
            "--job-id" => {
                id = Some(
                    p.take_val(&flag)?
                        .parse::<u64>()
                        .map_err(|e| e.to_string())?,
                )
            }
            "--token-program" => program_token = parse_addr(&p.take_val(&flag)?, &flag)?,
            "--payment-ata" => destination = Some(parse_addr(&p.take_val(&flag)?, &flag)?),
            _ => return Err(format!("unknown recovery option {flag}")),
        }
    }
    let key =
        load_keypair_file(key.as_deref().ok_or("missing --keypair")?).map_err(|e| e.to_string())?;
    let id = id.ok_or("missing --job-id")?;
    let job = rpc
        .fetch_job(&program, id)
        .map_err(|e| e.to_string())?
        .ok_or("job missing")?;
    let mint = Address::new_from_array(job.payment_mint);
    let ata = destination.unwrap_or_else(|| derive_ata(&key.pubkey(), &mint, &program_token));
    let token = (job.payment_mint != NATIVE_SOL_MINT).then_some((&ata, &mint, &program_token));
    let ix = if close {
        dreggference_sdk::ix_close_job(&program, &key.pubkey(), id, token)
    } else {
        dreggference_sdk::ix_cancel_expired_job(&program, &key.pubkey(), id, token)
    };
    let tx = rpc
        .send_and_confirm(&[ix], &key, &[&key])
        .map_err(|e| e.to_string())?;
    println!(
        "{} job {id} in {}",
        if close { "Closed" } else { "Refunded" },
        tx.signature
    );
    Ok(())
}

fn cmd_user_decrypt(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut job_id: Option<u64> = None;
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--job-id" => {
                job_id = Some(
                    p.take_val("--job-id")?
                        .parse()
                        .map_err(|e| format!("{e}"))?,
                )
            }
            other => return Err(format!("unknown flag for user decrypt: {other}")),
        }
    }
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let jid = job_id.ok_or("missing --job-id")?;
    let client = UserClient::new(rpc, program_id);
    match client
        .decrypt_job_response(&kp, jid)
        .map_err(|e| e.to_string())?
    {
        Some(resp) => {
            println!(
                "job_id={} status={:?} gpu_worker={} text={}",
                resp.job_id,
                resp.status,
                resp.gpu_worker,
                String::from_utf8_lossy(&resp.completion)
            );
            Ok(())
        }
        None => Err(format!("job {jid} has no response yet")),
    }
}

enum AnyPeerBus {
    Dir(DirShareBus),
    Http(HttpPeerBus),
}

impl PeerShareBus for AnyPeerBus {
    fn observe_job(&self, job: &dreggference_node::custodian::PeerJob) {
        match self {
            Self::Dir(b) => b.observe_job(job),
            Self::Http(b) => b.observe_job(job),
        }
    }
    fn publish_share(&self, share: &CustodyNotice) -> Result<(), NodeError> {
        match self {
            AnyPeerBus::Dir(b) => b.publish_share(share),
            AnyPeerBus::Http(b) => b.publish_share(share),
        }
    }
    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyNotice>, NodeError> {
        match self {
            AnyPeerBus::Dir(b) => b.load_shares(job_id),
            AnyPeerBus::Http(b) => b.load_shares(job_id),
        }
    }
    fn publish_worker_result(&self, packet: &WorkerResultPacket) -> Result<(), NodeError> {
        match self {
            AnyPeerBus::Dir(b) => b.publish_worker_result(packet),
            AnyPeerBus::Http(b) => b.publish_worker_result(packet),
        }
    }
    fn load_worker_result(&self, job_id: u64) -> Result<Option<WorkerResultPacket>, NodeError> {
        match self {
            AnyPeerBus::Dir(b) => b.load_worker_result(job_id),
            AnyPeerBus::Http(b) => b.load_worker_result(job_id),
        }
    }
    fn publish_erasure_sig(&self, share: &ErasureAttestationShare) -> Result<(), NodeError> {
        match self {
            AnyPeerBus::Dir(b) => b.publish_erasure_sig(share),
            AnyPeerBus::Http(b) => b.publish_erasure_sig(share),
        }
    }
    fn load_erasure_sigs(&self, job_id: u64) -> Result<Vec<ErasureAttestationShare>, NodeError> {
        match self {
            AnyPeerBus::Dir(b) => b.load_erasure_sigs(job_id),
            AnyPeerBus::Http(b) => b.load_erasure_sigs(job_id),
        }
    }
}

fn parse_allow_model(spec: &str) -> Result<(u64, [u8; 32]), String> {
    let (id_s, hex_s) = spec.split_once(':').ok_or_else(|| {
        format!("--allow-model expects '<model_id>:<64-hex-merkle-root>', got '{spec}'")
    })?;
    let id: u64 = id_s
        .parse()
        .map_err(|e| format!("invalid model_id in --allow-model '{spec}': {e}"))?;
    let root = parse_hex32(hex_s, "allow-model root")?;
    Ok((id, root))
}

fn cmd_custodian(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut peer_dir = PathBuf::from("./dregg-peer-bus");
    let mut listen_addr: Option<String> = None;
    let mut peer_urls: Vec<String> = Vec::new();
    let mut allow_models: Vec<(u64, [u8; 32])> = Vec::new();
    let mut poll_ms: u64 = 500;
    let mut once = false;

    let mut matrix_dir: Option<PathBuf> = None;
    let mut model_path: Option<PathBuf> = None;
    let mut probe_path: Option<PathBuf> = None;
    let mut matrix_rows = 1;
    let mut matrix_cols = 128;
    let mut state_dir = PathBuf::from(".dreggference-custody");
    let mut custody_ip = std::net::IpAddr::V4(std::net::Ipv4Addr::LOCALHOST);
    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--matrix-dir" => matrix_dir = Some(p.take_val("--matrix-dir")?.into()),
            "--model-path" => model_path = Some(p.take_val("--model-path")?.into()),
            "--custodian-probes" => probe_path = Some(p.take_val("--custodian-probes")?.into()),
            "--matrix-rows" => {
                matrix_rows = p
                    .take_val("--matrix-rows")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--matrix-cols" => {
                matrix_cols = p
                    .take_val("--matrix-cols")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--state-dir" => state_dir = p.take_val("--state-dir")?.into(),
            "--custody-ip" => {
                custody_ip = p
                    .take_val("--custody-ip")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--peer-dir" => peer_dir = PathBuf::from(p.take_val("--peer-dir")?),
            "--listen" => listen_addr = Some(p.take_val("--listen")?),
            "--peer" => peer_urls.push(p.take_val("--peer")?),
            "--peer-urls" => {
                for u in p.take_val("--peer-urls")?.split(',') {
                    let t = u.trim();
                    if !t.is_empty() {
                        peer_urls.push(t.to_string());
                    }
                }
            }
            "--allow-model" => allow_models.push(parse_allow_model(&p.take_val("--allow-model")?)?),
            "--poll-ms" => {
                poll_ms = p
                    .take_val("--poll-ms")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--once" => once = true,
            other => return Err(format!("unknown flag for custodian: {other}")),
        }
    }
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let (_srv, bus, transport_desc) = if listen_addr.is_some() || !peer_urls.is_empty() {
        let local = InMemoryShareBus::new();
        let srv = match listen_addr {
            Some(ref bind) => {
                Some(PeerHttpServer::start(bind, local.clone()).map_err(|e| e.to_string())?)
            }
            None => None,
        };
        let desc = format!(
            "http(listen={}, peers={})",
            srv.as_ref()
                .map(|s| s.base_url())
                .unwrap_or_else(|| "none".to_string()),
            peer_urls.len()
        );
        (
            srv,
            AnyPeerBus::Http(HttpPeerBus::new(local, peer_urls)),
            desc,
        )
    } else {
        let dir_bus = DirShareBus::new(&peer_dir).map_err(|e| e.to_string())?;
        let desc = format!("dir({})", peer_dir.display());
        (None, AnyPeerBus::Dir(dir_bus), desc)
    };
    let mut node = CustodianNode::new(kp, program_id, bus);
    node.matrix_verifier = match (matrix_dir, probe_path, model_path) {
        (Some(dir), Some(pp), _) => {
            let probes = dreggference_node::inference::CustodianProbeVerifier::load_file(&pp)
                .map_err(|e| e.to_string())?;
            Some((probes, dir))
        }
        (Some(dir), None, Some(path)) => {
            let tiles = std::fs::read(path).map_err(|e| e.to_string())?;
            let worker = Ptq1MatrixWorker::new(matrix_rows, matrix_cols)
                .and_then(|eng| eng.with_weight_tiles(tiles))
                .map_err(|e| e.to_string())?;
            // Precompute 0-weight Freivalds probes once at startup and drop full weights immediately.
            let probes = dreggference_node::inference::CustodianProbeVerifier::precompute(&worker)
                .map_err(|e| e.to_string())?;
            Some((probes, dir))
        }
        (None, None, None) => None,
        _ => {
            return Err(
                "matrix verification requires --matrix-dir plus --custodian-probes (or --model-path)"
                    .into(),
            )
        }
    };
    node.custody_ip = custody_ip;
    node.state_dir = Some(state_dir);
    node.admissibility = {
        let mut g = ModelAdmissibilityGate::strict();
        for (mid, root) in allow_models {
            g.admit_verified_root(mid, root);
        }
        g
    };
    eprintln!(
        "custodian daemon started | pubkey={} transport={} rpc={}",
        node.pubkey(),
        transport_desc,
        rpc.rpc_url()
    );

    loop {
        match node.poll_once(rpc) {
            Ok(rep) => {
                for jid in rep.shares_published {
                    println!(
                        "custodian {} published signed partial share for job {jid}",
                        node.pubkey()
                    );
                }
                for (jid, tx) in rep.responses_posted {
                    println!(
                        "custodian {} posted PostResponse for job {jid} | sig={} slot={} cu={}",
                        node.pubkey(),
                        tx.signature,
                        tx.slot,
                        tx.compute_units
                    );
                }
                for jid in rep.erasure_sigs_published {
                    println!(
                        "custodian {} published Ed25519 erasure attestation share for job {jid}",
                        node.pubkey()
                    );
                }
                for (jid, txs) in rep.erasures_answered {
                    let total_cu: u64 = txs.iter().map(|t| t.compute_units).sum();
                    let last = txs.last();
                    println!(
                        "custodian {} answered ErasureChallenge (1,072 B attested receipt) for job {jid} | txs={} total_cu={} last_sig={}",
                        node.pubkey(),
                        txs.len(),
                        total_cu,
                        last.map(|t| t.signature.as_str()).unwrap_or("-")
                    );
                }
            }
            Err(e) => eprintln!("custodian tick error: {e}"),
        }
        if once {
            break;
        }
        std::thread::sleep(Duration::from_millis(poll_ms));
    }
    Ok(())
}

enum AnyBackend {
    Ptq1Matrix(Ptq1MatrixWorker),
    MockEcho(MockEchoWorker),
}

impl InferenceBackend for AnyBackend {
    fn matrix_weights(&self) -> Option<&Ptq1MatrixWorker> {
        match self {
            AnyBackend::Ptq1Matrix(engine) => Some(engine),
            AnyBackend::MockEcho(_) => None,
        }
    }

    fn public_operation(&self) -> dreggference_node::inference::PublicOperation {
        match self {
            AnyBackend::MockEcho(x) => x.public_operation(),
            AnyBackend::Ptq1Matrix(x) => x.public_operation(),
        }
    }
    fn infer(
        &self,
        req: &dreggference_node::inference::InferenceRequest,
    ) -> Result<
        dreggference_node::inference::InferenceOutput,
        dreggference_node::inference::InferenceError,
    > {
        match self {
            AnyBackend::Ptq1Matrix(e) => e.infer(req),
            AnyBackend::MockEcho(e) => e.infer(req),
        }
    }
}

fn cmd_worker(
    rpc: &mut RpcChainClient,
    program_id: Address,
    p: &mut ArgParser,
) -> Result<(), String> {
    let mut keypair_path: Option<PathBuf> = None;
    let mut peer_dir = PathBuf::from("./dregg-peer-bus");
    let mut listen_addr: Option<String> = None;
    let mut peer_urls: Vec<String> = Vec::new();
    let mut allow_models: Vec<(u64, [u8; 32])> = Vec::new();
    let mut known_workers: Vec<[u8; 32]> = Vec::new();
    let mut failover_slots: u64 = 12;
    let mut matrix_dir = None;
    let mut backend_kind = "ptq1-matrix".to_string();
    let mut allow_mock_echo = false;
    let mut matrix_rows: u32 = 1;
    let mut matrix_cols: u32 = 128;
    let mut model_path: Option<PathBuf> = None;
    let mut vfhe_proof_path: Option<PathBuf> = None;
    let mut work_budget: u8 = 2;
    let mut poll_ms: u64 = 500;
    let mut once = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--peer-dir" => peer_dir = PathBuf::from(p.take_val("--peer-dir")?),
            "--listen" => listen_addr = Some(p.take_val("--listen")?),
            "--peer" => peer_urls.push(p.take_val("--peer")?),
            "--peer-urls" => {
                for u in p.take_val("--peer-urls")?.split(',') {
                    let t = u.trim();
                    if !t.is_empty() {
                        peer_urls.push(t.to_string());
                    }
                }
            }
            "--allow-model" => allow_models.push(parse_allow_model(&p.take_val("--allow-model")?)?),
            "--known-worker" => {
                let addr = parse_addr(&p.take_val("--known-worker")?, "known-worker")?;
                known_workers.push(*addr.as_array());
            }
            "--failover-slots" => {
                failover_slots = p
                    .take_val("--failover-slots")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--backend" => backend_kind = p.take_val("--backend")?,
            "--allow-mock-echo" => allow_mock_echo = true,
            "--matrix-dir" => matrix_dir = Some(PathBuf::from(p.take_val("--matrix-dir")?)),
            "--matrix-rows" => {
                matrix_rows = p
                    .take_val("--matrix-rows")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--matrix-cols" => {
                matrix_cols = p
                    .take_val("--matrix-cols")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--model-path" => model_path = Some(PathBuf::from(p.take_val("--model-path")?)),
            "--vfhe-proof" => vfhe_proof_path = Some(PathBuf::from(p.take_val("--vfhe-proof")?)),
            "--work-budget" => {
                work_budget = p
                    .take_val("--work-budget")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--poll-ms" => {
                poll_ms = p
                    .take_val("--poll-ms")?
                    .parse()
                    .map_err(|e| format!("{e}"))?
            }
            "--once" => once = true,
            other => return Err(format!("unknown flag for worker: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let (_srv, bus, transport_desc) = if listen_addr.is_some() || !peer_urls.is_empty() {
        let local = InMemoryShareBus::new();
        let srv = match listen_addr {
            Some(ref bind) => {
                Some(PeerHttpServer::start(bind, local.clone()).map_err(|e| e.to_string())?)
            }
            None => None,
        };
        let desc = format!(
            "http(listen={}, peers={})",
            srv.as_ref()
                .map(|s| s.base_url())
                .unwrap_or_else(|| "none".to_string()),
            peer_urls.len()
        );
        (
            srv,
            AnyPeerBus::Http(HttpPeerBus::new(local, peer_urls)),
            desc,
        )
    } else {
        let dir_bus = DirShareBus::new(&peer_dir).map_err(|e| e.to_string())?;
        let desc = format!("dir({})", peer_dir.display());
        (None, AnyPeerBus::Dir(dir_bus), desc)
    };

    let backend = match backend_kind.as_str() {
        "llama-dark-pouw"|"subprocess" =>return Err("the tokenizing frontend runs on the prompt owner's host with dreggference-owner-llama; the worker accepts masked matrix requests".into()),
        "ptq1-matrix" => {
            if matrix_dir.is_none(){return Err("--matrix-dir is required for public masked objects".into());}
            let mut eng = Ptq1MatrixWorker::new(matrix_rows, matrix_cols)
                .map_err(|e| e.to_string())?;
            let tiles = model_path.as_ref().ok_or("--backend ptq1-matrix requires --model-path with packed registered PTQ1 tiles")?;
            eng = eng.with_weight_tiles(std::fs::read(tiles).map_err(|e|e.to_string())?).map_err(|e|e.to_string())?;
            if let Some(ref pf_path) = vfhe_proof_path {
                let bytes = std::fs::read(pf_path)
                    .map_err(|e| format!("read --vfhe-proof {}: {e}", pf_path.display()))?;
                eng = eng.with_vfhe_proof(bytes);
            }
            AnyBackend::Ptq1Matrix(eng)
        }
        "mock-echo" => {
            if !allow_mock_echo {
                return Err(
                    "--backend mock-echo is a non-LLM CI/localnet protocol test harness and requires explicit --allow-mock-echo"
                        .to_string(),
                );
            }
            let mut eng = MockEchoWorker::new("dregg-mock-echo");
            if let Some(ref pf_path) = vfhe_proof_path {
                let bytes = std::fs::read(pf_path)
                    .map_err(|e| format!("read --vfhe-proof {}: {e}", pf_path.display()))?;
                eng = eng.with_vfhe_proof(bytes);
            }
            AnyBackend::MockEcho(eng)
        }
        "ptq1" => {
            return Err(
                "--backend ptq1 was removed; use --backend ptq1-matrix (real K=5120 PTQ1_0 \
                 matmul + PTJ1 witness), --backend mock-echo --allow-mock-echo (CI/localnet \
                 test harness), or run dreggference-owner-llama on the prompt owner's host"
                    .to_string(),
            );
        }
        other => {
            return Err(format!(
                "unknown --backend '{other}' (ptq1-matrix|mock-echo; tokenizing frontends run on the owner's host via dreggference-owner-llama)"
            ))
        }
    };

    let mut worker = WorkerNode::new(kp, program_id, backend, bus, known_workers);
    worker.matrix_dir = matrix_dir;
    worker.admissibility = {
        let mut g = ModelAdmissibilityGate::strict();
        for (mid, root) in allow_models {
            g.admit_verified_root(mid, root);
        }
        g
    };
    worker.failover_slots = failover_slots;
    worker.vfhe_work_budget = work_budget;

    eprintln!(
        "worker daemon started | pubkey={} backend={} transport={} rpc={}",
        worker.pubkey(),
        backend_kind,
        transport_desc,
        rpc.rpc_url()
    );

    loop {
        match worker.poll_once(rpc) {
            Ok(rep) => {
                for jid in rep.jobs_executed {
                    println!(
                        "worker {} executed confidential inference for job {jid}",
                        worker.pubkey()
                    );
                }
                for (jid, tx) in rep.responses_posted_directly {
                    println!(
                        "worker {} posted PostResponse directly for job {jid} | sig={} slot={} cu={}",
                        worker.pubkey(),
                        tx.signature,
                        tx.slot,
                        tx.compute_units
                    );
                }
                for v in rep.vfhe_verified {
                    println!(
                        "worker {} verified Ring71+OuterLab for job {} | proof={}B upload_txs={} upload_cu={} steps={} max_step_cu={} verify_cu={} close_cu={} rent_reclaimed={}",
                        worker.pubkey(),
                        v.job_id,
                        v.proof_bytes,
                        v.upload_txs,
                        v.upload_total_cu,
                        v.verify_steps,
                        v.verify_max_step_cu,
                        v.verify_total_cu,
                        v.close_cu,
                        v.rent_reclaimed_lamports
                    );
                }
            }
            Err(e) => eprintln!("worker tick error: {e}"),
        }
        if once {
            break;
        }
        std::thread::sleep(Duration::from_millis(poll_ms));
    }
    Ok(())
}

fn cmd_status(rpc: &RpcChainClient, program_id: Address, genesis: &str) -> Result<(), String> {
    let slot = rpc.get_slot().map_err(|e| e.to_string())?;
    let cfg = rpc.fetch_config(&program_id).map_err(|e| e.to_string())?;
    let reg = rpc.fetch_registry(&program_id).map_err(|e| e.to_string())?;
    println!("Cluster RPC:      {}", rpc.rpc_url());
    println!("Genesis Hash:     {genesis}");
    println!("Current Slot:     {slot}");
    println!("Program ID:       {program_id}");
    println!(
        "DREGG Mint:       {}",
        Address::new_from_array(cfg.dregg_mint)
    );
    println!(
        "Builder Treasury: {}",
        Address::new_from_array(cfg.builder_treasury)
    );
    println!(
        "Split (bps):      GPU={} Custodians={} Treasury={} Slash={}",
        cfg.gpu_bps, cfg.custodian_bps, cfg.treasury_bps, cfg.slash_bps
    );
    println!(
        "Windows (slots):  challenge={} erasure={} unbond={}",
        cfg.challenge_window_slots, cfg.erasure_window_slots, cfg.unbond_slots
    );
    println!("Next Job ID:      {}", cfg.next_job_id);
    println!("Active Operators: {}", reg.count);
    for op in reg.active_slice() {
        let addr = Address::new_from_array(*op);
        if let Ok(bond) = rpc.fetch_operator_bond(&program_id, &addr) {
            println!(
                "  - {} bonded={} unbonding={} epochs_clean={} weight={} slashed={} auto_compound={}",
                addr,
                bond.bonded_amount,
                bond.unbonding_amount,
                bond.epochs_clean,
                bond.reputation_weight,
                bond.slashed_count,
                bond.auto_compound
            );
        }
    }
    let jobs = rpc
        .get_program_accounts(&program_id, &disc::JOB)
        .map_err(|e| e.to_string())?;
    println!("PromptJobs ({}):", jobs.len());
    for acc in jobs {
        if let Some(job) = PromptJob::unpack(&acc.data) {
            println!(
                "  - job={} model={} mode={:?} status={:?} escrow={} vfhe_verified={} erasure_resolved={}",
                job.job_id,
                job.model_id,
                JobMode::from_u8(job.mode),
                JobStatus::from_u8(job.status),
                job.escrow_amount,
                job.vfhe_verified,
                job.erasure_resolved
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
