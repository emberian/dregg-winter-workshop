// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Runnable `dreggference-node` CLI binary for localnet (`http://127.0.0.1:8899`) and
//! Solana Devnet (`https://api.devnet.solana.com`). Strictly blocks Solana Mainnet-Beta.

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

use dreggference_node::admissibility::ModelAdmissibilityGate;
use dreggference_node::chain::{derive_ata, load_keypair_file, ChainClient, RpcChainClient};
use dreggference_node::crypto::CustodyPartialShare;
use dreggference_node::custodian::{
    CustodianNode, DirShareBus, ErasureAttestationShare, InMemoryShareBus, PeerShareBus,
    WorkerResultPacket,
};
use dreggference_node::inference::{
    InferenceBackend, MockEchoWorker, Ptq1MatrixWorker, SubprocessBridgeBackend, SubprocessMode,
};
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
  user submit            Encrypt prompt to 3-custodian committee, submit PromptJob, optionally wait/decrypt/settle
  user decrypt           Fetch and decrypt the completion of an existing PromptJob
  custodian              Run bonded 3-custodian pool daemon (partial decryption, PostResponse, ErasureReceipt)
  worker                 Run permissionless GPU/CPU pool worker daemon
                         Primary backend: --backend llama-dark-pouw --backend-cmd <llama-completion> --model-path <model.gguf>
                         Matrix witness mode: --backend ptq1-matrix
                         CI/localnet test harness: --backend mock-echo --allow-mock-echo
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
        return Err(format!("{name} must be 64 hex chars (32 bytes), got {}", trimmed.len()));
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
            let action = p
                .next()
                .ok_or("expected 'user submit' or 'user decrypt'")?;
            match action.as_str() {
                "submit" => cmd_user_submit(&mut rpc, program_id, &mut p),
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

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--dregg-mint" => dregg_mint = parse_addr(&p.take_val("--dregg-mint")?, "dregg-mint")?,
            "--treasury" => treasury = Some(parse_addr(&p.take_val("--treasury")?, "treasury")?),
            "--unbond-slots" => unbond_slots = p.take_val("--unbond-slots")?.parse().map_err(|e| format!("{e}"))?,
            "--challenge-window-slots" => challenge_window_slots = p.take_val("--challenge-window-slots")?.parse().map_err(|e| format!("{e}"))?,
            "--erasure-window-slots" => erasure_window_slots = p.take_val("--erasure-window-slots")?.parse().map_err(|e| format!("{e}"))?,
            "--max-bond-cap" => max_bond_cap = p.take_val("--max-bond-cap")?.parse().map_err(|e| format!("{e}"))?,
            "--min-bond" => min_operator_bond = p.take_val("--min-bond")?.parse().map_err(|e| format!("{e}"))?,
            "--dregg-decimals" => dregg_decimals = p.take_val("--dregg-decimals")?.parse().map_err(|e| format!("{e}"))?,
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
    let mut dim_m: u32 = 128;
    let mut dim_k: u32 = 256;
    let mut dim_n: u32 = 256;
    let mut dim_r: u32 = 128;
    let mut creator: Option<Address> = None;
    let mut royalty_bps: u16 = 0;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--merkle-root-hex" => merkle_root = parse_hex32(&p.take_val("--merkle-root-hex")?, "merkle-root-hex")?,
            "--dim-m" => dim_m = p.take_val("--dim-m")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-k" => dim_k = p.take_val("--dim-k")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-n" => dim_n = p.take_val("--dim-n")?.parse().map_err(|e| format!("{e}"))?,
            "--dim-r" => dim_r = p.take_val("--dim-r")?.parse().map_err(|e| format!("{e}"))?,
            "--creator" => creator = Some(parse_addr(&p.take_val("--creator")?, "creator")?),
            "--royalty-bps" => royalty_bps = p.take_val("--royalty-bps")?.parse().map_err(|e| format!("{e}"))?,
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
            "--dregg-mint" => dregg_mint_opt = Some(parse_addr(&p.take_val("--dregg-mint")?, "dregg-mint")?),
            "--operator-ata" => operator_ata_opt = Some(parse_addr(&p.take_val("--operator-ata")?, "operator-ata")?),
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
    let mut prompt_text: Option<String> = None;
    let mut lamports: Option<u64> = None;
    let mut payment_mint: Option<Address> = None;
    let mut payment_ata: Option<Address> = None;
    let mut token_program: Option<Address> = None;
    let mut token_amount: u64 = 1_000_000;
    let mut decimals: u8 = 6;
    let mut wait = false;
    let mut poll_ms: u64 = 500;
    let mut timeout_secs: u64 = 60;
    let mut settle = false;
    let mut challenge_erasure = false;
    let mut erasure_realm: u64 = 42;
    let mut erasure_episode: u64 = 7;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--model-id" => model_id = p.take_val("--model-id")?.parse().map_err(|e| format!("{e}"))?,
            "--mode" => {
                mode = match p.take_val("--mode")?.as_str() {
                    "optimistic" => JobMode::Optimistic,
                    "eager-pq-vfhe" | "eager" => JobMode::EagerPqVfhe,
                    other => return Err(format!("invalid --mode '{other}' (optimistic|eager-pq-vfhe)")),
                };
            }
            "--prompt" => prompt_text = Some(p.take_val("--prompt")?),
            "--lamports" => lamports = Some(p.take_val("--lamports")?.parse().map_err(|e| format!("{e}"))?),
            "--payment-mint" => payment_mint = Some(parse_addr(&p.take_val("--payment-mint")?, "payment-mint")?),
            "--payment-ata" => payment_ata = Some(parse_addr(&p.take_val("--payment-ata")?, "payment-ata")?),
            "--token-program" => token_program = Some(parse_addr(&p.take_val("--token-program")?, "token-program")?),
            "--amount" => token_amount = p.take_val("--amount")?.parse().map_err(|e| format!("{e}"))?,
            "--decimals" => decimals = p.take_val("--decimals")?.parse().map_err(|e| format!("{e}"))?,
            "--wait" => wait = true,
            "--poll-ms" => poll_ms = p.take_val("--poll-ms")?.parse().map_err(|e| format!("{e}"))?,
            "--timeout-secs" => timeout_secs = p.take_val("--timeout-secs")?.parse().map_err(|e| format!("{e}"))?,
            "--settle" => settle = true,
            "--challenge-erasure" => challenge_erasure = true,
            "--erasure-realm" => erasure_realm = p.take_val("--erasure-realm")?.parse().map_err(|e| format!("{e}"))?,
            "--erasure-episode" => erasure_episode = p.take_val("--erasure-episode")?.parse().map_err(|e| format!("{e}"))?,
            other => return Err(format!("unknown flag for user submit: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let prompt = prompt_text.ok_or("missing --prompt")?;

    let payment = if let Some(mint) = payment_mint {
        let tp = token_program.unwrap_or_else(token_2022_program_address);
        let ata = payment_ata.unwrap_or_else(|| derive_ata(&kp.pubkey(), &mint, &tp));
        PaymentSource::Token {
            user_token_account: ata,
            mint,
            token_program: tp,
            amount: token_amount,
            decimals,
        }
    } else {
        PaymentSource::NativeSol {
            lamports: lamports.unwrap_or(10_000_000),
        }
    };

    let slot = rpc.get_slot().map_err(|e| e.to_string())?;
    let mut slot_entropy = [0u8; 32];
    slot_entropy[..8].copy_from_slice(&slot.to_le_bytes());
    slot_entropy[8..16].copy_from_slice(&model_id.to_le_bytes());

    let mut client = UserClient::new(rpc, program_id);
    let submitted = client
        .submit_encrypted_prompt(
            &kp,
            model_id,
            mode,
            payment,
            prompt.as_bytes(),
            slot_entropy,
            None,
        )
        .map_err(|e| e.to_string())?;
    println!(
        "submit-prompt OK | job_id={} mode={:?} sig={} slot={} cu={}",
        submitted.job_id,
        mode,
        submitted.receipt.signature,
        submitted.receipt.slot,
        submitted.receipt.compute_units
    );

    if wait {
        let resp = client
            .poll_and_decrypt_response(
                &kp,
                submitted.job_id,
                Duration::from_millis(poll_ms),
                Duration::from_secs(timeout_secs),
            )
            .map_err(|e| e.to_string())?;
        println!(
            "response DECRYPTED | job_id={} gpu_worker={} text={}",
            resp.job_id,
            resp.gpu_worker,
            String::from_utf8_lossy(&resp.completion)
        );

        if challenge_erasure {
            let target_op = Address::new_from_array(submitted.committee[0]);
            let chal = client
                .request_erasure_challenge(
                    &kp,
                    submitted.job_id,
                    &target_op,
                    erasure_realm,
                    erasure_episode,
                )
                .map_err(|e| e.to_string())?;
            println!(
                "challenge-erasure OK | job_id={} target={} sig={} slot={} cu={}",
                submitted.job_id, target_op, chal.signature, chal.slot, chal.compute_units
            );
        }

        if settle {
            let cfg = client
                .chain
                .fetch_config(&program_id)
                .map_err(|e| e.to_string())?;
            loop {
                let job = client
                    .chain
                    .fetch_job(&program_id, submitted.job_id)
                    .map_err(|e| e.to_string())?
                    .ok_or("job disappeared")?;
                let cur_slot = client.chain.get_slot().map_err(|e| e.to_string())?;
                let ready = match mode {
                    JobMode::Optimistic => {
                        job.status == JobStatus::Responded as u8
                            && cur_slot >= job.response_slot.saturating_add(cfg.challenge_window_slots)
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
                        let tp = token_program.unwrap_or_else(token_2022_program_address);
                        let mint = Address::new_from_array(job.payment_mint);
                        let model = client
                            .chain
                            .fetch_model(&program_id, job.model_id)
                            .map_err(|e| e.to_string())?;
                        let gpu_ta = derive_ata(&Address::new_from_array(job.gpu_worker), &mint, &tp);
                        let treas_ta = derive_ata(&Address::new_from_array(cfg.builder_treasury), &mint, &tp);
                        let creator_ta = derive_ata(&Address::new_from_array(model.creator_royalty_pubkey), &mint, &tp);
                        let is_dregg = job.payment_mint == cfg.dregg_mint;
                        let mut cust_tas = [Address::default(); 3];
                        for i in 0..3 {
                            let c_addr = Address::new_from_array(job.committee[i]);
                            let bond = client
                                .chain
                                .fetch_operator_bond(&program_id, &c_addr)
                                .map_err(|e| e.to_string())?;
                            cust_tas[i] = if is_dregg && bond.auto_compound != 0 {
                                Address::new_from_array(bond.vault)
                            } else {
                                derive_ata(&c_addr, &mint, &tp)
                            };
                        }
                        let stx = client
                            .settle_token_job(
                                &kp,
                                &job,
                                &gpu_ta,
                                &cust_tas,
                                &treas_ta,
                                &creator_ta,
                                &tp,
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
            "--job-id" => job_id = Some(p.take_val("--job-id")?.parse().map_err(|e| format!("{e}"))?),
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
    fn publish_share(&self, share: &CustodyPartialShare) -> Result<(), NodeError> {
        match self {
            AnyPeerBus::Dir(b) => b.publish_share(share),
            AnyPeerBus::Http(b) => b.publish_share(share),
        }
    }
    fn load_shares(&self, job_id: u64) -> Result<Vec<CustodyPartialShare>, NodeError> {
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
    let (id_s, hex_s) = spec
        .split_once(':')
        .ok_or_else(|| format!("--allow-model expects '<model_id>:<64-hex-merkle-root>', got '{spec}'"))?;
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
    let mut allow_any_flag = false;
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
            "--allow-any-admissible-flag" => allow_any_flag = true,
            "--poll-ms" => poll_ms = p.take_val("--poll-ms")?.parse().map_err(|e| format!("{e}"))?,
            "--once" => once = true,
            other => return Err(format!("unknown flag for custodian: {other}")),
        }
    }
    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let (_srv, bus, transport_desc) = if listen_addr.is_some() || !peer_urls.is_empty() {
        let local = InMemoryShareBus::new();
        let srv = match listen_addr {
            Some(ref bind) => Some(
                PeerHttpServer::start(bind, local.clone()).map_err(|e| e.to_string())?,
            ),
            None => None,
        };
        let desc = format!(
            "http(listen={}, peers={})",
            srv.as_ref()
                .map(|s| s.base_url())
                .unwrap_or_else(|| "none".to_string()),
            peer_urls.len()
        );
        (srv, AnyPeerBus::Http(HttpPeerBus::new(local, peer_urls)), desc)
    } else {
        let dir_bus = DirShareBus::new(&peer_dir).map_err(|e| e.to_string())?;
        let desc = format!("dir({})", peer_dir.display());
        (None, AnyPeerBus::Dir(dir_bus), desc)
    };
    let mut node = CustodianNode::new(kp, program_id, bus);
    node.admissibility = if allow_any_flag {
        ModelAdmissibilityGate::flag_and_dims_only()
    } else {
        let mut g = ModelAdmissibilityGate::strict();
        for (mid, root) in allow_models {
            g.admit_verified_root(mid, root);
        }
        g
    };
    eprintln!(
        "custodian daemon started | pubkey={} transport={} strict_models={} rpc={}",
        node.pubkey(),
        transport_desc,
        node.admissibility.require_verified_allowlist,
        rpc.rpc_url()
    );

    loop {
        match node.poll_once(rpc) {
            Ok(rep) => {
                for jid in rep.shares_published {
                    println!("custodian {} published signed partial share for job {jid}", node.pubkey());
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
    Subprocess(SubprocessBridgeBackend),
    Ptq1Matrix(Ptq1MatrixWorker),
    MockEcho(MockEchoWorker),
}

impl InferenceBackend for AnyBackend {
    fn infer(
        &self,
        req: &dreggference_node::inference::InferenceRequest,
    ) -> Result<dreggference_node::inference::InferenceOutput, dreggference_node::inference::InferenceError>
    {
        match self {
            AnyBackend::Subprocess(e) => e.infer(req),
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
    let mut allow_any_flag = false;
    let mut known_workers: Vec<[u8; 32]> = Vec::new();
    let mut failover_slots: u64 = 12;
    let mut backend_kind = "llama-dark-pouw".to_string();
    let mut allow_mock_echo = false;
    let mut matrix_rows: u32 = 1;
    let mut matrix_cols: u32 = 128;
    let mut backend_cmd: Option<PathBuf> = None;
    let mut model_path: Option<PathBuf> = None;
    let mut max_tokens: u32 = 96;
    let mut dark_pouw_hook: Option<PathBuf> = None;
    let mut dpw_scheme: Option<String> = None;
    let mut dpw_layers: Option<String> = None;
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
            "--allow-any-admissible-flag" => allow_any_flag = true,
            "--known-worker" => {
                let addr = parse_addr(&p.take_val("--known-worker")?, "known-worker")?;
                known_workers.push(*addr.as_array());
            }
            "--failover-slots" => failover_slots = p.take_val("--failover-slots")?.parse().map_err(|e| format!("{e}"))?,
            "--backend" => backend_kind = p.take_val("--backend")?,
            "--allow-mock-echo" => allow_mock_echo = true,
            "--matrix-rows" => matrix_rows = p.take_val("--matrix-rows")?.parse().map_err(|e| format!("{e}"))?,
            "--matrix-cols" => matrix_cols = p.take_val("--matrix-cols")?.parse().map_err(|e| format!("{e}"))?,
            "--backend-cmd" => backend_cmd = Some(PathBuf::from(p.take_val("--backend-cmd")?)),
            "--model-path" => model_path = Some(PathBuf::from(p.take_val("--model-path")?)),
            "--max-tokens" => max_tokens = p.take_val("--max-tokens")?.parse().map_err(|e| format!("{e}"))?,
            "--dark-pouw-hook" => dark_pouw_hook = Some(PathBuf::from(p.take_val("--dark-pouw-hook")?)),
            "--dpw-scheme" => dpw_scheme = Some(p.take_val("--dpw-scheme")?),
            "--dpw-layers" => dpw_layers = Some(p.take_val("--dpw-layers")?),
            "--vfhe-proof" => vfhe_proof_path = Some(PathBuf::from(p.take_val("--vfhe-proof")?)),
            "--work-budget" => work_budget = p.take_val("--work-budget")?.parse().map_err(|e| format!("{e}"))?,
            "--poll-ms" => poll_ms = p.take_val("--poll-ms")?.parse().map_err(|e| format!("{e}"))?,
            "--once" => once = true,
            other => return Err(format!("unknown flag for worker: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let (_srv, bus, transport_desc) = if listen_addr.is_some() || !peer_urls.is_empty() {
        let local = InMemoryShareBus::new();
        let srv = match listen_addr {
            Some(ref bind) => Some(
                PeerHttpServer::start(bind, local.clone()).map_err(|e| e.to_string())?,
            ),
            None => None,
        };
        let desc = format!(
            "http(listen={}, peers={})",
            srv.as_ref()
                .map(|s| s.base_url())
                .unwrap_or_else(|| "none".to_string()),
            peer_urls.len()
        );
        (srv, AnyPeerBus::Http(HttpPeerBus::new(local, peer_urls)), desc)
    } else {
        let dir_bus = DirShareBus::new(&peer_dir).map_err(|e| e.to_string())?;
        let desc = format!("dir({})", peer_dir.display());
        (None, AnyPeerBus::Dir(dir_bus), desc)
    };

    let backend = match backend_kind.as_str() {
        "llama-dark-pouw" => {
            let cmd = backend_cmd.ok_or(
                "missing --backend-cmd (path to llama-completion) for primary --backend llama-dark-pouw \
                 (for CI/localnet protocol testing without an LLM, pass --backend mock-echo --allow-mock-echo, \
                 or --backend ptq1-matrix for real K=5120 PTQ1_0 matmul + PTJ1 witnesses)",
            )?;
            let model = model_path.ok_or(
                "missing --model-path (<model.gguf>) for primary --backend llama-dark-pouw",
            )?;
            let mut sub = SubprocessBridgeBackend::llama_dark_pouw(cmd, model, max_tokens);
            sub.mode = SubprocessMode::LlamaDarkPouw {
                max_tokens,
                hook_lib: dark_pouw_hook,
                dpw_scheme,
                dpw_layers,
            };
            sub.vfhe_proof_path = vfhe_proof_path;
            AnyBackend::Subprocess(sub)
        }
        "subprocess" => {
            let cmd = backend_cmd.ok_or("missing --backend-cmd for --backend subprocess")?;
            let mut sub = SubprocessBridgeBackend::new(cmd);
            sub.model_path = model_path;
            sub.vfhe_proof_path = vfhe_proof_path;
            AnyBackend::Subprocess(sub)
        }
        "ptq1-matrix" => {
            let mut eng = Ptq1MatrixWorker::new(matrix_rows, matrix_cols)
                .map_err(|e| e.to_string())?;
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
                "--backend ptq1 was removed; use --backend llama-dark-pouw (real LLM), \
                 --backend ptq1-matrix (real K=5120 PTQ1_0 matmul + PTJ1 witness), \
                 or --backend mock-echo --allow-mock-echo (CI/localnet test harness)"
                    .to_string(),
            );
        }
        other => {
            return Err(format!(
                "unknown --backend '{other}' (llama-dark-pouw|subprocess|ptq1-matrix|mock-echo)"
            ))
        }
    };

    let mut worker = WorkerNode::new(kp, program_id, backend, bus, known_workers);
    worker.admissibility = if allow_any_flag {
        ModelAdmissibilityGate::flag_and_dims_only()
    } else {
        let mut g = ModelAdmissibilityGate::strict();
        for (mid, root) in allow_models {
            g.admit_verified_root(mid, root);
        }
        g
    };
    worker.failover_slots = failover_slots;
    worker.vfhe_work_budget = work_budget;

    eprintln!(
        "worker daemon started | pubkey={} backend={} transport={} strict_models={} rpc={}",
        worker.pubkey(),
        backend_kind,
        transport_desc,
        worker.admissibility.require_verified_allowlist,
        rpc.rpc_url()
    );

    loop {
        match worker.poll_once(rpc) {
            Ok(rep) => {
                for jid in rep.jobs_executed {
                    println!("worker {} executed confidential inference for job {jid}", worker.pubkey());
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
    println!("DREGG Mint:       {}", Address::new_from_array(cfg.dregg_mint));
    println!("Builder Treasury: {}", Address::new_from_array(cfg.builder_treasury));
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
