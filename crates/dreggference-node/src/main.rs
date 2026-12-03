// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Runnable `dreggference-node` CLI binary for localnet (`http://127.0.0.1:8899`) and
//! Solana Devnet (`https://api.devnet.solana.com`). Strictly blocks Solana Mainnet-Beta.

use std::env;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dark_pouw::stream_reinspire::{StreamPackingSketch, StreamParams};
use dark_pouw::xof::SeedSource;
use dreggference_node::chain::{derive_ata, load_keypair_file, ChainClient, RpcChainClient};
use dreggference_node::channel::{
    ChannelSessionError, ColumnWatcher, KeygateSigner, LocalSigner, StateSigner, UserChannel,
};
use dreggference_node::http_node::{
    HttpWatcherClient, HttpWorkerClient, QueryRequest, SettleChannelRequest, WatcherHttpServer,
    WatcherServerConfig, WorkerHttpServer, WorkerServerConfig,
};
use dreggference_node::inference::{
    Ptq1MatrixWorker, SecurityTier, StageSettledVerifier, StreamReinsPireClient, ThinClientHint,
    PTJ1_K,
};
use dreggference_sdk::channel::{ix_open_channel, ChannelKeys, ChannelToken};
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_init_config, ix_register_model,
    token_2022_program_address,
};
use dreggference_wire::channel::{Channel, CHANNEL_DISC};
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
  register-model         Register a PTQ1_0 model (K in {{5120, 6144, 10240, 17408}})
  bond                   Bond Token-2022 $DREGG stake into an OperatorBondVault PDA
  open-channel           Open a DRGCHN01 channel (SOL or Token-2022 $DREGG / SPL)
  status                 Inspect live ProtocolConfig, OperatorBonds, and DRGCHN01 channels

OFF-CHAIN PREPARATION:
  prepare-matrix-hint WEIGHTS N FILE [--dim-k K] [--security 80|128] [--lwe-dim D]
                         Precompute reusable zero-weight TCH1 hint (Everyday80 D=1536 default)
  prepare-settled-verifier WEIGHTS N WORKER_PK FILE [--dim-k K]
                         Precompute zero-weight SSV1 pre-decrypt Settled verifier

NETWORKED HTTP/TCP NODES:
  serve                  Run HTTP/TCP GPU worker (--listen HOST:PORT --weights FILE --keypair KP ...)
  query                  Stream verified confidential queries over HTTP/TCP (--worker URL --channel PDA ...)
                         Defaults to Everyday80 (--security 80; opt-in --security 128).
                         Supports --keypair or --keygate-sock <SOCK> and auto-reports to --watcher URL.
  watcher                Run HTTP/TCP zero-leakage Bounty Watcher (--listen HOST:PORT --weights FILE ...)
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

    // Offline preparation subcommands do not require RPC or --program-id.
    match sub.as_str() {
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
        "status" => cmd_status(&rpc, program_id, &genesis),
        other => Err(format!("unknown subcommand '{other}' (run with --help)")),
    }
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
            block_admissible_flag: 1,
            creator_royalty_pubkey: *creator_addr.as_array(),
            royalty_bps,
        },
    );
    let tx = rpc.send_and_confirm(&[ix], &kp, &[&kp]).map_err(|e| e.to_string())?;
    println!(
        "register-model OK | model_id={model_id} dims={dim_k}x{dim_n} sig={} slot={} cu={}",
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

fn cmd_serve(rpc_url: String, program_id: Address, p: &mut ArgParser) -> Result<(), String> {
    let mut listen = "127.0.0.1:8080".to_string();
    let mut weights_path: Option<PathBuf> = None;
    let mut keypair_path: Option<PathBuf> = None;
    let mut model_id: u64 = 1;
    let mut dim_k: u32 = PTJ1_K as u32;
    let mut dim_n: u32 = 128;
    let mut max_rows: u32 = 1;
    let mut security = SecurityTier::Everyday80;
    let mut fee: u64 = 1_000;
    let mut cheat_cell: Option<(usize, usize)> = None;
    let mut test_ring_n: Option<usize> = None;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--listen" => listen = p.take_val("--listen")?,
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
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
            other => return Err(format!("unknown flag for serve: {other}")),
        }
    }

    let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair")?)
        .map_err(|e| e.to_string())?;
    let tiles = std::fs::read(weights_path.ok_or("missing --weights")?)
        .map_err(|e| format!("read --weights: {e}"))?;
    let weights = Ptq1MatrixWorker::new_with_k(max_rows, dim_k, dim_n)
        .and_then(|w| w.with_weight_tiles(tiles))
        .map_err(|e| e.to_string())?;
    let root = weights.weight_root().map_err(|e| e.to_string())?;
    let worker_pk = kp.pubkey();
    let srv = WorkerHttpServer::start(
        &listen,
        WorkerServerConfig {
            program_id,
            model_id,
            worker_keypair: kp,
            weights,
            security,
            stream_params_override: test_ring_n.map(StreamParams::insecure_test),
            fee_per_prompt: fee,
            rpc_url: Some(rpc_url),
            cheat_cell,
        },
    )
    .map_err(|e| e.to_string())?;
    println!(
        "worker serving | url={} pubkey={} model_id={} dims={}x{} security={} root={} cheat={:?}",
        srv.base_url(),
        worker_pk,
        model_id,
        dim_k,
        dim_n,
        security.name(),
        hex_of(&root),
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
    let mut security = SecurityTier::Everyday80;
    let mut hint_path: Option<PathBuf> = None;
    let mut verifier_path: Option<PathBuf> = None;
    let mut weights_path: Option<PathBuf> = None;
    let mut input_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut prompts: usize = 1;
    let mut deposit_cap: Option<u64> = None;
    let mut max_fee: u64 = 100_000;
    let mut close_nonce_hex: Option<String> = None;
    let mut allow_insecure = false;

    while let Some(flag) = p.next() {
        match flag.as_str() {
            "--worker" => worker_url = Some(p.take_val("--worker")?),
            "--watcher" => watcher_url = Some(p.take_val("--watcher")?),
            "--channel" => channel_addr = Some(parse_addr(&p.take_val("--channel")?, "channel")?),
            "--owner" => owner_addr = Some(parse_addr(&p.take_val("--owner")?, "owner")?),
            "--keypair" => keypair_path = Some(PathBuf::from(p.take_val("--keypair")?)),
            "--keygate-sock" => keygate_sock = Some(PathBuf::from(p.take_val("--keygate-sock")?)),
            "--mode" => mode = p.take_val("--mode")?,
            "--security" => {
                let bits: u32 = p.take_val("--security")?.parse().map_err(|e| format!("{e}"))?;
                security = SecurityTier::parse_bits(bits).map_err(|e| e.to_string())?;
            }
            "--hint" => hint_path = Some(PathBuf::from(p.take_val("--hint")?)),
            "--settled-verifier" => {
                verifier_path = Some(PathBuf::from(p.take_val("--settled-verifier")?))
            }
            "--weights" => weights_path = Some(PathBuf::from(p.take_val("--weights")?)),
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
            other => return Err(format!("unknown flag for query: {other}")),
        }
    }

    let worker_client = HttpWorkerClient::new(worker_url.ok_or("missing --worker URL")?);
    let info = worker_client.info().map_err(|e| e.to_string())?;
    let worker_pk = parse_addr(&info.worker_pubkey, "worker_pubkey")?;
    let weight_root = parse_hex_fixed::<32>(&info.weight_root_hex, "weight_root")?;
    let channel_pk = channel_addr.ok_or("missing --channel PDA")?;

    let signer = if let Some(ref sock) = keygate_sock {
        AnyStateSigner::Keygate(KeygateSigner::connect(sock, channel_pk.as_array())?)
    } else {
        let kp = load_keypair_file(keypair_path.as_deref().ok_or("missing --keypair or --keygate-sock")?)
            .map_err(|e| e.to_string())?;
        let seed: [u8; 32] = kp.to_bytes()[..32].try_into().unwrap();
        AnyStateSigner::Local(LocalSigner(SigningKey::from_bytes(&seed)))
    };
    let user_pk = signer.public_key();

    // Fetch on-chain deposit_cap if not overridden.
    let cap = if let Some(c) = deposit_cap {
        c
    } else {
        let rpc = RpcChainClient::new(&rpc_url).map_err(|e| e.to_string())?;
        rpc.fetch_channel(&channel_pk)
            .map_err(|e| e.to_string())?
            .map(|c| c.deposit_cap)
            .unwrap_or(10_000_000)
    };

    let local_worker = match &weights_path {
        Some(wp) => Some(
            Ptq1MatrixWorker::new_with_k(1, info.dim_k, info.dim_n)
                .and_then(|w| w.with_weight_tiles(std::fs::read(wp)?))
                .map_err(|e| e.to_string())?,
        ),
        None => None,
    };

    let verifier = if let Some(ref vp) = verifier_path {
        StageSettledVerifier::load_file(vp).map_err(|e| e.to_string())?
    } else if let Some(ref lw) = local_worker {
        StageSettledVerifier::precompute(0, worker_pk.to_bytes(), lw).map_err(|e| e.to_string())?
    } else {
        return Err("provide --settled-verifier <SSV1> (0 B weights online) or --weights <PTQ1>".into());
    };

    let input_bytes = match &input_path {
        Some(ip) => std::fs::read(ip).map_err(|e| format!("read --input: {e}"))?,
        None => (0..info.dim_k as usize)
            .map(|i| ((((i * 37) % 7) as i8) - 3) as u8)
            .collect(),
    };
    let k = info.dim_k as usize;
    if input_bytes.is_empty() || input_bytes.len() % k != 0 {
        return Err(format!("input length {} must be a positive multiple of K={k}", input_bytes.len()));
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

    match mode.as_str() {
        "stream" => {
            let sp_wire = worker_client.stream_params().map_err(|e| e.to_string())?;
            let (lp, mask) = sp_wire
                .to_layer_and_mask(allow_insecure)
                .map_err(|e| e.to_string())?;
            let lw = local_worker
                .as_ref()
                .ok_or("stream mode currently needs --weights to derive StreamPackingSketch")?;
            let iw = lw.to_int_weight("stream-layer").map_err(|e| e.to_string())?;
            let sketch = StreamPackingSketch::build(
                &lp,
                &iw,
                &SeedSource::FixedForBenchmark(b"dreggference-sketch"),
            )
            .map_err(|e| format!("StreamPackingSketch: {e:?}"))?;
            let amp = lp.x_abs_max().min(127) as i8;
            let clamped_x: Vec<i8> = x_i8.iter().map(|&v| v.clamp(-amp, amp)).collect();

            for p_idx in 0..prompts {
                let seq = user_ch.next_seq();
                let client = StreamReinsPireClient::new(&lp.params, &lp.seed, m_rows)
                    .map_err(|e| e.to_string())?;
                let sid = format!("{}-{seq}", hex_of(&channel_pk.to_bytes()[..8]));
                worker_client
                    .upload_ksk(&sid, client.upload())
                    .map_err(|e| e.to_string())?;
                let (b_i40, _q, _pending) =
                    client.encrypt(&lp, &clamped_x).map_err(|e| e.to_string())?;
                let qresp = worker_client
                    .query(&QueryRequest {
                        channel_hex: hex_of(channel_pk.as_array()),
                        user_hex: hex_of(&user_pk),
                        deposit_cap: cap,
                        seq,
                        fee: info.fee_per_prompt,
                        m_rows: m_rows as u32,
                        b_i40_b64: BASE64.encode(&b_i40),
                        session_id: Some(sid),
                    })
                    .map_err(|e| e.to_string())?;
                let (attested, b_star_opt) = qresp.to_attested().map_err(|e| e.to_string())?;
                let b_star = b_star_opt.ok_or("worker did not return StreamReinsPIRe b_star")?;

                // 1. Pre-decrypt Settled + channel accounting check BEFORE decrypting & BEFORE signing payment!
                let ack = match user_ch.accept(&b_i40, &verifier, &attested) {
                    Ok(a) => a,
                    Err(ChannelSessionError::Unsettled(ev)) => {
                        return handle_unsettled_evidence(watcher_url.as_deref(), &worker_pk, &ev);
                    }
                    Err(e) => return Err(format!("prompt {seq} rejected before decrypt: {e}")),
                };
                // 2. Verify StreamReinsPIRe packing sketch + decrypt (0 sk reads on tamper!).
                let clear = client
                    .verify_and_decrypt_zero_weight(
                        &lp,
                        &mask,
                        &sketch,
                        &verifier,
                        &b_i40,
                        &attested.y_q5,
                        &attested.z_wrap,
                        &b_star,
                    )
                    .map_err(|e| format!("StreamReinsPIRe pre-decrypt rejection: {e}"))?;
                // 3. Deliver signed ChannelState Acknowledgement to worker.
                let cosigned = worker_client
                    .ack(channel_pk.as_array(), &ack)
                    .map_err(|e| e.to_string())?;
                println!(
                    "query OK [{}/{}] | mode=StreamReinsPIRe({}) seq={} cum_fee={} upload={}B sk_reads={}",
                    p_idx + 1,
                    prompts,
                    security.name(),
                    cosigned.state.seq,
                    cosigned.state.cum_fee,
                    client.upload_bytes(),
                    client.sk_reads(),
                );
                final_output = clear;
            }
        }
        "tch1" => {
            let mut hint = if let Some(ref hp) = hint_path {
                ThinClientHint::load_file_with_policy(
                    hp,
                    info.dim_k,
                    info.dim_n,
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
                let qresp = worker_client
                    .query(&QueryRequest {
                        channel_hex: hex_of(channel_pk.as_array()),
                        user_hex: hex_of(&user_pk),
                        deposit_cap: cap,
                        seq,
                        fee: info.fee_per_prompt,
                        m_rows: m_rows as u32,
                        b_i40_b64: BASE64.encode(&masked.public_b_i40),
                        session_id: None,
                    })
                    .map_err(|e| e.to_string())?;
                let (attested, _) = qresp.to_attested().map_err(|e| e.to_string())?;

                let ack = match user_ch.accept(&masked.public_b_i40, &verifier, &attested) {
                    Ok(a) => a,
                    Err(ChannelSessionError::Unsettled(ev)) => {
                        return handle_unsettled_evidence(watcher_url.as_deref(), &worker_pk, &ev);
                    }
                    Err(e) => return Err(format!("prompt {seq} rejected before decrypt: {e}")),
                };
                let cert = verifier
                    .certify_output(&masked.public_b_i40, &attested.y_q5, &attested.z_wrap, m_rows)
                    .map_err(|r| format!("Settled cert failed on row {r}"))?;
                let clear = hint.unmask(&handle, &cert).map_err(|e| e.to_string())?;
                let cosigned = worker_client
                    .ack(channel_pk.as_array(), &ack)
                    .map_err(|e| e.to_string())?;
                println!(
                    "query OK [{}/{}] | mode=TCH1(D={}) seq={} cum_fee={}",
                    p_idx + 1,
                    prompts,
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
    ev: &dreggference_node::channel::Evidence,
) -> Result<(), String> {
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
            "watcher CONVICTED & SLASHED | row={} col={} claimed={} actual={} resolve_cu={:?} slash_cu={:?} slash_sig={:?}",
            rep.row, rep.col, rep.claimed, rep.actual, rep.resolve_cu, rep.slash_cu, rep.slash_sig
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
                "  model #{}: dims={}x{} admissible={} royalty_bps={} root={}",
                m.model_id,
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
