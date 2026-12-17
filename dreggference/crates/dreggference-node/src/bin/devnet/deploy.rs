// SPDX-License-Identifier: AGPL-3.0-or-later
//! `dreggfi-devnetd deploy`: a fresh Solana deployment from program images the tree just built.
//!
//! ```text
//! dreggfi-devnetd deploy --rpc-url URL --run NEW_DIR --solana SOLANA_CLI --node DREGGFERENCE_NODE
//!     --authority KEYPAIR --relayer KEYPAIR --operator KEYPAIR
//!     --core-so FILE --verifier-so FILE --court-so FILE [--fill-so FILE]
//!     [--description NETWORK.json] [--public-rpc URL] --offer-url URL --session-url URL [--model-id N]
//!     [--model-arg ARG]... [--enrol-arg ARG]... [--model-sha256 HEX] [--serve-root-key FILE --market-grant BIN]
//! ```
//!
//! The cluster is Solana Devnet or a validator on a loopback address (the same rule as every other
//! subcommand; Mainnet is refused). In order, each step checked before the next:
//!
//! 1. A fresh program keypair per image in `NEW_DIR/keys/` and `solana program deploy` of each
//!    image under `--authority`, its output in `NEW_DIR/logs/deploy-NAME.log`. The program's
//!    `programdata[45..45 + len]` must equal the file and name `--authority` as its upgrade
//!    authority. The Ethereum fill adapter (`--fill-so`) is optional; its anchor is set
//!    afterwards by the finality runbook, under the same authority.
//! 2. `init-devnet` into `NEW_DIR/relay` (the relay's state directory): protocol config, test
//!    mints, the swap pool, the Pool5 pool and the four verifier keys built into this binary.
//! 3. The operator's `$DREGG` bond and rent: 0.2 SOL and `min_operator_bond` atoms from the relay.
//! 4. `dreggference-node register-model` of model `--model-id` under `--authority` with the
//!    `--model-arg`s, when given (the record is the protocol authority's), then
//!    `dreggference-node enrol` of `--operator` (bond, ML-DSA identity, endpoint), its output in
//!    `NEW_DIR/logs/enrol.log` and the offer it prints in `NEW_DIR/operator/offer.json`.
//! 5. `NEW_DIR/network.json`: `--description` with its `deployment` and `solana` sections
//!    rewritten from what was deployed. It and the relay's config.json record `--public-rpc`
//!    (Devnet: the public endpoint), never `--rpc-url`, which may carry a provider key.
//!
//! The run directory is new on every invocation; a failed run is not resumed but rerun into a new
//! directory, so nothing from an earlier deployment is reused.
use super::*;
use dreggference_wire::protocol::ProtocolConfig;
use sha2::{Digest, Sha256};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::process::{Command, Stdio};

const PROGRAMDATA_HEADER: usize = 45;

struct Image {
    name: &'static str,
    so: PathBuf,
    bytes: Vec<u8>,
    sha256: String,
    id: Address,
}

fn required(args: &[String], name: &str) -> Result<String, String> {
    flag_val(args, name).ok_or_else(|| format!("missing {name}"))
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex_encode(&Sha256::digest(bytes))
}

fn write_keypair(path: &Path, kp: &Keypair) -> Result<(), String> {
    let text = serde_json::to_string(&kp.to_bytes().to_vec()).map_err(|e| e.to_string())?;
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    file.write_all(text.as_bytes()).map_err(|e| e.to_string())
}

/// Run `exe args` to completion with its output in `log`; error unless it exits 0.
fn run_logged(exe: &str, args: &[String], log: &Path) -> Result<(), String> {
    let out = fs::File::create(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let err = out.try_clone().map_err(|e| e.to_string())?;
    eprintln!("[deploy] {exe} {}", args.join(" "));
    let status = Command::new(exe)
        .args(args)
        .stdin(Stdio::null())
        .stdout(out)
        .stderr(err)
        .status()
        .map_err(|e| format!("{exe}: {e}"))?;
    if !status.success() {
        return Err(format!("{exe} exited {status}; see {}", log.display()));
    }
    Ok(())
}

/// The deployed image of `program`: `programdata[45..45 + len]` and its upgrade authority.
fn deployed(rpc: &RpcChainClient, program: &Address, len: usize) -> Result<(Vec<u8>, Address), String> {
    let acct = rpc
        .get_account_info(program)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("{program} absent"))?;
    if !acct.executable || acct.data.len() != 36 {
        return Err(format!("{program} is not an upgradeable program"));
    }
    let programdata = Address::new_from_array(acct.data[4..36].try_into().unwrap());
    let data = rpc
        .get_account_data(&programdata)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("{programdata} absent"))?;
    if data.len() < PROGRAMDATA_HEADER + len || data[12] != 1 {
        return Err(format!("{programdata} is shorter than the image or has no authority"));
    }
    let authority = Address::new_from_array(data[13..45].try_into().unwrap());
    Ok((data[PROGRAMDATA_HEADER..PROGRAMDATA_HEADER + len].to_vec(), authority))
}

fn fund_operator(
    rpc: &mut RpcChainClient,
    relayer: &Keypair,
    cfg: &DevnetConfig,
    program: &Address,
    operator: &Address,
) -> Result<(), String> {
    use spl_token_2022_interface::instruction as tok22;
    let raw = rpc
        .get_account_data(&config_pda(program).0)
        .map_err(|e| e.to_string())?
        .ok_or("protocol config absent")?;
    let config = ProtocolConfig::unpack(&raw).ok_or("protocol config does not parse")?;
    let mint = Address::from_str(&cfg.dregg.mint).map_err(|e| e.to_string())?;
    let tok22_prog = token_2022_program_address();
    let ata = ensure_ata(rpc, relayer, operator, &mint, &tok22_prog)?;
    let mint_ix = tok22::mint_to(&tok22_prog, &mint, &ata, &relayer.pubkey(), &[], config.min_operator_bond)
        .map_err(|e| e.to_string())?;
    let rent = system_ix::transfer(&relayer.pubkey(), operator, 200_000_000);
    rpc.send_and_confirm(&[rent, mint_ix], relayer, &[relayer])
        .map_err(|e| format!("fund operator: {e}"))?;
    eprintln!("[deploy] operator {operator}: 0.2 SOL and {} $DREGG atoms on {ata}", config.min_operator_bond);
    Ok(())
}

/// The JSON after `enrol offer.json | ` in enrol's output, and the `enrol OK` line.
fn enrol_result(log: &str) -> Result<(Value, String), String> {
    let offer = log
        .lines()
        .find_map(|l| l.strip_prefix("enrol offer.json | "))
        .ok_or("enrol printed no offer")?;
    let ok = log
        .lines()
        .find(|l| l.starts_with("enrol OK | "))
        .ok_or("enrol printed no OK line")?;
    Ok((serde_json::from_str(offer).map_err(|e| format!("offer: {e}"))?, ok.to_owned()))
}

pub(super) fn deploy(args: &[String]) -> Result<(), String> {
    let rpc_url = required(args, "--rpc-url")?;
    let run = PathBuf::from(required(args, "--run")?);
    let solana = required(args, "--solana")?;
    let node = required(args, "--node")?;
    let authority_path = PathBuf::from(required(args, "--authority")?);
    let relayer_path = PathBuf::from(required(args, "--relayer")?);
    let operator_path = PathBuf::from(required(args, "--operator")?);
    // fi-stack gives every step the description it runs from.
    let description_path = PathBuf::from(
        flag_val(args, "--description")
            .or_else(|| std::env::var(dreggference_node::network::ENV).ok())
            .ok_or("missing --description (or DREGG_NETWORK)")?,
    );
    let offer_url = required(args, "--offer-url")?;
    let session_url = required(args, "--session-url")?;
    let model_id = flag_val(args, "--model-id").unwrap_or_else(|| "1".into());
    let repeated = |flag: &str| -> Vec<String> {
        args.windows(2).filter(|w| w[0] == flag).map(|w| w[1].clone()).collect()
    };
    let enrol_extra = repeated("--enrol-arg");
    let model_args = repeated("--model-arg");
    let mut description: Value = serde_json::from_slice(
        &fs::read(&description_path).map_err(|e| format!("{}: {e}", description_path.display()))?,
    )
    .map_err(|e| format!("{}: {e}", description_path.display()))?;

    let (mut rpc, genesis) = assert_strictly_devnet(&rpc_url)?;
    let public_rpc = flag_val(args, "--public-rpc").unwrap_or_else(|| {
        if genesis == DEVNET_GENESIS_HASH { DEFAULT_RPC_URL.to_owned() } else { rpc_url.clone() }
    });
    let authority = read_keypair_file(&authority_path)?;
    let relayer = read_keypair_file(&relayer_path)?;
    let operator = read_keypair_file(&operator_path)?;
    fs::DirBuilder::new()
        .mode(0o700)
        .create(&run)
        .map_err(|e| format!("{} must be a new directory: {e}", run.display()))?;
    for sub in ["keys", "logs", "operator"] {
        fs::create_dir(run.join(sub)).map_err(|e| e.to_string())?;
    }

    // 1. Programs, the largest image first: a deploy holds its write buffer (the image's size
    // in rent) until it finishes, so the authority's peak is the verifier's program and buffer
    // (10.49 SOL at Devnet rent) instead of those plus the core program (13.08 SOL).
    let mut images = Vec::new();
    let programs = [
        ("verifier", "--verifier-so", true),
        ("core", "--core-so", true),
        ("court", "--court-so", true),
        ("fill_adapter", "--fill-so", false),
    ];
    for (name, flag, needed) in programs {
        let Some(so) = flag_val(args, flag).map(PathBuf::from) else {
            if needed {
                return Err(format!("missing {flag}"));
            }
            continue;
        };
        let bytes = fs::read(&so).map_err(|e| format!("{}: {e}", so.display()))?;
        let keypair = Keypair::new();
        let key_path = run.join("keys").join(format!("{name}-program.json"));
        write_keypair(&key_path, &keypair)?;
        let deploy_args: Vec<String> = [
            "program", "deploy", "--url", &rpc_url, "--keypair", &authority_path.display().to_string(),
            "--upgrade-authority", &authority_path.display().to_string(),
            "--program-id", &key_path.display().to_string(), "--commitment", "confirmed",
            &so.display().to_string(),
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        run_logged(&solana, &deploy_args, &run.join("logs").join(format!("deploy-{name}.log")))?;
        let (live, owner) = deployed(&rpc, &keypair.pubkey(), bytes.len())?;
        if live != bytes || owner != authority.pubkey() {
            return Err(format!("{name}: the deployed image or its authority differs from {}", so.display()));
        }
        eprintln!("[deploy] {name} {} {} bytes sha256 {}", keypair.pubkey(), bytes.len(), sha256_hex(&bytes));
        images.push(Image { name, so, sha256: sha256_hex(&bytes), bytes, id: keypair.pubkey() });
    }
    let deployed_slot = rpc.get_slot().map_err(|e| e.to_string())?;
    let (verifier, core, court) = (&images[0], &images[1], &images[2]);

    // 2. State.
    let state_dir = run.join("relay");
    cmd_init_devnet(
        &rpc_url,
        &state_dir,
        &relayer_path,
        Some(&authority_path),
        &core.id.to_string(),
        &verifier.id.to_string(),
        &court.id.to_string(),
        true,
    )?;
    let mut cfg: DevnetConfig = serde_json::from_slice(
        &fs::read(state_dir.join("config.json")).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    // The endpoint used to deploy may carry a provider key; what is recorded is public.
    cfg.rpc_url = public_rpc.clone();
    fs::write(state_dir.join("config.json"), serde_json::to_vec_pretty(&cfg).unwrap()).map_err(|e| e.to_string())?;
    let mut cfg_for_keys = cfg.clone();
    let pool_raw = rpc
        .get_account_data(&Address::from_str(&cfg.pool5_pda).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?
        .ok_or("pool absent after init")?;
    let pool = Pool5State::load(pool_raw).ok_or("pool does not parse")?;
    pool_deployment::check_configured_keys(&mut cfg_for_keys, &pool, &rpc_url)?;

    // 3-4. Operator.
    // The model record is the protocol authority's to write; enrol then finds it present.
    if !model_args.is_empty() {
        let mut register: Vec<String> = [
            "--rpc-url", &rpc_url, "--program-id", &core.id.to_string(), "register-model",
            "--keypair", &authority_path.display().to_string(), "--model-id", &model_id,
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        register.extend(model_args);
        run_logged(&node, &register, &run.join("logs").join("register-model.log"))?;
    }
    fund_operator(&mut rpc, &relayer, &cfg, &core.id, &operator.pubkey())?;
    let enrol_log = run.join("logs").join("enrol.log");
    let mut enrol_args: Vec<String> = [
        "--rpc-url", &rpc_url, "--program-id", &core.id.to_string(), "enrol",
        "--keypair", &operator_path.display().to_string(), "--offer-url", &offer_url,
        "--session-url", &session_url, "--model-id", &model_id,
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    enrol_args.extend(enrol_extra);
    run_logged(&node, &enrol_args, &enrol_log)?;
    let (mut offer, ok) = enrol_result(&fs::read_to_string(&enrol_log).map_err(|e| e.to_string())?)?;
    eprintln!("[deploy] {ok}");
    // The operator's offer terms also name the weights file the record's roots come from.
    if let Some(sha) = flag_val(args, "--model-sha256") {
        offer["model_sha256"] = json!(sha);
    }

    // 4b. With a serving root key (a rehearsal; on Devnet the owner keeps it offline and follows
    // the runbook), grant the enrolled operator SERVE on the model: the operator's directory then
    // holds worker.key, serve.grant and offer.json, and the description pins the root.
    let mut serve_root = None;
    if let Some(root_key) = flag_val(args, "--serve-root-key") {
        let grant_bin = required(args, "--market-grant")?;
        let worker_key = run.join("operator").join("worker.key");
        let derive: Vec<String> = [
            "--rpc-url", &rpc_url, "--program-id", &core.id.to_string(), "operator-keys",
            "--keypair", &operator_path.display().to_string(),
            "--write-ed448-key", &worker_key.display().to_string(),
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        run_logged(&node, &derive, &run.join("logs").join("operator-keys.log"))?;
        let expires = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs()
            + 30 * 86_400;
        let grant_log = run.join("logs").join("serve-grant.log");
        let grant: Vec<String> = [
            "serve", "--root-key", &root_key, "--worker-key", &worker_key.display().to_string(),
            "--program", &core.id.to_string(), "--genesis", &genesis, "--model-id", &model_id,
            "--expires", &expires.to_string(),
            "--out", &run.join("operator").join("serve.grant").display().to_string(),
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        run_logged(&grant_bin, &grant, &grant_log)?;
        let pin = fs::read_to_string(&grant_log)
            .map_err(|e| e.to_string())?
            .lines()
            .find_map(|l| l.strip_prefix("serve_root ").map(str::to_owned))
            .ok_or("market-grant serve printed no serve_root")?;
        offer["serve_root"] = json!(pin);
        serve_root = Some(pin);
    }
    fs::write(run.join("operator").join("offer.json"), serde_json::to_vec_pretty(&offer).unwrap())
        .map_err(|e| e.to_string())?;

    // 5. Description.
    if let Some(pin) = &serve_root {
        description["authority"] = json!({ "serve_root": pin });
    }
    let created = chrono_utc_now();
    let cluster = if genesis == DEVNET_GENESIS_HASH { "devnet" } else { "local" };
    description["deployment"] = json!({
        "id": format!("{cluster}-{}", &created[..16].replace(['-', ':', 'T'], "")),
        "created": created,
    });
    let solana = description
        .as_object_mut()
        .ok_or("description is not an object")?
        .entry("solana")
        .or_insert_with(|| json!({}));
    for (key, value) in [
        ("rpc", json!(public_rpc)),
        ("genesis", json!(genesis)),
        ("cluster", json!(cluster)),
        ("program", json!(core.id.to_string())),
        ("verifier", json!(verifier.id.to_string())),
        ("court", json!(court.id.to_string())),
        ("fill_adapter", json!(images.get(3).map(|i| i.id.to_string()))),
        ("pool_id", json!(cfg.pool_id_hex)),
        ("payword_vk", json!(cfg.payword_vk_pda)),
        ("spend_vk", json!(cfg.spend_vk_pda)),
        ("deployed_slot", json!(deployed_slot)),
        ("program_sha256", json!(core.sha256)),
        ("program_len", json!(core.bytes.len())),
        ("verifier_sha256", json!(verifier.sha256)),
        ("verifier_len", json!(verifier.bytes.len())),
    ] {
        solana[key] = value;
    }
    let out = run.join("network.json");
    fs::write(&out, serde_json::to_vec_pretty(&description).unwrap()).map_err(|e| e.to_string())?;
    let images: Vec<Value> = images
        .iter()
        .map(|i| json!({"name": i.name, "so": i.so.display().to_string(), "program": i.id.to_string(), "sha256": i.sha256, "len": i.bytes.len()}))
        .collect();
    let summary = json!({
        "cluster": cluster, "genesis": genesis, "deployed_slot": deployed_slot, "programs": images,
        "relay_state": state_dir.display().to_string(), "network": out.display().to_string(),
        "operator": operator.pubkey().to_string(), "authority": authority.pubkey().to_string(),
    });
    fs::write(run.join("deployment.json"), serde_json::to_vec_pretty(&summary).unwrap()).map_err(|e| e.to_string())?;
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
    Ok(())
}

/// `YYYY-MM-DDTHH:MM:SSZ` from the system clock.
fn chrono_utc_now() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let (days, rem) = (secs / 86_400, secs % 86_400);
    // Civil date from days since 1970-01-01 (Howard Hinnant's algorithm).
    let z = days as i64 + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z", rem / 3600, rem % 3600 / 60, rem % 60)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enrol_output_yields_the_offer_and_the_ok_line() {
        let log = "noise\nenrol offer.json | {\"a\":1}\nenrol OK | operator=X verified=1\n";
        let (offer, ok) = enrol_result(log).unwrap();
        assert_eq!(offer, json!({"a": 1}));
        assert!(ok.ends_with("verified=1"));
        assert!(enrol_result("enrol OK | x\n").is_err());
    }
}
