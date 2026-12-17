// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only Devnet checks around a core-program upgrade. Neither command signs or sends.
//!
//! `upgrade-fixtures` records the live accounts the wallet journeys read
//! ([`dreggference_node::program_upgrade::LiveFixture`]) for the replay test, and reports whether
//! the pool's four key pins and frozen key accounts still match the keys this build compiles in.
//! `program-arms` simulates one empty instruction per opcode against the live program and compares
//! each answer with the built image's table, and the live image's SHA-256 with the recorded ones.
use super::*;
use dreggference_node::program_upgrade::{
    answer_from_rpc, arm_probe, parse_arms, recorded_image, sha256_hex, LiveAccount, LiveFixture,
    EXPECTED_ARMS, FIXTURE_SCHEMA,
};
use dreggference_wire::pool5::{Pool5AssetVault, POOL5_VAULT_DISC};
use dsig_solana_wire::wire::VK_HEADER_BYTES;

const CLOCK_SYSVAR: &str = "SysvarC1ock11111111111111111111111111111111";
/// `UpgradeableLoaderState::ProgramData` header: tag, slot, authority option, authority.
const PROGRAMDATA_HEADER: usize = 45;

fn endpoint(args: &[String], fallback: &str) -> Result<String, String> {
    if args.iter().any(|a| a == "--helius") {
        return helius_endpoint();
    }
    Ok(flag_val(args, "--rpc-url").unwrap_or_else(|| fallback.to_owned()))
}

fn load_config(path: &str) -> Result<DevnetConfig, String> {
    let raw = fs::read(path).map_err(|e| format!("read {path}: {e}"))?;
    serde_json::from_slice(&raw).map_err(|e| format!("{path}: {e}"))
}

fn parse_address(s: &str) -> Result<Address, String> {
    Address::from_str(s).map_err(|e| format!("{s}: {e}"))
}

struct Raw {
    owner: Address,
    lamports: u64,
    executable: bool,
    rent_epoch: u64,
    data: Vec<u8>,
}

fn decode(value: &Value, what: &str) -> Result<Raw, String> {
    if value.is_null() {
        return Err(format!("{what}: account absent"));
    }
    let data = value["data"][0].as_str().ok_or_else(|| format!("{what}: no data"))?;
    Ok(Raw {
        owner: parse_address(value["owner"].as_str().ok_or_else(|| format!("{what}: no owner"))?)?,
        lamports: value["lamports"].as_u64().ok_or_else(|| format!("{what}: no lamports"))?,
        executable: value["executable"].as_bool().unwrap_or(false),
        rent_epoch: value["rentEpoch"].as_u64().unwrap_or(0),
        data: BASE64.decode(data).map_err(|e| format!("{what}: {e}"))?,
    })
}

fn account(endpoint: &str, address: &Address, what: &str) -> Result<Raw, String> {
    let res = rpc_raw_call(
        endpoint,
        "getAccountInfo",
        json!([address.to_string(), {"encoding": "base64", "commitment": "finalized"}]),
    )?;
    decode(&res["value"], what)
}

/// `(programdata address, upgrade authority, the bytes after the header)`.
fn program_image(endpoint: &str, program: &Address) -> Result<(Address, Address, Vec<u8>), String> {
    let acct = account(endpoint, program, "program")?;
    if !acct.executable || acct.data.len() != 36 {
        return Err(format!("{program} is not an upgradeable program"));
    }
    let programdata = Address::new_from_array(acct.data[4..36].try_into().unwrap());
    let data = account(endpoint, &programdata, "programdata")?.data;
    if data.len() < PROGRAMDATA_HEADER || data[12] != 1 {
        return Err(format!("{programdata} has no upgrade authority"));
    }
    let authority = Address::new_from_array(data[13..45].try_into().unwrap());
    Ok((programdata, authority, data[PROGRAMDATA_HEADER..].to_vec()))
}

/// The pool's asset vaults with their mints, found by discriminator and pool id.
fn asset_vaults(endpoint: &str, program: &Address, pool_id: &[u8; 32]) -> Result<Vec<(Address, [u8; 32])>, String> {
    let res = rpc_raw_call(
        endpoint,
        "getProgramAccounts",
        json!([program.to_string(), {
            "encoding": "base64", "commitment": "finalized",
            "dataSlice": {"offset": 40, "length": 32},
            "filters": [
                {"dataSize": Pool5AssetVault::LEN},
                {"memcmp": {"offset": 0, "bytes": bs58::encode(POOL5_VAULT_DISC).into_string()}},
                {"memcmp": {"offset": 8, "bytes": bs58::encode(pool_id).into_string()}},
            ],
        }]),
    )?;
    let mut out = Vec::new();
    for item in res.as_array().ok_or("getProgramAccounts: not a list")? {
        let address = parse_address(item["pubkey"].as_str().ok_or("vault without pubkey")?)?;
        let mint = BASE64
            .decode(item["account"]["data"][0].as_str().ok_or("vault without data")?)
            .map_err(|e| e.to_string())?;
        out.push((address, mint.try_into().map_err(|_| "vault mint slice")?));
    }
    out.sort();
    Ok(out)
}

/// `dreggfi-devnetd upgrade-fixtures --config POOL/config.json --out DIR [--helius | --rpc-url URL]`
pub(super) fn fixtures(args: &[String]) -> Result<(), String> {
    let cfg = load_config(&flag_val(args, "--config").ok_or("missing --config")?)?;
    let out = PathBuf::from(flag_val(args, "--out").ok_or("missing --out")?);
    let endpoint = endpoint(args, &cfg.rpc_url)?;
    let (_, genesis) = assert_strictly_devnet(&endpoint)?;
    let program = parse_address(&cfg.dreggfi_program_id)?;
    let verifier = parse_address(&cfg.dsig_verifier_program_id)?;
    let pool_id = hex_decode_fixed::<32>(&cfg.pool_id_hex)?;
    let pool = parse_address(&cfg.pool5_pda)?;
    if pool5_pda(&program, &pool_id).0 != pool {
        return Err("config pool5_pda is not the pool id's PDA".into());
    }

    // One getMultipleAccounts call: every small account at one slot, with the clock.
    let mut roles: Vec<(String, Address)> = vec![
        ("clock".into(), parse_address(CLOCK_SYSVAR)?),
        ("pool".into(), pool),
        ("config".into(), dreggference_sdk::config_pda(&program).0),
        ("spine_vault".into(), parse_address(&cfg.spine_vault_pda)?),
    ];
    for (vault, mint) in asset_vaults(&endpoint, &program, &pool_id)? {
        let name = Address::new_from_array(mint).to_string();
        roles.push((format!("vault:{name}"), vault));
        if mint != dreggference_wire::protocol::NATIVE_SOL_MINT {
            roles.push((format!("token_vault:{name}"), pool5_token_vault_pda(&program, &pool_id, &mint).0));
            roles.push((format!("mint:{name}"), Address::new_from_array(mint)));
        }
    }
    let res = rpc_raw_call(
        &endpoint,
        "getMultipleAccounts",
        json!([roles.iter().map(|(_, a)| a.to_string()).collect::<Vec<_>>(),
               {"encoding": "base64", "commitment": "finalized"}]),
    )?;
    let slot = res["context"]["slot"].as_u64().ok_or("no context slot")?;
    let values = res["value"].as_array().ok_or("getMultipleAccounts: not a list")?;
    let mut accounts = Vec::new();
    let mut clock = None;
    for ((role, address), value) in roles.iter().zip(values) {
        let raw = decode(value, role)?;
        if role == "clock" {
            clock = Some(raw.data);
            continue;
        }
        accounts.push(LiveAccount::record(
            role.clone(), address, &raw.owner, raw.lamports, raw.executable, raw.rent_epoch, &raw.data, None,
        ));
    }
    let clock = clock.ok_or("no clock")?;
    let epoch = u64::from_le_bytes(clock[16..24].try_into().unwrap());
    let unix_timestamp = i64::from_le_bytes(clock[32..40].try_into().unwrap());

    // Frozen key accounts: owner, shape and digest as the relay checks them at startup.
    let pool_bytes = accounts.iter().find(|a| a.role == "pool").ok_or("no pool")?.bytes()?;
    let pool_state = Pool5State::load(pool_bytes).ok_or("live pool does not parse")?;
    let mut report = Vec::new();
    for key in Registration::ALL {
        let mut cfg = cfg.clone();
        let Some(pda) = key.configured(&mut cfg).clone() else {
            continue;
        };
        let address = parse_address(&pda)?;
        let raw = account(&endpoint, &address, key.name())?;
        let frozen = raw.owner == verifier && key.check_frozen(&raw.data).is_ok();
        let pinned = key.check_pool(&pool_state).is_ok();
        let acct = LiveAccount::record(
            format!("key:{}", key.name()), &address, &raw.owner, raw.lamports, raw.executable,
            raw.rent_epoch, &raw.data, Some((key.name(), VK_HEADER_BYTES)),
        );
        report.push(json!({
            "key": key.name(), "account": pda, "frozen_matches_build": frozen,
            "pool_pin_matches_build": pinned, "body_matches_build": acct.key.is_some(),
        }));
        accounts.push(acct);
    }

    let (programdata, upgrade_authority, image) = program_image(&endpoint, &program)?;
    let (verifier_programdata, _, verifier_image) = program_image(&endpoint, &verifier)?;
    let fixture = LiveFixture {
        schema: FIXTURE_SCHEMA.into(),
        cluster_genesis: genesis,
        slot,
        epoch,
        unix_timestamp,
        program: program.to_string(),
        programdata: programdata.to_string(),
        upgrade_authority: upgrade_authority.to_string(),
        program_sha256: sha256_hex(&image),
        program_len: image.len(),
        verifier: verifier.to_string(),
        verifier_programdata: verifier_programdata.to_string(),
        verifier_sha256: sha256_hex(&verifier_image),
        verifier_len: verifier_image.len(),
        pool_id: cfg.pool_id_hex.clone(),
        accounts,
    };
    fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let path = out.join("live.json");
    let mut text = serde_json::to_string_pretty(&fixture).map_err(|e| e.to_string())?;
    text.push('\n');
    fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    println!("{}", serde_json::to_string_pretty(&json!({
        "fixture": path.display().to_string(), "slot": slot,
        "accounts": fixture.accounts.len(), "keys": report,
        "program_sha256": fixture.program_sha256, "program_len": fixture.program_len,
        "verifier_sha256": fixture.verifier_sha256, "verifier_len": fixture.verifier_len,
    })).unwrap());
    if report.iter().any(|r| r.as_object().unwrap().values().any(|v| v == &json!(false))) {
        return Err("a live key differs from the keys this build compiles in".into());
    }
    Ok(())
}

/// `dreggfi-devnetd program-arms [--config POOL/config.json | --program ID] [--helius | --rpc-url URL]`
pub(super) fn program_arms(args: &[String]) -> Result<(), String> {
    let cfg = flag_val(args, "--config").map(|p| load_config(&p)).transpose()?;
    let program = match (flag_val(args, "--program"), &cfg) {
        (Some(id), _) => parse_address(&id)?,
        (None, Some(cfg)) => parse_address(&cfg.dreggfi_program_id)?,
        (None, None) => return Err("pass --config or --program".into()),
    };
    let endpoint = endpoint(args, cfg.as_ref().map_or(DEFAULT_RPC_URL, |c| c.rpc_url.as_str()))?;
    assert_strictly_devnet(&endpoint)?;
    let (_, authority, image) = program_image(&endpoint, &program)?;
    println!("program {program} image {} bytes sha256 {}", image.len(), sha256_hex(&image));
    match recorded_image(&image) {
        Some(name) => println!("  recorded in dreggference-program/deploy/SHA256SUMS as {name}"),
        None => println!("  not recorded in dreggference-program/deploy/SHA256SUMS"),
    }
    let expected = parse_arms(EXPECTED_ARMS)?;
    let mut differ = Vec::new();
    for (op, want) in &expected {
        // The upgrade authority is a funded account; nothing is signed or sent.
        let message = solana_message::Message::new(&[arm_probe(&program, *op)], Some(&authority));
        let tx = solana_transaction::Transaction::new_unsigned(message);
        let wire = bincode::serialize(&tx).map_err(|e| e.to_string())?;
        let res = rpc_raw_call(
            &endpoint,
            "simulateTransaction",
            json!([BASE64.encode(wire), {
                "encoding": "base64", "sigVerify": false, "replaceRecentBlockhash": true,
                "commitment": "confirmed",
            }]),
        )?;
        let got = answer_from_rpc(&res["value"]["err"]);
        if &got != want {
            println!("  opcode {op}: live {got}, built image {want}");
            differ.push(*op);
        }
    }
    if differ.is_empty() {
        println!("all 256 opcodes answer as the built image does");
        Ok(())
    } else {
        Err(format!("{} opcodes answer differently from the built image: {differ:?}", differ.len()))
    }
}
