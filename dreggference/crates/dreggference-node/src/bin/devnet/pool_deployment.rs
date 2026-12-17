// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Public deployment metadata only. Never copy an old pool's ledger, signers or operating keys.
use super::*;
use dreggference_wire::pool5_banked::{banked_sbf_vk, BankedCircuit};
use dsig_solana_wire::wire::{VK_DIGEST, VK_HEADER_BYTES, VK_MAGIC, VK_TOTAL_LEN, VK_WRITTEN};

#[derive(Clone, Copy)]
pub(super) enum Registration {
    Fill,
    JoinSplit,
    Spend,
    PayWord,
    /// The association circuit at `POI_DEPTH` (opcode `121`).
    Association,
}

impl Registration {
    pub const ALL: [Self; 5] = [Self::Fill, Self::JoinSplit, Self::Spend, Self::PayWord, Self::Association];

    pub fn name(self) -> &'static str {
        match self {
            Self::Fill => "coreceipt",
            Self::JoinSplit => "joinsplit",
            Self::Spend => "spend",
            Self::PayWord => "payword",
            Self::Association => "association",
        }
    }

    pub fn salt(self) -> [u8; 32] {
        [match self {
            Self::Fill => 0xf1,
            Self::JoinSplit => 0xf2,
            Self::Spend => 0xf3,
            Self::PayWord => 0xf4,
            Self::Association => 0xf5,
        }; 32]
    }

    // The direct routes all use the verifier's frozen-account transcript. Every key is a banked
    // SLBC form: the Keccak calls in a chunked uniform-row bank the SLIR verifier lowers.
    pub fn key(self) -> (&'static [u8], [u8; 32]) {
        match self {
            Self::Fill => banked_sbf_vk(BankedCircuit::Fill, POOL_DEPTH).unwrap(),
            Self::JoinSplit => {
                pool5_joinsplit_sbf_vk(POOL_DEPTH, dreggference_wire::pool5_joinsplit::POOL5_JOINSPLIT_SOLANA_FORM).unwrap()
            }
            Self::Spend => banked_sbf_vk(BankedCircuit::Spend, POOL_DEPTH).unwrap(),
            Self::PayWord => banked_sbf_vk(BankedCircuit::PayWord, POOL_DEPTH).unwrap(),
            Self::Association => banked_sbf_vk(BankedCircuit::Association, POI_DEPTH).unwrap(),
        }
    }

    pub fn configured(self, cfg: &mut DevnetConfig) -> &mut Option<String> {
        match self {
            Self::Fill => &mut cfg.coreceipt_fill_vk_pda,
            Self::JoinSplit => &mut cfg.joinsplit_vk_pda,
            Self::Spend => &mut cfg.spend_vk_pda,
            Self::PayWord => &mut cfg.payword_vk_pda,
            Self::Association => &mut cfg.association_vk_pda,
        }
    }

    pub fn check_pool<D: AsRef<[u8]>>(self, pool: &Pool5State<D>) -> Result<(), String> {
        let pin = match self {
            Self::Fill => pool.coreceipt_fill_vk_digest(),
            Self::JoinSplit => pool.joinsplit_vk_digest(),
            Self::Spend => pool.spend_vk_digest(),
            Self::PayWord => pool.payword_vk_digest(),
            Self::Association => pool.association_vk_digest(),
        };
        if pin != &self.key().1 {
            return Err(format!(
                "{} pool pin {} differs from SBF {}",
                self.name(),
                hex_encode(pin),
                hex_encode(&self.key().1)
            ));
        }
        Ok(())
    }

    pub fn check_frozen(self, header: &[u8]) -> Result<(), String> {
        let (payload, digest) = self.key();
        let len = (payload.len() as u32).to_le_bytes();
        if header.len() < VK_HEADER_BYTES
            || &header[..8] != VK_MAGIC
            || !zk_vk_frozen(header)
            || header[VK_TOTAL_LEN..VK_TOTAL_LEN + 4] != len
            || header[VK_WRITTEN..VK_WRITTEN + 4] != len
            || header[VK_DIGEST..VK_DIGEST + 32] != digest
        {
            return Err(format!(
                "{} registration is not the expected frozen SBF key",
                self.name()
            ));
        }
        Ok(())
    }

    pub fn selected(only: Option<&str>) -> Result<Vec<Self>, String> {
        let keys: Vec<_> = Self::ALL
            .into_iter()
            .filter(|key| only.is_none_or(|s| s == key.name()))
            .collect();
        if keys.is_empty() {
            return Err("--only expects coreceipt, joinsplit, spend, payword or association".into());
        }
        Ok(keys)
    }
}

/// Refuse a configuration belonging to another pool, even if both pools are empty.
pub(super) fn check_identity<D: AsRef<[u8]>>(
    cfg: &DevnetConfig,
    pool: &Pool5State<D>,
) -> Result<(), String> {
    let program = Address::from_str(&cfg.dreggfi_program_id).map_err(|e| e.to_string())?;
    let verifier = Address::from_str(&cfg.dsig_verifier_program_id).map_err(|e| e.to_string())?;
    if cfg.network != network_name(&cfg.genesis_hash)
        || validate_devnet_genesis(&cfg.rpc_url, &cfg.genesis_hash).is_err()
        || bs58::encode(pool.cluster_genesis()).into_string() != cfg.genesis_hash
        || pool.verifier_program() != verifier.as_array()
        || pool.pool_id() != &hex_decode_fixed::<32>(&cfg.pool_id_hex)?
        || pool.pool_scope(program.as_array()) != hex_decode_fixed::<32>(&cfg.pool_scope_hex)?
        || pool.depth() as usize != POOL_DEPTH
        || cfg.pool_depth != POOL_DEPTH
        || cfg.poi_depth != POI_DEPTH
    {
        return Err("DRGPOOL5 deployment identity mismatch".into());
    }
    relay_tier(pool.min_security_tier(), None)?;
    Ok(())
}

pub(super) fn check_configured_keys<D: AsRef<[u8]>>(
    cfg: &mut DevnetConfig,
    pool: &Pool5State<D>,
    endpoint: &str,
) -> Result<(), String> {
    check_identity(cfg, pool)?;
    for key in Registration::ALL {
        let Some(pda) = key.configured(cfg).clone() else {
            continue;
        };
        key.check_pool(pool)?;
        let account = rpc_raw_call(
            endpoint,
            "getAccountInfo",
            json!([
                pda, {"encoding":"base64", "commitment":"confirmed", "dataSlice":{"offset":0,"length":VK_HEADER_BYTES}}
            ]),
        )?;
        let info = &account["value"];
        if info["owner"] != cfg.dsig_verifier_program_id
            || info["executable"] != false
            || info["space"].as_u64() != Some((VK_HEADER_BYTES + key.key().0.len()) as u64)
        {
            return Err(format!(
                "{} registration owner or account shape mismatch",
                key.name()
            ));
        }
        let data = BASE64
            .decode(info["data"][0].as_str().ok_or("missing VK header")?)
            .map_err(|e| e.to_string())?;
        key.check_frozen(&data)?;
    }
    Ok(())
}

fn rebind(
    cfg: &mut DevnetConfig,
    pool_id: [u8; 32],
    program: Address,
    verifier: Address,
) -> Result<(), String> {
    let genesis = Address::from_str(DEVNET_GENESIS_HASH).map_err(|e| e.to_string())?;
    let pool = pool5_pda(&program, &pool_id).0;
    if pool.to_string() == cfg.pool5_pda {
        return Err("cannot import the source pool into an empty ledger".into());
    }
    cfg.dreggfi_program_id = program.to_string();
    cfg.dsig_verifier_program_id = verifier.to_string();
    cfg.pool_id_hex = hex_encode(&pool_id);
    cfg.pool5_pda = pool.to_string();
    cfg.pool_scope_hex = hex_encode(&pool5_scope(
        program.as_array(),
        genesis.as_array(),
        &pool_id,
    ));
    cfg.alt_address = "pending".into();
    let writer = Address::from_str(&cfg.relayer_pubkey).map_err(|e| e.to_string())?;
    for key in Registration::ALL {
        *key.configured(cfg) = Some(zk_vk_pda(&verifier, &writer, &key.salt()).to_string());
    }
    Ok(())
}

pub(super) fn import_pool(args: &[String]) -> Result<(), String> {
    let required = |name: &str| flag_val(args, name).ok_or_else(|| format!("missing {name}"));
    let src = PathBuf::from(required("--from-dir")?);
    let dest = PathBuf::from(required("--state-dir")?);
    let apply = args.iter().any(|v| v == "--apply");
    if dest.try_exists().map_err(|e| e.to_string())? {
        return Err("import requires a new state directory".into());
    }
    let raw = fs::read(src.join("config.json")).map_err(|e| format!("read public config: {e}"))?;
    let mut cfg: DevnetConfig = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
    let pool_id = hex_decode_fixed::<32>(&required("--pool-id")?)?;
    let program = Address::from_str(
        &flag_val(args, "--dreggfi-program").unwrap_or_else(|| cfg.dreggfi_program_id.clone()),
    )
    .map_err(|e| e.to_string())?;
    let verifier = Address::from_str(
        &flag_val(args, "--dsig-verifier-program")
            .unwrap_or_else(|| cfg.dsig_verifier_program_id.clone()),
    )
    .map_err(|e| e.to_string())?;
    rebind(&mut cfg, pool_id, program, verifier)?;
    let endpoint = if args.iter().any(|arg| arg == "--helius") {
        helius_endpoint()?
    } else {
        cfg.rpc_url.clone()
    };
    let (mut rpc, _) = assert_strictly_devnet(&endpoint)?;
    rpc.set_compute_unit_price(None);
    let bytes = load_checked_pool(&rpc, &cfg)?;
    let pool = Pool5State::load(bytes).ok_or("invalid Pool5 account")?;
    check_identity(&cfg, &pool)?;
    let mut ledger = PersistedLedger::default();
    if let Some(recovered) = native_history::recover(&cfg, &endpoint, &ledger, &pool)? {
        ledger = recovered;
    }
    let (tree, _, _) = replay_leaf_entries(&cfg, &ledger.leaves)?;
    check_pool5_mirror_parity(&pool, &tree)?;
    check_configured_keys(&mut cfg, &pool, &endpoint)?;
    println!(
        "{}",
        json!({
            "apply": apply, "pool5_pda": cfg.pool5_pda, "pool_scope": cfg.pool_scope_hex,
            "relayer": cfg.relayer_pubkey, "min_security_tier": pool.min_security_tier()
        })
    );
    if !apply {
        return Ok(());
    }
    let relayer = read_keypair_file(Path::new(&required("--relayer-keypair")?))?;
    if relayer.pubkey().to_string() != cfg.relayer_pubkey {
        return Err("wrong deployment relayer".into());
    }
    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = tempfile::Builder::new()
        .prefix(".fi-import-")
        .tempdir_in(parent)
        .map_err(|e| e.to_string())?;
    write_recovery_file(tmp.path(), "config.json", &cfg)?;
    write_ledger_atomic(tmp.path(), &ledger)?;
    fs::rename(tmp.path(), &dest).map_err(|e| e.to_string())?;
    sync_directory(parent)
}

/// `close-vks`: retire verifier keys and return their rent to their writer (`OP_CLOSE_VK`).
///
/// Every key must exist, be owned by `--verifier`, carry the key magic and name the signer as
/// its writer; otherwise nothing is sent. Without `--apply` it prints what each key would return
/// and sends nothing. A pool pinned to a closed key's digest accepts no new proof, so close an
/// old deployment's keys only after its relay is stopped, and before its verifier program is
/// closed (a closed program can no longer close its keys).
pub(super) fn close_vks(args: &[String]) -> Result<(), String> {
    use dreggference_sdk::pool_tab::{build_zk_tx_auto, ix_zk_close_vk};
    use dsig_solana_wire::wire::VK_WRITER;
    let required = |name: &str| flag_val(args, name).ok_or_else(|| format!("missing {name}"));
    let rpc_url = required("--rpc-url")?;
    assert_strictly_devnet(&rpc_url)?;
    let writer = read_keypair_file(Path::new(&required("--writer-keypair")?))?;
    let verifier = Address::from_str(&required("--verifier")?).map_err(|e| e.to_string())?;
    let apply = args.iter().any(|a| a == "--apply");
    let keys: Vec<Address> = args
        .windows(2)
        .filter(|w| w[0] == "--vk")
        .map(|w| Address::from_str(&w[1]).map_err(|e| format!("--vk {}: {e}", w[1])))
        .collect::<Result<_, _>>()?;
    if keys.is_empty() {
        return Err("pass one --vk <ADDRESS> per key".into());
    }
    let mut total = 0u64;
    for vk in &keys {
        let info = rpc_raw_call(
            &rpc_url,
            "getAccountInfo",
            json!([vk.to_string(), {"encoding": "base64", "commitment": "confirmed",
                "dataSlice": {"offset": 0, "length": VK_DIGEST}}]),
        )?;
        let value = info.get("value").filter(|v| !v.is_null()).ok_or_else(|| format!("{vk}: no account"))?;
        let head = BASE64
            .decode(value.pointer("/data/0").and_then(Value::as_str).ok_or("missing key data")?)
            .map_err(|e| e.to_string())?;
        if value["owner"].as_str() != Some(verifier.to_string().as_str())
            || head.len() < VK_DIGEST
            || &head[..8] != VK_MAGIC
            || head[VK_WRITER..VK_DIGEST] != writer.pubkey().to_bytes()
        {
            return Err(format!("{vk}: not a key of {verifier} written by {}", writer.pubkey()));
        }
        let lamports = value["lamports"].as_u64().ok_or("missing lamports")?;
        total += lamports;
        println!("{vk}: {:.9} SOL returns to {}", lamports as f64 / 1e9, writer.pubkey());
    }
    println!("total {:.9} SOL from {} keys", total as f64 / 1e9, keys.len());
    if !apply {
        return Ok(());
    }
    for vk in &keys {
        let ix = ix_zk_close_vk(&verifier, &writer.pubkey(), vk);
        let tx = build_zk_tx_auto(&[ix], &writer.pubkey(), &[&writer], get_latest_blockhash(&rpc_url)?, None)
            .map_err(|e| format!("sign close: {e}"))?;
        let wire = wincode::serialize(&tx).map_err(|e| format!("encode close: {e}"))?;
        let sig = send_raw_wire_and_confirm(&rpc_url, &wire).map_err(|e| format!("{vk}: {e}"))?;
        println!("closed {vk}: {sig}");
    }
    Ok(())
}

pub(super) fn save_config(dir: &Path, cfg: &DevnetConfig) -> Result<(), String> {
    let mut tmp = tempfile::NamedTempFile::new_in(dir).map_err(|e| e.to_string())?;
    serde_json::to_writer_pretty(&mut tmp, cfg).map_err(|e| e.to_string())?;
    tmp.as_file().sync_all().map_err(|e| e.to_string())?;
    tmp.persist(dir.join("config.json"))
        .map_err(|e| e.to_string())?;
    sync_directory(dir)
}

pub(super) fn quote_registration(
    rpc: &RpcChainClient,
    key: Registration,
    writer: &Address,
    verifier: &Address,
) -> Result<(), String> {
    let pda = zk_vk_pda(verifier, writer, &key.salt());
    let (payload, digest) = key.key();
    let rent = rpc
        .minimum_balance_for_rent_exemption(VK_HEADER_BYTES + payload.len())
        .map_err(|e| e.to_string())?;
    if rent > 20_000_000_000 {
        return Err(format!(
            "{} exceeds the 20 SOL per-key Devnet rent limit",
            key.name()
        ));
    }
    let packets = zk_vk_packets_v1(verifier, writer, &key.salt(), payload)
        .ok_or("invalid VK packet layout")?
        .len();
    eprintln!(
        "{}",
        json!({
            "route": key.name(), "vk": pda.to_string(), "digest": hex_encode(&digest),
            "full_rent_lamports": rent, "new_upload_packets": packets,
            "max_packet_submissions": packets * 3 + 32 + 2 + 64
        })
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_solana_wire::wire::VK_PHASE;

    #[test]
    fn fresh_pool_checks_all_five_frozen_banked_pins_and_rejects_host_joinsplit() {
        for key in Registration::ALL {
            let mut header = [0; VK_HEADER_BYTES];
            let (payload, digest) = key.key();
            header[..8].copy_from_slice(VK_MAGIC);
            header[VK_PHASE] = 1;
            header[VK_DIGEST..VK_DIGEST + 32].copy_from_slice(&digest);
            for at in [VK_TOTAL_LEN, VK_WRITTEN] {
                header[at..at + 4].copy_from_slice(&(payload.len() as u32).to_le_bytes());
            }
            key.check_frozen(&header).unwrap();
            header[VK_DIGEST] ^= 1;
            assert!(key.check_frozen(&header).is_err());
            header[VK_DIGEST] ^= 1;
            header[VK_PHASE] = 4;
            assert!(key.check_frozen(&header).is_err());
        }
        assert_ne!(Registration::JoinSplit.key().1, dreggference_wire::pool5_joinsplit::pool5_joinsplit_vk(POOL_DEPTH).unwrap().1);
        for key in Registration::ALL {
            let (payload, _) = key.key();
            assert_eq!(&payload[4..8], b"SLBC", "{} registers a banked SLBC key", key.name());
        }
    }
}
