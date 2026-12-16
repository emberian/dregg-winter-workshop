// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Public deployment metadata only. Never copy an old pool's ledger, signers or operating keys.
use super::*;
use dsig_solana_wire::wire::{VK_DIGEST, VK_HEADER_BYTES, VK_MAGIC, VK_TOTAL_LEN, VK_WRITTEN};
use sha2::{Digest, Sha256};

#[derive(Clone, Copy)]
pub(super) enum Registration {
    Fill,
    JoinSplit,
    Spend,
    PayWord,
}

impl Registration {
    pub const ALL: [Self; 4] = [Self::Fill, Self::JoinSplit, Self::Spend, Self::PayWord];

    pub fn name(self) -> &'static str {
        match self {
            Self::Fill => "coreceipt",
            Self::JoinSplit => "joinsplit",
            Self::Spend => "spend",
            Self::PayWord => "payword",
        }
    }

    pub fn salt(self) -> [u8; 32] {
        [match self {
            Self::Fill => 0xf1,
            Self::JoinSplit => 0xf2,
            Self::Spend => 0xf3,
            Self::PayWord => 0xf4,
        }; 32]
    }

    // The direct routes all use the verifier's frozen-account transcript.
    pub fn key(self) -> (&'static [u8], [u8; 32]) {
        match self {
            Self::Fill => {
                let (payload, pin) = coreceipt_fill_d12_vk();
                (payload, *pin)
            }
            Self::JoinSplit => {
                pool5_joinsplit_sbf_vk(POOL_DEPTH, Pool5JoinSplitForm::Flat).unwrap()
            }
            Self::Spend => {
                let (payload, pin) = pool5_spend_vk(Pool5DepthMode::ProductionD12);
                (payload, *pin)
            }
            Self::PayWord => (
                &pool5_payword_d12_vk().0,
                dreggference_sdk::pool_tab::payword::sbf_key_digest(),
            ),
        }
    }

    pub fn configured(self, cfg: &mut DevnetConfig) -> &mut Option<String> {
        match self {
            Self::Fill => &mut cfg.coreceipt_fill_vk_pda,
            Self::JoinSplit => &mut cfg.joinsplit_vk_pda,
            Self::Spend => &mut cfg.spend_vk_pda,
            Self::PayWord => &mut cfg.payword_vk_pda,
        }
    }

    pub fn check_pool<D: AsRef<[u8]>>(self, pool: &Pool5State<D>) -> Result<(), String> {
        let pin = match self {
            Self::Fill => pool.coreceipt_fill_vk_digest(),
            Self::JoinSplit => pool.joinsplit_vk_digest(),
            Self::Spend => pool.spend_vk_digest(),
            Self::PayWord => pool.payword_vk_digest(),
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
            return Err("--only expects coreceipt, joinsplit, spend or payword".into());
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
    if cfg.network != "solana-devnet"
        || cfg.genesis_hash != DEVNET_GENESIS_HASH
        || bs58::encode(pool.cluster_genesis()).into_string() != DEVNET_GENESIS_HASH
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

pub(super) fn spine_rules(
    pool_id: [u8; 32],
    spine_id: [u8; 32],
    verifier: Address,
) -> SpineVaultRules {
    // Spine is an assertion of the host proof. Its admission list is deliberately
    // distinct from opcode 103's segmented verifier receipt.
    let joinsplit = pool5_joinsplit_vk(POOL_DEPTH).unwrap().1;
    let admitted = AdmittedLaneVks::new(&[
        joinsplit,
        Registration::Fill.key().1,
        Registration::Spend.key().1,
    ])
    .unwrap();
    SpineVaultRules {
        spine_id,
        agent_bushel_id: 1,
        agent_instance_id: 1,
        verifier_program: verifier.to_bytes(),
        outbox_vk_digest: joinsplit,
        challenge_window_slots: MIN_SPINE_WINDOW_SLOTS,
        asserter_bond_lamports: MIN_ASSERTER_BOND_LAMPORTS,
        challenger_bond_lamports: MIN_CHALLENGER_RESPONSE_BOND,
        genesis_tip_root: keccak256_parts(&[b"DREGGFI/SPINE-GENESIS-TIP/v1", &spine_id]),
        admitted_lane_vk_root: admitted.root(),
        genesis_agent_state_root: keccak256_parts(&[b"DREGGFI/SPINE-GENESIS-STATE/v1", &pool_id]),
        outbox_rail: outbox_rail::POOL_QUAD,
    }
}

fn rebind(
    cfg: &mut DevnetConfig,
    pool_id: [u8; 32],
    program: Address,
    verifier: Address,
) -> Result<SpineVaultRules, String> {
    let genesis = Address::from_str(DEVNET_GENESIS_HASH).map_err(|e| e.to_string())?;
    let pool = pool5_pda(&program, &pool_id).0;
    if pool.to_string() == cfg.pool5_pda {
        return Err("cannot import the source pool into an empty ledger".into());
    }
    let spine_id = Sha256::digest(b"DreggFi/Devnet/workshop/2026-12-15/Spine/v1").into();
    let rules = spine_rules(pool_id, spine_id, verifier);
    cfg.dreggfi_program_id = program.to_string();
    cfg.dsig_verifier_program_id = verifier.to_string();
    cfg.pool_id_hex = hex_encode(&pool_id);
    cfg.pool5_pda = pool.to_string();
    cfg.pool_scope_hex = hex_encode(&pool5_scope(
        program.as_array(),
        genesis.as_array(),
        &pool_id,
    ));
    cfg.spine_id_hex = hex_encode(&spine_id);
    cfg.spine_vault_pda = zk_spine_vault_pda(&program, &rules).0.to_string();
    cfg.spine_rules_verifier = verifier.to_string();
    cfg.alt_address = "pending".into();
    let writer = Address::from_str(&cfg.relayer_pubkey).map_err(|e| e.to_string())?;
    for key in Registration::ALL {
        *key.configured(cfg) = Some(zk_vk_pda(&verifier, &writer, &key.salt()).to_string());
    }
    Ok(rules)
}

pub(super) fn import_pool(args: &[String]) -> Result<(), String> {
    const BACKING: u64 = 50_000_000;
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
    let rules = rebind(&mut cfg, pool_id, program, verifier)?;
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
    let (tree, _, _) = replay_leaf_entries(&cfg, &ledger.leaves, LeafTree::Pool5L1)?;
    check_pool5_mirror_parity(&pool, &tree)?;
    check_configured_keys(&mut cfg, &pool, &endpoint)?;
    let (vault, bump) = zk_spine_vault_pda(&program, &rules);
    let existing = rpc.get_account_info(&vault).map_err(|e| e.to_string())?;
    let rent = rpc
        .minimum_balance_for_rent_exemption(ZkSpineVault::LEN)
        .map_err(|e| e.to_string())?;
    if rent > 10_000_000 {
        return Err("Spine rent exceeds Devnet ceiling".into());
    }
    let validate = |info: &dreggference_node::chain::AccountInfoSummary| {
        if info.owner != program
            || info.executable
            || info.lamports < rent + BACKING
            || ZkSpineVault::unpack(&info.data) != ZkSpineVault::genesis(rules, bump)
        {
            return Err("Spine is not an unused, backed vault with the expected rules");
        }
        Ok(())
    };
    if let Some(ref info) = existing {
        validate(info)?;
    }
    println!(
        "{}",
        json!({
            "apply": apply, "pool5_pda": cfg.pool5_pda, "pool_scope": cfg.pool_scope_hex,
            "spine_vault_pda": vault.to_string(), "spine_exists": existing.is_some(),
            "spine_rent_lamports": rent, "spine_backing_lamports": BACKING,
            "new_lamports_excluding_network_fee": if existing.is_none() { rent + BACKING } else { 0 },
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
    if existing.is_none() {
        let init = ix_init_zk_spine_vault(
            &program,
            &relayer.pubkey(),
            &InitSpineVaultArgs {
                rules,
                initial_deposit: BACKING,
            },
        );
        let tx = rpc
            .send_and_confirm(&[init], &relayer, &[&relayer])
            .map_err(|e| format!("create Spine: {e}"))?;
        eprintln!("Created {vault} {}", explorer_url(&tx.signature));
        let info = rpc
            .get_account_info(&vault)
            .map_err(|e| e.to_string())?
            .ok_or("created Spine not visible yet")?;
        validate(&info)?;
        ledger.recent_txs.push(RecentTx {
            explorer_url: explorer_url(&tx.signature),
            tx_signature: tx.signature,
            kind: "init_zk_spine_vault".into(),
        });
    }
    // A crash after the transaction can resume by verifying the same deterministic vault.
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
    fn fresh_pool_checks_all_four_frozen_pins_and_rejects_host_joinsplit() {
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
        assert_ne!(Registration::JoinSplit.key().1, pool5_joinsplit_vk(POOL_DEPTH).unwrap().1);
        assert_ne!(Registration::PayWord.key().1, pool5_payword_d12_vk().1);
    }
}
