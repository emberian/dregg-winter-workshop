// SPDX-License-Identifier: AGPL-3.0-or-later
//! `dreggfi-devnetd journeys --state-dir RELAY_STATE --relayer KEYPAIR [--out FILE]`: the wallet's
//! three payment instructions on a freshly deployed pool, with proofs from this binary's provers.
//!
//! 1. `DEPOSIT_POOL5_NOTE` (97): 3 USDC from the relay's account into a note.
//! 2. `EXECUTE_POOL5_JOINSPLIT` (103) spending it, after publishing its two frames (122, 123):
//!    0.5 USDC withdrawn to a fresh public recipient, 0.1 USDC to the relay, the rest in two notes.
//! 3. `SETTLE_OR_REFUND_POOL5_PAYWORD` (102): a 12-tick channel deposited and closed at five ticks.
//!
//! Each proof is staged and cranked on the verifier the way the relay does it
//! (`stage_and_crank_proof_devnet`). After each instruction the pool, its USDC vault and the
//! token balances are read back and compared with what the instruction must have done. The spends
//! open the note the pool appended last, whose path is the pool's own frontier. It signs only with
//! the relay key and a fresh recipient's address; it is for a deployment's first minutes, before
//! the relay serves, and on Devnet it spends about 3 test USDC and the fees.
use super::*;
use dreggference_sdk::coreceipt_flash::ix_settle_or_refund_pool5_payword;
use dreggference_sdk::dreggfi_router::{seal_dreggfi_joinsplit_memo, DreggFiClientWallet};
use dreggference_wire::coreceipt_flash::SettleOrRefundPool5PayWordArgs;
use dreggference_wire::pool5::{pool5_off, pool5_owner_root, pool5_pk_prf, Pool5AssetVault, POOL5_QUAD_ZERO_HASHES};
use dreggference_wire::pool5_payword::{
    pool5_payword_binding, Pool5PayWordSettleWitness, ShieldedPayWordPayer, ShieldedPayWordVerifier,
    PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
};
use dreggference_wire::pool_spend::quad_path_root;

struct Deployed {
    cfg: DevnetConfig,
    rpc: RpcChainClient,
    relayer: Keypair,
    program: Address,
    verifier: Address,
    pool_id: [u8; 32],
    pool: Address,
    usdc: Address,
    token_program: Address,
}

impl Deployed {
    fn pool(&self) -> Result<Pool5State<Vec<u8>>, String> {
        let raw = self.rpc.get_account_data(&self.pool).map_err(|e| e.to_string())?.ok_or("pool absent")?;
        Pool5State::load(raw).ok_or_else(|| "pool does not parse".into())
    }

    fn liability(&self) -> Result<u64, String> {
        let (vault, _) = pool5_asset_vault_pda(&self.program, &self.pool_id, self.usdc.as_array());
        match self.rpc.get_account_data(&vault).map_err(|e| e.to_string())? {
            None => Ok(0),
            Some(raw) => Ok(Pool5AssetVault::unpack(&raw).ok_or("USDC vault does not parse")?.liability),
        }
    }

    fn balance(&self, account: &Address) -> Result<u64, String> {
        Ok(self.rpc.get_token_balance(account).unwrap_or(0))
    }

    fn send(&mut self, ixs: &[Instruction], what: &str) -> Result<String, String> {
        let r = self
            .rpc
            .send_and_confirm(ixs, &self.relayer, &[&self.relayer])
            .map_err(|e| format!("{what}: {e}"))?;
        eprintln!("[journeys] {what} {}", r.signature);
        Ok(r.signature)
    }

    fn deposit(&mut self, note: DrgPool5Note, from: &Address) -> Result<String, String> {
        let ix = ix_deposit_pool5_note(
            &self.program,
            &self.relayer.pubkey(),
            &self.pool_id,
            &DepositPool5NoteArgs { note, decimals: self.cfg.usdc.decimals },
            Some((from, &self.token_program)),
        );
        self.send(&[ix_compute_unit_limit(400_000), ix], "deposit (97)")
    }
}

/// The opening of the last leaf the pool appended: at every level the siblings to its left are the
/// pool's frontier and those to its right are empty subtrees. Checked against the pool's root.
fn last_leaf_opening(pool: &Pool5State<Vec<u8>>, leaf: &[u8; 32]) -> Result<(u32, Vec<QuadStep>), String> {
    let b = pool.as_bytes();
    let idx = pool.next_leaf_index().checked_sub(1).ok_or("empty pool")?;
    let path: Vec<QuadStep> = (0..usize::from(pool.depth()))
        .map(|lvl| {
            let position = ((idx >> (2 * lvl)) & 3) as u8;
            let f = pool5_off::FRONTIER + lvl * 96;
            let mut siblings = [POOL5_QUAD_ZERO_HASHES[lvl]; 3];
            for (s, i) in (0..4u8).filter(|i| *i != position).enumerate() {
                if i < position {
                    let at = f + 32 * usize::from(i);
                    siblings[s] = b[at..at + 32].try_into().unwrap();
                }
            }
            QuadStep { position, siblings }
        })
        .collect();
    if quad_path_root(leaf, &path) != pool.current_root() {
        return Err(format!("leaf {idx} is not the pool's last leaf"));
    }
    Ok((idx, path))
}

fn ensure(cond: bool, what: &str) -> Result<(), String> {
    if cond { Ok(()) } else { Err(format!("after the instruction: {what}")) }
}

pub(super) fn journeys(args: &[String]) -> Result<(), String> {
    let state_dir = PathBuf::from(flag_val(args, "--state-dir").ok_or("missing --state-dir")?);
    let relayer = read_keypair_file(Path::new(&flag_val(args, "--relayer").ok_or("missing --relayer")?))?;
    let cfg: DevnetConfig = serde_json::from_slice(
        &fs::read(state_dir.join("config.json")).map_err(|e| format!("{}: {e}", state_dir.display()))?,
    )
    .map_err(|e| e.to_string())?;
    if relayer.pubkey().to_string() != cfg.relayer_pubkey {
        return Err("--relayer is not this deployment's relay key".into());
    }
    let (rpc, _) = assert_strictly_devnet(&cfg.rpc_url)?;
    let mut d = Deployed {
        program: Address::from_str(&cfg.dreggfi_program_id).map_err(|e| e.to_string())?,
        verifier: Address::from_str(&cfg.dsig_verifier_program_id).map_err(|e| e.to_string())?,
        pool_id: hex_decode_fixed::<32>(&cfg.pool_id_hex)?,
        pool: Address::from_str(&cfg.pool5_pda).map_err(|e| e.to_string())?,
        usdc: Address::from_str(&cfg.usdc.mint).map_err(|e| e.to_string())?,
        token_program: Address::from_str(&cfg.usdc.token_program).map_err(|e| e.to_string())?,
        rpc,
        relayer,
        cfg,
    };
    let rpc_url = d.cfg.rpc_url.clone();
    let relayer_pk = d.relayer.pubkey();
    let relayer_tok = derive_ata(&relayer_pk, &d.usdc, &d.token_program);
    let (token_vault, _) = pool5_token_vault_pda(&d.program, &d.pool_id, d.usdc.as_array());
    let pool = d.pool()?;
    let depth = usize::from(pool.depth());
    let scope = pool.pool_scope(d.program.as_array());
    let mut entropy = [0u8; 32];
    OsRng.fill_bytes(&mut entropy);
    let mut sk = [0u8; 32];
    OsRng.fill_bytes(&mut sk);
    let guard = keccak256_parts(&[b"DREGGFI/JOURNEYS/GUARD/v1", &sk]);
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    let salt = |tag: u8| -> [u8; 24] {
        let mut s = [0u8; 24];
        OsRng.fill_bytes(&mut s);
        s[0] = tag;
        s
    };
    let mut report = serde_json::Map::new();

    // 1. Deposit.
    let note = DrgPool5Note::standard(d.usdc.to_bytes(), 3_000_000, owner, salt(1));
    let (leaves, liability, vault_bal) = (pool.next_leaf_index(), d.liability()?, d.balance(&token_vault)?);
    report.insert("deposit".into(), json!(d.deposit(note, &relayer_tok)?));
    let pool = d.pool()?;
    ensure(pool.next_leaf_index() == leaves + 1, "one leaf appended")?;
    ensure(d.liability()? == liability + 3_000_000, "USDC liability +3,000,000")?;
    ensure(d.balance(&token_vault)? == vault_bal + 3_000_000, "USDC vault +3,000,000")?;
    let (idx, path) = last_leaf_opening(&pool, &note.commitment())?;

    // 2. JoinSplit with a public withdrawal and the relay's fee.
    let recipient = Keypair::new().pubkey();
    let recipient_tok = derive_ata(&recipient, &d.usdc, &d.token_program);
    let mut setup = missing_ata_ixs(&d.rpc, &relayer_pk, &d.usdc, &d.token_program, &[recipient])
        .map_err(|e| e.to_string())?;
    if !setup.is_empty() {
        setup.insert(0, ix_compute_unit_limit(200_000));
        d.send(&setup, "recipient token account")?;
    }
    // Both outputs go to a fresh wallet, and their discovery frames are sealed to it the way a
    // wallet seals a send (DRGJSM03 v3 pair), so a relay rebuilding from the logs can place them.
    let wallet = DreggFiClientWallet::from_os_prf(None).map_err(|e| format!("wallet: {e:?}"))?;
    let outs = [
        DrgPool5Note::standard(d.usdc.to_bytes(), 2_000_000, wallet.owner_root(), salt(2)),
        DrgPool5Note::standard(d.usdc.to_bytes(), 400_000, wallet.owner_root(), salt(3)),
    ];
    let frames: Vec<Vec<u8>> = (0..2u8)
        .map(|slot| seal_dreggfi_joinsplit_memo(&wallet.descriptor(), &scope, &outs, TREE_POOL5_L1, slot))
        .collect::<Result<_, _>>()
        .map_err(|e| format!("discovery frames: {e:?}"))?;
    let frame_refs: Vec<&[u8]> = frames.iter().map(Vec::as_slice).collect();
    let memo_hash = pool5_joinsplit_memo_hash(&frame_refs);
    let wit = Pool5JoinSplitWitness {
        depth,
        pool_root: pool.current_root(),
        pool_scope: scope,
        tx_asset_id: d.usdc.to_bytes(),
        inputs: [
            Pool5JoinSplitInput {
                is_dummy: false,
                sk_spend: sk,
                guardian_policy_root: guard,
                note,
                leaf_idx: u64::from(idx),
                path,
                bus_salt: entropy,
            },
            Pool5JoinSplitInput::dummy_from_os(depth, sk, guard, d.usdc.to_bytes())
                .map_err(|e| format!("dummy input: {e:?}"))?,
        ],
        out_note0: outs[0],
        out_note1: outs[1],
        relayer_terms: Pool5JoinSplitRelayerTerms {
            recipient: recipient.to_bytes(),
            relayer: relayer_pk.to_bytes(),
            relayer_fee: 100_000,
            public_withdraw_amount: 500_000,
            target_chain_scope: scope,
            memo_hash,
        },
    };
    let (stmt, _, proved) = prove_pool5_joinsplit_sbf_for_pool(&wit, &entropy)?;
    let frames_b64: Vec<String> = frames.iter().map(|f| BASE64.encode(f)).collect();
    report.insert(
        "memo".into(),
        json!(publish_memo_frames(&rpc_url, &d.relayer, &d.program, &d.pool_id, &frames_b64)?),
    );
    let js_vk = Address::from_str(d.cfg.joinsplit_vk_pda.as_deref().ok_or("no JoinSplit key")?)
        .map_err(|e| e.to_string())?;
    let stage = stage_and_crank_proof_devnet(
        &rpc_url, &d.verifier, &d.relayer, &js_vk, Registration::JoinSplit.key().0,
        &proved.statements_root, ZK_RECEIPT_TIER, &proved.proof_bytes, "journeys_joinsplit",
    )?;
    let js_args = ExecutePool5JoinSplitArgs::from_public(&stmt, memo_hash, d.cfg.usdc.decimals);
    let (liability, vault_bal, relay_bal) = (d.liability()?, d.balance(&token_vault)?, d.balance(&relayer_tok)?);
    let mut expected = pool.clone();
    expected.insert_leaf(stmt.cm_out0).map_err(|e| format!("{e:?}"))?;
    expected.insert_leaf(stmt.cm_out1).map_err(|e| format!("{e:?}"))?;
    let ix = ix_execute_pool5_joinsplit(
        &d.program, &relayer_pk, &d.verifier, &stage, &d.pool_id, &recipient, &js_args,
        Some(JoinSplitSplAccounts { recipient_tok: &recipient_tok, relayer_tok: &relayer_tok, token_program: &d.token_program }),
    );
    report.insert("joinsplit".into(), json!(d.send(&[ix_compute_unit_limit(500_000), ix], "JoinSplit (103)")?));
    ensure(d.balance(&recipient_tok)? == 500_000, "recipient holds 500,000")?;
    ensure(d.balance(&relayer_tok)? == relay_bal + 100_000, "relay fee 100,000")?;
    ensure(d.balance(&token_vault)? == vault_bal - 600_000, "USDC vault -600,000")?;
    ensure(d.liability()? == liability - 600_000, "USDC liability -600,000")?;
    ensure(d.pool()?.current_root() == expected.current_root(), "both outputs appended")?;
    for nf in [stmt.nf0, stmt.nf1] {
        ensure(d.rpc.get_account_data(&pool5_nullifier_pda(&d.program, &d.pool_id, &nf).0)
            .map_err(|e| e.to_string())?.is_some(), "nullifier marker created")?;
    }

    // 3. PayWord: a channel deposited and closed at five ticks.
    let mut payee_sk = [0u8; 32];
    OsRng.fill_bytes(&mut payee_sk);
    let payee_guard = keccak256_parts(&[b"DREGGFI/JOURNEYS/PAYEE/v1", &payee_sk]);
    let payee = Keypair::new().pubkey();
    let payee_tok = derive_ata(&payee, &d.usdc, &d.token_program);
    let expiry = d.rpc.get_slot().map_err(|e| e.to_string())? + 100_000;
    let mut seed = [0u8; 32];
    OsRng.fill_bytes(&mut seed);
    let mut payer = ShieldedPayWordPayer::new(
        seed, scope, 12, 1_000, expiry, pool5_owner_root(&pool5_pk_prf(&payee_sk), &payee_guard), owner,
    )
    .map_err(|e| format!("{e:?}"))?;
    let terms = *payer.terms();
    let mut checker = ShieldedPayWordVerifier::new(terms, scope, 16).map_err(|e| format!("{e:?}"))?;
    for t in 1..=5 {
        let tick = payer.issue_tick(t).map_err(|e| format!("{e:?}"))?.to_wire_bytes();
        checker.verify_wire_tick(&tick).map_err(|e| format!("{e:?}"))?;
    }
    let mut chan_secret = [0u8; 32];
    OsRng.fill_bytes(&mut chan_secret);
    let salt_in = salt(4);
    let channel = terms.channel_note(d.usdc.to_bytes(), 12_000, &chan_secret, salt_in);
    report.insert("payword_deposit".into(), json!(d.deposit(channel, &relayer_tok)?));
    let pool = d.pool()?;
    let (idx, path) = last_leaf_opening(&pool, &channel.commitment())?;
    let memo = keccak256_parts(&[b"DREGGFI/JOURNEYS/PAYWORD/v1", &chan_secret]);
    let settle = Pool5PayWordSettleWitness {
        depth,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: pool.current_root(),
        pool_scope: scope,
        asset_id: d.usdc.to_bytes(),
        deposit_amt: 12_000,
        salt_in,
        leaf_idx: u64::from(idx),
        chan_secret,
        terms,
        path,
        k: 5,
        tick_preimage: checker.current_voucher().preimage,
        payee_salt: salt(5),
        auth_sk: payee_sk,
        auth_guardian_policy_root: payee_guard,
        binding: pool5_payword_binding(
            d.program.as_array(), &d.pool_id, &scope, expiry, PAYWORD_SETTLE_MODE_TICKS,
            payee.as_array(), payee_tok.as_array(), &memo,
        ),
    };
    let (pw, pw_proof) = dreggference_sdk::pool_tab::payword::prove_sbf(&settle, SolanaSecurityTier::Everyday80)
        .map_err(|e| format!("PayWord proof: {e:?}"))?;
    let pw_vk = Address::from_str(d.cfg.payword_vk_pda.as_deref().ok_or("no PayWord key")?)
        .map_err(|e| e.to_string())?;
    let stage = stage_and_crank_proof_devnet(
        &rpc_url, &d.verifier, &d.relayer, &pw_vk, Registration::PayWord.key().0,
        &pw_proof.statements_root, ZK_RECEIPT_TIER, &pw_proof.proof_bytes, "journeys_payword",
    )?;
    let (leaves, liability) = (pool.next_leaf_index(), d.liability()?);
    let ix = ix_settle_or_refund_pool5_payword(
        &d.program, &relayer_pk, &d.verifier, &stage, &d.pool_id, &payee,
        &SettleOrRefundPool5PayWordArgs {
            pool_root: pw.pool_root,
            nullifier: pw.nf,
            payee_proceeds_cm: pw.payee_proceeds_cm,
            payer_refund_cm: pw.payer_refund_cm,
            expiry_slot: expiry,
            settle_mode: PAYWORD_SETTLE_MODE_TICKS,
            memo_hash: memo,
        },
        Some(&payee_tok),
    );
    report.insert("payword".into(), json!(d.send(&[ix_compute_unit_limit(500_000), ix], "PayWord close (102)")?));
    ensure(d.pool()?.next_leaf_index() > leaves, "proceeds and refund notes appended")?;
    ensure(d.liability()? == liability, "value stays in the pool")?;
    ensure(d.rpc.get_account_data(&pool5_nullifier_pda(&d.program, &d.pool_id, &pw.nf).0)
        .map_err(|e| e.to_string())?.is_some(), "channel nullifier marker created")?;

    let body = serde_json::to_vec_pretty(&Value::Object(report)).map_err(|e| e.to_string())?;
    if let Some(out) = flag_val(args, "--out") {
        fs::write(&out, &body).map_err(|e| format!("{out}: {e}"))?;
    }
    println!("{}", String::from_utf8_lossy(&body));
    Ok(())
}

fn prove_pool5_joinsplit_sbf_for_pool(
    wit: &Pool5JoinSplitWitness,
    entropy: &[u8; 32],
) -> Result<(Pool5JoinSplitPublic, [DrgPool5Note; 2], dsig_solana_wire::prover::ProvedSlab), String> {
    dreggference_wire::pool5_joinsplit::prove_pool5_joinsplit_sbf(
        wit, dreggference_wire::pool5_joinsplit::POOL5_JOINSPLIT_SOLANA_FORM, SolanaSecurityTier::Everyday80, entropy,
    )
    .map_err(|e| format!("JoinSplit proof: {e:?}"))
}

/// `dreggfi-devnetd rebuild --state-dir RELAY_STATE --out FILE`: what a relay starting on an empty
/// ledger with this deployment's config.json reconstructs from the cluster alone. The same
/// recovery the relay runs at startup (`native_history::recover`) reads the pool's append and
/// nullifier logs and publications, replays them, and must reach the pool's own leaf count and
/// root; nothing from the existing relay's ledger is read. The output lists the leaf
/// commitments in pool order, from which any leaf's opening follows.
pub(super) fn rebuild(args: &[String]) -> Result<(), String> {
    let state_dir = PathBuf::from(flag_val(args, "--state-dir").ok_or("missing --state-dir")?);
    let out = PathBuf::from(flag_val(args, "--out").ok_or("missing --out")?);
    let cfg: DevnetConfig = serde_json::from_slice(
        &fs::read(state_dir.join("config.json")).map_err(|e| format!("{}: {e}", state_dir.display()))?,
    )
    .map_err(|e| e.to_string())?;
    let (rpc, _) = assert_strictly_devnet(&cfg.rpc_url)?;
    let pool = Pool5State::load(load_checked_pool(&rpc, &cfg)?).ok_or("pool does not parse")?;
    let ledger = native_history::recover(&cfg, &cfg.rpc_url, &PersistedLedger::default(), &pool)?
        .unwrap_or_default();
    let (tree, _, _) = replay_leaf_entries(&cfg, &ledger.leaves)?;
    check_pool5_mirror_parity(&pool, &tree)?;
    let body = json!({
        "leaves": tree.len(), "root": hex_encode(&tree.root()),
        "pool_leaves": pool.next_leaf_index(), "pool_root": hex_encode(&pool.current_root()),
        "commitments": ledger.leaves.iter().map(|l| l.note_cm_hex.clone()).collect::<Vec<_>>(),
    });
    fs::write(&out, serde_json::to_vec_pretty(&body).unwrap()).map_err(|e| format!("{}: {e}", out.display()))?;
    println!("{body}");
    Ok(())
}
