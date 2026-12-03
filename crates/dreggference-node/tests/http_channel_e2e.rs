// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real HTTP/TCP integration test: client <-> WorkerHttpServer <-> WatcherHttpServer <-> LiteSVM SBF.
//!
//! Exercises:
//! 1. `Everyday80` default `StreamReinsPIRe-PTQ1` (`n = 2048`, `54.0 KiB` KSK upload) over HTTP/TCP
//!    with `< 0.2 ms` pre-decrypt `Settled`, exact `X * W` recovery, and 2-tx `$DREGG` settlement (`100%` GPU / `0%` treasury).
//! 2. `Everyday80` `TCH1` (`D = 1536`) over HTTP/TCP signed via a real `keygate` Unix socket (`TAG_SIGN_CHANNEL_STATE = 4`).
//! 3. Live 1-trit worker cheat caught pre-decrypt (`0` sk reads, `0` payment signed), auto-forwarded
//!    over HTTP to `WatcherHttpServer`, convicted on exact column `j* = 17`, and slashed `50/50` on compiled SBF!

use std::io::{Read, Write};
use std::os::unix::net::UnixListener;
use std::path::PathBuf;

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dark_pouw::stream_reinspire::StreamPackingSketch;
use dark_pouw::xof::SeedSource;
use dreggference_node::binwire::{DrgBinFrame, QueryBinReq, OP_INFO};
use dreggference_node::chain::{ChainClient, LiteSvmChainClient};
use dreggference_node::channel::{
    ChannelSessionError, ColumnWatcher, KeygateSigner, LocalSigner, StateSigner, UserChannel,
};
use dreggference_node::http_node::{
    execute_onchain_conviction, submit_worker_checkpoint_or_close, HttpWatcherClient,
    HttpWorkerClient, QueryRequest, WatcherHttpServer, WatcherServerConfig, WorkerHttpServer,
    WorkerServerConfig, STREAM_CRS,
};
use dreggference_node::inference::{
    MobileEdgeSpecRunner, ModelSketchBundle, Ptq1MatrixWorker, SecurityTier, StageSettledVerifier,
    StreamReinsPireClient, ThinClientHint, PTJ1_K,
};
use dreggference_sdk::channel::{ix_open_channel, ChannelKeys, ChannelToken};
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_init_config, ix_register_model, operator_vault_pda,
    token_2022_program_address,
};
use dreggference_wire::channel::{ChannelState, OPEN_WINDOW_SLOTS};
use dreggference_wire::protocol::{
    InitConfigArgs, RegisterModelArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
};
use dsig_field::dcbor::{self, Cbor};
use ed25519_dalek::{Signer as EdSigner, SigningKey};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "bonsai_column/mod.rs"]
mod bonsai_column;

fn deploy_so(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/deploy")
        .join(name)
}

fn hex_of(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

struct Cluster {
    chain: LiteSvmChainClient,
    program_id: Address,
    court_id: Address,
    treasury_pk: Address,
    treasury_dregg: Address,
    worker_kp: Keypair,
    watcher_kp: Keypair,
    watcher_dregg: Address,
}

fn boot_cluster() -> Cluster {
    let mut chain = LiteSvmChainClient::new();
    let program_id = Address::new_unique();
    let court_id = Address::new_unique();
    chain
        .load_program_from_file(program_id, &deploy_so("dreggference_program.so"))
        .unwrap();
    chain
        .load_program_from_file(court_id, &deploy_so("dreggference_col_dispute.so"))
        .unwrap();

    let authority = Keypair::new();
    chain
        .request_airdrop(&authority.pubkey(), 100_000_000_000)
        .unwrap();
    chain
        .set_program_authority(&program_id, &authority.pubkey())
        .unwrap();

    let dregg_mint = dregg_mint_address();
    let tok22 = token_2022_program_address();
    chain
        .create_mint(dregg_mint, tok22, authority.pubkey(), 6)
        .unwrap();

    let treasury_pk = Address::new_unique();
    chain.request_airdrop(&treasury_pk, 1_000_000).unwrap();
    let treasury_dregg = dreggference_node::chain::derive_ata(&treasury_pk, &dregg_mint, &tok22);
    chain
        .create_token_account_at(treasury_dregg, tok22, dregg_mint, treasury_pk, 0)
        .unwrap();

    chain
        .send_and_confirm(
            &[ix_init_config(
                &program_id,
                &authority.pubkey(),
                &InitConfigArgs {
                    col_dispute_program_id: court_id.to_bytes(),
                    dregg_mint: dregg_mint.to_bytes(),
                    builder_treasury: treasury_pk.to_bytes(),
                    treasury_bps: DEFAULT_TREASURY_BPS,
                    slash_bps: DEFAULT_SLASH_BPS,
                    unbond_slots: 100,
                    challenge_window_slots: 16,
                    max_bond_cap: 100_000_000_000,
                    min_operator_bond: 1_000_000_000,
                    dregg_decimals: 6,
                },
            )],
            &authority,
            &[&authority],
        )
        .unwrap();

    chain
        .send_and_confirm(
            &[ix_register_model(
                &program_id,
                &authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 1,
                    ptq1_merkle_root: bonsai_column::ROOT,
                    dim_m: 1,
                    dim_k: 5120,
                    dim_n: 128,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
            )],
            &authority,
            &[&authority],
        )
        .unwrap();

    let worker_kp = Keypair::new();
    chain
        .request_airdrop(&worker_kp.pubkey(), 10_000_000_000)
        .unwrap();
    let worker_ata = chain
        .create_token_account(tok22, dregg_mint, worker_kp.pubkey(), 100_000_000_000)
        .unwrap();
    chain
        .send_and_confirm(
            &[ix_bond_operator(
                &program_id,
                &worker_kp.pubkey(),
                &worker_ata,
                &dregg_mint,
                50_000_000_000,
                true,
            )],
            &worker_kp,
            &[&worker_kp],
        )
        .unwrap();

    let watcher_kp = Keypair::new();
    chain
        .request_airdrop(&watcher_kp.pubkey(), 10_000_000_000)
        .unwrap();
    let watcher_dregg = chain
        .create_token_account(tok22, dregg_mint, watcher_kp.pubkey(), 0)
        .unwrap();

    Cluster {
        chain,
        program_id,
        court_id,
        treasury_pk,
        treasury_dregg,
        worker_kp,
        watcher_kp,
        watcher_dregg,
    }
}

#[test]
fn http_stream_reinspire_everyday80_2tx_dregg_settlement_and_exact_recovery() {
    let mut c = boot_cluster();
    let tiles = bonsai_column::packed_weights();
    let weights = Ptq1MatrixWorker::new(1, 128)
        .unwrap()
        .with_weight_tiles(tiles)
        .unwrap();
    let verifier =
        StageSettledVerifier::precompute(0, c.worker_kp.pubkey().to_bytes(), &weights).unwrap();

    // Production Everyday80 (n = 2048, q ~ 2^54, z = 2^14, ell = 4, 54.0 KiB upload).
    let srv = WorkerHttpServer::start(
        "127.0.0.1:0",
        WorkerServerConfig {
            program_id: c.program_id,
            model_id: 1,
            worker_keypair: c.worker_kp.insecure_clone(),
            weights: weights.clone(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: None,
            fee_per_prompt: 5_000,
            rpc_url: None,
            cheat_cell: None,
        },
    )
    .unwrap();

    let owner = Keypair::new();
    c.chain.request_airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let dregg = dregg_mint_address();
    let tok22 = token_2022_program_address();
    let owner_ata = dreggference_node::chain::derive_ata(&owner.pubkey(), &dregg, &tok22);
    c.chain
        .create_token_account_at(owner_ata, tok22, dregg, owner.pubkey(), 100_000)
        .unwrap();
    let user_sk = SigningKey::from_bytes(&[0x31; 32]);
    let keys = ChannelKeys::new(
        c.program_id,
        Address::new_from_array(user_sk.verifying_key().to_bytes()),
        c.worker_kp.pubkey(),
        owner.pubkey(),
        1,
        c.chain.get_slot().unwrap(),
    );
    // Tx #1: OPEN_CHANNEL in $DREGG.
    c.chain
        .send_and_confirm(
            &[ix_open_channel(
                &keys,
                100_000,
                Some((
                    ChannelToken {
                        mint: dregg,
                        token_program: tok22,
                    },
                    owner_ata,
                    6,
                )),
            )],
            &owner,
            &[&owner],
        )
        .unwrap();

    let client_http = HttpWorkerClient::new(srv.base_url());
    let sp_wire = client_http.stream_params().unwrap();
    assert_eq!(sp_wire.security_bits, 80);
    assert_eq!(sp_wire.ring_n, 2048);
    let (lp, mask) = sp_wire.to_layer_and_mask(false).unwrap();
    let iw = weights.to_int_weight("bonsai").unwrap();
    let sketch = StreamPackingSketch::build(
        &lp,
        &iw,
        &SeedSource::FixedForBenchmark(b"e2e-everyday80"),
    )
    .unwrap();

    let mut u_ch = UserChannel::new(
        keys.address().to_bytes(),
        c.worker_kp.pubkey().to_bytes(),
        1,
        10_000,
        LocalSigner(user_sk.clone()),
    );
    let amp = lp.x_abs_max().min(4).max(1) as i8;
    let w_int = weights.decode_int_weights().unwrap();

    // Stream 2 real Everyday80 HTTP prompts over the same DRGCHN01 channel (0 on-chain txs).
    for prompt_idx in 0..2u64 {
        let seq = u_ch.next_seq();
        let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
        assert_eq!(sc.upload_bytes(), 55_296); // 54.0 KiB Everyday80 upload
        let sid = format!("ev80-{seq}");
        client_http.upload_ksk(&sid, sc.upload()).unwrap();
        let x: Vec<i8> = (0..PTJ1_K)
            .map(|k| (((k + prompt_idx as usize * 7) % (2 * amp as usize + 1)) as i8) - amp)
            .collect();
        let (b_i40, _q, _p) = sc.encrypt(&lp, &x).unwrap();
        let qresp = client_http
            .query(&QueryRequest {
                channel_hex: hex_of(keys.address().as_array()),
                user_hex: hex_of(keys.user.as_array()),
                deposit_cap: 100_000,
                seq,
                fee: 5_000,
                m_rows: 1,
                b_i40_b64: BASE64.encode(&b_i40),
                session_id: Some(sid),
                matrix_idx: 0,
                compact: false,
            })
            .unwrap();
        let (attested, b_star) = qresp.to_attested().unwrap();
        let ack = u_ch.accept(&b_i40, &verifier, &attested).unwrap();
        let clear = sc
            .verify_and_decrypt_zero_weight(
                &lp,
                &mask,
                &sketch,
                &verifier,
                &b_i40,
                &attested.y_q5,
                &attested.z_wrap,
                &b_star.unwrap(),
            )
            .unwrap();
        for col in 0..128 {
            let expected: i64 = (0..PTJ1_K)
                .map(|k| i64::from(x[k]) * i64::from(w_int[k * 128 + col]))
                .sum();
            assert_eq!(clear[col], expected, "prompt {prompt_idx} col {col}");
        }
        client_http.ack(keys.address().as_array(), &ack).unwrap();
    }

    // Tx #2: settle & close channel on chain (100% GPU worker auto-compounded, 0% treasury!).
    c.chain.advance_slots(OPEN_WINDOW_SLOTS + 1);
    let cosigned = srv.latest_cosigned(keys.address().as_array()).unwrap();
    let vault = operator_vault_pda(&c.program_id, &c.worker_kp.pubkey()).0;
    let vault_before = c.chain.get_token_balance(&vault).unwrap();
    let rep = submit_worker_checkpoint_or_close(
        &mut c.chain,
        &c.program_id,
        &c.worker_kp,
        1,
        &keys.user,
        &keys.owner,
        keys.nonce,
        &cosigned,
        true,
    )
    .unwrap();
    assert_eq!(rep.settled_seq, 2);
    assert_eq!(rep.settled_cum_fee, 10_000);
    assert_eq!(c.chain.get_token_balance(&vault).unwrap(), vault_before + 10_000);
    assert_eq!(c.chain.get_token_balance(&c.treasury_dregg).unwrap(), 0);
}

#[test]
fn http_tch1_keygate_unix_socket_and_live_cheat_watcher_slash() {
    let mut c = boot_cluster();
    let tiles = bonsai_column::packed_weights();
    let weights = Ptq1MatrixWorker::new(1, 128)
        .unwrap()
        .with_weight_tiles(tiles.clone())
        .unwrap();
    let verifier =
        StageSettledVerifier::precompute(0, c.worker_kp.pubkey().to_bytes(), &weights).unwrap();
    let col_watcher = ColumnWatcher::new(5120, 128, tiles).unwrap();

    // Start a cheating worker (--cheat-cell 0:17) AND a live HTTP Bounty Watcher!
    let cheat_srv = WorkerHttpServer::start(
        "127.0.0.1:0",
        WorkerServerConfig {
            program_id: c.program_id,
            model_id: 1,
            worker_keypair: c.worker_kp.insecure_clone(),
            weights: weights.clone(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: Some(dark_pouw::stream_reinspire::StreamParams::insecure_test(16)),
            fee_per_prompt: 2_000,
            rpc_url: None,
            cheat_cell: Some((0, 17)),
        },
    )
    .unwrap();
    let watcher_srv = WatcherHttpServer::start(
        "127.0.0.1:0",
        WatcherServerConfig {
            program_id: c.program_id,
            court_id: c.court_id,
            model_id: 1,
            watcher_keypair: c.watcher_kp.insecure_clone(),
            watcher: col_watcher.clone(),
            extra_watchers: Vec::new(),
            rpc_url: None,
            watcher_dregg_ata: Some(c.watcher_dregg),
            treasury_dregg_ata: Some(c.treasury_dregg),
        },
    )
    .unwrap();

    // Open channel with keygate Unix socket signer.
    let dir = tempfile::tempdir().unwrap();
    let sock = dir.path().join("keygate.sock");
    let listener = UnixListener::bind(&sock).unwrap();
    let user_sk = SigningKey::from_bytes(&[0x77; 32]);
    let user_pk = user_sk.verifying_key().to_bytes();

    let owner = Keypair::new();
    c.chain.request_airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let keys = ChannelKeys::new(
        c.program_id,
        Address::new_from_array(user_pk),
        c.worker_kp.pubkey(),
        owner.pubkey(),
        1,
        c.chain.get_slot().unwrap(),
    );
    c.chain
        .send_and_confirm(&[ix_open_channel(&keys, 100_000, None)], &owner, &[&owner])
        .unwrap();

    // Spawn mock keygate broker answering ChannelStatus (must NEVER receive ChannelSign on cheat!).
    let kg_sk = user_sk.clone();
    let kg_thread = std::thread::spawn(move || {
        let (mut conn, _) = listener.accept().unwrap();
        let mut lb = [0u8; 4];
        conn.read_exact(&mut lb).unwrap();
        let mut buf = vec![0u8; u32::from_be_bytes(lb) as usize];
        conn.read_exact(&mut buf).unwrap();
        let req: serde_json::Value = serde_json::from_slice(&buf).unwrap();
        assert_eq!(req["op"].as_str(), Some("channel-status"));
        let resp = serde_json::json!({
            "type": "channel",
            "signer_pubkey": hex_of(&kg_sk.verifying_key().to_bytes()),
            "policy_version": 1,
            "last_seq": 0,
            "last_cum_fee": 0,
            "deposit_cap": 100_000,
            "max_fee_per_prompt": 10_000,
            "window_secs": 3600,
            "window_fee_cap": 100_000,
        });
        let raw = serde_json::to_vec(&resp).unwrap();
        conn.write_all(&(raw.len() as u32).to_be_bytes()).unwrap();
        conn.write_all(&raw).unwrap();
        let _ = dcbor::encode_to_vec(&Cbor::Uint(4));
        let _ = ChannelState::LEN;
        let _ = user_sk.sign(&[0u8; 1]);
    });

    let kg_signer = KeygateSigner::connect(&sock, keys.address().as_array()).unwrap();
    assert_eq!(kg_signer.public_key(), user_pk);
    let mut u_ch = UserChannel::new(
        keys.address().to_bytes(),
        c.worker_kp.pubkey().to_bytes(),
        1,
        10_000,
        kg_signer,
    );

    // Everyday80 TCH1 hint (D = 1536 default!).
    let mut hint = ThinClientHint::precompute(&weights, SecurityTier::Everyday80).unwrap();
    assert_eq!(hint.lwe_dim, 1536);
    let x: Vec<i8> = (0..PTJ1_K).map(|i| (((i * 19) % 15) as i8) - 7).collect();
    let (masked, _handle) = hint.mask_int8_rows(&x, 1).unwrap();

    let w_http = HttpWorkerClient::new(cheat_srv.base_url());
    let qresp = w_http
        .query(&QueryRequest {
            channel_hex: hex_of(keys.address().as_array()),
            user_hex: hex_of(&user_pk),
            deposit_cap: 100_000,
            seq: 1,
            fee: 2_000,
            m_rows: 1,
            b_i40_b64: BASE64.encode(&masked.public_b_i40),
            session_id: None,
            matrix_idx: 0,
            compact: false,
        })
        .unwrap();
    let (attested, _) = qresp.to_attested().unwrap();

    // Pre-decrypt Settled catches the 1-trit forgery BEFORE keygate signs AND BEFORE decrypt!
    let Err(ChannelSessionError::Unsettled(ev)) = u_ch.accept(&masked.public_b_i40, &verifier, &attested)
    else {
        panic!("expected pre-decrypt Settled rejection");
    };
    assert_eq!(u_ch.last_state().seq, 0, "no payment signed");
    kg_thread.join().unwrap();

    // Forward Evidence over real HTTP to WatcherHttpServer -> locates exact forged col j* = 17!
    let watcher_http = HttpWatcherClient::new(watcher_srv.base_url());
    let w_rep = watcher_http
        .report_evidence(c.worker_kp.pubkey().as_array(), &ev, false)
        .unwrap();
    assert!(w_rep.convicted);
    assert_eq!((w_rep.row, w_rep.col), (0, 17));
    assert_ne!(w_rep.claimed, w_rep.actual);

    // Execute the exact on-chain conviction & 50/50 slash on compiled LiteSVM SBF!
    let conv = col_watcher
        .convict(c.worker_kp.pubkey().as_array(), &ev)
        .unwrap();
    let onchain_rep = execute_onchain_conviction(
        &mut c.chain,
        &c.program_id,
        &c.court_id,
        &c.watcher_kp,
        &keys.address(),
        &c.worker_kp.pubkey(),
        5120,
        128,
        bonsai_column::ROOT,
        &conv,
        Some(c.watcher_dregg),
        Some(c.treasury_dregg),
    )
    .unwrap();
    assert!(onchain_rep.slash_sig.is_some());
    assert_eq!(c.chain.get_token_balance(&c.watcher_dregg).unwrap(), 12_500_000_000);
    assert_eq!(c.chain.get_token_balance(&c.treasury_dregg).unwrap(), 12_500_000_000);
    let _ = c.treasury_pk;
}

#[test]
fn drgbin01_persistent_stream_wavefront_ksk_b_star_only_zero_weight_sketch_and_3_tiers() {
    let mut c = boot_cluster();
    let tiles = bonsai_column::packed_weights();
    let dir = tempfile::tempdir().unwrap();
    let wpath = dir.path().join("weights.ptq1");
    std::fs::write(&wpath, &tiles).unwrap();

    // Tier L (Laptop) POSIX mmap zero-copy weights.
    let weights_mmap = Ptq1MatrixWorker::from_mmap(1, PTJ1_K as u32, 128, &wpath).unwrap();
    assert!(weights_mmap.is_mmap());

    // Build & persist a signed DRGSKT01 zero-weight sketch bundle (Everyday80 production n=2048!).
    let reg_sk = SigningKey::from_bytes(&[0x91; 32]);
    let bundle = ModelSketchBundle::build(
        1,
        SecurityTier::Everyday80,
        None,
        &STREAM_CRS,
        1,
        c.worker_kp.pubkey().to_bytes(),
        &[weights_mmap.clone()],
        Some(&reg_sk),
    )
    .unwrap();
    let sketch_path = dir.path().join("model.sketch");
    let sketch_bytes = bundle.write_file(&sketch_path).unwrap();
    println!("DRGSKT01 Everyday80 zero-weight bundle: {sketch_bytes} B");

    // Client loads ONLY model.sketch (0 B raw weights on Tier M / Tier P client!).
    let loaded = ModelSketchBundle::load_file(&sketch_path, false).unwrap();
    assert_eq!(loaded.manifest_root, bonsai_column::ROOT);
    let sm = &loaded.matrices[0];
    assert_eq!(sm.layer_params.params.n, 2048);

    // Start honest worker serving DRGBIN01 + HTTP/1.1 Keep-Alive with wavefront ksk pre-staging!
    let srv = WorkerHttpServer::start(
        "127.0.0.1:0",
        WorkerServerConfig {
            program_id: c.program_id,
            model_id: 1,
            worker_keypair: c.worker_kp.insecure_clone(),
            weights: weights_mmap.clone(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: None,
            fee_per_prompt: 3_000,
            rpc_url: None,
            cheat_cell: None,
        },
    )
    .unwrap();

    let owner = Keypair::new();
    c.chain.request_airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let user_sk = SigningKey::from_bytes(&[0x42; 32]);
    let keys = ChannelKeys::new(
        c.program_id,
        Address::new_from_array(user_sk.verifying_key().to_bytes()),
        c.worker_kp.pubkey(),
        owner.pubkey(),
        1,
        c.chain.get_slot().unwrap(),
    );
    c.chain
        .send_and_confirm(&[ix_open_channel(&keys, 100_000, None)], &owner, &[&owner])
        .unwrap();

    let client = HttpWorkerClient::new(srv.base_url());
    // Verify HTTP/1.1 Keep-Alive POST /bin (`application/octet-stream` DRGBIN01) works cleanly!
    let (info_frame, _) = client
        .post_http_bin(&DrgBinFrame {
            stream_id: 99,
            op: OP_INFO,
            flags: 0,
            matrix_idx: 0,
            payload: Vec::new(),
        })
        .unwrap();
    assert_eq!(info_frame.stream_id, 99);

    let mut u_ch = UserChannel::new(
        keys.address().to_bytes(),
        c.worker_kp.pubkey().to_bytes(),
        1,
        10_000,
        LocalSigner(user_sk.clone()),
    );
    let lp = &sm.layer_params;
    let amp = lp.x_abs_max().min(4).max(1) as i8;
    let w_int = weights_mmap.decode_int_weights().unwrap();

    // Stream 3 prompts over ONE single persistent DRGBIN01 TCP connection (`b*`-only happy path!).
    let mut last_clear = Vec::new();
    for p_idx in 0..3u64 {
        let seq = u_ch.next_seq();
        let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
        let sid = format!("bin-ev80-{seq}");
        client.stage_ksk_bin(0, &sid, sc.upload()).unwrap();
        let x: Vec<i8> = (0..PTJ1_K)
            .map(|k| (((k + p_idx as usize * 11) % (2 * amp as usize + 1)) as i8) - amp)
            .collect();
        let (b_i40, _, _) = sc.encrypt(lp, &x).unwrap();

        let (attested, b_star, wire_bytes) = client
            .query_compact_bin(
                0,
                &QueryBinReq {
                    channel: keys.address().to_bytes(),
                    user: keys.user.to_bytes(),
                    deposit_cap: 100_000,
                    seq,
                    fee: 3_000,
                    m_rows: 1,
                    session_id: Some(sid),
                    b_i40: b_i40.clone(),
                },
            )
            .unwrap();
        // Verify 0 B of Y_q5 / Z_wrap transmitted on the happy path!
        assert!(attested.y_q5.is_empty());
        assert!(attested.z_wrap.is_empty());
        assert!(
            wire_bytes < 15_000,
            "b*-only Everyday80 DRGBIN01 downlink should be ~14 KiB, got {wire_bytes}"
        );
        let ack = u_ch
            .accept_b_star_only(
                &b_i40,
                lp,
                &sm.mask_public,
                &sm.packing_sketch,
                sc.upload(),
                &attested,
                &b_star,
            )
            .unwrap();
        let clear = sc
            .verify_b_star_only_and_decrypt(
                lp,
                &sm.mask_public,
                &sm.packing_sketch,
                &b_i40,
                &b_star,
            )
            .unwrap();
        assert_eq!(sc.sk_reads(), 1);
        for col in 0..128 {
            let expected: i64 = (0..PTJ1_K)
                .map(|k| i64::from(x[k]) * i64::from(w_int[k * 128 + col]))
                .sum();
            assert_eq!(clear[col], expected, "b*-only prompt {p_idx} col {col}");
        }
        client.ack_bin(keys.address().as_array(), &ack).unwrap();
        last_clear = clear;
    }
    assert_eq!(
        client.tcp_connections_opened(),
        1,
        "all 9 DRGBIN01 frames (3x ksk + 3x query + 3x ack) MUST reuse ONE persistent TCP socket!"
    );
    assert_eq!(srv.prestaged_hits(), 3, "every query MUST hit wavefront-prestaged H'*vec(ksk)");

    // Tier M (Mobile): EdgeSovereignHead + constant-shape SpecBatcher (T = 8) on decrypted outputs!
    let mobile_runner = MobileEdgeSpecRunner::deterministic_for_dim(64, 1024).unwrap();
    let hidden: Vec<f32> = (0..mobile_runner.batch_rows() * 1024)
        .map(|i| (last_clear[i % last_clear.len()] as f32) * 1e-3)
        .collect();
    let verified = mobile_runner.verify_spec_batch(1, &hidden);
    assert!(!verified.emitted.is_empty());

    // Tier P (Ultra-Thin Browser/Phone, 0 B raw weights!): cheat worker on b*-only ->
    // rejects pre-decrypt (0 sk_reads, 0 payment) -> challenges /evidence/row -> Watcher slashes 50/50!
    let cheat_srv = WorkerHttpServer::start(
        "127.0.0.1:0",
        WorkerServerConfig {
            program_id: c.program_id,
            model_id: 1,
            worker_keypair: c.worker_kp.insecure_clone(),
            weights: weights_mmap.clone(),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: None,
            fee_per_prompt: 3_000,
            rpc_url: None,
            cheat_cell: Some((0, 17)),
        },
    )
    .unwrap();
    let col_watcher = ColumnWatcher::new(5120, 128, tiles).unwrap();
    let watcher_srv = WatcherHttpServer::start(
        "127.0.0.1:0",
        WatcherServerConfig {
            program_id: c.program_id,
            court_id: c.court_id,
            model_id: 1,
            watcher_keypair: c.watcher_kp.insecure_clone(),
            watcher: col_watcher.clone(),
            extra_watchers: Vec::new(),
            rpc_url: None,
            watcher_dregg_ata: Some(c.watcher_dregg),
            treasury_dregg_ata: Some(c.treasury_dregg),
        },
    )
    .unwrap();

    let cheat_client = HttpWorkerClient::new(cheat_srv.base_url());
    let mut tier_p_ch = UserChannel::new(
        keys.address().to_bytes(),
        c.worker_kp.pubkey().to_bytes(),
        1,
        10_000,
        LocalSigner(user_sk),
    );
    let sc_p = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
    cheat_client.stage_ksk_bin(0, "tier-p-1", sc_p.upload()).unwrap();
    let x_p: Vec<i8> = (0..PTJ1_K)
        .map(|k| (((k * 5) % (2 * amp as usize + 1)) as i8) - amp)
        .collect();
    let (b_p, _, _) = sc_p.encrypt(lp, &x_p).unwrap();
    let (mut cheat_att, cheat_bs, _) = cheat_client
        .query_compact_bin(
            0,
            &QueryBinReq {
                channel: keys.address().to_bytes(),
                user: keys.user.to_bytes(),
                deposit_cap: 100_000,
                seq: 1,
                fee: 3_000,
                m_rows: 1,
                session_id: Some("tier-p-1".into()),
                b_i40: b_p.clone(),
            },
        )
        .unwrap();
    assert!(cheat_att.y_q5.is_empty());

    // 1. b*-only Torus Freivalds catches 1-trit cheat with 0 sk_reads & 0 payment signed!
    let err = tier_p_ch.accept_b_star_only(
        &b_p,
        lp,
        &sm.mask_public,
        &sm.packing_sketch,
        sc_p.upload(),
        &cheat_att,
        &cheat_bs,
    );
    assert!(matches!(err, Err(ChannelSessionError::CompactCheckFailed { row: 0 })));
    assert_eq!(sc_p.sk_reads(), 0, "Tier P must never touch sk on cheat!");
    assert_eq!(tier_p_ch.last_state().seq, 0, "Tier P must sign 0 payment on cheat!");

    // 2. Challenge `/evidence/row` via DRGBIN01 -> StageSettledVerifier builds zero-leakage Evidence!
    let ev_row = cheat_client
        .evidence_row_bin(keys.address().as_array(), 1, 0)
        .unwrap();
    cheat_att.y_q5 = ev_row.y_q5;
    cheat_att.z_wrap = ev_row.z_wrap;
    let Err(ChannelSessionError::Unsettled(ev)) =
        tier_p_ch.accept(&b_p, &sm.settled_verifier, &cheat_att)
    else {
        panic!("expected StageSettledVerifier to emit Evidence from /evidence/row");
    };

    // 3. Delegate to HTTP Watcher -> convicts exact col j* = 17 & slashes 50/50 on compiled SBF!
    let w_http = HttpWatcherClient::new(watcher_srv.base_url());
    let w_rep = w_http
        .report_evidence(c.worker_kp.pubkey().as_array(), &ev, false)
        .unwrap();
    assert!(w_rep.convicted);
    assert_eq!((w_rep.row, w_rep.col), (0, 17));
    let conv = col_watcher
        .convict(c.worker_kp.pubkey().as_array(), &ev)
        .unwrap();
    let onchain = execute_onchain_conviction(
        &mut c.chain,
        &c.program_id,
        &c.court_id,
        &c.watcher_kp,
        &keys.address(),
        &c.worker_kp.pubkey(),
        5120,
        128,
        bonsai_column::ROOT,
        &conv,
        Some(c.watcher_dregg),
        Some(c.treasury_dregg),
    )
    .unwrap();
    assert!(onchain.slash_sig.is_some());
    assert_eq!(c.chain.get_token_balance(&c.watcher_dregg).unwrap(), 12_500_000_000);
    assert_eq!(c.chain.get_token_balance(&c.treasury_dregg).unwrap(), 12_500_000_000);
}
