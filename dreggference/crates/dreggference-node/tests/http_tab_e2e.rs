// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real HTTP/TCP integration test: client <-> WorkerHttpServer <-> LiteSVM SBF.
//!
//! Exercises:
//! 1. `Everyday80` default `StreamReinsPIRe-PTQ1` (`n = 2048`, `54.0 KiB` KSK upload) over HTTP/TCP
//!    with the pre-decrypt direct relation check, exact `X * W` recovery, `DTIK0001` tick payment
//!    from a Token-2022 `$DREGG` `DRGTAB01` escrow, and the worker's on-chain voucher claim.
//! 2. Persistent `DRGBIN01` stream with wavefront KSK pre-staging, `b*`-only downlink, a zero-weight
//!    `DRGSKT04` direct sketch, and a `b*` cheat rejected pre-decrypt (`0` sk reads, `0` ticks released), paid from a SOL escrow.

use std::path::PathBuf;

use dark_pouw::stream_reinspire::DirectStreamSketch;
use dark_pouw::xof::SeedSource;
use dreggference_node::binwire::{DrgBinFrame, QueryBinReq, SessionSigner, OP_INFO};
use dreggference_node::chain::{ChainClient, LiteSvmChainClient};
use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::channel::{PqTabPayer, PqTabSessionError, PqTabTerms, StreamAnswer};
use dreggference_node::dsketch::{
    build_direct_dsketch_from_ptq1, direct_dsketch_entry_name, retire_entry, DsketchError,
    DsketchReader, SketchMacKey,
};
use dreggference_node::http_node::{
    submit_tab_claim, HttpWorkerClient, WorkerHttpServer, WorkerServerConfig, STREAM_CRS,
};
use dreggference_node::inference::{
    MobileEdgeSpecRunner, Ptq1MatrixWorker, SecurityTier, StreamReinsPireClient, DEFAULT_DIM_K,
};
use dreggference_sdk::ed448_slash::{
    ix_finalize_node_id, ix_register_operator_node_id, ix_step_ed448, node_id_pda, pop_job_pda,
    register_node_id_args,
};
use dreggference_sdk::pq_tab::TabToken;
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_compute_unit_limit, ix_init_config,
    ix_register_stream_model, operator_vault_pda, token_2022_program_address,
};
use dreggference_wire::ed448_slash::{job_state, Ed448Job, OperatorNodeIdentity};
use dreggference_wire::protocol::{
    InitConfigArgs, ProtocolConfig, RegisterModelArgs, RegisterStreamModelArgs, DEFAULT_SLASH_BPS,
    DEFAULT_TREASURY_BPS,
};
use dreggference_wire::tab_escrow::MIN_CLAIM_GRACE_SLOTS;
use ed25519_dalek::SigningKey;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "bonsai_column/mod.rs"]
mod bonsai_column;
#[path = "common/query_key.rs"]
mod query_key;

use query_key::QueryKey;

fn deploy_so(name: &str) -> PathBuf {
    let var = match name {
        "dreggference_program.so" => "DREGG_PROGRAM_SO",
        "dreggference_col_dispute.so" => "DREGG_COL_DISPUTE_SO",
        _ => panic!("no variable for {name}"),
    };
    if let Some(p) = std::env::var_os(var) {
        return PathBuf::from(p);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/deploy")
        .join(name)
}

struct Cluster {
    chain: LiteSvmChainClient,
    program_id: Address,
    treasury_dregg: Address,
    worker_kp: Keypair,
    /// The worker's on-chain `OperatorId`, which every escrow opened to it commits to.
    worker_ed448_id: [u8; 32],
}

/// Ed448 proof-of-possession transactions run past the default 200k CU budget.
const ED448_TX_CU_LIMIT: u32 = 1_400_000;

/// Register `operator`'s Ed448 node identity and crank its proof of possession to acceptance.
fn register_node_id(chain: &mut LiteSvmChainClient, program_id: &Address, operator: &Keypair) -> [u8; 32] {
    let op = operator.pubkey();
    let ed448_sk = Ed448SigningKey::from_seed([0x61; 57]);
    let mldsa44_pk_hash = dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&ed448_sk).pk_hash();
    let args = register_node_id_args(&op, &ed448_sk, [0x62; 56], [0x63; 32], mldsa44_pk_hash);
    let send = |chain: &mut LiteSvmChainClient, ix| {
        chain
            .send_and_confirm(&[ix_compute_unit_limit(ED448_TX_CU_LIMIT), ix], operator, &[operator])
            .unwrap();
    };
    send(chain, ix_register_operator_node_id(program_id, &op, &args));
    let job = pop_job_pda(program_id, &op);
    for _ in 0..64 {
        let state = chain
            .get_account_data(&job)
            .unwrap()
            .and_then(|d| Ed448Job::read_header(&d))
            .expect("proof-of-possession job")
            .state;
        if state != job_state::RUNNING {
            assert_eq!(state, job_state::ACCEPTED);
            break;
        }
        send(chain, ix_step_ed448(program_id, &op, &job, None));
    }
    send(chain, ix_finalize_node_id(program_id, &op, &op));
    let id = chain
        .get_account_data(&node_id_pda(program_id, &op).0)
        .unwrap()
        .and_then(|d| OperatorNodeIdentity::unpack(&d))
        .expect("registered identity");
    assert_eq!(id.verified, 1);
    id.operator_id
}

/// `owner`'s key as the signer of session binds and query-key bindings.
fn signing_key(owner: &Keypair) -> SigningKey {
    SigningKey::from_bytes(&owner.to_bytes()[..32].try_into().unwrap())
}

/// Signs the session binds of `payer`'s escrow with `owner`, the escrow's on-chain payer.
fn session_signer(owner: &Keypair, payer: &PqTabPayer) -> SessionSigner {
    SessionSigner::new(payer.tab().to_bytes(), signing_key(owner))
}

/// `OPEN_PQ_TAB` on chain from `owner` to the cluster's worker (in `token`, or lamports), then
/// have `srv` read the new escrow account, verify its ticks and bind the query key of its payer.
/// Returns the payer session and that key.
fn open_tab(
    c: &mut Cluster,
    srv: &WorkerHttpServer,
    owner: &Keypair,
    token: Option<(TabToken, Address)>,
    max_ticks: u32,
    unit_price: u64,
    salt: u8,
) -> (PqTabPayer, QueryKey) {
    let terms = PqTabTerms {
        nonce: [salt; 32],
        allowance_id: [0x5A; 32],
        max_ticks,
        unit_price,
        expiry_slot: c.chain.get_slot().unwrap() + 10_000,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: [0x71; 32],
        worker_ed448_id: c.worker_ed448_id,
        model_id: 1,
        payment_decimals: if token.is_some() { 6 } else { 9 },
    };
    let session = PqTabPayer::new(
        c.program_id,
        &owner.pubkey(),
        c.worker_kp.pubkey(),
        terms,
        token,
        [salt.wrapping_add(1); 32],
    )
    .unwrap();
    c.chain
        .send_and_confirm(&[session.open_ix().expect("payer-funded session")], owner, &[owner])
        .unwrap();
    let account = c.chain.get_account_data(&session.tab()).unwrap().expect("escrow opened");
    srv.register_tab_escrow(session.tab(), &account).unwrap();
    let query_key = QueryKey::new(&signing_key(owner), session.tab().to_bytes());
    query_key.register(&HttpWorkerClient::new(srv.base_url())).unwrap();
    (session, query_key)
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
                    unbond_slots: ProtocolConfig::min_required_unbond_slots(16).unwrap(),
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
            &[ix_register_stream_model(
                &program_id,
                &authority.pubkey(),
                &RegisterStreamModelArgs {
                    base: RegisterModelArgs {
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
                    w_mat_root: bonsai_column::ROOT,
                    h_mat_root: [0u8; 32],
                    case_a_len: 0,
                    scale_mode: 0,
                    scale_shift_s: 0,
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

    let worker_ed448_id = register_node_id(&mut chain, &program_id, &worker_kp);

    Cluster {
        chain,
        program_id,
        treasury_dregg,
        worker_kp,
        worker_ed448_id,
    }
}

#[test]
fn http_stream_reinspire_everyday80_dregg_tab_ticks_claim_and_exact_recovery() {
    let mut c = boot_cluster();
    let tiles = bonsai_column::packed_weights();
    let weights = Ptq1MatrixWorker::new(1, 128)
        .unwrap()
        .with_weight_tiles(tiles)
        .unwrap();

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
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 5_000,
            rpc_url: None,
            defense_cache_capacity: 4096,
            ed448_signer: None,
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
    // OPEN_PQ_TAB in $DREGG: 100 ticks of 1,000 atoms, so a 5,000-atom prompt costs five ticks.
    let token = TabToken {
        mint: dregg,
        token_program: tok22,
    };
    let (mut payer, query_key) = open_tab(&mut c, &srv, &owner, Some((token, owner_ata)), 100, 1_000, 0x31);
    let tab = payer.tab();
    assert_eq!(c.chain.get_token_balance(&owner_ata).unwrap(), 0);

    let client_http = HttpWorkerClient::new(srv.base_url());
    let sp_wire = client_http.stream_params().unwrap();
    assert_eq!(sp_wire.security_bits, 80);
    assert_eq!(sp_wire.ring_n, 2048);
    let (lp, mask) = sp_wire.to_layer_and_mask(false).unwrap();
    let iw = weights.to_int_weight("bonsai").unwrap();
    let sketch = DirectStreamSketch::build(
        &lp,
        &iw,
        &SeedSource::FixedForBenchmark(b"e2e-everyday80"),
    )
    .unwrap();

    let amp = lp.x_abs_max().min(4).max(1) as i8;
    let w_int = weights.decode_int_weights().unwrap();
    let min_slot = c.chain.get_slot().unwrap();

    // Stream 2 real Everyday80 HTTP prompts paid from the same escrow (0 on-chain txs).
    for prompt_idx in 0..2u64 {
        let seq = payer.next_seq();
        let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
        assert_eq!(sc.upload_bytes(), 118_784); // 116 KiB Everyday80 upload: ell 8 x n 2048 x 58-bit q
        let sid = format!("ev80-{seq}");
        let prepaid = payer.prepay(5_000).unwrap();
        for tick in &prepaid {
            client_http.pay_tab_tick_bin(tick).unwrap();
        }
        // A billing worker stages nothing for a session no escrow vouches for.
        assert!(client_http.stage_ksk_bin(0, &sid, sc.upload(), None).is_err());
        let bind = session_signer(&owner, &payer).bind(&sid, sc.upload()).unwrap();
        client_http.stage_ksk_bin(0, &sid, sc.upload(), Some(&bind)).unwrap();
        let x: Vec<i8> = (0..DEFAULT_DIM_K)
            .map(|k| (((k + prompt_idx as usize * 7) % (2 * amp as usize + 1)) as i8) - amp)
            .collect();
        let (query, stream_query, pending) = sc.encrypt(&lp, &x).unwrap();
        let qauth = query_key.authorize(seq, &stream_query, sc.upload(), min_slot, 5_000);
        let (receipt, resp, _) = client_http
            .query_compact_bin(
                0,
                &QueryBinReq {
                    tab: tab.to_bytes(),
                    seq,
                    fee: 5_000,
                    min_slot,
                    m_rows: 1,
                    session_id: Some(sid),
                    qauth: Some(qauth),
                    query,
                },
            )
            .unwrap();
        // Checked before any secret is read; prepayment above is not released a second time.
        let ticks = payer
            .accept_stream(&StreamAnswer {
                pending: &pending,
                query: &stream_query,
                lp: &lp,
                mask: &mask,
                sketch: &sketch,
                ksk: sc.upload(),
                min_slot,
                max_fee: 10_000,
                receipt: &receipt,
                resp: &resp,
            })
            .unwrap();
        assert_eq!(sc.sk_reads(), 0);
        let clear = sc.verify_and_decrypt(pending, &lp, &resp, &mask, &sketch).unwrap();
        assert_eq!(sc.sk_reads(), 1);
        for col in 0..128 {
            let expected: i64 = (0..DEFAULT_DIM_K)
                .map(|k| i64::from(x[k]) * i64::from(w_int[k * 128 + col]))
                .sum();
            assert_eq!(clear[col], expected, "prompt {prompt_idx} col {col}");
        }
        for tick in &ticks {
            client_http.pay_tab_tick(tick).unwrap();
        }
        assert_eq!(u64::from(payer.released_ticks()), 5 * (prompt_idx + 1));
    }

    // The worker lands its voucher with CLAIM_PQ_TAB_TICKS: 100% to the GPU worker,
    // auto-compounded into its bond vault, 0% treasury in $DREGG.
    let voucher = srv
        .tab_verifier_voucher(tab.as_array(), &payer.open_args().allowance_id)
        .unwrap();
    assert_eq!(voucher.tick, 10);
    let vault = operator_vault_pda(&c.program_id, &c.worker_kp.pubkey()).0;
    let vault_before = c.chain.get_token_balance(&vault).unwrap();
    let rep = submit_tab_claim(&mut c.chain, &c.program_id, &c.worker_kp, &tab, &voucher).unwrap();
    assert_eq!((rep.settled_tick, rep.claimed_ticks, rep.payout), (10, 10, 10_000));
    assert_eq!(c.chain.get_token_balance(&vault).unwrap(), vault_before + 10_000);
    assert_eq!(c.chain.get_token_balance(&c.treasury_dregg).unwrap(), 0);
    // Landing the same voucher again settles nothing.
    let again = submit_tab_claim(&mut c.chain, &c.program_id, &c.worker_kp, &tab, &voucher).unwrap();
    assert_eq!((again.settled_tick, again.claimed_ticks, again.payout), (10, 0, 0));
}

/// A voucher well past what the old checkpoint budget covered (about 1,430 PayWord steps at
/// ~292 CU each) lands as ONE `CLAIM_PQ_TAB_TICKS` transaction under the budget
/// `submit_tab_claim` requests.
#[test]
fn large_tab_voucher_settles_in_one_checkpoint_within_its_compute_budget() {
    let mut c = boot_cluster();
    let owner = Keypair::new();
    c.chain.request_airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let terms = PqTabTerms {
        nonce: [0x44; 32],
        allowance_id: [0x5A; 32],
        max_ticks: 4_000,
        unit_price: 1_000,
        expiry_slot: c.chain.get_slot().unwrap() + 10_000,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: [0x71; 32],
        worker_ed448_id: c.worker_ed448_id,
        model_id: 1,
        payment_decimals: 9,
    };
    let mut payer =
        PqTabPayer::new(c.program_id, &owner.pubkey(), c.worker_kp.pubkey(), terms, None, [0x45; 32]).unwrap();
    c.chain
        .send_and_confirm(&[payer.open_ix().expect("payer-funded session")], &owner, &[&owner])
        .unwrap();
    payer.pay(3_000 * 1_000).unwrap();
    let voucher = payer.released_voucher().unwrap().expect("released ticks");
    assert_eq!(voucher.tick, 3_000);
    let rep = submit_tab_claim(&mut c.chain, &c.program_id, &c.worker_kp, &payer.tab(), &voucher).unwrap();
    assert_eq!((rep.settled_tick, rep.claimed_ticks, rep.signatures.len()), (3_000, 3_000, 1));
    assert_eq!(rep.payout, 3_000_000);
    assert!(rep.compute_units > 680_000, "{} CU: the old 200k + 160/step budget is too small", rep.compute_units);
}

#[test]
fn drgbin01_persistent_stream_wavefront_ksk_b_star_only_zero_weight_sketch_and_3_tiers() {
    let mut c = boot_cluster();
    let tiles = bonsai_column::packed_weights();
    let dir = tempfile::tempdir().unwrap();
    let wpath = dir.path().join("weights.ptq1");
    std::fs::write(&wpath, &tiles).unwrap();

    // Tier L (Laptop) POSIX mmap zero-copy weights.
    let weights_mmap = Ptq1MatrixWorker::from_mmap(1, DEFAULT_DIM_K as u32, 128, &wpath).unwrap();
    assert!(weights_mmap.is_mmap());

    // Build & persist a DRGSKT04 zero-weight direct entry (Everyday80 production n=2048).
    let sketch_path = dir.path().join("model.dsketch");
    let sketch_key = SketchMacKey::from_secret(&[0x51; 32]);
    let report = build_direct_dsketch_from_ptq1(
        &sketch_path,
        &sketch_key,
        &SecurityTier::Everyday80.stream_profile().params(),
        &STREAM_CRS,
        1,
        &[weights_mmap.clone()],
    )
    .unwrap();
    println!("DRGSKT04 Everyday80 zero-weight direct cache: {} B", report.file_bytes);

    // Client loads ONLY model.dsketch (0 B raw weights on Tier M / Tier P client).
    let loaded = DsketchReader::open(&sketch_path, &sketch_key)
        .unwrap()
        .load_direct(&direct_dsketch_entry_name(0))
        .unwrap();
    assert_eq!(weights_mmap.weight_root().unwrap(), bonsai_column::ROOT);
    assert_eq!(loaded.layer.params.n, 2048);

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
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 3_000,
            rpc_url: None,
            defense_cache_capacity: 4096,
            ed448_signer: None,
        },
    )
    .unwrap();

    let owner = Keypair::new();
    c.chain.request_airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    // OPEN_PQ_TAB in lamports: 100 ticks of 1,000 lamports, three per 3,000-lamport prompt.
    let (mut payer, query_key) = open_tab(&mut c, &srv, &owner, None, 100, 1_000, 0x42);
    let tab = payer.tab();
    let min_slot = c.chain.get_slot().unwrap();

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

    let (worker_lp, mask) = client.stream_params().unwrap().to_layer_and_mask(false).unwrap();
    assert_eq!(worker_lp, loaded.layer);
    let lp = &loaded.layer;
    let amp = lp.x_abs_max().min(4).max(1) as i8;
    let w_int = weights_mmap.decode_int_weights().unwrap();

    // Stream 3 prompts over ONE single persistent DRGBIN01 TCP connection (`b*`-only happy path!).
    let mut last_clear = Vec::new();
    for p_idx in 0..3u64 {
        let seq = payer.next_seq();
        let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
        let sid = format!("bin-ev80-{seq}");
        let prepaid = payer.prepay(3_000).unwrap();
        for tick in &prepaid {
            client.pay_tab_tick_bin(tick).unwrap();
        }
        let bind = session_signer(&owner, &payer).bind(&sid, sc.upload()).unwrap();
        client.stage_ksk_bin(0, &sid, sc.upload(), Some(&bind)).unwrap();
        let x: Vec<i8> = (0..DEFAULT_DIM_K)
            .map(|k| (((k + p_idx as usize * 11) % (2 * amp as usize + 1)) as i8) - amp)
            .collect();
        let (query, stream_query, pending) = sc.encrypt(lp, &x).unwrap();

        let qauth = query_key.authorize(seq, &stream_query, sc.upload(), min_slot, 3_000);
        let (receipt, resp, wire_bytes) = client
            .query_compact_bin(
                0,
                &QueryBinReq {
                    tab: tab.to_bytes(),
                    seq,
                    fee: 3_000,
                    min_slot,
                    m_rows: 1,
                    session_id: Some(sid),
                    qauth: Some(qauth),
                    query,
                },
            )
            .unwrap();
        // Only `b*` and the `y_root` cross the wire on the happy path.
        assert!(
            wire_bytes < 15_000,
            "b*-only Everyday80 DRGBIN01 downlink should be ~14 KiB, got {wire_bytes}"
        );
        let ticks = payer
            .accept_stream(&StreamAnswer {
                pending: &pending,
                query: &stream_query,
                lp,
                mask: &mask,
                sketch: &loaded.sketch,
                ksk: sc.upload(),
                min_slot,
                max_fee: 10_000,
                receipt: &receipt,
                resp: &resp,
            })
            .unwrap();
        assert_eq!(sc.sk_reads(), 0);
        let clear = sc
            .verify_and_decrypt(pending, lp, &resp, &mask, &loaded.sketch)
            .unwrap();
        assert_eq!(sc.sk_reads(), 1);
        for col in 0..128 {
            let expected: i64 = (0..DEFAULT_DIM_K)
                .map(|k| i64::from(x[k]) * i64::from(w_int[k * 128 + col]))
                .sum();
            assert_eq!(clear[col], expected, "b*-only prompt {p_idx} col {col}");
        }
        let mut paid = payer.released_ticks();
        for tick in &ticks {
            paid = client.pay_tab_tick_bin(tick).unwrap().highest_tick;
        }
        assert_eq!(u64::from(paid), 3 * (p_idx + 1));
        last_clear = clear;
    }
    assert_eq!(
        client.tcp_connections_opened(),
        1,
        "all 9 DRGBIN01 frames (3x ksk + 3x query + 3x tick) MUST reuse ONE persistent TCP socket!"
    );
    assert_eq!(srv.prestaged_hits(), 3, "every query MUST hit wavefront-prestaged H'*vec(ksk)");

    // Tier M (Mobile): EdgeSovereignHead + constant-shape SpecBatcher (T = 8) on decrypted outputs!
    let mobile_runner = MobileEdgeSpecRunner::deterministic_for_dim(64, 1024).unwrap();
    let hidden: Vec<f32> = (0..mobile_runner.batch_rows() * 1024)
        .map(|i| (last_clear[i % last_clear.len()] as f32) * 1e-3)
        .collect();
    let verified = mobile_runner.verify_spec_batch(1, &hidden);
    assert!(!verified.emitted.is_empty());

    // Tier P (Ultra-Thin Browser/Phone, 0 B raw weights!): a worker that corrupts one `b*`
    // coefficient is rejected pre-decrypt with 0 sk reads and 0 ticks released, and the sketch
    // retires on that first failure. (On-chain `Dispute58` slashing of a stream cheat is covered by
    // `stream_dispute` and the SDK `svm_e2e` tests.)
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
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 3_000,
            rpc_url: None,
            defense_cache_capacity: 4096,
            ed448_signer: None,
        },
    )
    .unwrap();
    cheat_srv.set_cheat_cell(Some((0, 17)));

    let cheat_client = HttpWorkerClient::new(cheat_srv.base_url());
    // A fresh load: the sketch used above is private to that run.
    let tier_p_bundle = DsketchReader::open(&sketch_path, &sketch_key)
        .unwrap()
        .load_direct(&direct_dsketch_entry_name(0))
        .unwrap();
    let (cheat_lp, cheat_mask) = cheat_client
        .stream_params()
        .unwrap()
        .to_layer_and_mask(false)
        .unwrap();
    assert_eq!(cheat_lp, tier_p_bundle.layer);
    // A second escrow from the same payer to the same operator key, registered on the cheater.
    let (mut tier_p, query_key_p) = open_tab(&mut c, &cheat_srv, &owner, None, 100, 1_000, 0x43);
    let sc_p = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
    let prepaid = tier_p.prepay(3_000).unwrap();
    for tick in &prepaid {
        cheat_client.pay_tab_tick_bin(tick).unwrap();
    }
    let bind_p = session_signer(&owner, &tier_p).bind("tier-p-1", sc_p.upload()).unwrap();
    cheat_client
        .stage_ksk_bin(0, "tier-p-1", sc_p.upload(), Some(&bind_p))
        .unwrap();
    let x_p: Vec<i8> = (0..DEFAULT_DIM_K)
        .map(|k| (((k * 5) % (2 * amp as usize + 1)) as i8) - amp)
        .collect();
    let (q_p, stream_q_p, pending_p) = sc_p.encrypt(lp, &x_p).unwrap();
    let qauth_p = query_key_p.authorize(tier_p.next_seq(), &stream_q_p, sc_p.upload(), min_slot, 3_000);
    let (cheat_receipt, cheat_resp, _) = cheat_client
        .query_compact_bin(
            0,
            &QueryBinReq {
                tab: tier_p.tab().to_bytes(),
                seq: tier_p.next_seq(),
                fee: 3_000,
                min_slot,
                m_rows: 1,
                session_id: Some("tier-p-1".into()),
                qauth: Some(qauth_p),
                query: q_p,
            },
        )
        .unwrap();

    let err = tier_p.accept_stream(&StreamAnswer {
        pending: &pending_p,
        query: &stream_q_p,
        lp: &tier_p_bundle.layer,
        mask: &cheat_mask,
        sketch: &tier_p_bundle.sketch,
        ksk: sc_p.upload(),
        min_slot,
        max_fee: 10_000,
        receipt: &cheat_receipt,
        resp: &cheat_resp,
    });
    assert!(matches!(err, Err(PqTabSessionError::CompactCheckFailed { row: 0 })));
    assert!(tier_p_bundle.sketch.is_retired(), "the first failure retires the sketch");
    assert_eq!(sc_p.sk_reads(), 0, "Tier P must never touch sk on cheat!");
    assert_eq!(
        (tier_p.released_ticks(), tier_p.accepted_fee(), tier_p.next_seq()),
        (3, 0, 1),
        "cheating answer leaves its three prepaid ticks disputable and its sequence unaccepted"
    );
    assert!(sc_p
        .verify_and_decrypt(pending_p, &tier_p_bundle.layer, &cheat_resp, &cheat_mask, &tier_p_bundle.sketch)
        .is_err());
    assert_eq!(sc_p.sk_reads(), 0);
    retire_entry(&sketch_path, &sketch_key, &direct_dsketch_entry_name(0)).unwrap();
    assert!(matches!(
        DsketchReader::open(&sketch_path, &sketch_key)
            .unwrap()
            .load_direct(&direct_dsketch_entry_name(0)),
        Err(DsketchError::Retired(_))
    ));
}
