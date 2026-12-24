// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full-system acceptance on the compiled SBF programs in an in-process `LiteSVM`.
//!
//! Every worker here is started with `rpc_url` pointing at `full_system::rpc_bridge`, so its
//! production chain reads (`register_tab_from_chain`, the serving clock behind `charge_tab` and
//! `admit_session`) go over JSON-RPC to the same VM the test writes. Each test calls the public
//! entry point a fix lives behind and asserts that entry point's own refusal, so deleting the
//! check it guards fails the test (review 2026-12-08, section 3).

#[path = "bonsai_column/mod.rs"]
mod bonsai_column;
#[path = "full_system/mod.rs"]
mod full_system;
#[path = "common/query_key.rs"]
mod query_key;

use std::time::Duration;

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::binwire::{QueryBinReq, SessionSigner};
use dreggference_node::chain::ChainClient;
use dreggference_node::channel::{PqTabPayer, PqTabTerms};
use dreggference_node::dpw_packed_gpu::{
    DpwPackedGpuClient, DpwPackedGpuConfig, DpwPackedQAuthConfig, DpwPackedTabPayer,
    DPW_MSG_REGISTER_TAB_VERIFIER,
};
use dreggference_node::http_node::{qauth_key_bind_message, HttpWorkerClient, WorkerHttpServer};
use dreggference_node::inference::{StreamReinsPireClient, DEFAULT_DIM_K};
use dreggference_node::worker_ed448::WorkerQueryAuth;
use dreggference_sdk::pay_channel::{
    ix_open_pay_channel, ix_open_vault, ix_request_channel_close, pay_channel_pda, user_vault_pda,
};
use dreggference_sdk::pq_tab::pq_tab_pda;
use dreggference_wire::pay_channel::{
    channel_payer, release_commitment, split_payout, ChannelTerms, OpenVaultArgs, PayChannel,
    CHANNEL_CLOSE_GRACE_SLOTS,
};
use dreggference_wire::protocol::DEFAULT_TREASURY_BPS;
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{TabEscrow, MIN_CLAIM_GRACE_SLOTS};
use dreggference_wire::tab_voucher::merkle::{
    keccak256_block104, merkle_capacity, merkle_tick_position, MerklePaywordPayer, MerkleTabVoucher,
    MERKLE_VOUCHER_MAX_WIRE_BYTES,
};
use dreggference_wire::tab_voucher::DEFAULT_MAX_STEP_TICKS;
use dark_pouw::stream_reinspire::ksk_upload_dispute58_root;
use ed25519_dalek::{Signer as _, SigningKey};
use full_system::cluster::{Deployment, MODEL_ID, OPERATOR_ED448_SEED};
use full_system::dpw_hello;
use query_key::QueryKey;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

/// The worker caches the chain slot this long (`CHAIN_SLOT_CACHE_TTL`): a clock warp is visible
/// to its serving gate only after it.
const WORKER_SLOT_CACHE: Duration = Duration::from_millis(4_200);
/// `TAB_EXPIRY_FINALIZE_SLOTS` and `TAB_SERVE_MARGIN_SLOTS` of `http_node`: an escrow is claimable
/// until `expiry + grace + FINALIZE`, and served only while `now + MARGIN` is below that.
const TAB_EXPIRY_FINALIZE_SLOTS: u64 = 150;
const TAB_SERVE_MARGIN_SLOTS: u64 = 1_500;

/// `owner`'s key as the signer of session binds and query-key bindings.
fn signing_key(owner: &Keypair) -> SigningKey {
    SigningKey::from_bytes(&owner.to_bytes()[..32].try_into().unwrap())
}

/// Signs the session binds of `payer`'s escrow with `owner`, the escrow's on-chain payer.
fn session_signer(owner: &Keypair, payer: &PqTabPayer) -> SessionSigner {
    SessionSigner::new(payer.tab().to_bytes(), signing_key(owner))
}

fn registered(srv: &WorkerHttpServer, tab: &Address) -> bool {
    srv.tab_verifier_voucher(tab.as_array(), &[0x5A; 32]).is_some()
}

/// `DRGTAB01` bytes an honest `OPEN_PQ_TAB` would leave for a fresh payer and `nonce`, paying the
/// deployment's operator, at the payer's canonical escrow address (returned with them, after the
/// payer).
fn escrow_bytes_for_fresh_payer(d: &Deployment, nonce: [u8; 32]) -> (Keypair, Address, Vec<u8>) {
    let owner = Keypair::new();
    let payer = owner.pubkey();
    let session = PqTabPayer::new(
        d.program_id,
        &payer,
        d.operator.pubkey(),
        PqTabTerms {
            nonce,
            allowance_id: [0x5A; 32],
            max_ticks: 100,
            unit_price: 1_000,
            expiry_slot: d.slot() + 10_000,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            payer_pq_root: [0x71; 32],
            worker_ed448_id: d.operator_ed448_id,
            model_id: MODEL_ID,
            payment_decimals: 9,
        },
        None,
        [0x0F; 32],
    )
    .unwrap();
    let (tab, bump) = pq_tab_pda(&d.program_id, &payer, &nonce);
    let escrow = TabEscrow::opened(
        sha256,
        tab.as_array(),
        *payer.as_array(),
        *d.operator.pubkey().as_array(),
        session.open_args(),
        NATIVE_SOL_MINT,
        bump,
        0,
    );
    let mut data = vec![0u8; TabEscrow::LEN];
    escrow.pack(&mut data).unwrap();
    (owner, tab, data)
}

/// Section 3, "Forged escrow": `POST /v1/tab/register` reads the account over RPC and must refuse
/// escrow-shaped bytes under a foreign owner or at a non-canonical address. Each forgery is
/// paired with the same bytes made genuine in exactly one respect, which the worker accepts, so
/// the refusal is attributable to the owner and address checks alone. Every registration carries
/// the query-key binding of the escrow's payer, without which a paid worker reads no account.
#[test]
fn forged_escrow_refused_at_http_tab_register() {
    let d = Deployment::boot();
    let (srv, _) = d.worker(5_000);
    let client = HttpWorkerClient::new(srv.base_url());

    // Foreign owner: valid bytes at the canonical address, owned by another deployed SBF program.
    let (forged_payer, forged, bytes) = escrow_bytes_for_fresh_payer(&d, [0x44; 32]);
    let unbound = client.register_tab(forged.as_array()).unwrap_err().to_string();
    assert!(unbound.contains("401") && unbound.contains("payer-signed QAUTH key binding"), "{unbound}");
    let forged_key = QueryKey::new(&signing_key(&forged_payer), forged.to_bytes());
    d.rpc.lock().chain.set_raw_account(forged, bytes.clone(), d.court_id).unwrap();
    let err = forged_key.register(&client).unwrap_err().to_string();
    assert!(err.contains("400") && err.contains("not the escrow program"), "{err}");
    assert!(!registered(&srv, &forged));
    // The same bytes at the same address under the escrow program register.
    d.rpc.lock().chain.set_raw_account(forged, bytes, d.program_id).unwrap();
    forged_key.register(&client).unwrap();
    assert!(registered(&srv, &forged));

    // Non-canonical address: a real escrow's bytes copied under the escrow program elsewhere.
    let (owner, genuine) = d.open_sol_tab(100, 1_000, 10_000, 0x31);
    let genuine_bytes = d.rpc.lock().chain.get_account_data(&genuine.tab()).unwrap().unwrap();
    let elsewhere = Address::new_unique();
    d.rpc
        .lock()
        .chain
        .set_raw_account(elsewhere, genuine_bytes, d.program_id)
        .unwrap();
    let elsewhere_key = QueryKey::new(&signing_key(&owner), elsewhere.to_bytes());
    let err = elsewhere_key.register(&client).unwrap_err().to_string();
    assert!(err.contains("400") && err.contains("not the canonical escrow address"), "{err}");
    assert!(!registered(&srv, &elsewhere));
    // The escrow `OPEN_PQ_TAB` actually created registers at its own address.
    QueryKey::new(&signing_key(&owner), genuine.tab().to_bytes()).register(&client).unwrap();
    assert!(registered(&srv, &genuine.tab()));
}

/// Section 3, "Expired escrows": an escrow registered while open is refused by `admit_session`
/// (DRGBIN `STAGE_KSK`) and by `charge_tab` (DRGBIN `QUERY`) once the chain clock the worker reads
/// over RPC reaches the serving cutoff. One slot earlier the same session stages.
#[test]
fn expired_escrow_refused_at_admit_session_and_charge_tab() {
    let d = Deployment::boot();
    let (srv, _) = d.worker(5_000);
    let client = HttpWorkerClient::new(srv.base_url());
    let (owner, mut payer) = d.open_sol_tab(100, 1_000, 10_000, 0x52);
    let tab = payer.tab();
    let query_key = QueryKey::new(&signing_key(&owner), tab.to_bytes());
    query_key.register(&client).unwrap();

    let expiry = payer.open_args().expiry_slot;
    let cutoff = expiry + MIN_CLAIM_GRACE_SLOTS + TAB_EXPIRY_FINALIZE_SLOTS - TAB_SERVE_MARGIN_SLOTS;
    assert!(cutoff > d.slot());

    let sp = client.stream_params().unwrap();
    let (lp, _mask) = sp.to_layer_and_mask(false).unwrap();
    let signer = session_signer(&owner, &payer);
    // Each bind is dated at the slot it is sent in, so only the escrow's window can refuse it.
    let stage = |sid: &str, sc: &StreamReinsPireClient, slot: u64| {
        let bind = signer.bind_at(sid, sc.upload(), slot).unwrap();
        client.stage_ksk_bin(0, sid, sc.upload(), Some(&bind))
    };

    // One slot before the cutoff the worker still serves: pay, stage, and keep the session.
    d.warp_to_slot(cutoff - 1);
    std::thread::sleep(WORKER_SLOT_CACHE);
    for tick in &payer.prepay(5_000).unwrap() {
        client.pay_tab_tick_bin(tick).unwrap();
    }
    let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
    stage("open-window", &sc, cutoff - 1).expect("serving window still open one slot before the cutoff");

    d.warp_to_slot(cutoff);
    std::thread::sleep(WORKER_SLOT_CACHE);

    // admit_session: a new session is not admitted.
    let late = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
    let err = stage("past-cutoff", &late, cutoff).unwrap_err().to_string();
    assert!(err.contains("can be claimed only until slot"), "{err}");

    // charge_tab: the session staged in time is not charged or answered, whoever authorizes it.
    let x: Vec<i8> = (0..DEFAULT_DIM_K).map(|k| (k % 5) as i8 - 2).collect();
    let (query, stream_query, _pending) = sc.encrypt(&lp, &x).unwrap();
    let seq = payer.next_seq();
    let qauth = query_key.authorize(seq, &stream_query, sc.upload(), cutoff, 5_000);
    let err = client
        .query_compact_bin(
            0,
            &QueryBinReq {
                tab: tab.to_bytes(),
                seq,
                fee: 5_000,
                min_slot: cutoff,
                m_rows: 1,
                session_id: Some("open-window".into()),
                qauth: Some(qauth),
                query,
            },
        )
        .err().expect("the worker refuses this query")
        .to_string();
    assert!(err.contains("can be claimed only until slot"), "{err}");
}

/// Section 3, "Client recourse gate": `DpwPackedGpuClient::attach_tab_payer` refuses to pay a
/// worker unless the client signs `QAUTH` and pins the operator's on-chain ML-DSA-44 key, before
/// it sends the worker anything; and an all-zero pin is refused before HELLO. With both present the
/// same call reaches the worker's `REGISTER_TAB_VERIFIER`.
#[test]
fn client_recourse_gate_refuses_before_any_worker_frame() {
    let payer_session = |dir: &std::path::Path| {
        let session = PqTabPayer::new(
            Address::new_from_array([3; 32]),
            &Address::new_from_array([4; 32]),
            Address::new_from_array([5; 32]),
            PqTabTerms {
                nonce: [1; 32],
                allowance_id: [2; 32],
                max_ticks: 16,
                unit_price: 100,
                expiry_slot: 1_000,
                claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
                payer_pq_root: [6; 32],
                worker_ed448_id: [7; 32],
                model_id: MODEL_ID,
                payment_decimals: 9,
            },
            None,
            [8; 32],
        )
        .unwrap()
        .persist_to(dir.join("tab.session"))
        .unwrap();
        DpwPackedTabPayer::new(session, 100).unwrap()
    };
    let qauth = || DpwPackedQAuthConfig {
        channel: [9; 32],
        model_id: MODEL_ID,
        fee_per_query: 100,
        client_ed448_sk: Ed448SigningKey::from_seed([0x33; 57]),
        current_slot: 1,
        max_slot_skew: 64,
    };
    let attempt = |qauth: Option<DpwPackedQAuthConfig>, pin: Option<[u8; 32]>| {
        let peer = dpw_hello::spawn(OPERATOR_ED448_SEED);
        let cfg = DpwPackedGpuConfig {
            qauth,
            expected_mldsa44_pk_hash: pin.map(|p| if p == [0xFF; 32] { peer.mldsa44_pk_hash } else { p }),
            ..DpwPackedGpuConfig::default()
        };
        let dir = tempfile::tempdir().unwrap();
        let res = DpwPackedGpuClient::connect_pinned(&peer.addr.to_string(), peer.ed448_pk, cfg)
            .and_then(|mut client| client.attach_tab_payer(payer_session(dir.path()), DEFAULT_MAX_STEP_TICKS).map(|_| ()));
        let frames: Vec<u32> = std::iter::from_fn(|| peer.after_hello.recv_timeout(Duration::from_millis(300)).ok()).collect();
        (res.err().map(|e| e.to_string()), frames)
    };
    // `[0xFF; 32]` stands for "the peer's real pin".
    let real_pin = Some([0xFF; 32]);

    let (err, frames) = attempt(None, real_pin);
    assert!(err.unwrap().contains("needs QAUTH"));
    assert!(frames.is_empty(), "{frames:?}");

    let (err, frames) = attempt(Some(qauth()), None);
    assert!(err.unwrap().contains("ML-DSA-44 pin"));
    assert!(frames.is_empty(), "{frames:?}");

    let (err, frames) = attempt(Some(qauth()), Some([0u8; 32]));
    assert!(err.unwrap().contains("no on-chain ML-DSA-44 pin"));
    assert!(frames.is_empty(), "{frames:?}");

    // Recourse present: the client goes on to register its verifier (the peer then refuses it).
    let (err, frames) = attempt(Some(qauth()), real_pin);
    assert!(err.is_some());
    assert_eq!(frames.first(), Some(&DPW_MSG_REGISTER_TAB_VERIFIER), "{frames:?}");
}

/// The next `DVCH0002` cold Merkle voucher of `payer`, wire-encoded as the client sends it.
fn next_channel_voucher(payer: &mut MerklePaywordPayer) -> Vec<u8> {
    let tick = payer.next_tick().unwrap();
    // The desk and worker require a self-contained voucher on every request. A streaming
    // tick omits the siblings after the first tick of each chain, so fetch the full path.
    let segment = payer.segment();
    let (chain, _) = merkle_tick_position(segment.log2_len, tick.frame.tick);
    let (depth, path) = payer.chain_path(chain).unwrap();
    let voucher = MerkleTabVoucher::new(
        tick.frame.tab_id,
        segment.seg_id,
        tick.frame.tick,
        tick.frame.preimage,
        &path[..usize::from(depth)],
    )
    .unwrap();
    let mut wire = [0u8; MERKLE_VOUCHER_MAX_WIRE_BYTES];
    let len = voucher.write_wire_bytes(&mut wire);
    wire[..len].to_vec()
}

fn pay_channel_at(d: &Deployment, channel: &Address) -> PayChannel {
    let data = d.rpc.lock().chain.get_account_data(channel).unwrap().expect("channel account");
    PayChannel::unpack(&data).expect("DRGPCHN1")
}

/// Tier 2, `UserVault` + `PayChannel` pays for inference end to end over `LiteSvmRpc`. The owner
/// opens a SOL vault and a channel to the operator on the compiled program; the worker registers
/// both from the chain; `DVCH0002` vouchers prepay queries billed to the channel's address, a
/// query its vouchers do not cover is refused before it runs, and after the owner's
/// `REQUEST_CHANNEL_CLOSE` the worker's own channel watcher lands `SETTLE_PAY_CHANNEL` for the
/// highest voucher inside the close grace, moving exactly the vouchers' value out of the vault.
#[test]
fn pay_channel_vouchers_pay_for_inference_and_the_watcher_settles_on_close() {
    let d = Deployment::boot();
    let fee = 5_000u64;
    let (srv, _) = d.worker(fee);
    let client = HttpWorkerClient::new(srv.base_url());
    let program = d.program_id;

    // The owner's vault and a channel to the operator, one query per tick.
    let owner = Keypair::new();
    let owner_sk = SigningKey::from_bytes(&owner.to_bytes()[..32].try_into().unwrap());
    let open_vault = OpenVaultArgs { nonce: [0x56; 32], deposit: 1_000_000_000, decimals: 9 };
    let vault = user_vault_pda(&program, &owner.pubkey(), &open_vault.nonce).0;
    let (log2_len, log2_chains) = (2, 2);
    let cap_ticks = merkle_capacity(log2_len, log2_chains).unwrap();
    let channel_id = [0xC7; 32];
    let (mut payer, seg_root) = channel_payer(
        program.as_array(),
        vault.as_array(),
        &channel_id,
        log2_len,
        log2_chains,
        cap_ticks,
        [0x78; 32],
    )
    .unwrap();
    let terms = ChannelTerms {
        channel_id,
        payee: d.operator.pubkey().to_bytes(),
        seg_root,
        release_commit: release_commitment(vault.as_array(), &channel_id, &[0x5F; 32], keccak256_block104),
        split_recipient: [0u8; 32],
        unit_price: fee,
        cap_ticks,
        split_bps: 0,
        log2_len,
        log2_chains,
    };
    let channel = pay_channel_pda(&program, &vault, &channel_id).0;
    {
        let mut ledger = d.rpc.lock();
        ledger.chain.request_airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
        let ixs = [
            ix_open_vault(&program, &owner.pubkey(), &open_vault, None),
            ix_open_pay_channel(&program, &owner.pubkey(), &vault, &terms),
        ];
        ledger.chain.send_and_confirm(&ixs, &owner, &[&owner]).unwrap();
    }

    // The worker reads both accounts over RPC; the vault owner binds the channel's query key.
    client.register_pay_channel(vault.as_array(), &channel_id).unwrap();
    let qauth_sk = Ed448SigningKey::from_seed([0x47; 57]);
    let qauth_pk = qauth_sk.verifying_key().0;
    let bind_sig = owner_sk.sign(&qauth_key_bind_message(channel.as_array(), &qauth_pk)).to_bytes();
    client.bind_tab_qauth(channel.as_array(), &qauth_pk, &bind_sig).unwrap();

    // Two vouchers prepay two queries; the session is staged under the channel.
    for _ in 0..2 {
        client.pay_channel_voucher_bin(&next_channel_voucher(&mut payer)).unwrap();
    }
    let sp = client.stream_params().unwrap();
    let (lp, _mask) = sp.to_layer_and_mask(false).unwrap();
    let signer = SessionSigner::new(channel.to_bytes(), owner_sk.clone());
    let x: Vec<i8> = (0..DEFAULT_DIM_K).map(|k| (k % 7) as i8 - 3).collect();
    // A secret row can encrypt only once on this layer. Stage all three sessions while
    // credit remains so the third refusal comes from the query's own payment gate.
    let prepare = |seq: u64| {
        let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
        let sid = format!("paid-{seq}");
        let bind = signer.bind_at(&sid, sc.upload(), d.slot()).unwrap();
        client.stage_ksk_bin(0, &sid, sc.upload(), Some(&bind)).unwrap();
        let ksk_root = ksk_upload_dispute58_root(sc.upload()).unwrap();
        let (query, stream_query, _pending) = sc.encrypt(&lp, &x).unwrap();
        let min_slot = d.slot();
        let qauth = WorkerQueryAuth::sign(
            channel.to_bytes(),
            seq,
            stream_query.dispute58_query_root().unwrap(),
            ksk_root,
            min_slot,
            fee,
            &qauth_sk,
        );
        QueryBinReq {
            tab: channel.to_bytes(),
            seq,
            fee,
            min_slot,
            m_rows: 1,
            session_id: Some(sid),
            qauth: Some(qauth),
            query,
        }
    };
    let [first, second, third] = [1, 2, 3].map(prepare);
    for req in [&first, &second] {
        client.query_compact_bin(0, req).unwrap_or_else(|e| panic!("prepaid query {}: {e}", req.seq));
    }
    // Two answered fees use up two ticks: the third query is refused before it runs.
    let err = client.query_compact_bin(0, &third).err().expect("the worker refuses this query").to_string();
    assert!(err.contains("DVCH0002") && err.contains("would be billed"), "{err}");
    let backlog = client.pay_channel_backlog().unwrap();
    assert_eq!((backlog[0].answered_fee, backlog[0].highest_tick), (2 * fee, 2));

    // A third voucher; then the owner starts the close clock.
    client.pay_channel_voucher_bin(&next_channel_voucher(&mut payer)).unwrap();
    let treasury = Address::new_from_array(d.rpc.lock().chain.fetch_config(&program).unwrap().builder_treasury);
    let lamports = |a: &Address| d.rpc.lock().chain.get_lamports(a).unwrap();
    let (vault_before, payee_before, treasury_before) =
        (lamports(&vault), lamports(&d.operator.pubkey()), lamports(&treasury));
    d.rpc
        .lock()
        .chain
        .send_and_confirm(&[ix_request_channel_close(&program, &owner.pubkey(), &vault, &channel_id)], &owner, &[&owner])
        .unwrap();
    let close_requested_at = pay_channel_at(&d, &channel).close_requested_at;
    assert!(close_requested_at > 0);

    // The worker's watcher (no operator action) settles the highest voucher.
    let deadline = std::time::Instant::now() + Duration::from_secs(60);
    while pay_channel_at(&d, &channel).settled_tick < 3 {
        assert!(std::time::Instant::now() < deadline, "the channel watcher never settled");
        std::thread::sleep(Duration::from_millis(250));
    }
    assert!(d.slot() < close_requested_at + CHANNEL_CLOSE_GRACE_SLOTS, "settled inside the close grace");
    let paid = 3 * fee;
    let split = split_payout(paid, 0, DEFAULT_TREASURY_BPS).unwrap();
    assert_eq!(lamports(&vault), vault_before - paid, "the vault pays exactly the settled vouchers");
    assert_eq!(lamports(&treasury), treasury_before + split.fee);
    // The operator signs and pays one 5,000-lamport signature fee for the settlement.
    assert_eq!(lamports(&d.operator.pubkey()) + 5_000, payee_before + split.payee);

    // A closing channel is settled, not spent: even a covered query is refused.
    let err = client.query_compact_bin(0, &third).err().expect("the worker refuses this query").to_string();
    assert!(err.contains("close was requested"), "{err}");
}
