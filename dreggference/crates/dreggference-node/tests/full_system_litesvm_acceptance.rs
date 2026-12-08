// SPDX-License-Identifier: Apache-2.0 OR MIT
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

use std::time::Duration;

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::binwire::{QueryBinReq, SessionSigner};
use dreggference_node::channel::{PqTabPayer, PqTabTerms};
use dreggference_node::dpw_packed_gpu::{
    DpwPackedGpuClient, DpwPackedGpuConfig, DpwPackedQAuthConfig, DpwPackedTabPayer,
    DPW_MSG_REGISTER_TAB_VERIFIER,
};
use dreggference_node::http_node::{HttpWorkerClient, WorkerHttpServer};
use dreggference_node::inference::{StreamReinsPireClient, DEFAULT_DIM_K};
use dreggference_sdk::pq_tab::pq_tab_pda;
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{TabEscrow, MIN_CLAIM_GRACE_SLOTS};
use dreggference_wire::tab_voucher::DEFAULT_MAX_STEP_TICKS;
use ed25519_dalek::SigningKey;
use full_system::cluster::{Deployment, MODEL_ID, OPERATOR_ED448_SEED};
use full_system::dpw_hello;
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

/// Signs the session binds of `payer`'s escrow with `owner`, the escrow's on-chain payer.
fn session_signer(owner: &Keypair, payer: &PqTabPayer) -> SessionSigner {
    let seed: [u8; 32] = owner.to_bytes()[..32].try_into().unwrap();
    SessionSigner::new(payer.tab().to_bytes(), SigningKey::from_bytes(&seed))
}

fn registered(srv: &WorkerHttpServer, tab: &Address) -> bool {
    srv.tab_verifier_voucher(tab.as_array(), &[0x5A; 32]).is_some()
}

/// `DRGTAB01` bytes an honest `OPEN_PQ_TAB` would leave for a fresh payer and `nonce`, paying the
/// deployment's operator, at the payer's canonical escrow address (returned with them).
fn escrow_bytes_for_fresh_payer(d: &Deployment, nonce: [u8; 32]) -> (Address, Vec<u8>) {
    let payer = Keypair::new().pubkey();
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
    (tab, data)
}

/// Section 3, "Forged escrow": `POST /v1/tab/register` reads the account over RPC and must refuse
/// escrow-shaped bytes under a foreign owner or at a non-canonical address. Each forgery is
/// paired with the same bytes made genuine in exactly one respect, which the worker accepts, so
/// the refusal is attributable to the owner and address checks alone.
#[test]
fn forged_escrow_refused_at_http_tab_register() {
    let d = Deployment::boot();
    let (srv, _) = d.worker(5_000);
    let client = HttpWorkerClient::new(srv.base_url());

    // Foreign owner: valid bytes at the canonical address, owned by another deployed SBF program.
    let (forged, bytes) = escrow_bytes_for_fresh_payer(&d, [0x44; 32]);
    d.rpc.lock().chain.set_raw_account(forged, bytes.clone(), d.foreign_id).unwrap();
    let err = client.register_tab(forged.as_array()).unwrap_err().to_string();
    assert!(err.contains("400") && err.contains("not the escrow program"), "{err}");
    assert!(!registered(&srv, &forged));
    // The same bytes at the same address under the escrow program register.
    d.rpc.lock().chain.set_raw_account(forged, bytes, d.program_id).unwrap();
    client.register_tab(forged.as_array()).unwrap();
    assert!(registered(&srv, &forged));

    // Non-canonical address: a real escrow's bytes copied under the escrow program elsewhere.
    let (_owner, genuine) = d.open_sol_tab(100, 1_000, 10_000, 0x31);
    let genuine_bytes = d.rpc.lock().chain.get_account_data(&genuine.tab()).unwrap().unwrap();
    let elsewhere = Address::new_unique();
    d.rpc
        .lock()
        .chain
        .set_raw_account(elsewhere, genuine_bytes, d.program_id)
        .unwrap();
    let err = client.register_tab(elsewhere.as_array()).unwrap_err().to_string();
    assert!(err.contains("400") && err.contains("not the canonical escrow address"), "{err}");
    assert!(!registered(&srv, &elsewhere));
    // The escrow `OPEN_PQ_TAB` actually created registers at its own address.
    client.register_tab(genuine.tab().as_array()).unwrap();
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
    client.register_tab(tab.as_array()).unwrap();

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

    // charge_tab: the session staged in time is not charged or answered.
    let x: Vec<i8> = (0..DEFAULT_DIM_K).map(|k| (k % 5) as i8 - 2).collect();
    let (query, _stream_query, _pending) = sc.encrypt(&lp, &x).unwrap();
    let err = client
        .query_compact_bin(
            0,
            &QueryBinReq {
                tab: tab.to_bytes(),
                seq: payer.next_seq(),
                fee: 5_000,
                min_slot: cutoff,
                m_rows: 1,
                session_id: Some("open-window".into()),
                query,
            },
        )
        .unwrap_err()
        .to_string();
    assert!(err.contains("can be claimed only until slot"), "{err}");
}

/// Section 3, "Client recourse gate": `DpwPackedGpuClient::attach_tab_payer` refuses to pay a
/// worker unless the client signs `QAUTH` and pins the operator's on-chain ML-DSA-44 key, before
/// it sends the worker anything; and an all-zero pin is refused at HELLO. With both present the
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
