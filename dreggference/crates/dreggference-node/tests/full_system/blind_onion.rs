// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A paid `DRGBIN01` inference session carried through a `DRGBLND1` blind stream
//! (client -> ingress relay -> egress relay -> worker), settled on the compiled escrow program.
//!
//! Registration (and the payer's Ed448 query key) goes to the worker's HTTP control plane; every
//! data-plane frame of the session (`PAY_TAB_TICK`, `STAGE_KSK`, `QUERY_COMPACT`) goes through the
//! tunnel, whose egress relay is the only peer the worker sees. The worker's voucher then lands
//! with `CLAIM_PQ_TAB_TICKS` on the shared VM.

use std::net::TcpListener;

use dark_pouw::stream_reinspire::{ksk_upload_dispute58_root, DirectStreamSketch};
use dark_pouw::xof::SeedSource;
use dregg_id::ed448::Ed448SigningKey;
use dregg_onion::blind_stream::{
    BlindEgressRelay, BlindIngressRelay, BlindRelayPolicy, BlindRoute, BlindStreamClient, BlindStreamConfig,
};
use dregg_onion::hornet::generate_worker_keypair;
use dreggference_node::binwire::{
    encode_pay_tab_tick_req, DrgBinFrame, QueryBinReq, QueryCompactBinResp, SessionSigner, StageKskBin,
    DRGBIN_MAGIC, FLAG_COMPACT_BSTAR_ONLY, OP_ERROR, OP_PAY_TAB_TICK, OP_QUERY_COMPACT, OP_RESP_BIT,
    OP_STAGE_KSK,
};
use dreggference_node::channel::StreamAnswer;
use dreggference_node::http_node::{qauth_key_bind_message, submit_tab_claim, HttpWorkerClient};
use dreggference_node::inference::{StreamReinsPireClient, DEFAULT_DIM_K};
use dreggference_node::worker_ed448::WorkerQueryAuth;
use ed25519_dalek::{Signer as _, SigningKey};

use super::cluster::Deployment;

/// `DRGBIN01` request/response over one blind stream.
struct BlindDrgBin {
    stream: BlindStreamClient,
    rx: Vec<u8>,
    next_id: u32,
}

impl BlindDrgBin {
    fn open(stream: BlindStreamClient) -> Self {
        let mut this = Self { stream, rx: Vec::new(), next_id: 1 };
        this.stream.send(&DRGBIN_MAGIC).unwrap();
        this
    }

    /// Send one request frame and return the worker's response payload, or its `OP_ERROR` text.
    fn call(&mut self, op: u8, flags: u8, payload: Vec<u8>) -> Result<Vec<u8>, String> {
        let stream_id = self.next_id;
        self.next_id += 1;
        let mut wire = Vec::new();
        DrgBinFrame { stream_id, op, flags, matrix_idx: 0, payload }.write_to(&mut wire).unwrap();
        self.stream.send(&wire).unwrap();
        let frame = loop {
            let mut cur = &self.rx[..];
            if let Ok(Some(frame)) = DrgBinFrame::read_from(&mut cur) {
                let used = self.rx.len() - cur.len();
                self.rx.drain(..used);
                break frame;
            }
            let chunk = self.stream.recv().unwrap().expect("the worker closed the tunnel");
            self.rx.extend_from_slice(&chunk);
        };
        if frame.op == OP_ERROR {
            return Err(String::from_utf8_lossy(&frame.payload).into_owned());
        }
        assert_eq!((frame.stream_id, frame.op), (stream_id, op | OP_RESP_BIT));
        Ok(frame.payload)
    }
}

/// Acceptance configuration "3-hop `DRGBLND1` onion with a paid query". The control is the
/// decrypted `X W` and the claimed payout; the worker refuses the unbound session the tunnel
/// carries first, so the paid answer is attributable to the escrow, not to an open worker.
#[test]
fn paid_inference_through_drgblnd1_tunnel_claims_on_chain() {
    let d = Deployment::boot();
    let (srv, weights) = d.worker(5_000);
    let http = HttpWorkerClient::new(srv.base_url());
    let (owner, mut payer) = d.open_sol_tab(100, 1_000, 10_000, 0x6B);
    let tab = payer.tab();
    let tab_id = tab.to_bytes();

    // The payer binds the Ed448 key its query authorizations are signed with.
    let owner_seed: [u8; 32] = owner.to_bytes()[..32].try_into().unwrap();
    let owner_sk = SigningKey::from_bytes(&owner_seed);
    let query_key = Ed448SigningKey::from_seed([0x6C; 57]);
    let query_pk = query_key.verifying_key().0;
    let bind_sig = owner_sk.sign(&qauth_key_bind_message(&tab_id, &query_pk)).to_bytes();
    http.register_tab_with_qauth(&tab_id, &query_pk, &bind_sig).unwrap();

    // Ingress and egress relays; the egress pins the ingress and reaches only this worker.
    let worker_addr = srv.base_url().trim_start_matches("http://").trim_end_matches('/').to_string();
    let ingress_keys = generate_worker_keypair();
    let ingress_pk = ingress_keys.public.clone();
    let egress = BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.clone()]))
        .with_ingress(ingress_pk.clone());
    let egress_pk = egress.public_key().clone();
    let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
    let egress_addr = egress.local_addr().to_string();
    let ingress = BlindIngressRelay::new(ingress_keys, BlindRelayPolicy::only([egress_addr.clone()]))
        .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
        .unwrap();
    let ingress_addr = ingress.local_addr().to_string();
    let route = BlindRoute {
        ingress_addr: &ingress_addr,
        ingress_pk: &ingress_pk,
        egress_addr: &egress_addr,
        egress_pk: &egress_pk,
        worker_addr: &worker_addr,
    };
    let mut tunnel = BlindDrgBin::open(BlindStreamClient::connect(&route, &BlindStreamConfig::default()).unwrap());

    let sp = http.stream_params().unwrap();
    let (lp, mask) = sp.to_layer_and_mask(false).unwrap();
    let iw = weights.to_int_weight("bonsai").unwrap();
    let sketch = DirectStreamSketch::build(&lp, &iw, &SeedSource::FixedForBenchmark(b"blind-onion")).unwrap();
    let w_int = weights.decode_int_weights().unwrap();
    let min_slot = d.slot();
    let signer = SessionSigner::new(tab_id, owner_sk.clone());
    let sc = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
    let sid = "blind-0";

    // Unbound sessions are refused through the tunnel just as they are directly.
    let err = tunnel
        .call(OP_STAGE_KSK, 0, StageKskBin::encode(sid, sc.upload()).unwrap())
        .unwrap_err();
    assert!(err.contains("stages key material only for a DRGTAB01 escrow"), "{err}");

    let seq = payer.next_seq();
    for tick in &payer.prepay(5_000).unwrap() {
        tunnel.call(OP_PAY_TAB_TICK, 0, encode_pay_tab_tick_req(tick).to_vec()).unwrap();
    }
    let mut stage = StageKskBin::encode(sid, sc.upload()).unwrap();
    signer.bind_at(sid, sc.upload(), min_slot).unwrap().append_to(&mut stage);
    tunnel.call(OP_STAGE_KSK, 0, stage).unwrap();

    let x: Vec<i8> = (0..DEFAULT_DIM_K).map(|k| (k % 7) as i8 - 3).collect();
    let (query, stream_query, pending) = sc.encrypt(&lp, &x).unwrap();
    let qauth = WorkerQueryAuth::sign(
        tab_id,
        seq,
        stream_query.dispute58_query_root().unwrap(),
        ksk_upload_dispute58_root(sc.upload()).unwrap(),
        min_slot,
        5_000,
        &query_key,
    );
    let req = QueryBinReq {
        tab: tab_id,
        seq,
        fee: 5_000,
        min_slot,
        m_rows: 1,
        session_id: Some(sid.into()),
        qauth: Some(qauth),
        query,
    };
    let reply = tunnel
        .call(OP_QUERY_COMPACT, FLAG_COMPACT_BSTAR_ONLY, req.encode().unwrap())
        .unwrap();
    let QueryCompactBinResp { receipt, resp } = QueryCompactBinResp::decode(&reply).unwrap();
    let released = payer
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
    let clear = sc.verify_and_decrypt(pending, &lp, &resp, &mask, &sketch).unwrap();
    for col in 0..128 {
        let expected: i64 = (0..DEFAULT_DIM_K).map(|k| i64::from(x[k]) * i64::from(w_int[k * 128 + col])).sum();
        assert_eq!(clear[col], expected, "col {col}");
    }
    for tick in &released {
        tunnel.call(OP_PAY_TAB_TICK, 0, encode_pay_tab_tick_req(tick).to_vec()).unwrap();
    }

    // The worker lands what the tunnel paid it on the shared VM.
    let voucher = srv
        .tab_verifier_voucher(tab.as_array(), &payer.open_args().allowance_id)
        .unwrap();
    let ticks = u64::from(voucher.tick);
    assert_eq!(ticks, u64::from(payer.released_ticks()));
    assert!(ticks >= 5, "the 5,000-atom answer is paid at 1,000 atoms a tick");
    let rep = submit_tab_claim(&mut d.rpc.lock().chain, &d.program_id, &d.operator, &tab, &voucher).unwrap();
    assert_eq!((u64::from(rep.claimed_ticks), rep.payout), (ticks, ticks * 1_000));
}
