// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Packed `StreamReinsPIRe` over `DRGSTRM1` onion streams.
//!
//! The client sends one `DRGBIN01` request stream (`OP_STAGE_PACKED_KSK` with the Galois key, then
//! `OP_QUERY_PACKED_COMPACT` with the packed query and a signed Ed448 `QAUTH`) over `n = k + m`
//! relay-disjoint live 3-relay TCP conveyors, and gets back one reply stream (`b*`, `y_root` and the
//! worker's Ed448 + `ML-DSA-44` receipt) over the in-band SURBs. The relays see fixed-size cells at a
//! constant rate; the worker sees an RLWE ciphertext; the client checks the receipt and the
//! [`PackedDirectStreamSketch`] before any secret read.
//!
//! Faults, `m = 2` per tick in each direction: `R_1` of conveyor 0 overwrites the client's frame every
//! tick and a rotating exit relay corrupts every cell it delivers; on the way back one rotating
//! circuit's reply is dropped and another's is corrupted.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::Ordering;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::proof_freivalds::exact_int_gemm;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, ksk_upload_dispute58_root, PackedDirectStreamSketch, PackedStreamLayerParams,
    PackedStreamResponse, PackedStreamServerLayer, StreamMaskPublic, StreamReinsPireProfile, StreamReject, StreamSession,
    Q_STREAM,
};
use dark_pouw::xof::SeedSource;
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SIGNATURE_LEN};
use dregg_onion::coded::stream::{stream_reply_ticks, CodedStreamAssembler, StreamEvent, StreamLimits};
use dregg_onion::coded::{derive_stripe_key, CodeParams, CodedMultiCircuitConveyor};
use dregg_onion::conveyor::{pack_e2e_cover_cell, CellClass, ConveyorFaults, LiveTcpConveyor, TcpConveyorClient};
use dregg_onion::hornet::{
    decapsulate_worker_session_key, encapsulate_worker_session_key, generate_worker_keypair, BackwardPacket,
    ClientCircuit, ForwardPacket, RelayNode,
};
use dreggference_node::binwire::{
    DrgBinFrame, PackedEd448ReceiptBundle, QueryPackedCompactBinReq, QueryPackedCompactBinResp, StagePackedKskBin,
    FLAG_COMPACT_BSTAR_ONLY, FLAG_HAS_ED448_RECEIPT, FLAG_PACKED_MULTI_ROW, OP_QUERY_PACKED_COMPACT,
    OP_STAGE_PACKED_KSK,
};
use dreggference_node::worker_ed448::{
    WorkerEd448Signer, WorkerQueryAuth, WorkerStreamReceipt, WORKER_STREAM_RECEIPT_WIRE_BYTES,
};
use dreggference_wire::pq_receipt::PqAttestation;

const WORKER_ID: u32 = 5_150;
const BATCH: usize = 4;
const CRS: [u8; 32] = [0x3e; 32];
const LAYER: u64 = 12;
const MODEL_ID: u64 = 2;
const CHANNEL: [u8; 32] = [0xA7; 32];
const SLOT: u64 = 4_000;

/// The worker's public layer and signing state.
struct Serving {
    srv: PackedStreamServerLayer,
    w: IntWeight,
    signer: Mutex<WorkerEd448Signer>,
    /// Requests answered with a corrupted, signed `b*`.
    lie_on: BTreeSet<usize>,
}

/// One request stream into one reply body (`DRGBIN01` frames in, one frame out).
fn serve(serving: &Serving, served: usize, request: &[u8]) -> Vec<u8> {
    let mut cur = request;
    let stage = DrgBinFrame::read_from(&mut cur).unwrap().unwrap();
    let query = DrgBinFrame::read_from(&mut cur).unwrap().unwrap();
    assert!(cur.is_empty() && stage.op == OP_STAGE_PACKED_KSK && query.op == OP_QUERY_PACKED_COMPACT);
    let stage = StagePackedKskBin::decode(&stage.payload).unwrap();
    let req = QueryPackedCompactBinReq::decode(&query.payload).unwrap();
    let auth = req.qauth.expect("QAUTH");
    assert!(auth.verify());
    assert_eq!(Some(auth.query_root), req.query.dispute58_query_root());
    assert_eq!(Some(auth.ksk_root), ksk_upload_dispute58_root(std::slice::from_ref(&stage.upload)));

    let (mut resp, _record, _mask) = serving.srv.respond_packed_rows(&serving.w, &req.query, &stage.upload).unwrap();
    if serving.lie_on.contains(&served) {
        resp.b_star[5] = (resp.b_star[5] + 1) % Q_STREAM;
    }
    let receipt = WorkerStreamReceipt {
        channel: auth.channel,
        worker: serving.signer.lock().unwrap().verifying_key(),
        model_id: MODEL_ID,
        matrix_idx: LAYER as u32,
        m_rows: req.query.packed_rows as u32,
        seq: auth.seq,
        issued_slot: auth.min_slot,
        query_root: auth.query_root,
        ksk_root: auth.ksk_root,
        y_root: resp.y_root,
        b_star_root: resp.dispute58_b_star_root().unwrap(),
        fee: auth.fee,
        signature: Ed448Signature([0; SIGNATURE_LEN]),
        pq: PqAttestation::UNSIGNED,
    };
    let mut signer = serving.signer.lock().unwrap();
    let (receipt, commitment_sig) = signer.sign_receipt_and_commitment(receipt).unwrap();
    let body = QueryPackedCompactBinResp {
        resp,
        ed448_bundle: Some(PackedEd448ReceiptBundle {
            receipt,
            commitment_sig: commitment_sig.0,
            epoch: signer.epoch(),
            pq_root: signer.pq_root(),
        }),
        per_row_y_roots: Vec::new(),
        per_row_d58_open_sigs: Vec::new(),
    }
    .encode()
    .unwrap();
    let flags = FLAG_PACKED_MULTI_ROW | FLAG_HAS_ED448_RECEIPT | FLAG_COMPACT_BSTAR_ONLY;
    let mut out = Vec::new();
    DrgBinFrame::response(query.stream_id, OP_QUERY_PACKED_COMPACT, flags, LAYER as u16, body).write_to(&mut out).unwrap();
    out
}

struct HubState {
    deposits: BTreeMap<u64, Vec<Option<Vec<Vec<u8>>>>>,
    processed: BTreeSet<u64>,
    assembler: CodedStreamAssembler,
    pending: BTreeMap<u64, Vec<Option<BackwardPacket>>>,
    served: usize,
    failures: Vec<String>,
}

/// The worker behind `n` conveyors: the last exit handler of a tick runs the assembler; each handler
/// returns its own circuit's reply shard.
struct WorkerHub {
    n: usize,
    class: CellClass,
    stripe_key: [u8; 32],
    serving: Serving,
    state: Mutex<HubState>,
    cv: Condvar,
}

impl WorkerHub {
    fn deposit(&self, i: usize, tick: u64, cells: Vec<Vec<u8>>) -> Option<BackwardPacket> {
        let mut st = self.state.lock().unwrap();
        let n = self.n;
        let slot = st.deposits.entry(tick).or_insert_with(|| vec![None; n]);
        slot[i] = Some(cells);
        if slot.iter().all(Option::is_some) {
            let all: Vec<Vec<u8>> = st.deposits.remove(&tick).unwrap().into_iter().flatten().flatten().collect();
            for ev in st.assembler.ingest_exit_cells(self.class, tick, &all) {
                match ev {
                    StreamEvent::Progress { .. } => {}
                    StreamEvent::Complete(s) => {
                        let body = serve(&self.serving, st.served, &s.payload);
                        st.served += 1;
                        let reply = s.reply.expect("request provisions reply ticks");
                        match reply.seal_reply(self.class, &self.stripe_key, &body) {
                            Ok(ticks) => {
                                for (t, pkts) in ticks {
                                    st.pending.insert(t, pkts.into_iter().map(Some).collect());
                                }
                            }
                            Err(e) => st.failures.push(format!("seal_reply: {e:?}")),
                        }
                    }
                    failed => st.failures.push(format!("{failed:?}")),
                }
            }
            st.processed.insert(tick);
            self.cv.notify_all();
        } else {
            st = self.cv.wait_timeout_while(st, Duration::from_secs(120), |s| !s.processed.contains(&tick)).unwrap().0;
        }
        st.pending.get_mut(&tick).and_then(|v| v[i].take())
    }
}

/// Exact reply length of one `OP_QUERY_PACKED_COMPACT` frame for `rows x n_cols` outputs.
fn reply_len(rows: usize, n_cols: usize) -> usize {
    let resp = PackedStreamResponse { packed_rows: rows, n_cols, b_star: vec![0; rows * n_cols], y_root: [0; 32] };
    16 + 4 + resp.wire_bytes() + 1 + WORKER_STREAM_RECEIPT_WIRE_BYTES + SIGNATURE_LEN + 8 + 32 + 2
}

fn send(clients: &mut [TcpConveyorClient], tick: u64, pkts: Vec<ForwardPacket>) -> Vec<Vec<BackwardPacket>> {
    std::thread::scope(|s| {
        let handles: Vec<_> =
            clients.iter_mut().zip(pkts).map(|(c, p)| s.spawn(move || c.send_tick(tick, &[p]).unwrap())).collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

struct Client<'a> {
    plp: PackedStreamLayerParams,
    mask: &'a StreamMaskPublic,
    /// Built from two providers' images of additive probe shares: the client never holds `W`.
    sketch: PackedDirectStreamSketch,
    sk: Ed448SigningKey,
    worker_key: dregg_id::ed448::Ed448VerifyingKey,
    seq: u64,
}

struct RoundTrip {
    result: Result<Vec<i64>, StreamReject>,
    sk_reads: u64,
    up_bytes: usize,
    down_bytes: usize,
    fwd_ticks: usize,
    reply_ticks: usize,
    end_tick: u64,
}

#[allow(clippy::too_many_arguments)]
fn round_trip(
    client: &mut Client<'_>,
    coded: &CodedMultiCircuitConveyor,
    clients: &mut [TcpConveyorClient],
    class: CellClass,
    params: CodeParams,
    base_tick: u64,
    x: &[i8],
    rows: usize,
) -> RoundTrip {
    let p = client.plp.base.params;
    let session = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
    let (query, pending) = session.query_packed_rows(&client.plp, x, rows).unwrap();
    let upload = &session.upload()[0];
    let auth = WorkerQueryAuth::sign(
        CHANNEL,
        client.seq,
        query.dispute58_query_root().unwrap(),
        ksk_upload_dispute58_root(std::slice::from_ref(upload)).unwrap(),
        SLOT,
        25,
        &client.sk,
    );
    client.seq += 1;
    let mut request = Vec::new();
    let stage = StagePackedKskBin::encode("s", client.plp.packed_rows as u32, client.plp.block_cols as u32, upload).unwrap();
    DrgBinFrame { stream_id: 1, op: OP_STAGE_PACKED_KSK, flags: FLAG_PACKED_MULTI_ROW, matrix_idx: 0, payload: stage }
        .write_to(&mut request)
        .unwrap();
    let q = QueryPackedCompactBinReq {
        tab: CHANNEL,
        seq: auth.seq,
        fee: auth.fee,
        court_id: [0; 32],
        min_slot: SLOT,
        session_id: "s".into(),
        qauth: Some(auth),
        query,
    }
    .encode()
    .unwrap();
    DrgBinFrame { stream_id: 2, op: OP_QUERY_PACKED_COMPACT, flags: FLAG_PACKED_MULTI_ROW, matrix_idx: LAYER as u16, payload: q }
        .write_to(&mut request)
        .unwrap();

    let expect_len = reply_len(rows, client.plp.base.n_cols);
    let reply_ticks = stream_reply_ticks(class, params, expect_len);
    let emitted = coded.emit_stream_with_surbs(base_tick, reply_ticks, &request, &StreamLimits::default()).unwrap();
    let fwd_ticks = emitted.ticks.len();
    let mut handle = emitted.reply.expect("reply provisioned");
    for tick in emitted.ticks {
        assert!(tick.packets.iter().all(|p| p.payload.len() == class.payload_bytes()));
        let replies = send(clients, tick.tick_id, tick.packets);
        assert!(replies.iter().all(|r| r.len() == BATCH));
    }
    let mut body = None;
    for tick in handle.tick_ids() {
        let pkts: Vec<ForwardPacket> = coded
            .circuits()
            .iter()
            .map(|c: &ClientCircuit| c.build_forward(tick, &pack_e2e_cover_cell(c.worker_key(), tick, c.cohort_id, class).unwrap()))
            .collect();
        let replies = send(clients, tick, pkts);
        assert!(replies.iter().all(|b| b.len() == BATCH && b.iter().all(|x| x.payload.len() == class.payload_bytes())));
        for ev in coded.open_stream_reply_tick(&mut handle, tick, &replies).unwrap() {
            match ev {
                StreamEvent::Progress { .. } => {}
                StreamEvent::Complete(s) => body = Some(s.payload),
                failed => panic!("reply stream failed: {failed:?}"),
            }
        }
    }
    let body = body.expect("reply stream completes in its last provisioned tick");
    let end_tick = handle.tick_ids().end;

    let mut cur = body.as_slice();
    let frame = DrgBinFrame::read_from(&mut cur).unwrap().unwrap();
    assert_eq!(frame.op, OP_QUERY_PACKED_COMPACT | 0x80);
    let reply = QueryPackedCompactBinResp::decode(&frame.payload).unwrap();
    let bundle = reply.ed448_bundle.expect("receipt");
    let rc = bundle.receipt;
    // Receipt first: it must bind the client's QAUTH, this worker, this layer, and the b* it carries.
    rc.verify_against_client_auth(&auth, &reply.resp.dispute58_b_star_root().unwrap(), SLOT, 4).unwrap();
    assert_eq!((rc.worker, rc.model_id, rc.matrix_idx, rc.y_root), (client.worker_key, MODEL_ID, LAYER as u32, reply.resp.y_root));
    let result = session.verify_and_decrypt_packed(pending, &client.plp, &reply.resp, client.mask, &client.sketch);
    RoundTrip {
        result,
        sk_reads: session.sk_reads(),
        up_bytes: request.len(),
        down_bytes: body.len(),
        fwd_ticks,
        reply_ticks,
        end_tick,
    }
}

fn weight_for_test() -> IntWeight {
    let (k, n) = (2048usize, 2048usize);
    let mut s = 0x0A10_5EEDu64;
    let w = (0..k * n)
        .map(|_| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (((s >> 33) % 3) as i64 - 1) as i8 * 7
        })
        .collect();
    IntWeight::from_integers(k, n, w).unwrap()
}

/// `Everyday80` (`n = 2048`), `K = N = 2048`, `R = 8`: a `~232 KiB` request (`116 KiB` Galois key + `116 KiB`
/// packed query) and a `~117 KiB` reply, each a multi-tick `DRGSTRM1` stream over `k = 2, m = 2` live onion
/// conveyors with `m` faults per tick each way. Round 1 decodes exactly; in round 2 the worker signs a
/// corrupted `b*`, which the onion delivers intact and the client rejects with no secret read.
#[test]
fn packed_stream_reinspire_over_live_drgstrm1_onion_with_relay_faults() {
    let class = CellClass::Stream40KiB;
    let params = CodeParams::new(2, 2).unwrap();
    let n = params.n();
    let p = StreamReinsPireProfile::Everyday80.params();
    let rows = 8usize;
    let w = weight_for_test();
    let bc = default_packed_block_cols(p.n, w.k, rows).unwrap();
    let t = Instant::now();
    let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, LAYER, &w, rows, bc).unwrap();
    let setup_s = t.elapsed().as_secs_f64();
    let plp = srv.public;

    let worker_kp = generate_worker_keypair();
    let (capsule, client_wk) = encapsulate_worker_session_key(&worker_kp.public, WORKER_ID).unwrap();
    let worker_wk = decapsulate_worker_session_key(&worker_kp, &capsule, WORKER_ID).unwrap();
    let stripe_key = derive_stripe_key(&worker_wk);
    let worker_sk = Ed448SigningKey::from_seed([0x5a; 57]);
    let worker_key = worker_sk.verifying_key();
    let hub = Arc::new(WorkerHub {
        n,
        class,
        stripe_key,
        serving: Serving {
            srv,
            w: weight_for_test(),
            signer: Mutex::new(WorkerEd448Signer::new(worker_sk, 1, [0x77; 32])),
            lie_on: BTreeSet::from([1]),
        },
        state: Mutex::new(HubState {
            deposits: BTreeMap::new(),
            processed: BTreeSet::new(),
            assembler: CodedStreamAssembler::forward(&stripe_key, StreamLimits::default()),
            pending: BTreeMap::new(),
            served: 0,
            failures: Vec::new(),
        }),
        cv: Condvar::new(),
    });

    let (t_start, t_end) = (0u32, 400u32);
    let mut conveyors = Vec::with_capacity(n);
    let mut circuits = Vec::with_capacity(n);
    for i in 0..n {
        let base = 7_300 + 3 * i as u32;
        let relays = [RelayNode::new(base), RelayNode::new(base + 1), RelayNode::new(base + 2)];
        let cohort_id = 1_300 + i as u32;
        circuits.push(ClientCircuit::setup_with_worker_key(&relays, WORKER_ID, cohort_id, t_start, t_end, client_wk).unwrap());
        let faults = if i == 0 { ConveyorFaults { r1_corrupt_slot: Some(0), ..Default::default() } } else { ConveyorFaults::default() };
        let hub = hub.clone();
        conveyors.push(
            LiveTcpConveyor::start(relays, cohort_id, t_start, t_end, WORKER_ID, BATCH, class, faults, move |tick, mut cells| {
                if i == 1 + tick as usize % (n - 1) {
                    cells.iter_mut().for_each(|c| c[64] ^= 0x08);
                }
                let mut reply = hub.deposit(i, tick, cells);
                if i == tick as usize % n {
                    reply = None;
                } else if i == (tick as usize + 1) % n {
                    if let Some(r) = reply.as_mut() {
                        r.payload[100] ^= 0x01;
                    }
                }
                reply.into_iter().collect()
            })
            .unwrap(),
        );
    }
    let coded = CodedMultiCircuitConveyor::from_circuits(circuits, params, class).unwrap();
    let mut clients: Vec<TcpConveyorClient> = conveyors.iter().map(|c| c.connect().unwrap()).collect();
    // Two providers hold the public weights; each sees one additive share of the client's probes.
    let shares = PackedDirectStreamSketch::sample_probe_shares(&plp, 2, 2, &SeedSource::OsEntropy).unwrap();
    let images: Vec<_> = shares.iter().map(|sh| PackedDirectStreamSketch::probe_images(&plp, &w, sh).unwrap()).collect();
    let sketch = PackedDirectStreamSketch::from_linear_shares(&plp, &shares, &images).unwrap();
    let mut client = Client { plp, mask: &mask, sketch, sk: Ed448SigningKey::from_seed([0x1c; 57]), worker_key, seq: 0 };

    let x: Vec<i8> = (0..rows * w.k).map(|i| ((i * 13 + 5) % 15) as i8 - 7).collect();
    let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
    let truth: Vec<i64> = exact_int_gemm(&xi, &w.w, rows, w.k, w.n).into_iter().map(|v| v as i64).collect();

    let t = Instant::now();
    let honest = round_trip(&mut client, &coded, &mut clients, class, params, 1, &x, rows);
    let honest_s = t.elapsed().as_secs_f64();
    assert_eq!(honest.result.as_deref(), Ok(truth.as_slice()));
    assert_eq!(honest.sk_reads, 1);
    assert!(honest.up_bytes > 200 * 1024 && honest.down_bytes > 100 * 1024);
    assert!(honest.fwd_ticks > 1 && honest.reply_ticks > 1);

    let liar = round_trip(&mut client, &coded, &mut clients, class, params, honest.end_tick, &x, rows);
    assert_eq!(liar.result, Err(StreamReject::Direct));
    assert_eq!(liar.sk_reads, 0, "a signed lie is rejected before any secret read");
    assert!(client.sketch.is_retired());

    {
        let st = hub.state.lock().unwrap();
        assert!(st.failures.is_empty(), "worker-side stream failures: {:?}", st.failures);
        assert_eq!(st.served, 2);
    }
    let total_ticks = (honest.fwd_ticks + honest.reply_ticks + liar.fwd_ticks + liar.reply_ticks) as u64;
    assert_eq!(conveyors[0].r2_tamper_count.load(Ordering::Relaxed), total_ticks);
    eprintln!(
        "ONION_INFER | Everyday80 R={rows} K=N=2048 | setup {setup_s:.2} s | up {:.1} KiB in {} ticks, down {:.1} KiB in {} ticks | honest round {honest_s:.2} s | {} cells/tick/circuit of {} B",
        honest.up_bytes as f64 / 1024.0,
        honest.fwd_ticks,
        honest.down_bytes as f64 / 1024.0,
        honest.reply_ticks,
        BATCH,
        class.payload_bytes(),
    );
    drop(clients);
    for c in conveyors {
        c.shutdown();
    }
}
