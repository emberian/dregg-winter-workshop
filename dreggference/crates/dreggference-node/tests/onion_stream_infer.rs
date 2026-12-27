// SPDX-License-Identifier: AGPL-3.0-or-later
//! Packed `StreamReinsPIRe` over `DRGSTRM1` onion streams.
//!
//! The client sends one `DRGBIN01` request stream (`OP_STAGE_PACKED_KSK` with the Galois key, then
//! `OP_QUERY_PACKED_COMPACT` with the packed query and a signed Ed448 `QAUTH`) over `n = k + m`
//! relay-disjoint live 3-relay TCP conveyors, and gets back one reply stream (`b*`, `y_root` and the
//! worker's Ed448 + `ML-DSA-44` receipt) over the in-band SURBs. The relays see fixed-size cells
//! per simulated tick. The worker sees an RLWE ciphertext. The client checks the receipt and the
//! [`PackedDirectStreamSketch`] before any secret read.
//!
//! Faults, `m = 2` per tick in each direction: `R_1` of conveyor 0 overwrites the client's frame every
//! tick and a rotating exit relay corrupts every cell it delivers; on the way back one rotating
//! circuit's reply is dropped and another's is corrupted.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::proof_freivalds::exact_int_gemm;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, ksk_upload_dispute58_root, PackedDirectStreamSketch, PackedStreamLayerParams,
    PackedStreamServerLayer, StreamMaskPublic, StreamReinsPireProfile, StreamReject, StreamSession, Q_STREAM,
};
use dark_pouw::xof::SeedSource;
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SIGNATURE_LEN};
use dregg_onion::coded::stream::StreamLimits;
use dregg_onion::coded::{CodeParams, CodedMultiCircuitConveyor};
use dregg_onion::conveyor::{CellClass, ConveyorFaults, LiveTcpConveyor, ManualTickClock};
use dregg_onion::hornet::{
    decapsulate_worker_session_key, encapsulate_worker_session_key, generate_worker_keypair, ClientCircuit, RelayNode,
};
use dreggference_node::binwire::{
    DrgBinFrame, PackedEd448ReceiptBundle, QueryPackedCompactBinReq, QueryPackedCompactBinResp, StagePackedKskBin,
    FLAG_COMPACT_BSTAR_ONLY, FLAG_HAS_ED448_RECEIPT, FLAG_HAS_D58_OPEN_SIGS, FLAG_PACKED_MULTI_ROW, FRAME_HEADER_LEN,
    OP_QUERY_PACKED_COMPACT, OP_STAGE_PACKED_KSK,
};
use dreggference_node::onion_transport::{packed_query_reply_len, OnionExitBridge, OnionStreamClient};
use dreggference_node::worker_ed448::{WorkerEd448Signer, WorkerQueryAuth, WorkerStreamReceipt};
use dreggference_wire::pq_receipt::PqAttestation;
use dreggference_node::inference::Ptq1MatrixWorker;
use dreggference_node::stream_dispute::{
    produce_packed_row_d58_sigs_and_defenses, Ed448StreamReceiptExpectation, PackedModelCommitments,
    PendingPackedDispute58Evidence, StreamWorkerDefense, Verdict, WorkerCourtStrategy,
};
use dreggference_node::worker_signer::sign_packed_row_opens_with;
use dreggference_wire::col_dispute::{dispute58::FaultKind, ptq1_0_encode, TILE};
use ed25519_dalek::SigningKey;
use solana_address::Address;

const COURT: [u8; 32] = [0xd8; 32];

struct CourtFixture {
    model: PackedModelCommitments,
    // The challenger receives no worker defense material in its reply.
    // Supply it to the local court only after checking all signed evidence.
    defense: Mutex<Option<Vec<StreamWorkerDefense>>>,
}

const WORKER_ID: u32 = 5_150;
const BATCH: usize = 4;
const FIRST_TICK: u64 = 1;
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
    court: Option<Arc<CourtFixture>>,
    worker_ed25519: SigningKey,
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

    let (mut resp, record, _mask) = serving.srv.respond_packed_rows(&serving.w, &req.query, &stage.upload).unwrap();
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
    let (receipt, commitment_sig, commitment_pq) = signer.sign_receipt_and_commitment(receipt).unwrap();
    let mut flags = FLAG_PACKED_MULTI_ROW | FLAG_HAS_ED448_RECEIPT | FLAG_COMPACT_BSTAR_ONLY;
    let (per_row_y_roots, per_row_d58_open_sigs) = if let Some(fixture) = &serving.court {
        assert_eq!(req.court_id, COURT);
        let model = &fixture.model;
        let key = &serving.worker_ed25519;
        let (roots, sigs, defenses) = produce_packed_row_d58_sigs_and_defenses(
            &Address::new_from_array(COURT),
            model.scale_mode,
            model.scale_shift_s,
            &receipt.digest(),
            &model.w_mat_root(),
            &model.h_mat_roots(),
            model.case_a_len as u32,
            &req.query,
            &stage.upload,
            &resp,
            record.y(),
            &key.verifying_key().to_bytes(),
            |court, bodies| sign_packed_row_opens_with(key, court, bodies).map_err(|e| e.to_string()),
        ).unwrap();
        *fixture.defense.lock().unwrap() = Some(defenses);
        flags |= FLAG_HAS_D58_OPEN_SIGS;
        (roots, sigs)
    } else {
        (Vec::new(), Vec::new())
    };
    let body = QueryPackedCompactBinResp {
        resp,
        ed448_bundle: Some(PackedEd448ReceiptBundle {
            receipt,
            commitment_sig: commitment_sig.0,
            commitment_pq_sig: commitment_pq.signature,
            epoch: signer.epoch(),
            pq_root: signer.pq_root(),
        }),
        per_row_y_roots,
        per_row_d58_open_sigs,
    }
    .encode()
    .unwrap();
    let mut out = Vec::new();
    DrgBinFrame::response(query.stream_id, OP_QUERY_PACKED_COMPACT, flags, LAYER as u16, body).write_to(&mut out).unwrap();
    out
}

struct Client<'a> {
    plp: PackedStreamLayerParams,
    mask: &'a StreamMaskPublic,
    /// Built from two providers' images of additive probe shares: the client never holds `W`.
    sketch: PackedDirectStreamSketch,
    sk: Ed448SigningKey,
    worker_key: dregg_id::ed448::Ed448VerifyingKey,
    seq: u64,
    court_worker: Option<[u8; 32]>,
}

struct RoundTrip {
    result: Result<Vec<i64>, StreamReject>,
    sk_reads: u64,
    up_bytes: usize,
    down_bytes: usize,
    fwd_ticks: usize,
    reply_ticks: usize,
    evidence: Option<PendingPackedDispute58Evidence>,
}

struct Prepared {
    session: StreamSession,
    query: dark_pouw::stream_reinspire::PackedStreamBatchQuery,
    pending: dark_pouw::stream_reinspire::PackedStreamPending,
    auth: WorkerQueryAuth,
    frames: [DrgBinFrame; 2],
}

fn prepare(client: &mut Client<'_>, x: &[i8], rows: usize) -> Prepared {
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
    let stage = StagePackedKskBin::encode("s", client.plp.packed_rows as u32, client.plp.block_cols as u32, upload).unwrap();
    let q = QueryPackedCompactBinReq {
        tab: CHANNEL,
        seq: auth.seq,
        fee: auth.fee,
        court_id: if client.court_worker.is_some() { COURT } else { [0; 32] },
        min_slot: SLOT,
        session_id: "s".into(),
        qauth: Some(auth),
        query: query.clone(),
    }
    .encode()
    .unwrap();
    let frames = [
        DrgBinFrame { stream_id: 1, op: OP_STAGE_PACKED_KSK, flags: FLAG_PACKED_MULTI_ROW, matrix_idx: 0, payload: stage },
        DrgBinFrame { stream_id: 2, op: OP_QUERY_PACKED_COMPACT, flags: FLAG_PACKED_MULTI_ROW, matrix_idx: LAYER as u16, payload: q },
    ];
    Prepared { session, query, pending, auth, frames }
}

fn round_trip(client: &mut Client<'_>, onion: &mut OnionStreamClient, prepared: Prepared, rows: usize) -> RoundTrip {
    let Prepared { session, query, pending, auth, frames } = prepared;
    let upload = &session.upload()[0];
    let up_bytes: usize = frames.iter().map(|f| FRAME_HEADER_LEN + f.payload.len()).sum();

    let expect_len = packed_query_reply_len(rows, client.plp.base.n_cols)
        + if client.court_worker.is_some() { rows * (32 + 64) } else { 0 };
    let reply_ticks = onion.reply_ticks(expect_len);
    let first_tick = onion.next_tick();
    let mut replies = onion.call(&frames, expect_len).unwrap();
    let fwd_ticks = (onion.next_tick() - first_tick) as usize - reply_ticks;
    assert_eq!(replies.len(), 1);
    let frame = replies.pop().unwrap();
    let down_bytes = FRAME_HEADER_LEN + frame.payload.len();
    assert_eq!(frame.op, OP_QUERY_PACKED_COMPACT | 0x80);
    assert_eq!(down_bytes, expect_len);
    assert_eq!(frame.flags & FLAG_HAS_D58_OPEN_SIGS != 0, client.court_worker.is_some());
    let reply = QueryPackedCompactBinResp::decode(&frame.payload).unwrap();
    let bundle = reply.ed448_bundle.expect("receipt");
    let rc = bundle.receipt;
    // Receipt first: it must bind the client's QAUTH, this worker, this layer, and the b* it carries.
    rc.verify_against_client_auth(&auth, &reply.resp.dispute58_b_star_root().unwrap(), SLOT, 4).unwrap();
    assert!(bundle.verify_commitment_pq());
    let commitment = rc.to_fraud_envelope(
        bundle.epoch,
        bundle.pq_root,
        Ed448Signature(bundle.commitment_sig),
        &[],
    );
    dreggference_node::worker_ed448::verify_stream_column_envelope(&commitment).unwrap();
    assert_eq!((rc.worker, rc.model_id, rc.matrix_idx, rc.y_root), (client.worker_key, MODEL_ID, LAYER as u32, reply.resp.y_root));
    let result = session.verify_and_decrypt_packed(pending, &client.plp, &reply.resp, client.mask, &client.sketch);
    let evidence = client.court_worker.filter(|_| result.is_err()).map(|worker_ed25519| {
        assert_eq!(session.sk_reads(), 0);
        PendingPackedDispute58Evidence {
            weight_name: "onion-packed".into(),
            layer_id: LAYER,
            model_id: MODEL_ID,
            matrix_idx: LAYER as u32,
            query_index: auth.seq as usize,
            sk_reads_at_capture: session.sk_reads(),
            reject_reason: result.as_ref().err().copied(),
            court_id: Address::new_from_array(COURT),
            worker_ed25519,
            qauth: auth,
            worker_receipt: rc,
            ed448_commitment_sig: bundle.commitment_sig,
            ed448_commitment_pq: bundle.commitment_pq(),
            ed448_epoch: bundle.epoch,
            ed448_pq_root: bundle.pq_root,
            query,
            upload_ksk: upload.clone(),
            response: reply.resp,
            per_row_y_roots: reply.per_row_y_roots,
            per_row_d58_open_sigs: reply.per_row_d58_open_sigs,
            per_row_worker_defense: None,
        }
    });
    RoundTrip {
        evidence,
        result,
        sk_reads: session.sk_reads(),
        up_bytes,
        down_bytes,
        fwd_ticks,
        reply_ticks,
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
    run_stream(8, weight_for_test(), None);
}

#[test]
fn packed_onion_signed_rejection_reaches_standalone_court() {
    // A smaller real PTQ1 tile keeps the full per-row H trees bounded.
    // Preserve the original high-volume transport exercise separately.
    let rows = 2usize;
    let mut tiles = Vec::new();
    for col in 0..TILE {
        let trits = std::array::from_fn(|i| ((i * 7 + col) % 3) as i8 - 1);
        tiles.extend_from_slice(&ptq1_0_encode(&trits, 7));
    }
    tiles.extend_from_slice(&[7; TILE]);
    let ptq = Ptq1MatrixWorker::new_with_k(rows as u32, TILE as u32, TILE as u32)
        .unwrap().with_weight_tiles(tiles).unwrap();
    let w = ptq.to_int_weight("onion-packed").unwrap();
    let params = StreamReinsPireProfile::Everyday80.params();
    let bc = default_packed_block_cols(params.n, w.k, rows).unwrap();
    let model = PackedModelCommitments::from_ptq1_packed(
        ptq.weight_tiles(), w.k, w.n, &w, &params, &CRS, LAYER, rows, bc,
    ).unwrap();
    run_stream(rows, w, Some(Arc::new(CourtFixture { model, defense: Mutex::new(None) })));
}

fn run_stream(rows: usize, w: IntWeight, court: Option<Arc<CourtFixture>>) {
    let class = CellClass::Stream40KiB;
    let params = CodeParams::new(2, 2).unwrap();
    let n = params.n();
    let p = StreamReinsPireProfile::Everyday80.params();
    let bc = default_packed_block_cols(p.n, w.k, rows).unwrap();
    let t = Instant::now();
    let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, LAYER, &w, rows, bc).unwrap();
    let setup_s = t.elapsed().as_secs_f64();
    let plp = srv.public;

    let worker_kp = generate_worker_keypair();
    let (capsule, client_wk) = encapsulate_worker_session_key(&worker_kp.public, WORKER_ID).unwrap();
    let worker_wk = decapsulate_worker_session_key(&worker_kp, &capsule, WORKER_ID).unwrap();
    let worker_sk = Ed448SigningKey::from_seed([0x5a; 57]);
    let worker_key = worker_sk.verifying_key();
    let worker_ed25519 = SigningKey::from_bytes(&[0x47; 32]);
    let court_worker = court.as_ref().map(|_| worker_ed25519.verifying_key().to_bytes());
    let serving = Serving {
        srv,
        w: w.clone(),
        worker_ed25519,
        court: court.clone(),
        signer: Mutex::new(WorkerEd448Signer::new(worker_sk, 1, [0x77; 32])),
        lie_on: BTreeSet::from([1]),
    };
    let served = Arc::new(AtomicUsize::new(0));
    let served_by_hub = served.clone();
    let hub = Arc::new(OnionExitBridge::new(n, class, &worker_wk, StreamLimits::default(), move |request: &[u8]| {
        serve(&serving, served_by_hub.fetch_add(1, Ordering::SeqCst), request)
    }));

    // Two providers hold the public weights; each sees one additive share of the client's probes.
    let shares = PackedDirectStreamSketch::sample_probe_shares(&plp, 2, 2, &SeedSource::OsEntropy).unwrap();
    let images: Vec<_> = shares.iter().map(|sh| PackedDirectStreamSketch::probe_images(&plp, &w, sh).unwrap()).collect();
    let sketch = PackedDirectStreamSketch::from_linear_shares(&plp, &shares, &images).unwrap();
    let mut client = Client { plp, mask: &mask, sketch, sk: Ed448SigningKey::from_seed([0x1c; 57]), worker_key, seq: 0, court_worker };

    let x: Vec<i8> = (0..rows * w.k).map(|i| ((i * 13 + 5) % 15) as i8 - 7).collect();
    let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
    let truth: Vec<i64> = exact_int_gemm(&xi, &w.w, rows, w.k, w.n).into_iter().map(|v| v as i64).collect();

    // Both worker and entry sockets expire after 30 seconds of silence. Compute the
    // projections, reference product and both independent queries before
    // starting any conveyor, before its worker starts waiting on TCP.
    let t = Instant::now();
    let first = prepare(&mut client, &x, rows);
    let prepared_s = t.elapsed().as_secs_f64();
    let second = prepare(&mut client, &x, rows);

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
        // One synchronous session per conveyor. Its owner advances the simulated epoch
        // once the exit has delivered a whole batch, even when the reply is dropped.
        let schedule = ManualTickClock::new(FIRST_TICK);
        conveyors.push(
            LiveTcpConveyor::start_with_clock(relays, cohort_id, t_start, t_end, WORKER_ID, BATCH, class, faults, schedule.clock(), move |tick, mut cells| {
                assert_eq!(tick, schedule.now());
                if i == 1 + tick as usize % (n - 1) {
                    cells.iter_mut().for_each(|c| c[64] ^= 0x08);
                }
                let mut reply = hub.deposit(i, tick, cells);
                schedule.advance_to(tick + 1);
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
    let entries = conveyors.iter().map(|c| c.connect().unwrap()).collect();
    let mut onion = OnionStreamClient::new(coded, entries, class, params, FIRST_TICK).unwrap();
    let t = Instant::now();
    let honest = round_trip(&mut client, &mut onion, first, rows);
    let honest_s = prepared_s + t.elapsed().as_secs_f64();
    assert_eq!(honest.result.as_deref(), Ok(truth.as_slice()));
    assert_eq!(honest.sk_reads, 1);
    assert!(honest.evidence.is_none());
    if court.is_none() {
        assert!(honest.up_bytes > 200 * 1024 && honest.down_bytes > 100 * 1024);
        assert!(honest.fwd_ticks > 1 && honest.reply_ticks > 1);
    }

    let liar = round_trip(&mut client, &mut onion, second, rows);
    assert_eq!(liar.result, Err(StreamReject::Direct));
    assert_eq!(liar.sk_reads, 0, "a signed lie is rejected before any secret read");
    assert!(client.sketch.is_retired());

    if let Some(fixture) = court {
        let mut ev = liar.evidence.expect("signed rejection");
        let expected = Ed448StreamReceiptExpectation {
            worker: worker_key, model_id: MODEL_ID, matrix_idx: LAYER as u32, m_rows: rows as u32,
        };
        let worker_pk = court_worker.unwrap();
        ev.verify_admissibility(&fixture.model, &expected, &worker_pk, SLOT, 4).unwrap();
        ev.per_row_d58_open_sigs[0][0] ^= 1;
        assert!(ev.verify_admissibility(&fixture.model, &expected, &worker_pk, SLOT, 4).is_err());
        ev.per_row_d58_open_sigs[0][0] ^= 1;
        ev.per_row_worker_defense = fixture.defense.lock().unwrap().take();
        let challenge = ev.challenger(&fixture.model).unwrap();
        assert_eq!(challenge.locate_bad_cell(), Some((0, 5)));
        let outcome = challenge.drive_standalone_dispute58(
            &ev, &expected, &worker_pk, Address::new_from_array([0x22; 32]),
            SLOT + 1, SLOT, 4, WorkerCourtStrategy::BestDefense { lie_step: 0 }, None, None,
        ).unwrap();
        assert_eq!(outcome.court_outcome.verdict, Verdict::SlashWorker);
        assert_eq!(outcome.court_outcome.fault_kind, FaultKind::CaseAStepFault);
    }

    let failures = hub.take_failures();
    assert!(failures.is_empty(), "worker-side stream failures: {failures:?}");
    assert_eq!(served.load(Ordering::SeqCst), 2);
    let total_ticks = (honest.fwd_ticks + honest.reply_ticks + liar.fwd_ticks + liar.reply_ticks) as u64;
    assert_eq!(conveyors[0].r2_tamper_count.load(Ordering::Relaxed), total_ticks);
    eprintln!(
        "ONION_INFER | Everyday80 R={rows} K={} N={} | setup {setup_s:.2} s | up {:.1} KiB in {} ticks, down {:.1} KiB in {} ticks | honest round {honest_s:.2} s | {} cells/tick/circuit of {} B",
        w.k, w.n, honest.up_bytes as f64 / 1024.0,
        honest.fwd_ticks,
        honest.down_bytes as f64 / 1024.0,
        honest.reply_ticks,
        BATCH,
        class.payload_bytes(),
    );
    drop(onion);
    for c in conveyors {
        c.shutdown();
    }
}
