// SPDX-License-Identifier: Apache-2.0 OR MIT
use super::*;

use std::collections::BTreeSet;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Condvar, Mutex};
use std::time::Duration;

use crate::conveyor::{pack_e2e_cover_cell, ConveyorFaults, LiveTcpConveyor, TcpConveyorClient};
use crate::hornet::{
    decapsulate_worker_session_key, encapsulate_worker_session_key, generate_worker_keypair,
    RelayNode,
};

const KEY: [u8; 32] = [0x3c; 32];
const SMALL_SHARD: usize = CodedMultiCircuitConveyor::shard_capacity(CellClass::Small4KiB);

fn random_payload(len: usize) -> Vec<u8> {
    let mut p = vec![0u8; len];
    OsRng.fill_bytes(&mut p);
    p
}

fn seal(
    params: CodeParams,
    base_tick: u64,
    payload: &[u8],
    stream_id: Option<[u8; 16]>,
) -> SealedStream {
    seal_stream_chunks(
        &KEY,
        StripeDirection::StreamForward,
        base_tick,
        params,
        SMALL_SHARD,
        payload,
        1,
        (0, 0),
        DEFAULT_MAX_STREAM_BYTES,
        stream_id,
    )
    .unwrap()
}

/// Deliver tick `j` of `sealed` with the shard indices in `erase` removed, the first surviving
/// shard corrupted when `corrupt` is set.
fn deliver(
    asm: &mut CodedStreamAssembler,
    tick: u64,
    msgs: &[Vec<u8>],
    erase: &[usize],
    corrupt: bool,
) -> Vec<StreamEvent> {
    let mut kept: Vec<Vec<u8>> = msgs
        .iter()
        .enumerate()
        .filter(|(i, _)| !erase.contains(i))
        .map(|(_, m)| m.clone())
        .collect();
    if corrupt {
        kept[0][SHARD_HEADER_LEN + 9] ^= 0x40;
    }
    asm.ingest_msgs(tick, kept.iter().map(Vec::as_slice))
}

#[test]
fn stream_survives_m_erasures_every_tick_and_reports_loss_beyond_m_in_its_tick() {
    let params = CodeParams::new(3, 2).unwrap();
    let payload = random_payload(100_000);
    let sealed = seal(params, 40, &payload, None);
    let t = sealed.ticks.len();
    assert_eq!(t, payload.len().div_ceil(stream_chunk_capacity(params, SMALL_SHARD)));

    let mut asm = CodedStreamAssembler::forward(&KEY, StreamLimits::default());
    let mut done = None;
    for (j, msgs) in sealed.ticks.iter().enumerate() {
        // One dropped and one corrupted shard per tick, on rotating circuits.
        let events = deliver(&mut asm, 40 + j as u64, msgs, &[j % 5], j % 2 == 0);
        for ev in events {
            match ev {
                StreamEvent::Progress { received, total, .. } => {
                    assert_eq!((received, total), (j + 1, t));
                }
                StreamEvent::Complete(s) => done = Some((j, s)),
                other => panic!("unexpected {other:?}"),
            }
        }
    }
    let (j, s) = done.expect("stream completes");
    assert_eq!(j, t - 1, "completes in the tick of its last chunk");
    assert_eq!(s.payload, payload);
    assert_eq!(s.stream_id, sealed.stream_id);
    assert!(s.reply.is_none());
    assert_eq!(asm.open_streams(), 0);

    // m + 1 erasures on chunk 2: the stream is reported lost in tick base + 2, nothing later.
    let sealed = seal(params, 100, &payload, None);
    let mut lost = Vec::new();
    for (j, msgs) in sealed.ticks.iter().enumerate() {
        let erase: &[usize] = if j == 2 { &[0, 2, 4] } else { &[] };
        for ev in deliver(&mut asm, 100 + j as u64, msgs, erase, false) {
            if let StreamEvent::Failed { failure, .. } = ev {
                lost.push((j, failure));
            }
        }
    }
    assert_eq!(
        lost,
        vec![(2, StreamFailure::ChunkLost { chunk_idx: 2, tick: 102 })]
    );
    assert_eq!(asm.open_streams(), 0);
}

#[test]
fn spliced_reordered_or_retyped_chunks_never_assemble() {
    let params = CodeParams::new(2, 1).unwrap();
    let id = [0x77; 16];
    let a = random_payload(30_000);
    let mut b = a.clone();
    b[20_000] ^= 1;
    let sa = seal(params, 10, &a, Some(id));
    let sb = seal(params, 10, &b, Some(id));
    assert_eq!(sa.ticks.len(), 4);

    // Same stream id and shape, chunk 2 taken from the other stream: its carried stream tag
    // disagrees with the one the stream opened with.
    let mut asm = CodedStreamAssembler::forward(&KEY, StreamLimits::default());
    let mut events = Vec::new();
    for j in 0..4 {
        let src = if j == 2 { &sb } else { &sa };
        events.extend(deliver(&mut asm, 10 + j as u64, &src.ticks[j], &[], false));
    }
    assert!(events.iter().any(|e| matches!(
        e,
        StreamEvent::Failed { failure: StreamFailure::Malformed, .. }
    )));
    assert!(!events.iter().any(|e| matches!(e, StreamEvent::Complete(_))));

    // Chunk 2 keeps stream A's header and tag but carries stream B's bytes: every stripe
    // authenticates, and the recomputed whole-stream tag rejects the assembly.
    let open_chunk = |s: &SealedStream, j: usize| {
        open_stripe(
            &KEY,
            StripeDirection::StreamForward,
            10 + j as u64,
            s.ticks[j].iter().map(Vec::as_slice),
        )
        .unwrap()
        .payload
    };
    let mut forged = open_chunk(&sa, 2);
    let b2 = open_chunk(&sb, 2);
    forged[STREAM_CHUNK_HEADER_LEN..].copy_from_slice(&b2[STREAM_CHUNK_HEADER_LEN..]);
    assert_ne!(forged, open_chunk(&sa, 2));
    let forged_msgs =
        seal_stripe(&KEY, StripeDirection::StreamForward, 12, params, SMALL_SHARD, &forged).unwrap();
    let mut asm = CodedStreamAssembler::forward(&KEY, StreamLimits::default());
    let mut events = Vec::new();
    for j in 0..4 {
        let msgs = if j == 2 { &forged_msgs } else { &sa.ticks[j] };
        events.extend(deliver(&mut asm, 10 + j as u64, msgs, &[], false));
    }
    assert!(matches!(
        events.last(),
        Some(StreamEvent::Failed { failure: StreamFailure::TagMismatch, .. })
    ));

    // A chunk replayed in another tick fails its stripe AEAD: chunk 1 is lost in tick 11.
    let sa = seal(params, 10, &a, None);
    let mut asm = CodedStreamAssembler::forward(&KEY, StreamLimits::default());
    let mut events = deliver(&mut asm, 10, &sa.ticks[0], &[], false);
    events.extend(deliver(&mut asm, 11, &sa.ticks[2], &[], false));
    assert!(matches!(
        events.last(),
        Some(StreamEvent::Failed {
            failure: StreamFailure::ChunkLost { chunk_idx: 1, tick: 11 },
            ..
        })
    ));

    // Stream chunks are not single-tick stripes, and single-tick stripes are not stream chunks.
    let msgs: Vec<&[u8]> = sa.ticks[0].iter().map(Vec::as_slice).collect();
    assert!(open_stripe(&KEY, StripeDirection::Forward, 10, msgs.iter().copied()).is_err());
    let single = seal_stripe(&KEY, StripeDirection::Forward, 50, params, SMALL_SHARD, &a[..5000]).unwrap();
    let mut asm = CodedStreamAssembler::forward(&KEY, StreamLimits::default());
    assert!(asm.ingest_msgs(50, single.iter().map(Vec::as_slice)).is_empty());

    // A reply-direction assembler refuses forward chunks.
    let mut reply_asm =
        CodedStreamAssembler::new(&KEY, StripeDirection::StreamReply, StreamLimits::default(), None);
    assert!(reply_asm.ingest_msgs(10, msgs.iter().copied()).is_empty());
}

#[test]
fn assembler_bounds_stream_bytes_and_open_streams() {
    let params = CodeParams::new(2, 1).unwrap();
    let payload = random_payload(20_000);

    // Over the receiver's byte cap: rejected on the first chunk, before buffering anything.
    let tight = StreamLimits { max_stream_bytes: 10_000, max_open_streams: 4 };
    let mut asm = CodedStreamAssembler::forward(&KEY, tight);
    let sealed = seal(params, 5, &payload, None);
    let events = deliver(&mut asm, 5, &sealed.ticks[0], &[], false);
    assert!(matches!(
        events.as_slice(),
        [StreamEvent::Failed { failure: StreamFailure::Malformed, .. }]
    ));
    assert_eq!(asm.open_streams(), 0);
    // Later chunks of the abandoned stream are silent.
    assert!(deliver(&mut asm, 6, &sealed.ticks[1], &[], false).is_empty());

    // The sender refuses the same stream under the same cap.
    assert!(matches!(
        seal_stream_chunks(
            &KEY,
            StripeDirection::StreamForward,
            5,
            params,
            SMALL_SHARD,
            &payload,
            1,
            (0, 0),
            10_000,
            None,
        ),
        Err(CodedError::PayloadTooLarge { .. })
    ));

    // One open stream at a time: a second concurrent stream is refused.
    let one = StreamLimits { max_stream_bytes: DEFAULT_MAX_STREAM_BYTES, max_open_streams: 1 };
    let mut asm = CodedStreamAssembler::forward(&KEY, one);
    let s1 = seal(params, 5, &payload, None);
    let s2 = seal(params, 6, &payload, None);
    assert!(matches!(
        deliver(&mut asm, 5, &s1.ticks[0], &[], false).as_slice(),
        [StreamEvent::Progress { received: 1, .. }]
    ));
    let mut both: Vec<Vec<u8>> = s1.ticks[1].clone();
    both.extend(s2.ticks[0].iter().cloned());
    let events = asm.ingest_msgs(6, both.iter().map(Vec::as_slice));
    // `open_stripe` reconstructs the first stripe reaching `k`; s1 chunk 1 arrives first.
    assert!(matches!(events.as_slice(), [StreamEvent::Progress { received: 2, .. }]));
    let events = asm.ingest_msgs(6, s2.ticks[0].iter().map(Vec::as_slice));
    assert!(matches!(
        events.as_slice(),
        [StreamEvent::Failed { failure: StreamFailure::OpenLimit, .. }]
    ));
}

// ============================================================================
// Live multi-relay TCP conveyors
// ============================================================================

const WORKER_ID: u32 = 4_242;
const BATCH: usize = 4;

/// Deterministic stand-in for a worker's packed response to `request`.
fn response_for(request: &[u8], len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    blake3::Hasher::new()
        .update(b"stream-test-response")
        .update(request)
        .finalize_xof()
        .fill(&mut out);
    out
}

struct HubState {
    deposits: BTreeMap<u64, Vec<Option<Vec<Vec<u8>>>>>,
    processed: BTreeSet<u64>,
    assembler: CodedStreamAssembler,
    pending: BTreeMap<u64, Vec<Option<BackwardPacket>>>,
    /// `(tick, payload)` of every completed request.
    completed: Vec<(u64, Vec<u8>)>,
    failures: Vec<StreamEvent>,
}

/// The worker behind `n` relay-disjoint conveyors: each conveyor's exit handler deposits its
/// tick's cells, the last one to arrive runs the assembler, and every handler returns its own
/// circuit's reply shard for the tick.
struct WorkerHub {
    n: usize,
    class: CellClass,
    stripe_key: [u8; 32],
    reply_len: usize,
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
            let all: Vec<Vec<u8>> = st
                .deposits
                .remove(&tick)
                .unwrap()
                .into_iter()
                .flatten()
                .flatten()
                .collect();
            let events = st.assembler.ingest_exit_cells(self.class, tick, &all);
            for ev in events {
                match ev {
                    StreamEvent::Progress { .. } => {}
                    StreamEvent::Complete(s) => {
                        let reply = s.reply.expect("request provisions reply ticks");
                        let body = response_for(&s.payload, self.reply_len);
                        for (t, pkts) in reply.seal_reply(self.class, &self.stripe_key, &body).unwrap() {
                            st.pending.insert(t, pkts.into_iter().map(Some).collect());
                        }
                        st.completed.push((tick, s.payload));
                    }
                    failed => st.failures.push(failed),
                }
            }
            st.processed.insert(tick);
            self.cv.notify_all();
        } else {
            st = self
                .cv
                .wait_timeout_while(st, Duration::from_secs(60), |s| !s.processed.contains(&tick))
                .unwrap()
                .0;
        }
        st.pending.get_mut(&tick).and_then(|v| v[i].take())
    }
}

fn flip_body_bit(buf: &mut [u8]) {
    buf[SHARD_HEADER_LEN + 11] ^= 0x08;
}

/// `n = k + m` relay-disjoint live 3-relay TCP conveyors. Faults, `m = 2` per tick per direction:
/// forward, `R_1` of conveyor 0 overwrites the client's frame every tick and a rotating exit relay
/// corrupts every cell it delivers; backward, one rotating circuit's reply is dropped and another
/// is corrupted. The request is a multi-tick stream; the reply is a multi-tick stream returned
/// over the in-band SURBs in the ticks right after it.
fn run_live_stream(class: CellClass, k: usize, request_len: usize, reply_len: usize, relay_base: u32) {
    let m = 2usize;
    let params = CodeParams::new(k, m).unwrap();
    let n = params.n();
    let (t_start, t_end) = (0u32, 400u32);

    let worker_kp = generate_worker_keypair();
    let (capsule, client_wk) = encapsulate_worker_session_key(&worker_kp.public, WORKER_ID).unwrap();
    let worker_wk = decapsulate_worker_session_key(&worker_kp, &capsule, WORKER_ID).unwrap();
    let worker_stripe_key = derive_stripe_key(&worker_wk);

    let reply_ticks = stream_reply_ticks(class, params, reply_len);
    let hub = Arc::new(WorkerHub {
        n,
        class,
        stripe_key: worker_stripe_key,
        reply_len,
        state: Mutex::new(HubState {
            deposits: BTreeMap::new(),
            processed: BTreeSet::new(),
            assembler: CodedStreamAssembler::forward(&worker_stripe_key, StreamLimits::default()),
            pending: BTreeMap::new(),
            completed: Vec::new(),
            failures: Vec::new(),
        }),
        cv: Condvar::new(),
    });

    let mut conveyors = Vec::with_capacity(n);
    let mut circuits = Vec::with_capacity(n);
    for i in 0..n {
        let base = relay_base + 3 * i as u32;
        let relays = [RelayNode::new(base), RelayNode::new(base + 1), RelayNode::new(base + 2)];
        let cohort_id = 900 + i as u32;
        circuits.push(
            ClientCircuit::setup_with_worker_key(&relays, WORKER_ID, cohort_id, t_start, t_end, client_wk)
                .unwrap(),
        );
        let faults = if i == 0 {
            ConveyorFaults { r1_corrupt_slot: Some(0), ..Default::default() }
        } else {
            ConveyorFaults::default()
        };
        let hub = hub.clone();
        conveyors.push(
            LiveTcpConveyor::start(
                relays,
                cohort_id,
                t_start,
                t_end,
                WORKER_ID,
                BATCH,
                class,
                faults,
                move |tick, mut cells| {
                    if i == 1 + tick as usize % (n - 1) {
                        cells.iter_mut().for_each(|c| flip_body_bit(c));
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
                },
            )
            .unwrap(),
        );
    }
    let coded = CodedMultiCircuitConveyor::from_circuits(circuits, params, class).unwrap();
    let mut clients: Vec<TcpConveyorClient> = conveyors.iter().map(|c| c.connect().unwrap()).collect();

    let send = |clients: &mut [TcpConveyorClient], tick: u64, pkts: Vec<ForwardPacket>| {
        for conveyor in &conveyors {
            conveyor.advance_tick(tick);
        }
        std::thread::scope(|s| {
            let handles: Vec<_> = clients
                .iter_mut()
                .zip(pkts)
                .map(|(c, p)| s.spawn(move || c.send_tick(tick, &[p]).unwrap()))
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect::<Vec<_>>()
        })
    };

    let request = random_payload(request_len);
    let base_tick = 1u64;
    let emitted = coded
        .emit_stream_with_surbs(base_tick, reply_ticks, &request, &StreamLimits::default())
        .unwrap();
    let fwd_ticks = emitted.ticks.len();
    assert!(fwd_ticks > 1, "request spans several ticks");
    let mut handle = emitted.reply.expect("reply provisioned");
    assert_eq!(handle.base_tick(), base_tick + fwd_ticks as u64);
    assert_eq!(handle.ticks(), reply_ticks);

    for tick in emitted.ticks {
        for p in &tick.packets {
            assert_eq!(p.payload.len(), class.payload_bytes());
        }
        let replies = send(&mut clients, tick.tick_id, tick.packets);
        // One reply cell per forwarded frame: each client sent one.
        assert!(replies.iter().all(|r| r.len() == 1));
    }
    {
        let st = hub.state.lock().unwrap();
        assert!(st.failures.is_empty(), "forward failures: {:?}", st.failures);
        assert_eq!(st.completed.len(), 1);
        assert_eq!(st.completed[0].0, base_tick + fwd_ticks as u64 - 1);
        assert_eq!(st.completed[0].1, request);
    }

    // Reply ticks: the client keeps its constant rate with one cover cell per circuit.
    let mut reply_events = Vec::new();
    for tick in handle.tick_ids() {
        let pkts: Vec<ForwardPacket> = coded
            .circuits()
            .iter()
            .map(|c| {
                let cell = pack_e2e_cover_cell(c.worker_key(), tick, c.cohort_id, class).unwrap();
                c.build_forward(tick, &cell)
            })
            .collect();
        let replies = send(&mut clients, tick, pkts);
        for batch in &replies {
            assert_eq!(batch.len(), 1);
            assert!(batch.iter().all(|b| b.payload.len() == class.payload_bytes()));
        }
        let events = coded.open_stream_reply_tick(&mut handle, tick, &replies).unwrap();
        reply_events.push((tick, events));
    }
    let last_reply_tick = handle.tick_ids().end - 1;
    for (tick, events) in reply_events {
        for ev in events {
            match ev {
                StreamEvent::Progress { .. } => assert!(tick < last_reply_tick),
                StreamEvent::Complete(s) => {
                    assert_eq!(tick, last_reply_tick);
                    assert_eq!(s.payload, response_for(&request, reply_len));
                    assert_eq!(s.chunks, reply_ticks);
                }
                failed => panic!("reply failure {failed:?}"),
            }
        }
    }
    let total_ticks = (fwd_ticks + reply_ticks) as u64;
    assert_eq!(conveyors[0].r2_tamper_count.load(Ordering::Relaxed), total_ticks);

    drop(clients);
    for c in conveyors {
        c.shutdown();
    }
}

#[test]
fn live_tcp_stream40k_256k_request_96k_reply_with_m_faults_per_tick() {
    run_live_stream(CellClass::Stream40KiB, 2, 256 * 1024, 96 * 1024, 7_000);
}

#[test]
fn live_tcp_small4k_256k_request_96k_reply_with_m_faults_per_tick() {
    run_live_stream(CellClass::Small4KiB, 4, 256 * 1024, 96 * 1024, 7_100);
}
