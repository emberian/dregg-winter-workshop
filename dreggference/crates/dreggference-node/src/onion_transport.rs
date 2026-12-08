// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGBIN01` over `DRGSTRM1` onion streams.
//!
//! A client sends the frames of one request (`OP_STAGE_PACKED_KSK`, `OP_QUERY_PACKED_COMPACT`, ...)
//! as one stream over `n = k + m` relay-disjoint 3-relay conveyors and reads the worker's reply
//! frame from the in-band SURBs. The relays see fixed-size cells at a constant rate, and any `m`
//! circuits may drop or corrupt their cells in either direction.
//!
//! - [`OnionStreamClient`] is the client end: it owns the coded circuits and one entry connection
//!   per circuit.
//! - [`OnionExitBridge`] is the worker end: the exit relays of the `n` circuits hand it their
//!   cells, it reassembles each request stream, runs a handler on it and seals the reply.
//!   [`forward_to_worker`] is the handler that replays the request to a `DRGBIN01` listener.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, Write};
use std::net::{SocketAddr, TcpStream};
use std::sync::{Condvar, Mutex};
use std::time::Duration;

use dark_pouw::stream_reinspire::STREAM_Q_BITS;
use dregg_id::ed448::SIGNATURE_LEN as ED448_SIGNATURE_LEN;
use dregg_onion::coded::stream::{stream_reply_ticks, CodedStreamAssembler, StreamEvent, StreamLimits};
use dregg_onion::coded::{derive_stripe_key, CodeParams, CodedMultiCircuitConveyor};
use dregg_onion::conveyor::{pack_e2e_cover_cell, CellClass, TcpConveyorClient};
use dregg_onion::hornet::{BackwardPacket, ForwardPacket};
use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;

use crate::binwire::{DrgBinFrame, DRGBIN_MAGIC, FRAME_HEADER_LEN, OP_ERROR};
use crate::worker_ed448::WORKER_STREAM_RECEIPT_WIRE_BYTES;
use crate::NodeError;

/// How long an exit handler waits for the other circuits' cells of its tick.
const EXIT_TICK_WAIT: Duration = Duration::from_secs(120);
/// Ticks an exit bridge remembers as processed.
const EXIT_TICK_MEMORY: u64 = 4096;
/// Greatest distance above the window base from which an exit accepts deposits.
const EXIT_TICK_WINDOW: u64 = 64;
/// Maximum incomplete ticks buffered per circuit (also capped by the tick window).
const EXIT_MAX_DEPOSITS_PER_CIRCUIT: usize = 4;
/// I/O timeout of the bridge's connection to its worker.
const WORKER_IO_TIMEOUT: Duration = Duration::from_secs(240);

fn onion_err(what: &str, e: impl std::fmt::Debug) -> NodeError {
    NodeError::Http(format!("onion {what}: {e:?}"))
}

/// Exact length of the reply to one `OP_QUERY_PACKED_COMPACT` for `rows x n_cols` outputs that
/// carries the worker's receipt bundle (Ed448 receipt with its `ML-DSA-44` key, the Ed448 and
/// `ML-DSA-44` commitment signatures, epoch, `pq_root`) and no `Dispute58` open signatures.
/// Returns `usize::MAX` when the geometry's length is not representable, which the sender's
/// stream limits reject.
pub fn packed_query_reply_len(rows: usize, n_cols: usize) -> usize {
    let response_len = rows
        .checked_mul(n_cols)
        .and_then(|cells| cells.checked_mul(STREAM_Q_BITS as usize))
        .and_then(|bits| bits.div_ceil(8).checked_add(8 + 32))
        .unwrap_or(usize::MAX);
    (FRAME_HEADER_LEN
        + 4
        + 1
        + WORKER_STREAM_RECEIPT_WIRE_BYTES
        + ED448_SIGNATURE_LEN
        + MLDSA44_SIG_LEN
        + 8
        + 32
        + 2)
        .checked_add(response_len)
        .unwrap_or(usize::MAX)
}

/// Client end of a `DRGSTRM1` circuit bundle to one worker.
pub struct OnionStreamClient {
    coded: CodedMultiCircuitConveyor,
    /// Entry-relay connection of circuit `i`.
    entries: Vec<TcpConveyorClient>,
    class: CellClass,
    params: CodeParams,
    limits: StreamLimits,
    next_tick: u64,
}

impl OnionStreamClient {
    /// `entries[i]` is connected to the entry relay of `coded.circuits()[i]`; `first_tick` is
    /// the first tick the circuits are valid for that this client has not used.
    pub fn new(
        coded: CodedMultiCircuitConveyor,
        entries: Vec<TcpConveyorClient>,
        class: CellClass,
        params: CodeParams,
        first_tick: u64,
    ) -> Result<Self, NodeError> {
        if entries.len() != coded.circuits().len() {
            return Err(NodeError::Http(format!(
                "onion client has {} entry connections for {} circuits",
                entries.len(),
                coded.circuits().len()
            )));
        }
        Ok(Self {
            coded,
            entries,
            class,
            params,
            limits: StreamLimits::default(),
            next_tick: first_tick,
        })
    }

    /// The tick the next request starts at.
    pub fn next_tick(&self) -> u64 {
        self.next_tick
    }

    /// Reply ticks a reply of `reply_len` bytes takes.
    pub fn reply_ticks(&self, reply_len: usize) -> usize {
        stream_reply_ticks(self.class, self.params, reply_len)
    }

    fn send_tick(
        &mut self,
        tick: u64,
        packets: Vec<ForwardPacket>,
    ) -> Result<Vec<Vec<BackwardPacket>>, NodeError> {
        std::thread::scope(|s| {
            let handles: Vec<_> = self
                .entries
                .iter_mut()
                .zip(packets)
                .map(|(entry, packet)| {
                    s.spawn(move || entry.send_tick(tick, &[packet]).map_err(|e| format!("{e:?}")))
                })
                .collect();
            handles
                .into_iter()
                .map(|h| match h.join() {
                    Ok(replies) => replies.map_err(|e| NodeError::Http(format!("onion entry relay: {e}"))),
                    Err(_) => Err(NodeError::Http("onion entry relay thread panicked".into())),
                })
                .collect()
        })
    }

    /// Send `request` as one stream and return the reply stream, for which `reply_len` bytes
    /// are provisioned. A shorter reply (an error frame) still arrives; a longer one cannot be
    /// sealed by the worker.
    pub fn call_raw(&mut self, request: &[u8], reply_len: usize) -> Result<Vec<u8>, NodeError> {
        let reply_ticks = self.reply_ticks(reply_len);
        let emitted = self
            .coded
            .emit_stream_with_surbs(self.next_tick, reply_ticks, request, &self.limits)
            .map_err(|e| onion_err("emit", e))?;
        let mut handle = emitted
            .reply
            .ok_or_else(|| NodeError::Http("onion stream provisioned no reply".into()))?;
        let reply_range = handle.tick_ids();
        // Ticks are spent whether or not the round trip completes.
        self.next_tick = reply_range.end;
        for tick in emitted.ticks {
            self.send_tick(tick.tick_id, tick.packets)?;
        }
        let mut body = None;
        for tick in reply_range {
            let covers = self
                .coded
                .circuits()
                .iter()
                .map(|c| {
                    pack_e2e_cover_cell(c.worker_key(), tick, c.cohort_id, self.class)
                        .map(|cell| c.build_forward(tick, &cell))
                })
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| onion_err("cover cell", e))?;
            let replies = self.send_tick(tick, covers)?;
            let events = self
                .coded
                .open_stream_reply_tick(&mut handle, tick, &replies)
                .map_err(|e| onion_err("reply tick", e))?;
            for event in events {
                match event {
                    StreamEvent::Progress { .. } => {}
                    StreamEvent::Complete(stream) => body = Some(stream.payload),
                    failed => return Err(onion_err("reply stream", failed)),
                }
            }
        }
        body.ok_or_else(|| NodeError::Http("onion reply stream did not complete".into()))
    }

    /// Send `frames` as one request stream and decode the reply frames. An `OP_ERROR` reply is
    /// returned as an error.
    pub fn call(
        &mut self,
        frames: &[DrgBinFrame],
        reply_len: usize,
    ) -> Result<Vec<DrgBinFrame>, NodeError> {
        let mut request = Vec::new();
        for frame in frames {
            frame.write_to(&mut request)?;
        }
        let body = self.call_raw(&request, reply_len)?;
        let mut cur = body.as_slice();
        let mut replies = Vec::new();
        while let Some(frame) = DrgBinFrame::read_from(&mut cur)? {
            if frame.op == OP_ERROR {
                return Err(NodeError::Http(
                    String::from_utf8_lossy(&frame.payload).into_owned(),
                ));
            }
            replies.push(frame);
        }
        Ok(replies)
    }
}

struct TickDeposits {
    circuits: Vec<Option<Vec<Vec<u8>>>>,
    bytes: usize,
}

struct ExitState {
    /// Cells per tick, by circuit, until every circuit has delivered.
    deposits: BTreeMap<u64, TickDeposits>,
    deposit_bytes: usize,
    /// Ticks whose cells were assembled and whose handlers are running outside the mutex.
    processing: BTreeSet<u64>,
    processed: BTreeSet<u64>,
    /// First observed tick until the first completion, then the greatest completed tick.
    window_base: Option<u64>,
    assembler: CodedStreamAssembler,
    /// Sealed reply shards per tick, by circuit.
    pending: BTreeMap<u64, Vec<Option<BackwardPacket>>>,
    failures: Vec<String>,
}

struct ExitProcessingGuard<'a> {
    state: &'a Mutex<ExitState>,
    tick_done: &'a Condvar,
    tick: u64,
}

impl Drop for ExitProcessingGuard<'_> {
    fn drop(&mut self) {
        let cleared = self
            .state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .processing
            .remove(&self.tick);
        if cleared {
            // A handler panic must wake the other circuits so they do not wait for a completion
            // that will never arrive; the unprocessed tick can then be deposited again.
            self.tick_done.notify_all();
        }
    }
}

/// Worker end of `n` conveyors. Each exit relay calls [`Self::deposit`] with the cells it
/// delivers in a tick; the call that completes the tick reassembles the streams, runs the
/// handler on every completed request and seals its reply onto the request's SURBs.
pub struct OnionExitBridge<H> {
    n: usize,
    class: CellClass,
    stripe_key: [u8; 32],
    limits: StreamLimits,
    handler: H,
    state: Mutex<ExitState>,
    tick_done: Condvar,
}

impl<H: Fn(&[u8]) -> Vec<u8>> OnionExitBridge<H> {
    /// `worker_key` is the session key the client's circuits end at; `handler` maps one request
    /// stream to its reply stream.
    pub fn new(n: usize, class: CellClass, worker_key: &[u8; 32], limits: StreamLimits, handler: H) -> Self {
        let stripe_key = derive_stripe_key(worker_key);
        Self {
            n,
            class,
            stripe_key,
            limits,
            handler,
            state: Mutex::new(ExitState {
                deposits: BTreeMap::new(),
                deposit_bytes: 0,
                processing: BTreeSet::new(),
                processed: BTreeSet::new(),
                window_base: None,
                assembler: CodedStreamAssembler::forward(&stripe_key, limits),
                pending: BTreeMap::new(),
                failures: Vec::new(),
            }),
            tick_done: Condvar::new(),
        }
    }

    /// Hand over the cells circuit `circuit` delivered in `tick`; returns that circuit's reply
    /// shard for the tick, if a reply is due.
    pub fn deposit(&self, circuit: usize, tick: u64, cells: Vec<Vec<u8>>) -> Option<BackwardPacket> {
        if circuit >= self.n {
            return None;
        }
        let cell_bytes = cells
            .iter()
            .try_fold(0usize, |total, cell| total.checked_add(cell.len()))?;
        if cell_bytes > self.limits.max_stream_bytes {
            return None;
        }
        let max_buffered_bytes = self
            .limits
            .max_stream_bytes
            .saturating_mul(self.limits.max_open_streams);

        let mut st = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if st.window_base.is_some_and(|base| {
            tick < base || tick > base.saturating_add(EXIT_TICK_WINDOW)
        }) || st.processed.contains(&tick)
            || st.processing.contains(&tick)
        {
            return None;
        }
        if !st.deposits.contains_key(&tick)
            && st.deposits.len() >= self.n.saturating_mul(EXIT_MAX_DEPOSITS_PER_CIRCUIT)
        {
            return None;
        }
        let deposit_bytes = st.deposit_bytes.checked_add(cell_bytes)?;
        if deposit_bytes > max_buffered_bytes {
            return None;
        }

        st.window_base.get_or_insert(tick);
        let n = self.n;
        let slot = st.deposits.entry(tick).or_insert_with(|| TickDeposits {
            circuits: vec![None; n],
            bytes: 0,
        });
        if slot.circuits[circuit].is_some() {
            return None;
        }
        slot.bytes += cell_bytes;
        slot.circuits[circuit] = Some(cells);
        let all_ready = slot.circuits.iter().all(Option::is_some);
        st.deposit_bytes = deposit_bytes;
        if !all_ready {
            st = self
                .tick_done
                .wait_timeout_while(st, EXIT_TICK_WAIT, |s| {
                    !s.processed.contains(&tick)
                        && (s.deposits.contains_key(&tick) || s.processing.contains(&tick))
                })
                .unwrap_or_else(|e| e.into_inner())
                .0;
            return st
                .pending
                .get_mut(&tick)
                .and_then(|shards| shards.get_mut(circuit))
                .and_then(Option::take);
        }

        let deposited = st.deposits.remove(&tick).expect("completed tick was deposited");
        st.deposit_bytes -= deposited.bytes;
        let all: Vec<Vec<u8>> = deposited.circuits.into_iter().flatten().flatten().collect();
        let mut completed = Vec::new();
        for event in st.assembler.ingest_exit_cells(self.class, tick, &all) {
            match event {
                StreamEvent::Progress { .. } => {}
                StreamEvent::Complete(stream) => completed.push(stream),
                failed => st.failures.push(format!("{failed:?}")),
            }
        }
        st.processing.insert(tick);
        let _processing_guard = ExitProcessingGuard {
            state: &self.state,
            tick_done: &self.tick_done,
            tick,
        };
        drop(st);

        // Worker I/O and reply sealing must not stall deposits for unrelated circuits or ticks.
        let mut sealed = Vec::new();
        let mut failures = Vec::new();
        for stream in completed {
            let body = (self.handler)(&stream.payload);
            let Some(reply) = stream.reply else {
                continue;
            };
            match reply.seal_reply(self.class, &self.stripe_key, &body) {
                Ok(ticks) => sealed.extend(ticks),
                Err(e) => failures.push(format!("seal_reply: {e:?}")),
            }
        }

        let mut st = self.state.lock().unwrap_or_else(|e| e.into_inner());
        st.processing.remove(&tick);
        st.failures.extend(failures);
        for (t, packets) in sealed {
            st.pending.insert(t, packets.into_iter().map(Some).collect());
        }
        st.processed.insert(tick);
        let base = st.window_base.map_or(tick, |base| base.max(tick));
        st.window_base = Some(base);
        let window_end = base.saturating_add(EXIT_TICK_WINDOW);
        let memory_floor = base.saturating_sub(EXIT_TICK_MEMORY);
        st.processed.retain(|&t| t >= memory_floor);
        let mut pruned_bytes = 0usize;
        st.deposits.retain(|&t, slot| {
            let keep = t >= base && t <= window_end;
            if !keep {
                pruned_bytes = pruned_bytes.saturating_add(slot.bytes);
            }
            keep
        });
        st.deposit_bytes = st.deposit_bytes.saturating_sub(pruned_bytes);
        st.pending.retain(|&t, _| t >= memory_floor);
        self.tick_done.notify_all();
        st.pending
            .get_mut(&tick)
            .and_then(|shards| shards.get_mut(circuit))
            .and_then(Option::take)
    }

    /// Stream failures recorded since the last call (rejected streams, replies that did not fit).
    pub fn take_failures(&self) -> Vec<String> {
        std::mem::take(&mut self.state.lock().unwrap_or_else(|e| e.into_inner()).failures)
    }
}

/// A handler for [`OnionExitBridge`] that replays a request stream's frames to the `DRGBIN01`
/// listener at `worker` over one connection and returns the reply to the last frame, or the
/// first error reply. The worker sees the bridge's address, so it must count it as a relay.
pub fn forward_to_worker(worker: SocketAddr) -> impl Fn(&[u8]) -> Vec<u8> + Send + Sync {
    move |request: &[u8]| {
        let reply = replay_frames(worker, request)
            .unwrap_or_else(|e| DrgBinFrame::error(0, format!("onion exit: {e}")));
        let mut out = Vec::new();
        // Writing to a `Vec` cannot fail.
        let _ = reply.write_to(&mut out);
        out
    }
}

fn replay_frames(worker: SocketAddr, mut request: &[u8]) -> Result<DrgBinFrame, NodeError> {
    let mut stream = TcpStream::connect_timeout(&worker, Duration::from_secs(15))?;
    stream.set_nodelay(true)?;
    stream.set_read_timeout(Some(WORKER_IO_TIMEOUT))?;
    stream.set_write_timeout(Some(WORKER_IO_TIMEOUT))?;
    stream.write_all(&DRGBIN_MAGIC)?;
    let mut reader = BufReader::new(stream.try_clone()?);
    let mut last = None;
    while let Some(frame) = DrgBinFrame::read_from(&mut request)? {
        frame.write_to(&mut stream)?;
        stream.flush()?;
        let reply = DrgBinFrame::read_from(&mut reader)?
            .ok_or_else(|| NodeError::Http("worker closed the connection".into()))?;
        if reply.op == OP_ERROR {
            return Ok(reply);
        }
        last = Some(reply);
    }
    last.ok_or_else(|| NodeError::Http("empty request stream".into()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_reply_len_matches_wire_encoding_and_saturates_overflow() {
        use crate::binwire::{
            PackedEd448ReceiptBundle, QueryPackedCompactBinResp, OP_QUERY_PACKED_COMPACT,
        };
        use crate::worker_ed448::WorkerStreamReceipt;
        use dregg_id::ed448::{Ed448Signature, Ed448SigningKey};
        use dreggference_wire::pq_receipt::PqAttestation;

        let worker = Ed448SigningKey::from_seed([0x42; 57]);
        for (rows, n_cols) in [(1usize, 1usize), (3, 5), (8, 4096), (5, 7)] {
            let reply = QueryPackedCompactBinResp {
                resp: dark_pouw::stream_reinspire::PackedStreamResponse {
                    packed_rows: rows,
                    n_cols,
                    b_star: vec![0; rows * n_cols],
                    y_root: [0x33; 32],
                },
                ed448_bundle: Some(PackedEd448ReceiptBundle {
                    receipt: WorkerStreamReceipt {
                        channel: [0xAA; 32],
                        worker: worker.verifying_key(),
                        model_id: 9,
                        matrix_idx: 3,
                        m_rows: rows as u32,
                        seq: 7,
                        issued_slot: 101,
                        query_root: [0x11; 32],
                        ksk_root: [0x22; 32],
                        y_root: [0x33; 32],
                        b_star_root: [0x44; 32],
                        fee: 50,
                        signature: Ed448Signature([0; ED448_SIGNATURE_LEN]),
                        pq: PqAttestation::UNSIGNED,
                    },
                    commitment_sig: [0x55; ED448_SIGNATURE_LEN],
                    commitment_pq_sig: [0x66; MLDSA44_SIG_LEN],
                    epoch: 5,
                    pq_root: [0x77; 32],
                }),
                per_row_y_roots: Vec::new(),
                per_row_d58_open_sigs: Vec::new(),
            };
            let frame = DrgBinFrame::response(2, OP_QUERY_PACKED_COMPACT, 0, 3, reply.encode().unwrap());
            let mut wire = Vec::new();
            let written = frame.write_to(&mut wire).unwrap();
            assert_eq!(written, wire.len());
            assert_eq!(packed_query_reply_len(rows, n_cols), wire.len(), "rows={rows} n_cols={n_cols}");
        }
        assert_eq!(packed_query_reply_len(usize::MAX, 2), usize::MAX);
    }

    #[test]
    fn exit_handler_panic_clears_occupancy_and_allows_retry_and_advance() {
        use std::panic::{catch_unwind, AssertUnwindSafe};
        use std::sync::atomic::{AtomicUsize, Ordering};

        use dregg_onion::hornet::{ClientCircuit, RelayNode, TickDedupSet};

        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let circuit = ClientCircuit::setup(&relays, 9_000, 40, 0, 64).unwrap();
        let params = CodeParams::new(1, 0).unwrap();
        let class = CellClass::Small4KiB;
        let worker_key = [0x42u8; 32];
        let coded = CodedMultiCircuitConveyor::new(vec![circuit], params, class, worker_key).unwrap();
        let calls = AtomicUsize::new(0);
        let bridge = OnionExitBridge::new(1, class, &worker_key, StreamLimits::default(), |_: &[u8]| {
            if calls.fetch_add(1, Ordering::SeqCst) == 0 {
                panic!("synthetic exit handler panic");
            }
            Vec::new()
        });
        let exit_cell = |tick: u64| {
            let emitted = coded
                .emit_stream(tick, b"panic-retry", &StreamLimits::default())
                .unwrap();
            assert_eq!(emitted.ticks.len(), 1);
            let mut packet = emitted.ticks.into_iter().next().unwrap().packets.into_iter().next().unwrap();
            for relay in &relays {
                relay
                    .process_forward_in_place(&mut packet, &mut TickDedupSet::with_capacity(4))
                    .unwrap();
            }
            packet.payload
        };

        let first = exit_cell(10);
        let panicked = catch_unwind(AssertUnwindSafe(|| {
            bridge.deposit(0, 10, vec![first.clone()])
        }));
        assert!(panicked.is_err());
        {
            let st = bridge.state.lock().unwrap_or_else(|e| e.into_inner());
            assert!(!st.processing.contains(&10), "Drop must clear occupancy during unwinding");
            assert!(!st.processed.contains(&10), "a panicked tick is retryable, not completed");
        }

        // The same authenticated stream can be deposited again: the old processing marker would
        // silently discard it before the handler. With the guard it completes and advances.
        assert!(bridge.deposit(0, 10, vec![first]).is_none());
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        let next = exit_cell(11);
        assert!(bridge.deposit(0, 11, vec![next]).is_none());
        assert_eq!(calls.load(Ordering::SeqCst), 3);
        let st = bridge.state.lock().unwrap_or_else(|e| e.into_inner());
        assert!(st.processed.contains(&10));
        assert!(st.processed.contains(&11));
        assert!(st.processing.is_empty());
        assert_eq!(st.window_base, Some(11));
    }
}
