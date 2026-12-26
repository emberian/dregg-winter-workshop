// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGSTRM1`: authenticated multi-tick streams over `DRGCODE1` stripes.
//!
//! A payload larger than one tick's `k * shard_capacity` is cut into `T` chunks. Chunk `j` rides
//! one `DRGCODE1` stripe in tick `base_tick + j` (direction [`StripeDirection::StreamForward`] or
//! [`StripeDirection::StreamReply`], so a stream chunk can never be accepted as a single-tick
//! message and vice versa). Every chunk's stripe payload begins with a 68-byte header:
//!
//! ```text
//! stream_id[16] || chunk_idx u16 || total_chunks u16 || total_len u32 || base_tick u64
//!   || reply_ticks u16 || reply_n u8 || dir u8 || stream_tag[32]
//! ```
//!
//! `stream_tag` is a keyed `BLAKE3` MAC under a key derived from `stripe_key` over the stream
//! shape (`stream_id`, direction, `base_tick`, `total_chunks`, `total_len`, reply plan) and every
//! chunk's index, length and bytes in order. The receiver releases a stream only after all `T`
//! chunks arrived in their own ticks and the recomputed tag matches, so a stream cannot be
//! truncated, reordered, or assembled from chunks of different streams.
//!
//! Each chunk inherits `DRGCODE1`'s per-tick guarantee: any `k` of its `n` shards reconstruct it,
//! so up to `m` failed or corrupted circuits per tick cost nothing. A chunk with more than `m`
//! erasures is reported lost in the tick it was due ([`StreamFailure::ChunkLost`]); nothing is
//! retried, so there is no retry timing for an observer to learn from.
//!
//! **Replies.** A forward stream may carry `reply_ticks` sets of `n` return `SURB-AHDR` envelopes
//! (one set per reply tick, `reply_n = n`) as an authenticated prefix of its logical payload. Reply
//! tick `r` is `base_tick + total_chunks + r`, so the reply follows the request in lockstep. The
//! worker's reply ([`StreamReplySurbs::seal_reply`]) always fills every provisioned reply tick,
//! padding with empty chunks, so the reply's volume and duration are fixed by the client's plan
//! rather than by the response length.

use super::*;

/// Protocol identifier for multi-tick coded streams.
pub const STREAM_PROTOCOL_TAG: &[u8] = b"DRGSTRM1";
/// Per-chunk stream header carried at the front of every stripe payload.
pub const STREAM_CHUNK_HEADER_LEN: usize = 68;
/// Length of the whole-stream `BLAKE3` tag.
pub const STREAM_TAG_LEN: usize = 32;
/// Default anti-DoS bound on one stream's logical length (in-band SURBs included).
pub const DEFAULT_MAX_STREAM_BYTES: usize = 16 << 20;
/// Default bound on concurrently assembling streams per [`CodedStreamAssembler`].
pub const DEFAULT_MAX_OPEN_STREAMS: usize = 4;
/// Largest chunk count expressible in the header.
pub const MAX_STREAM_CHUNKS: usize = u16::MAX as usize;

/// Resource bounds applied by both senders and [`CodedStreamAssembler`]s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamLimits {
    /// Largest logical stream (payload plus in-band SURB section) accepted or emitted.
    pub max_stream_bytes: usize,
    /// Largest number of partially received streams held at once.
    pub max_open_streams: usize,
}

impl Default for StreamLimits {
    fn default() -> Self {
        Self {
            max_stream_bytes: DEFAULT_MAX_STREAM_BYTES,
            max_open_streams: DEFAULT_MAX_OPEN_STREAMS,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StreamMeta {
    stream_id: [u8; 16],
    total_chunks: u16,
    total_len: u32,
    base_tick: u64,
    reply_ticks: u16,
    reply_n: u8,
    dir: u8,
}

impl StreamMeta {
    fn last_tick(&self) -> u64 {
        self.base_tick + u64::from(self.total_chunks) - 1
    }

    fn surb_section_len(&self) -> usize {
        usize::from(self.reply_ticks) * usize::from(self.reply_n) * CODED_SURB_ENTRY_LEN
    }
}

fn write_header(meta: &StreamMeta, chunk_idx: u16, tag: &[u8; 32], out: &mut [u8]) {
    out[..16].copy_from_slice(&meta.stream_id);
    out[16..18].copy_from_slice(&chunk_idx.to_le_bytes());
    out[18..20].copy_from_slice(&meta.total_chunks.to_le_bytes());
    out[20..24].copy_from_slice(&meta.total_len.to_le_bytes());
    out[24..32].copy_from_slice(&meta.base_tick.to_le_bytes());
    out[32..34].copy_from_slice(&meta.reply_ticks.to_le_bytes());
    out[34] = meta.reply_n;
    out[35] = meta.dir;
    out[36..68].copy_from_slice(tag);
}

fn parse_header(buf: &[u8]) -> Option<(StreamMeta, u16, [u8; 32])> {
    if buf.len() < STREAM_CHUNK_HEADER_LEN {
        return None;
    }
    let mut stream_id = [0u8; 16];
    stream_id.copy_from_slice(&buf[..16]);
    let u16_at = |o: usize| u16::from_le_bytes([buf[o], buf[o + 1]]);
    let mut tag = [0u8; 32];
    tag.copy_from_slice(&buf[36..68]);
    let mut base = [0u8; 8];
    base.copy_from_slice(&buf[24..32]);
    Some((
        StreamMeta {
            stream_id,
            total_chunks: u16_at(18),
            total_len: u32::from_le_bytes([buf[20], buf[21], buf[22], buf[23]]),
            base_tick: u64::from_le_bytes(base),
            reply_ticks: u16_at(32),
            reply_n: buf[34],
            dir: buf[35],
        },
        u16_at(16),
        tag,
    ))
}

fn stream_mac_key(stripe_key: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(stripe_key);
    h.update(b"DRGSTRM1/STREAM_MAC_KEY/v1");
    *h.finalize().as_bytes()
}

fn stream_tag<'a>(
    mac_key: &[u8; 32],
    meta: &StreamMeta,
    chunks: impl IntoIterator<Item = &'a [u8]>,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(mac_key);
    h.update(STREAM_PROTOCOL_TAG);
    h.update(&meta.stream_id);
    h.update(&[meta.dir, meta.reply_n]);
    h.update(&meta.base_tick.to_le_bytes());
    h.update(&meta.total_chunks.to_le_bytes());
    h.update(&meta.total_len.to_le_bytes());
    h.update(&meta.reply_ticks.to_le_bytes());
    for (i, c) in chunks.into_iter().enumerate() {
        h.update(&(i as u16).to_le_bytes());
        h.update(&(c.len() as u32).to_le_bytes());
        h.update(c);
    }
    *h.finalize().as_bytes()
}

/// Logical bytes one chunk carries for `params` and shards of `shard_cap` bytes.
pub const fn stream_chunk_capacity(params: CodeParams, shard_cap: usize) -> usize {
    (params.k * shard_cap).saturating_sub(STREAM_CHUNK_HEADER_LEN)
}

/// Reply ticks needed to return `reply_len` bytes over `params` stripes of `class` reply cells.
pub fn stream_reply_ticks(class: CellClass, params: CodeParams, reply_len: usize) -> usize {
    let cap = stream_chunk_capacity(
        params,
        CodedMultiCircuitConveyor::reply_shard_capacity(class),
    );
    reply_len.div_ceil(cap.max(1)).max(1)
}

/// The shard messages of one stream, tick by tick: `ticks[j]` is the `n`-shard stripe for tick
/// `base_tick + j`.
struct SealedStream {
    stream_id: [u8; 16],
    ticks: Vec<Vec<Vec<u8>>>,
}

#[allow(clippy::too_many_arguments)]
fn seal_stream_chunks(
    stripe_key: &[u8; 32],
    dir: StripeDirection,
    base_tick: u64,
    params: CodeParams,
    shard_cap: usize,
    logical: &[u8],
    min_chunks: usize,
    reply: (u16, u8),
    max_stream_bytes: usize,
    stream_id: Option<[u8; 16]>,
) -> Result<SealedStream, CodedError> {
    if logical.len() > max_stream_bytes || logical.len() > u32::MAX as usize {
        return Err(CodedError::PayloadTooLarge {
            have: logical.len(),
            max: max_stream_bytes.min(u32::MAX as usize),
        });
    }
    let cap = stream_chunk_capacity(params, shard_cap);
    if cap == 0 {
        return Err(CodedError::StreamShape("stripe too small for a stream chunk header"));
    }
    let total = logical.len().div_ceil(cap).max(min_chunks).max(1);
    if total > MAX_STREAM_CHUNKS {
        return Err(CodedError::PayloadTooLarge {
            have: logical.len(),
            max: MAX_STREAM_CHUNKS * cap,
        });
    }
    if base_tick.checked_add(total as u64 - 1).is_none() {
        return Err(CodedError::StreamShape("stream tick span overflows"));
    }
    let stream_id = stream_id.unwrap_or_else(|| {
        let mut id = [0u8; 16];
        OsRng.fill_bytes(&mut id);
        id
    });
    let meta = StreamMeta {
        stream_id,
        total_chunks: total as u16,
        total_len: logical.len() as u32,
        base_tick,
        reply_ticks: reply.0,
        reply_n: reply.1,
        dir: dir as u8,
    };
    let chunk = |j: usize| {
        let lo = (j * cap).min(logical.len());
        let hi = ((j + 1) * cap).min(logical.len());
        &logical[lo..hi]
    };
    let mut mac_key = stream_mac_key(stripe_key);
    let tag = stream_tag(&mac_key, &meta, (0..total).map(chunk));
    zeroize::Zeroize::zeroize(&mut mac_key);

    let mut ticks = Vec::with_capacity(total);
    let mut plain = vec![0u8; STREAM_CHUNK_HEADER_LEN + cap];
    for j in 0..total {
        let data = chunk(j);
        let len = STREAM_CHUNK_HEADER_LEN + data.len();
        write_header(&meta, j as u16, &tag, &mut plain[..STREAM_CHUNK_HEADER_LEN]);
        plain[STREAM_CHUNK_HEADER_LEN..len].copy_from_slice(data);
        let sealed = seal_stripe(
            stripe_key,
            dir,
            base_tick + j as u64,
            params,
            shard_cap,
            &plain[..len],
        );
        zeroize::Zeroize::zeroize(&mut plain[..len]);
        ticks.push(sealed?);
    }
    Ok(SealedStream { stream_id, ticks })
}

// ============================================================================
// Receiver: CodedStreamAssembler
// ============================================================================

/// Why an assembler abandoned a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamFailure {
    /// Chunk `chunk_idx` (due in `tick`) did not reconstruct: more than `m` of its shards failed.
    ChunkLost { chunk_idx: u16, tick: u64 },
    /// All chunks arrived but the whole-stream tag did not verify.
    TagMismatch,
    /// A chunk disagreed with the stream's header, length, or reply plan.
    Malformed,
    /// The assembler already holds `max_open_streams` partial streams.
    OpenLimit,
}

/// Return `SURB-AHDR` sets recovered in-band from a forward stream, one set of `n` per reply tick.
/// Not `Clone`: every envelope is single-use and is consumed by [`Self::seal_reply`].
#[derive(Debug, PartialEq, Eq)]
pub struct StreamReplySurbs {
    base_tick: u64,
    params: CodeParams,
    sets: Vec<Vec<(SurbEnvelope, u32)>>,
}

impl StreamReplySurbs {
    /// First reply tick (`forward base_tick + forward total_chunks`).
    pub fn base_tick(&self) -> u64 {
        self.base_tick
    }

    /// Number of reply ticks the client provisioned.
    pub fn ticks(&self) -> usize {
        self.sets.len()
    }

    /// `(k, m)` of the forward stream; the reply uses the same code.
    pub fn params(&self) -> CodeParams {
        self.params
    }

    /// Largest reply payload these SURBs can carry in `class` reply cells.
    pub fn max_reply_payload(&self, class: CellClass) -> usize {
        self.sets.len()
            * stream_chunk_capacity(
                self.params,
                CodedMultiCircuitConveyor::reply_shard_capacity(class),
            )
    }

    /// Seal `payload` as a `DRGSTRM1` reply stream filling every provisioned reply tick. Returns
    /// `(tick_id, packets)` per reply tick; packet `i` returns over circuit `i`.
    pub fn seal_reply(
        self,
        class: CellClass,
        stripe_key: &[u8; 32],
        payload: &[u8],
    ) -> Result<Vec<(u64, Vec<BackwardPacket>)>, CodedError> {
        let max = self.max_reply_payload(class);
        if payload.len() > max {
            return Err(CodedError::PayloadTooLarge {
                have: payload.len(),
                max,
            });
        }
        let sealed = seal_stream_chunks(
            stripe_key,
            StripeDirection::StreamReply,
            self.base_tick,
            self.params,
            CodedMultiCircuitConveyor::reply_shard_capacity(class),
            payload,
            self.sets.len(),
            (0, 0),
            usize::MAX,
            None,
        )?;
        debug_assert_eq!(sealed.ticks.len(), self.sets.len());
        let base = self.base_tick;
        sealed
            .ticks
            .into_iter()
            .zip(self.sets)
            .enumerate()
            .map(|(j, (msgs, set))| {
                let tick = base + j as u64;
                let pkts = msgs
                    .iter()
                    .zip(set)
                    .map(|(msg, (surb, cohort_id))| {
                        surb.try_seal_reply(tick, cohort_id, msg)
                            .map_err(|e| CodedError::Conveyor(ConveyorError::from(e)))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((tick, pkts))
            })
            .collect()
    }
}

/// A fully received, tag-verified stream.
#[derive(Debug, PartialEq, Eq)]
pub struct AssembledStream {
    pub stream_id: [u8; 16],
    pub payload: Vec<u8>,
    /// Return SURBs for the reply, when the sender provisioned reply ticks.
    pub reply: Option<StreamReplySurbs>,
    pub base_tick: u64,
    pub chunks: usize,
    /// Shards that authenticated / were rejected across all of the stream's ticks.
    pub authentic: usize,
    pub rejected: usize,
}

/// What one ingested tick did to the streams in flight.
#[derive(Debug, PartialEq, Eq)]
pub enum StreamEvent {
    /// A chunk was accepted; `received` of `total` chunks are now held.
    Progress {
        stream_id: [u8; 16],
        received: usize,
        total: usize,
    },
    Complete(AssembledStream),
    Failed {
        stream_id: [u8; 16],
        failure: StreamFailure,
    },
}

struct PartialStream {
    meta: StreamMeta,
    tag: [u8; 32],
    params: CodeParams,
    chunks: Vec<Option<Vec<u8>>>,
    // All earlier chunks are present. Each slot passes this cursor at most once.
    first_missing: usize,
    received: usize,
    received_bytes: usize,
    authentic: usize,
    rejected: usize,
}

impl Drop for PartialStream {
    fn drop(&mut self) {
        for c in self.chunks.iter_mut().flatten() {
            zeroize::Zeroize::zeroize(c);
        }
    }
}

/// Receiver of `DRGSTRM1` streams in one direction under one `stripe_key`.
///
/// Feed it every tick in order ([`Self::ingest_exit_cells`] on the worker,
/// [`CodedMultiCircuitConveyor::open_stream_reply_tick`] on the client). Memory is bounded by
/// `max_open_streams * max_stream_bytes`.
pub struct CodedStreamAssembler {
    stripe_key: [u8; 32],
    mac_key: [u8; 32],
    dir: StripeDirection,
    limits: StreamLimits,
    /// Reply handles accept exactly one stream with this `(base_tick, total_chunks)`.
    expect: Option<(u64, u16)>,
    open: BTreeMap<[u8; 16], PartialStream>,
    /// Abandoned streams, remembered until their last tick so late chunks stay silent.
    dead: BTreeMap<[u8; 16], u64>,
}

impl Drop for CodedStreamAssembler {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.stripe_key);
        zeroize::Zeroize::zeroize(&mut self.mac_key);
    }
}

impl CodedStreamAssembler {
    /// A worker-side assembler for forward streams.
    pub fn forward(stripe_key: &[u8; 32], limits: StreamLimits) -> Self {
        Self::new(stripe_key, StripeDirection::StreamForward, limits, None)
    }

    fn new(
        stripe_key: &[u8; 32],
        dir: StripeDirection,
        limits: StreamLimits,
        expect: Option<(u64, u16)>,
    ) -> Self {
        Self {
            stripe_key: *stripe_key,
            mac_key: stream_mac_key(stripe_key),
            dir,
            limits,
            expect,
            open: BTreeMap::new(),
            dead: BTreeMap::new(),
        }
    }

    /// Number of partially received streams.
    pub fn open_streams(&self) -> usize {
        self.open.len()
    }

    /// Worker side: ingest the exit cells delivered in `tick_id` (cover and foreign cells are
    /// erasures).
    pub fn ingest_exit_cells(
        &mut self,
        class: CellClass,
        tick_id: u64,
        cells: &[Vec<u8>],
    ) -> Vec<StreamEvent> {
        let want = class.payload_bytes();
        self.ingest_msgs(
            tick_id,
            cells.iter().filter(|c| c.len() == want).map(Vec::as_slice),
        )
    }

    /// Ingest the shard messages delivered in `tick_id`, then report every chunk due by `tick_id`
    /// that never reconstructed.
    pub fn ingest_msgs<'a>(
        &mut self,
        tick_id: u64,
        msgs: impl IntoIterator<Item = &'a [u8]>,
    ) -> Vec<StreamEvent> {
        let mut events = Vec::new();
        if let Ok((opened, params)) =
            open_stripe_with_params(&self.stripe_key, self.dir, tick_id, msgs)
        {
            self.accept_chunk(tick_id, opened, params, &mut events);
        }
        self.expire(tick_id, &mut events);
        events
    }

    fn fail(&mut self, stream_id: [u8; 16], last_tick: u64, failure: StreamFailure) -> StreamEvent {
        self.open.remove(&stream_id);
        self.dead.insert(stream_id, last_tick);
        StreamEvent::Failed { stream_id, failure }
    }

    fn shape_ok(&self, meta: &StreamMeta, chunk_idx: u16, tick_id: u64, params: CodeParams) -> bool {
        let span_ok = meta.total_chunks >= 1
            && chunk_idx < meta.total_chunks
            && meta.base_tick.checked_add(u64::from(meta.total_chunks)).is_some()
            && meta.base_tick + u64::from(chunk_idx) == tick_id;
        let reply_ok = match self.dir {
            StripeDirection::StreamReply => meta.reply_ticks == 0 && meta.reply_n == 0,
            _ => {
                (meta.reply_ticks == 0 && meta.reply_n == 0)
                    || (meta.reply_ticks > 0 && usize::from(meta.reply_n) == params.n())
            }
        };
        let expect_ok = self
            .expect
            .map_or(true, |(b, t)| meta.base_tick == b && meta.total_chunks == t);
        span_ok
            && reply_ok
            && expect_ok
            && meta.dir == self.dir as u8
            && (meta.total_len as usize) <= self.limits.max_stream_bytes
            && meta.surb_section_len() <= meta.total_len as usize
    }

    fn accept_chunk(
        &mut self,
        tick_id: u64,
        mut opened: OpenedStripe,
        params: CodeParams,
        events: &mut Vec<StreamEvent>,
    ) {
        let Some((meta, chunk_idx, tag)) = parse_header(&opened.payload) else {
            zeroize::Zeroize::zeroize(&mut opened.payload);
            return;
        };
        let data = opened.payload.split_off(STREAM_CHUNK_HEADER_LEN);
        let id = meta.stream_id;
        if self.dead.contains_key(&id) {
            return;
        }
        if !self.shape_ok(&meta, chunk_idx, tick_id, params) {
            events.push(self.fail(id, meta.base_tick.saturating_add(u64::from(meta.total_chunks)), StreamFailure::Malformed));
            return;
        }
        if !self.open.contains_key(&id) {
            if chunk_idx != 0 {
                events.push(self.fail(
                    id,
                    meta.last_tick(),
                    StreamFailure::ChunkLost {
                        chunk_idx: 0,
                        tick: meta.base_tick,
                    },
                ));
                return;
            }
            if self.open.len() >= self.limits.max_open_streams {
                events.push(self.fail(id, meta.last_tick(), StreamFailure::OpenLimit));
                return;
            }
            self.open.insert(
                id,
                PartialStream {
                    meta,
                    tag,
                    params,
                    chunks: (0..meta.total_chunks).map(|_| None).collect(),
                    first_missing: 0,
                    received: 0,
                    received_bytes: 0,
                    authentic: 0,
                    rejected: 0,
                },
            );
        }
        let s = self.open.get_mut(&id).expect("inserted above");
        let consistent = s.meta == meta
            && keys_equal_ct(&s.tag, &tag)
            && s.params == params
            && s.chunks[usize::from(chunk_idx)].is_none()
            && s.received_bytes + data.len() <= meta.total_len as usize;
        if !consistent {
            events.push(self.fail(id, meta.last_tick(), StreamFailure::Malformed));
            return;
        }
        s.received_bytes += data.len();
        s.received += 1;
        s.authentic += opened.authentic;
        s.rejected += opened.rejected;
        s.chunks[usize::from(chunk_idx)] = Some(data);
        while s.chunks.get(s.first_missing).is_some_and(Option::is_some) {
            s.first_missing += 1;
        }
        if s.received < s.chunks.len() {
            events.push(StreamEvent::Progress {
                stream_id: id,
                received: s.received,
                total: s.chunks.len(),
            });
            return;
        }
        let s = self.open.remove(&id).expect("present");
        events.push(self.finish(s));
    }

    fn finish(&mut self, mut s: PartialStream) -> StreamEvent {
        let id = s.meta.stream_id;
        let last = s.meta.last_tick();
        if s.received_bytes != s.meta.total_len as usize {
            return self.fail(id, last, StreamFailure::Malformed);
        }
        let recomputed = stream_tag(
            &self.mac_key,
            &s.meta,
            s.chunks.iter().map(|c| c.as_deref().unwrap_or(&[])),
        );
        if !keys_equal_ct(&recomputed, &s.tag) {
            return self.fail(id, last, StreamFailure::TagMismatch);
        }
        let mut logical = Vec::with_capacity(s.received_bytes);
        for c in s.chunks.iter_mut() {
            if let Some(c) = c.take() {
                logical.extend_from_slice(&c);
                let mut c = c;
                zeroize::Zeroize::zeroize(&mut c);
            }
        }
        let surb_len = s.meta.surb_section_len();
        let reply = if s.meta.reply_ticks > 0 {
            let n = usize::from(s.meta.reply_n);
            let mut sets = Vec::with_capacity(usize::from(s.meta.reply_ticks));
            for r in 0..usize::from(s.meta.reply_ticks) {
                let mut set = Vec::with_capacity(n);
                for i in 0..n {
                    let off = (r * n + i) * CODED_SURB_ENTRY_LEN;
                    let cohort_id = u32::from_le_bytes([
                        logical[off],
                        logical[off + 1],
                        logical[off + 2],
                        logical[off + 3],
                    ]);
                    match SurbEnvelope::from_bytes(&logical[off + 4..off + CODED_SURB_ENTRY_LEN]) {
                        Ok(env) => set.push((env, cohort_id)),
                        Err(_) => {
                            zeroize::Zeroize::zeroize(&mut logical);
                            return self.fail(id, last, StreamFailure::Malformed);
                        }
                    }
                }
                sets.push(set);
            }
            Some(StreamReplySurbs {
                base_tick: last + 1,
                params: s.params,
                sets,
            })
        } else {
            None
        };
        let payload = if surb_len == 0 {
            logical
        } else {
            let payload = logical[surb_len..].to_vec();
            zeroize::Zeroize::zeroize(&mut logical);
            payload
        };
        StreamEvent::Complete(AssembledStream {
            stream_id: id,
            payload,
            reply,
            base_tick: s.meta.base_tick,
            chunks: s.chunks.len(),
            authentic: s.authentic,
            rejected: s.rejected,
        })
    }

    fn expire(&mut self, tick_id: u64, events: &mut Vec<StreamEvent>) {
        let lost: Vec<([u8; 16], u64, u16)> = self
            .open
            .values()
            .filter_map(|s| {
                let j = s.first_missing;
                debug_assert!(j < s.chunks.len()); // Completed streams have been removed.
                let due = s.meta.base_tick + j as u64;
                (due <= tick_id).then_some((s.meta.stream_id, s.meta.last_tick(), j as u16))
            })
            .collect();
        for (id, last, j) in lost {
            let tick = self.open[&id].meta.base_tick + u64::from(j);
            events.push(self.fail(id, last, StreamFailure::ChunkLost { chunk_idx: j, tick }));
        }
        self.dead.retain(|_, &mut last| last >= tick_id);
    }
}

// ============================================================================
// Client: multi-tick emission and reply opening
// ============================================================================

/// One tick of an emitted stream: packet `i` belongs to circuit `i`.
pub struct StreamTickPackets {
    pub tick_id: u64,
    pub packets: Vec<ForwardPacket>,
}

/// Client state for receiving a stream reply: the SURB states of every reply tick and the
/// reply-direction assembler pinned to the provisioned `(base_tick, ticks)`.
pub struct StreamReplyHandle {
    base_tick: u64,
    states: Vec<Vec<SurbState>>,
    assembler: CodedStreamAssembler,
}

impl StreamReplyHandle {
    pub fn base_tick(&self) -> u64 {
        self.base_tick
    }

    pub fn ticks(&self) -> usize {
        self.states.len()
    }

    /// Reply tick ids in order.
    pub fn tick_ids(&self) -> std::ops::Range<u64> {
        self.base_tick..self.base_tick + self.states.len() as u64
    }
}

/// A forward stream ready to send, tick by tick, plus the handle for its reply (if provisioned).
pub struct EmittedStream {
    pub stream_id: [u8; 16],
    pub ticks: Vec<StreamTickPackets>,
    pub reply: Option<StreamReplyHandle>,
}

impl CodedMultiCircuitConveyor {
    /// Logical bytes one forward stream chunk carries.
    pub fn stream_chunk_capacity(&self) -> usize {
        stream_chunk_capacity(self.params, Self::shard_capacity(self.class))
    }

    /// Emit `payload` as a `DRGSTRM1` forward stream starting at `base_tick`, with no reply.
    pub fn emit_stream(
        &self,
        base_tick: u64,
        payload: &[u8],
        limits: &StreamLimits,
    ) -> Result<EmittedStream, CodedError> {
        self.emit_stream_with_surbs(base_tick, 0, payload, limits)
    }

    /// Emit `payload` as a `DRGSTRM1` forward stream starting at `base_tick`, carrying `reply_ticks`
    /// in-band sets of `n` return SURBs for the reply ticks that immediately follow the stream.
    ///
    /// The forward stream spans at least `reply_ticks` chunks, so a short request still provisions
    /// a long reply.
    pub fn emit_stream_with_surbs(
        &self,
        base_tick: u64,
        reply_ticks: usize,
        payload: &[u8],
        limits: &StreamLimits,
    ) -> Result<EmittedStream, CodedError> {
        if reply_ticks > usize::from(u16::MAX) {
            return Err(CodedError::StreamShape("too many reply ticks"));
        }
        let n = self.params.n();
        let entry_bytes = reply_ticks * n * CODED_SURB_ENTRY_LEN;
        let logical_len = entry_bytes + payload.len();
        if logical_len > limits.max_stream_bytes {
            return Err(CodedError::PayloadTooLarge {
                have: logical_len,
                max: limits.max_stream_bytes,
            });
        }
        let cap = self.stream_chunk_capacity();
        if cap == 0 {
            return Err(CodedError::StreamShape("stripe too small for a stream chunk header"));
        }
        let total = logical_len.div_ceil(cap).max(reply_ticks).max(1);
        let reply_base = base_tick
            .checked_add(total as u64)
            .ok_or(CodedError::StreamShape("stream tick span overflows"))?;
        let last = reply_base + reply_ticks as u64 - 1;
        self.check_tick(base_tick)?;
        self.check_tick(last)?;

        let mut logical = Vec::with_capacity(logical_len);
        let mut states = Vec::with_capacity(reply_ticks);
        for r in 0..reply_ticks {
            let (envelopes, st) = self.build_surbs(reply_base + r as u64);
            for (env, circuit) in envelopes.iter().zip(&self.circuits) {
                logical.extend_from_slice(&circuit.cohort_id.to_le_bytes());
                logical.extend_from_slice(&env.to_bytes());
            }
            states.push(st);
        }
        logical.extend_from_slice(payload);

        let sealed = seal_stream_chunks(
            &self.stripe_key,
            StripeDirection::StreamForward,
            base_tick,
            self.params,
            Self::shard_capacity(self.class),
            &logical,
            reply_ticks,
            (reply_ticks as u16, if reply_ticks > 0 { n as u8 } else { 0 }),
            limits.max_stream_bytes,
            None,
        );
        zeroize::Zeroize::zeroize(&mut logical);
        let sealed = sealed?;
        debug_assert_eq!(sealed.ticks.len(), total);

        let ticks = sealed
            .ticks
            .iter()
            .enumerate()
            .map(|(j, msgs)| {
                let tick_id = base_tick + j as u64;
                StreamTickPackets {
                    tick_id,
                    packets: msgs
                        .iter()
                        .zip(&self.circuits)
                        .map(|(msg, c)| c.build_forward(tick_id, msg))
                        .collect(),
                }
            })
            .collect();
        let reply = (reply_ticks > 0).then(|| StreamReplyHandle {
            base_tick: reply_base,
            states,
            assembler: CodedStreamAssembler::new(
                &self.stripe_key,
                StripeDirection::StreamReply,
                *limits,
                Some((reply_base, reply_ticks as u16)),
            ),
        });
        Ok(EmittedStream {
            stream_id: sealed.stream_id,
            ticks,
            reply,
        })
    }

    /// Open one reply tick. `replies[i]` holds every backward packet that came back on circuit `i`
    /// this tick (cover replies included); whichever opens under circuit `i`'s SURB state is its
    /// shard, and everything else is an erasure.
    pub fn open_stream_reply_tick(
        &self,
        handle: &mut StreamReplyHandle,
        tick_id: u64,
        replies: &[Vec<BackwardPacket>],
    ) -> Result<Vec<StreamEvent>, CodedError> {
        if replies.len() != self.circuits.len() {
            return Err(CodedError::CircuitCountMismatch {
                have: replies.len(),
                want: self.circuits.len(),
            });
        }
        let Some(r) = tick_id
            .checked_sub(handle.base_tick)
            .map(|r| r as usize)
            .filter(|&r| r < handle.states.len())
        else {
            return Err(CodedError::StreamShape("tick outside the provisioned reply span"));
        };
        let want_plain = self.class.reply_plaintext_bytes();
        let mut msgs = Vec::with_capacity(self.circuits.len());
        for ((circuit, state), candidates) in self
            .circuits
            .iter()
            .zip(&handle.states[r])
            .zip(replies)
        {
            if let Some(msg) = candidates.iter().find_map(|b| {
                circuit
                    .open_surb_reply(state, b)
                    .ok()
                    .filter(|p| p.len() == want_plain)
            }) {
                msgs.push(msg);
            }
        }
        Ok(handle
            .assembler
            .ingest_msgs(tick_id, msgs.iter().map(Vec::as_slice)))
    }
}

#[cfg(test)]
mod tests;
