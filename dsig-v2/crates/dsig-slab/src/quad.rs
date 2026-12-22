//! The rounds of the degree-2 sum-check of `sum_x w(x) m(x)` over dense tables, one
//! implementation for every prover that ends in one: the low variable is bound first, and each
//! round's message is `[c0, c2] = [sum_j w_{2j} m_{2j}, sum_j (w_{2j} + w_{2j+1}) (m_{2j} + m_{2j+1})]`.
//!
//! With the `vulkan` feature, inside a [`crate::gpu`] scope (or under the automatic policy for
//! tables of at least `AUTO_GPU_MIN_ROWS` words) the tables are uploaded once and every round runs
//! on the device, which returns the same messages; the folded tables stay in VRAM until the last
//! `1,024` entries.

use dsig_binfield::ext::{fold_slice, pair_products_c02};
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_binfield::poly::WordBitMap;
use dsig_field::arena::{self, Buf};
use dsig_field::{par, tile};

use crate::hidden::Tx;
#[cfg(feature = "vulkan")]
use crate::hidden::{as_320, from_320, to_320};

/// Tables from this length split a round's products across the pool.
const PAR_MIN: usize = 1 << 12;

/// A sum-check's weight table `w` of `n` entries, mostly zero, kept as what was added to it:
/// streams (a support `[base, base + count)` adding `s[j] lo[i]` at `base + j |lo| + i`, the
/// claim batch's terms, equality tables of prior claims, grids of rows by words) and points
/// (one value at one entry). The GPU builds `w` from them in VRAM
/// ([`dsig_vulkan::sumcheck::WeightStreams`]); the CPU writes it once into an arena buffer
/// ([`Self::dense`]). Either way the same field values: each entry is the XOR of the same
/// products.
pub struct SparseWeights<E: ChallengeField = BinExt> {
    n: usize,
    /// `(base, count, step_log, lo_at, s_at)`, the tables at `lo_at` and `s_at` in `tables`.
    streams: Vec<(usize, usize, u32, usize, usize)>,
    tables: Vec<E>,
    points: Vec<u32>,
    values: Vec<E>,
}

impl<E: ChallengeField> SparseWeights<E> {
    /// The zero table of `n` entries.
    pub fn new(n: usize) -> Self {
        assert!(n <= u32::MAX as usize, "SparseWeights indexes entries by u32");
        Self { n, streams: Vec::new(), tables: Vec::new(), points: Vec::new(), values: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.n
    }

    pub fn is_empty(&self) -> bool {
        self.n == 0
    }

    /// Add `s[j] lo[i]` at `base + j lo.len() + i` for every `j lo.len() + i < count`
    /// (`lo.len()` a power of two; `s` holds at least `count / lo.len()` rounded up scales).
    pub fn stream(&mut self, base: usize, count: usize, lo: &[E], s: impl IntoIterator<Item = E>) {
        assert!(lo.len().is_power_of_two(), "a stream's low table has a power-of-two length");
        assert!(base + count <= self.n, "stream [{base}, {}) past {} entries", base + count, self.n);
        if count == 0 {
            return;
        }
        let lo_at = self.tables.len();
        self.tables.extend_from_slice(lo);
        let s_at = self.tables.len();
        self.tables.extend(s.into_iter().take(count.div_ceil(lo.len())));
        assert_eq!(self.tables.len() - s_at, count.div_ceil(lo.len()), "a stream's block scales cover its count");
        self.streams.push((base, count, lo.len().trailing_zeros(), lo_at, s_at));
    }

    /// Add `v` at entry `i`; a run of points at one entry is kept as one.
    pub fn point(&mut self, i: usize, v: E) {
        debug_assert!(i < self.n);
        if v == E::ZERO {
            return;
        }
        if self.points.last() == Some(&(i as u32)) {
            *self.values.last_mut().expect("a value per point") ^= v;
        } else {
            self.points.push(i as u32);
            self.values.push(v);
        }
    }

    /// Add `values[k]` at entry `entries[k]` for every `k` (repeated entries add up); the vectors
    /// are kept as they are when no point was added before.
    pub fn points(&mut self, entries: Vec<u32>, values: Vec<E>) {
        assert_eq!(entries.len(), values.len());
        debug_assert!(entries.iter().all(|&i| (i as usize) < self.n));
        if self.points.is_empty() {
            (self.points, self.values) = (entries, values);
        } else {
            self.points.extend_from_slice(&entries);
            self.values.extend_from_slice(&values);
        }
    }

    /// The streams and points: `(streams, table entries, points)`.
    pub fn counts(&self) -> (usize, usize, usize) {
        (self.streams.len(), self.tables.len(), self.points.len())
    }

    /// The table, written once by the workers into an arena buffer: each chunk applies the streams
    /// that meet it, then the points are added.
    pub fn dense(&self) -> dsig_field::arena::Buf<E> {
        let mut w = dsig_field::arena::fill(self.n, E::ZERO, 1 << 14, |off, part| {
            let end = off + part.len();
            for &(base, count, step_log, lo_at, s_at) in &self.streams {
                let (from, to) = (base.max(off), (base + count).min(end));
                let step = 1usize << step_log;
                let mut at = from;
                while at < to {
                    let rel = at - base;
                    let (j, i) = (rel >> step_log, rel & (step - 1));
                    let len = (step - i).min(to - at);
                    let sj = self.tables[s_at + j];
                    if sj != E::ZERO {
                        dsig_binfield::ext::mul_add_slice(sj, &self.tables[lo_at + i..lo_at + i + len], &mut part[at - off..at - off + len]);
                    }
                    at += len;
                }
            }
        });
        for (&i, &v) in self.points.iter().zip(&self.values) {
            w[i as usize] ^= v;
        }
        w
    }
}

/// The device's form of the weights, whose tables are `GF(2^320)` elements.
#[cfg(feature = "vulkan")]
impl SparseWeights<BinExt> {
    /// The streams routed to blocks of `min(2^11, n)` entries, and the points, for the device.
    pub fn into_device(self) -> dsig_vulkan::sumcheck::WeightStreams {
        let block = (1usize << 11).min(self.n);
        let blocks = self.n / block;
        let mut desc = Vec::with_capacity(6 * self.streams.len());
        let mut per_block: Vec<Vec<u32>> = vec![Vec::new(); blocks];
        for (id, &(base, count, step_log, lo_at, s_at)) in self.streams.iter().enumerate() {
            desc.extend([base, count, step_log as usize, lo_at, s_at, 0].map(|x| x as u32));
            for ids in &mut per_block[base / block..(base + count).div_ceil(block)] {
                ids.push(id as u32);
            }
        }
        let mut routes = Vec::with_capacity(blocks + 1);
        let mut at = 0u32;
        for ids in &per_block {
            routes.push(at);
            at += ids.len() as u32;
        }
        routes.push(at);
        routes.extend(per_block.into_iter().flatten());
        dsig_vulkan::sumcheck::WeightStreams {
            desc,
            routes,
            tables: self.tables,
            block_log: block.trailing_zeros(),
            blocks: blocks as u32,
            points: self.points,
            point_values: self.values,
        }
    }
}

/// The message of one round on the CPU.
fn message<E: ChallengeField>(w: &[E], m: &[E]) -> [E; 2] {
    if w.len() >= PAR_MIN {
        dsig_field::sumcheck::quadratic_message(w, m)
    } else {
        dsig_field::traffic::pass::<E>(w.len(), 2, 0);
        pair_products_c02(w, m)
    }
}

/// Where the challenges of a c02 sum-check come from, so that a device runs its rounds without a
/// host round trip each (`dsig_vulkan::sumcheck::RoundChallenges`): the transcript the round
/// closure writes, as its duplex words and the pads it adds to each sent element, two a round
/// ([`Tx::round_start`], [`RoundStart::of`]); or the challenges, given in advance. The closure must
/// write exactly that (absorb `[c0, c2]` plus the pads and draw one challenge, or return the given
/// one): the host replays it on each message the device sent and checks its challenge is the
/// device's.
#[derive(Clone)]
pub enum RoundStart {
    Duplex { duplex: [u64; 44], pads: Vec<BinExt> },
    Given(Vec<BinExt>),
}

impl RoundStart {
    /// The rounds of a bare transcript (`absorb_ext(&[c0, c2])`, then `challenge_ext()`); `None` on
    /// an EVM chain.
    pub fn of(t: &BinTranscript) -> Option<Self> {
        Some(Self::Duplex { duplex: t.device_duplex()?, pads: Vec::new() })
    }

    #[cfg(feature = "vulkan")]
    fn device(self) -> dsig_vulkan::sumcheck::RoundChallenges {
        match self {
            Self::Duplex { duplex, pads } => dsig_vulkan::sumcheck::RoundChallenges::Duplex { duplex, pads },
            Self::Given(rs) => dsig_vulkan::sumcheck::RoundChallenges::Given(rs),
        }
    }
}

/// Every round of the sum-check of `sum_x w(x) m(x)`: `round` receives each message, sends it
/// and returns the challenge the round's variable is bound to; `start` says how a device takes
/// those challenges itself (`None`: only the host can, and the rounds run on the CPU). Returns
/// `(w, m)` at the point. `w` and `m` have one equal power-of-two length.
pub fn c02_rounds<E: ChallengeField>(w: Vec<E>, m: Vec<E>, start: Option<RoundStart>, mut round: impl FnMut([E; 2]) -> E) -> (E, E) {
    assert_eq!(w.len(), m.len());
    assert!(w.len().is_power_of_two());
    let vars = w.len().trailing_zeros() as usize;
    #[cfg(feature = "vulkan")]
    if let Some(start) = start
        && let (Some(w3), Some(m3)) = (as_320(&w), as_320(&m))
        && let Some(session) = crate::gpu::maybe_start_dense_gpu(w3, m3)
        && let Ok(at_point) = session_rounds(session, vars, start, &mut device_round(&mut round))
    {
        return from_320(at_point);
    }
    #[cfg(not(feature = "vulkan"))]
    let _ = start;
    cpu_rounds(&w, &m, vars, &mut round)
}

/// The caller's round closure over `E` as the device's over `GF(2^320)`: a device session runs only
/// when `E` is `BinExt` ([`crate::hidden::is_320`]), so each message and challenge is handed over
/// as it is.
#[cfg(feature = "vulkan")]
fn device_round<E: ChallengeField>(round: &mut impl FnMut([E; 2]) -> E) -> impl FnMut([BinExt; 2]) -> BinExt + '_ {
    move |msg| to_320(round(from_320(msg))).expect("a device session runs at GF(2^320)")
}

/// Every round of a started session: on the device in one submission, each challenge taken there
/// from `start`; then the host replays `round` on the device's messages (each challenge must be the
/// device's) and finishes on the tail. `(w, m)` at the point, or `Err` (nothing sent) after an
/// automatic session's error.
#[cfg(feature = "vulkan")]
fn session_rounds(
    (mut session, auto): (crate::gpu::ServiceDenseSumcheck, bool),
    vars: usize,
    start: RoundStart,
    round: &mut impl FnMut([BinExt; 2]) -> BinExt,
) -> Result<(BinExt, BinExt), ()> {
    let ran = session.run_rounds(start.device());
    drop(session);
    let device = match ran {
        Ok(device) => device,
        Err(e) => {
            assert!(auto, "Vulkan dense sum-check rounds failed inside a GPU scope: {e}");
            crate::gpu::record_cpu_fallback();
            return Err(());
        }
    };
    crate::gpu::record_dense_session_stats(device.stats);
    for (i, (&msg, &taken)) in device.messages.iter().zip(&device.challenges).enumerate() {
        assert!(round(msg) == taken, "dense sum-check round {i}: the host's challenge is not the one the device drew");
    }
    let (w, m) = device.tail;
    Ok(cpu_rounds(&w, &m, vars - device.messages.len(), round))
}

/// [`c02_rounds`] sending each message on `tx` under `label` and drawing its challenge there
/// ([`crate::hidden::verify_quad_rounds`]): the rounds as sent, the point and `m` there.
pub fn prove_c02_rounds<E: ChallengeField>(w: Vec<E>, m: Vec<E>, label: &[u8], tx: &mut Tx<'_, E>) -> (Vec<[E; 2]>, Vec<E>, E) {
    let vars = w.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    let start = tx.round_start(vars);
    let (_, value) = c02_rounds(w, m, start, |msg| {
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        r
    });
    (rounds, point, value)
}

/// [`c02_rounds`] with `m` the table's 64-bit words at a bound point of their bit variables:
/// `m[i] = sum_b bit_b(words[i]) eq6[b]`.
/// On the GPU only the words cross the bus (`8 B` an entry instead of `40 B`) and the device
/// expands them.
pub fn c02_rounds_on_words<E: ChallengeField>(
    w: Vec<E>,
    words: &[u64],
    eq6: &[E; 64],
    start: Option<RoundStart>,
    mut round: impl FnMut([E; 2]) -> E,
) -> (E, E) {
    assert_eq!(w.len(), words.len());
    assert!(w.len().is_power_of_two());
    #[cfg(feature = "vulkan")]
    let vars = w.len().trailing_zeros() as usize;
    #[cfg(feature = "vulkan")]
    if let Some(start) = start
        && let (Some(w3), Some(eq3)) = (as_320(&w), as_320(eq6))
        && let Some(session) = crate::gpu::maybe_start_dense_gpu_on_words(w3, words, eq3.try_into().expect("64 bit weights"))
        && let Ok(at_point) = session_rounds(session, vars, start, &mut device_round(&mut round))
    {
        return from_320(at_point);
    }
    #[cfg(not(feature = "vulkan"))]
    let _ = start;
    cpu_rounds_on_words(&w, words, eq6, &mut round)
}

/// The rounds of `sum_y w(y) m(y)` on the GPU with `w` built on the device from `streams` and
/// `m` the `words` at `eq6`, when a GPU backend applies and `start` lets the device take the
/// challenges: `(w, m)` at the point, the messages as [`c02_rounds_on_words`] sends them. `None`
/// (nothing sent) otherwise.
#[cfg(feature = "vulkan")]
pub(crate) fn gpu_rounds_on_streams(
    streams: impl FnOnce() -> dsig_vulkan::sumcheck::WeightStreams,
    words: &[u64],
    eq6: &[BinExt; 64],
    start: Option<RoundStart>,
    mut round: impl FnMut([BinExt; 2]) -> BinExt,
) -> Option<(BinExt, BinExt)> {
    let n = words.len();
    assert!(n.is_power_of_two());
    let start = start?;
    let (session, auto, streams) = crate::gpu::maybe_start_dense_gpu_streams(n, streams, words, eq6)?;
    let vars = n.trailing_zeros() as usize;
    Some(match session_rounds((session, auto), vars, start, &mut round) {
        Ok(at_point) => at_point,
        Err(()) => cpu_rounds(&streams.to_vec(n), &word_values(words, eq6), vars, &mut round),
    })
}

/// The rounds of packed wiring block `slot`'s sum-check on the device that holds it
/// ([`crate::gpu::maybe_wiring_count`]): `w` built there from its entries at the group `scales`,
/// `m` its words at `eq6`, each message sent on `tx` under `label` and its challenge appended to
/// `rounds` and `point`. `w` gives the weights on the host for an automatic session's CPU finish.
/// Returns `m` at the point, or `None` (nothing sent) when the session could not start.
#[cfg(feature = "vulkan")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_c02_rounds_on_wiring_block<E: ChallengeField>(
    gpu: &crate::gpu::WiringGpu,
    slot: usize,
    scales: &[E],
    words: &[u64],
    eq6: &[E; 64],
    w: impl FnOnce() -> Vec<E>,
    label: &[u8],
    tx: &mut Tx<'_, E>,
    rounds: &mut Vec<[E; 2]>,
    point: &mut Vec<E>,
) -> Option<E> {
    let vars = words.len().trailing_zeros() as usize;
    let start = tx.round_start(vars)?;
    let (scales3, eq3) = (as_320(scales)?, as_320(eq6)?);
    let session = crate::gpu::maybe_start_wiring_sumcheck(gpu, slot, scales3, eq3.try_into().expect("64 bit weights"))?;
    let mut round = |msg| {
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        r
    };
    let ran = session_rounds(session, vars, start, &mut device_round(&mut round));
    Some(match ran {
        Ok((_, m)) => from_320(m),
        Err(()) => cpu_rounds(&w(), &word_values(words, eq6), vars, &mut round).1,
    })
}

/// `m[i] = sum_b bit_b(words[i]) eq6[b]` on the CPU, for a device session that ends there.
#[cfg(any(test, feature = "vulkan"))]
fn word_values<E: ChallengeField>(words: &[u64], eq6: &[E; 64]) -> Vec<E> {
    let map = WordBitMap::new(eq6);
    dsig_field::par::map_range(words.len(), 1024, |i| map.eval(words[i]))
}

/// [`c02_rounds_on_words`] with `w` given as [`SparseWeights`]: on the GPU the device builds `w`
/// from them, on the CPU they are written once into an arena buffer.
pub fn c02_rounds_on_weights<E: ChallengeField>(
    w: SparseWeights<E>,
    words: &[u64],
    eq6: &[E; 64],
    start: Option<RoundStart>,
    mut round: impl FnMut([E; 2]) -> E,
) -> (E, E) {
    assert_eq!(w.len(), words.len());
    assert!(w.len().is_power_of_two());
    if crate::slab::trace_enabled() {
        let (streams, entries, points) = w.counts();
        eprintln!("sparse weights: {streams} streams ({entries} table entries), {points} points, {} entries", w.len());
    }
    #[cfg(feature = "vulkan")]
    let w = {
        let mut w = Some(w);
        if let Some(eq3) = as_320(eq6)
            && let Some(at_point) = gpu_rounds_on_streams(
                || from_320::<SparseWeights<E>, SparseWeights<BinExt>>(w.take().expect("weights")).into_device(),
                words,
                eq3.try_into().expect("64 bit weights"),
                start,
                &mut device_round(&mut round),
            )
        {
            return from_320(at_point);
        }
        w.expect("weights kept when no GPU backend applies")
    };
    #[cfg(not(feature = "vulkan"))]
    let _ = start;
    cpu_rounds_on_words(&w.dense(), words, eq6, &mut round)
}

/// [`c02_rounds_on_weights`] sending each message on `tx` under `label`, appending the rounds as
/// sent and the challenges to `rounds` and `point`; returns `m` at the point.
pub fn prove_c02_rounds_on_weights<E: ChallengeField>(
    w: SparseWeights<E>,
    words: &[u64],
    eq6: &[E; 64],
    label: &[u8],
    tx: &mut Tx<'_, E>,
    rounds: &mut Vec<[E; 2]>,
    point: &mut Vec<E>,
) -> E {
    let start = tx.round_start(words.len().trailing_zeros() as usize);
    c02_rounds_on_weights(w, words, eq6, start, |msg| {
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        r
    })
    .1
}

/// [`c02_rounds_on_words`] sending each message on `tx` under `label`, appending the rounds as
/// sent and the challenges to `rounds` and `point`; returns `m` at the point.
pub fn prove_c02_rounds_on_words<E: ChallengeField>(
    w: Vec<E>,
    words: &[u64],
    eq6: &[E; 64],
    label: &[u8],
    tx: &mut Tx<'_, E>,
    rounds: &mut Vec<[E; 2]>,
    point: &mut Vec<E>,
) -> E {
    let start = tx.round_start(words.len().trailing_zeros() as usize);
    c02_rounds_on_words(w, words, eq6, start, |msg| {
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        r
    })
    .1
}

/// Pairs of entries a task of a round takes at a time: both sides' `2^11` entries stay in a
/// core's cache between the step that makes them and the step that multiplies them.
const BLOCK_PAIRS: usize = 1 << 10;

fn add_messages<E: ChallengeField>(a: [E; 2], b: [E; 2]) -> [E; 2] {
    [a[0] ^ b[0], a[1] ^ b[1]]
}

/// One pass over the tables that fills `w_out` and `m_out` a block at a time (`fill(at, w, m)`
/// writes the entries from `at` on) and returns the message of the round on them, read off each
/// block while it is in cache.
fn fill_with_message<E: ChallengeField>(w_out: &mut [E], m_out: &mut [E], fill: impl Fn(usize, &mut [E], &mut [E]) + Sync) -> [E; 2] {
    let n = w_out.len();
    assert_eq!(n, m_out.len());
    let (w_out, m_out) = (tile::Out::new(w_out), tile::Out::new(m_out));
    par::fold_range(
        n.div_ceil(2 * BLOCK_PAIRS),
        2,
        || [E::ZERO; 2],
        |acc, b| {
            let at = 2 * BLOCK_PAIRS * b;
            let len = (2 * BLOCK_PAIRS).min(n - at);
            // SAFETY: block `b` alone holds the entries `at .. at + len` of both tables.
            let (w, m) = unsafe { (w_out.range(at, len), m_out.range(at, len)) };
            fill(at, w, m);
            if n == 1 { acc } else { add_messages(acc, pair_products_c02(w, m)) }
        },
        add_messages,
    )
}

/// The rounds on the CPU, each fold and the message after it in one pass. `msg` is the first
/// round's message and `first(r, w, m)` folds the caller's tables of `2^rounds` entries at the
/// first challenge, returning the second's.
fn folding_rounds<E: ChallengeField>(
    rounds: usize,
    msg: [E; 2],
    first: impl FnOnce(E, &mut [E], &mut [E]) -> [E; 2],
    round: &mut impl FnMut([E; 2]) -> E,
) -> (E, E) {
    let half = 1usize << (rounds - 1);
    // SAFETY (both): every fold writes all the entries that the next one reads.
    let make = |n: usize| -> [Buf<E>; 2] { unsafe { [arena::uninit(n), arena::uninit(n)] } };
    let mut cur = make(half);
    let [w, m] = &mut cur;
    let mut msg = first(round(msg), w, m);
    let mut next = make(half.div_ceil(2));
    let mut len = half;
    while len > 1 {
        let r = round(msg);
        dsig_field::traffic::pass::<E>(len, 2, 1);
        let ([w, m], [wn, mn]) = (&cur, &mut next);
        msg = fill_with_message(&mut wn[..len / 2], &mut mn[..len / 2], |at, wo, mo| {
            fold_slice(&w[2 * at..2 * (at + wo.len())], r, wo);
            fold_slice(&m[2 * at..2 * (at + mo.len())], r, mo);
        });
        core::mem::swap(&mut cur, &mut next);
        len /= 2;
    }
    (cur[0][0], cur[1][0])
}

fn cpu_rounds<E: ChallengeField>(w: &[E], m: &[E], rounds: usize, round: &mut impl FnMut([E; 2]) -> E) -> (E, E) {
    if rounds == 0 {
        return (w[0], m[0]);
    }
    let first = |r: E, w_out: &mut [E], m_out: &mut [E]| {
        dsig_field::traffic::pass::<E>(w.len(), 2, 1);
        fill_with_message(w_out, m_out, |at, wo, mo| {
            fold_slice(&w[2 * at..2 * (at + wo.len())], r, wo);
            fold_slice(&m[2 * at..2 * (at + mo.len())], r, mo);
        })
    };
    folding_rounds(rounds, message(w, m), first, round)
}

/// `out[i] = map(words[i])`.
fn eval_words<E: ChallengeField>(map: &WordBitMap<E>, words: &[u64], out: &mut [E]) {
    let (ws, wt) = words.as_chunks::<8>();
    let (os, ot) = out.as_chunks_mut::<8>();
    for (o, w) in os.iter_mut().zip(ws) {
        *o = map.eval8(w);
    }
    for (o, &w) in ot.iter_mut().zip(wt) {
        *o = map.eval(w);
    }
}

/// [`cpu_rounds`] with `m` the words at `eq6`: the first two passes read the words and `m` is
/// first written folded once, `m'[j] = (1 + r) m[2j] + r m[2j + 1]`, each half one map of the word.
fn cpu_rounds_on_words<E: ChallengeField>(w: &[E], words: &[u64], eq6: &[E; 64], round: &mut impl FnMut([E; 2]) -> E) -> (E, E) {
    let n = words.len();
    let map = WordBitMap::new(eq6);
    if n == 1 {
        return (w[0], map.eval(words[0]));
    }
    dsig_field::traffic::stream(n * (core::mem::size_of::<E>() + 8), 0);
    let (msg, _) = par::fold_range(
        n.div_ceil(2 * BLOCK_PAIRS),
        2,
        || ([E::ZERO; 2], vec![E::ZERO; (2 * BLOCK_PAIRS).min(n)]),
        |(acc, mut m), b| {
            let at = 2 * BLOCK_PAIRS * b;
            let len = m.len().min(n - at);
            eval_words(&map, &words[at..at + len], &mut m[..len]);
            (add_messages(acc, pair_products_c02(&w[at..at + len], &m[..len])), m)
        },
        |(a, m), (b, _)| (add_messages(a, b), m),
    );
    let first = |r: E, w_out: &mut [E], m_out: &mut [E]| {
        let scaled = |s: E| WordBitMap::new(&eq6.map(|x| s * x));
        let (even, odd) = (scaled(E::ONE ^ r), scaled(r));
        dsig_field::traffic::stream(n * (core::mem::size_of::<E>() + 8), n * core::mem::size_of::<E>());
        fill_with_message(w_out, m_out, |at, wo, mo| {
            fold_slice(&w[2 * at..2 * (at + wo.len())], r, wo);
            for (o, pairs) in mo.chunks_mut(8).zip(words[2 * at..].chunks(16)) {
                let side = |s: usize| -> [u64; 8] { core::array::from_fn(|k| pairs.get(2 * k + s).copied().unwrap_or(0)) };
                let (a, b) = (even.eval8(&side(0)), odd.eval8(&side(1)));
                o.iter_mut().zip(a.iter().zip(&b)).for_each(|(o, (&a, &b))| *o = a ^ b);
            }
        })
    };
    folding_rounds(n.trailing_zeros() as usize, msg, first, round)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::poly::fold;
    use dsig_field::rng::SplitMix64;

    /// Both CPU round loops against the definition (message, then fold, each table on its own),
    /// for tables of one entry up to several blocks.
    #[test]
    fn the_fused_rounds_are_the_plain_rounds() {
        let mut rng = SplitMix64::new(0xC02);
        let mut ext = |zero: bool| if zero { BinExt::ZERO } else { BinExt([(); 5].map(|_| dsig_binfield::GF2_64(rng.next_u64()))) };
        for vars in [0usize, 1, 2, 3, 4, 5, 11, 12, 14] {
            let n = 1usize << vars;
            let w: Vec<BinExt> = (0..n).map(|i| ext(i % 5 == 2)).collect();
            let words: Vec<u64> = (0..n).map(|i| if i % 3 == 1 { 0 } else { ext(false).0[0].0 }).collect();
            let eq6: [BinExt; 64] = core::array::from_fn(|_| ext(false));
            let rs: Vec<BinExt> = (0..vars).map(|_| ext(false)).collect();
            let m = word_values(&words, &eq6);
            let (mut wt, mut mt, mut want) = (w.clone(), m.clone(), Vec::new());
            for &r in &rs {
                want.push(pair_products_c02(&wt, &mt));
                (wt, mt) = (fold(&wt, r), fold(&mt, r));
            }
            let run = |f: &dyn Fn(&mut dyn FnMut([BinExt; 2]) -> BinExt) -> (BinExt, BinExt)| {
                let mut sent = Vec::new();
                let end = f(&mut |msg| {
                    sent.push(msg);
                    rs[sent.len() - 1]
                });
                assert_eq!((sent, end), (want.clone(), (wt[0], mt[0])), "2^{vars} entries");
            };
            run(&|mut round| cpu_rounds(&w, &m, vars, &mut round));
            run(&|mut round| cpu_rounds_on_words(&w, &words, &eq6, &mut round));
        }
    }
}
