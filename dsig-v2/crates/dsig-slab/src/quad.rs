//! The rounds of the degree-2 sum-check of `sum_x w(x) m(x)` over dense tables, one
//! implementation for every prover that ends in one: the low variable is bound first, and each
//! round's message is `[c0, c2] = [sum_j w_{2j} m_{2j}, sum_j (w_{2j} + w_{2j+1}) (m_{2j} + m_{2j+1})]`.
//!
//! With the `vulkan` feature, inside a [`crate::gpu`] scope (or under the automatic policy for
//! tables of at least `AUTO_GPU_MIN_ROWS` words) the tables are uploaded once and every round runs
//! on the device, which returns the same messages; the folded tables stay in VRAM until the last
//! `1,024` entries.

use dsig_binfield::BinExt;
use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{WordBitMap, fold};

use crate::hidden::Tx;

/// Tables from this length split a round's products across the pool.
const PAR_MIN: usize = 1 << 12;

/// A sum-check's weight table `w` of `n` entries, mostly zero, kept as what was added to it:
/// streams (a support `[base, base + count)` adding `s[j] lo[i]` at `base + j |lo| + i`, the
/// claim batch's terms, equality tables of prior claims, grids of rows by words) and points
/// (one value at one entry). The GPU builds `w` from them in VRAM
/// ([`dsig_vulkan::sumcheck::WeightStreams`]); the CPU writes it once into an arena buffer
/// ([`Self::dense`]). Either way the same field values: each entry is the XOR of the same
/// products.
pub struct SparseWeights {
    n: usize,
    /// `(base, count, step_log, lo_at, s_at)`, the tables at `lo_at` and `s_at` in `tables`.
    streams: Vec<(usize, usize, u32, usize, usize)>,
    tables: Vec<BinExt>,
    points: Vec<u32>,
    values: Vec<BinExt>,
    /// `(i, a, b)` triples: `tables[a] tables[b]` added at entry `i`.
    products: Vec<u32>,
}

impl SparseWeights {
    /// The zero table of `n` entries.
    pub fn new(n: usize) -> Self {
        assert!(n <= u32::MAX as usize, "SparseWeights indexes entries by u32");
        Self { n, streams: Vec::new(), tables: Vec::new(), points: Vec::new(), values: Vec::new(), products: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.n
    }

    pub fn is_empty(&self) -> bool {
        self.n == 0
    }

    /// Add `s[j] lo[i]` at `base + j lo.len() + i` for every `j lo.len() + i < count`
    /// (`lo.len()` a power of two; `s` holds at least `count / lo.len()` rounded up scales).
    pub fn stream(&mut self, base: usize, count: usize, lo: &[BinExt], s: impl IntoIterator<Item = BinExt>) {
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
    pub fn point(&mut self, i: usize, v: BinExt) {
        debug_assert!(i < self.n);
        if v == BinExt::ZERO {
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
    pub fn points(&mut self, entries: Vec<u32>, values: Vec<BinExt>) {
        assert_eq!(entries.len(), values.len());
        debug_assert!(entries.iter().all(|&i| (i as usize) < self.n));
        if self.points.is_empty() {
            (self.points, self.values) = (entries, values);
        } else {
            self.points.extend_from_slice(&entries);
            self.values.extend_from_slice(&values);
        }
    }

    /// Add `factors[a] factors[b]` at entry `i` for every triple `(i, a, b)` of `triples` (repeated
    /// entries add up): a weight that is the product of two entries of small tables, which the
    /// device multiplies out itself.
    pub fn products(&mut self, factors: &[BinExt], mut triples: Vec<u32>) {
        assert_eq!(triples.len() % 3, 0, "products come in triples");
        debug_assert!(triples.chunks_exact(3).all(|t| (t[0] as usize) < self.n && (t[1] as usize) < factors.len() && (t[2] as usize) < factors.len()));
        let at = u32::try_from(self.tables.len() + factors.len()).map(|_| self.tables.len() as u32).expect("u32 table indices");
        self.tables.extend_from_slice(factors);
        if at != 0 {
            dsig_field::par::for_each_chunk_mut(&mut triples, 3 << 12, |off, part| {
                for (i, x) in part.iter_mut().enumerate() {
                    if (off + i) % 3 != 0 {
                        *x += at;
                    }
                }
            });
        }
        if self.products.is_empty() {
            self.products = triples;
        } else {
            self.products.extend_from_slice(&triples);
        }
    }

    /// The streams, points and products: `(streams, table entries, points, products)`.
    pub fn counts(&self) -> (usize, usize, usize, usize) {
        (self.streams.len(), self.tables.len(), self.points.len(), self.products.len() / 3)
    }

    /// The table, written once by the workers into an arena buffer: each chunk applies the streams
    /// that meet it, then the points are added.
    pub fn dense(&self) -> dsig_field::arena::Buf<BinExt> {
        let mut w = dsig_field::arena::fill(self.n, BinExt::ZERO, 1 << 14, |off, part| {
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
                    if sj != BinExt::ZERO {
                        dsig_binfield::ext::mul_add_slice(sj, &self.tables[lo_at + i..lo_at + i + len], &mut part[at - off..at - off + len]);
                    }
                    at += len;
                }
            }
        });
        for (&i, &v) in self.points.iter().zip(&self.values) {
            w[i as usize] ^= v;
        }
        let products = dsig_field::par::map_range(self.products.len() / 3, 1 << 12, |k| {
            self.tables[self.products[3 * k + 1] as usize] * self.tables[self.products[3 * k + 2] as usize]
        });
        for (t, v) in self.products.chunks_exact(3).zip(products) {
            w[t[0] as usize] ^= v;
        }
        w
    }

    /// The streams routed to blocks of `min(2^11, n)` entries, and the points, for the device.
    #[cfg(feature = "vulkan")]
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
            products: self.products,
        }
    }
}

/// The message of one round on the CPU.
fn message(w: &[BinExt], m: &[BinExt]) -> [BinExt; 2] {
    if w.len() >= PAR_MIN {
        dsig_field::sumcheck::quadratic_message(w, m)
    } else {
        dsig_field::traffic::pass::<BinExt>(w.len(), 2, 0);
        pair_products_c02(w, m)
    }
}

/// Every round of the sum-check of `sum_x w(x) m(x)`: `round` receives each message, sends it
/// and returns the challenge the round's variable is bound to. Returns `(w, m)` at the point.
/// `w` and `m` have one equal power-of-two length.
pub fn c02_rounds(w: Vec<BinExt>, m: Vec<BinExt>, mut round: impl FnMut([BinExt; 2]) -> BinExt) -> (BinExt, BinExt) {
    assert_eq!(w.len(), m.len());
    assert!(w.len().is_power_of_two());
    let vars = w.len().trailing_zeros() as usize;
    #[cfg(feature = "vulkan")]
    let (w, m, vars) = match gpu_rounds(w, m, vars, &mut round) {
        Ok(at_point) => return at_point,
        Err(rest) => rest,
    };
    cpu_rounds(&w, &m, vars, &mut round)
}

/// The rounds on the device when a GPU backend applies; otherwise, or after an automatic
/// session's error, the tables folded at the challenges already bound and the rounds left.
#[cfg(feature = "vulkan")]
fn gpu_rounds(
    mut w: Vec<BinExt>,
    mut m: Vec<BinExt>,
    vars: usize,
    round: &mut impl FnMut([BinExt; 2]) -> BinExt,
) -> Result<(BinExt, BinExt), (Vec<BinExt>, Vec<BinExt>, usize)> {
    let Some(session) = crate::gpu::maybe_start_dense_gpu(&w, &m) else {
        return Err((w, m, vars));
    };
    let (bound, start) = match session_rounds(session, vars, round) {
        Ok(at_point) => return Ok(at_point),
        Err(rest) => rest,
    };
    for &r in &bound {
        w = fold(&w, r);
        m = fold(&m, r);
    }
    Err((w, m, vars - start))
}

/// Every round on a started session: `(w, m)` at the point, or after an automatic session's
/// error the challenges it bound and the first round not yet sent.
#[cfg(feature = "vulkan")]
fn session_rounds(
    (mut session, auto): (crate::gpu::ServiceDenseSumcheck, bool),
    vars: usize,
    round: &mut impl FnMut([BinExt; 2]) -> BinExt,
) -> Result<(BinExt, BinExt), (Vec<BinExt>, usize)> {
    let mut bound = Vec::with_capacity(vars);
    let mut resume = None;
    for i in 0..vars {
        let msg = match session.round_pair_products() {
            Ok([c0, _, c2]) => [c0, c2],
            Err(e) => {
                assert!(auto, "Vulkan dense sum-check round failed inside a GPU scope: {e}");
                resume = Some(i);
                break;
            }
        };
        let r = round(msg);
        bound.push(r);
        if let Err(e) = session.bind_checked(r) {
            assert!(auto, "Vulkan dense sum-check bind failed inside a GPU scope: {e}");
            resume = Some(i + 1);
            break;
        }
    }
    crate::gpu::record_dense_session_stats(session.stats());
    match resume {
        None => Ok(session.final_wm().expect("every variable bound")),
        Some(start) => {
            crate::gpu::record_cpu_fallback();
            Err((bound, start))
        }
    }
}

/// [`c02_rounds`] sending each message on `tx` under `label` and drawing its challenge there
/// ([`crate::hidden::verify_quad_rounds`]): the rounds as sent, the point and `m` there.
pub fn prove_c02_rounds(w: Vec<BinExt>, m: Vec<BinExt>, label: &[u8], tx: &mut Tx<'_>) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let vars = w.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    let (_, value) = c02_rounds(w, m, |msg| {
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
pub fn c02_rounds_on_words(w: Vec<BinExt>, words: &[u64], eq6: &[BinExt; 64], mut round: impl FnMut([BinExt; 2]) -> BinExt) -> (BinExt, BinExt) {
    assert_eq!(w.len(), words.len());
    assert!(w.len().is_power_of_two());
    #[cfg(feature = "vulkan")]
    if let Some(session) = crate::gpu::maybe_start_dense_gpu_on_words(&w, words, eq6) {
        let vars = w.len().trailing_zeros() as usize;
        let m = || word_values(words, eq6);
        return match session_rounds(session, vars, &mut round) {
            Ok(at_point) => at_point,
            Err((bound, start)) => {
                let (mut w, mut m) = (w, m());
                for &r in &bound {
                    w = fold(&w, r);
                    m = fold(&m, r);
                }
                cpu_rounds(&w, &m, vars - start, &mut round)
            }
        };
    }
    c02_rounds(w, word_values(words, eq6), &mut round)
}

/// The rounds of `sum_y w(y) m(y)` on the GPU with `w` built on the device from `streams` and
/// `m` the `words` at `eq6`, when a GPU backend applies: `(w, m)` at the point, the messages as
/// [`c02_rounds_on_words`] sends them. `None` (nothing sent) without a backend.
#[cfg(feature = "vulkan")]
pub(crate) fn gpu_rounds_on_streams(
    streams: impl FnOnce() -> dsig_vulkan::sumcheck::WeightStreams,
    words: &[u64],
    eq6: &[BinExt; 64],
    mut round: impl FnMut([BinExt; 2]) -> BinExt,
) -> Option<(BinExt, BinExt)> {
    let n = words.len();
    assert!(n.is_power_of_two());
    let (session, auto, streams) = crate::gpu::maybe_start_dense_gpu_streams(n, streams, words, eq6)?;
    let vars = n.trailing_zeros() as usize;
    Some(match session_rounds((session, auto), vars, &mut round) {
        Ok(at_point) => at_point,
        Err((bound, start)) => {
            let (mut w, mut m) = (streams.to_vec(n), word_values(words, eq6));
            for &r in &bound {
                w = fold(&w, r);
                m = fold(&m, r);
            }
            cpu_rounds(&w, &m, vars - start, &mut round)
        }
    })
}

/// `m[i] = sum_b bit_b(words[i]) eq6[b]` on the CPU.
fn word_values(words: &[u64], eq6: &[BinExt; 64]) -> Vec<BinExt> {
    let map = WordBitMap::new(eq6);
    dsig_field::par::map_range(words.len(), 1024, |i| map.eval(words[i]))
}

/// [`c02_rounds_on_words`] with `w` given as [`SparseWeights`]: on the GPU the device builds `w`
/// from them, on the CPU they are written once into an arena buffer.
pub fn c02_rounds_on_weights(w: SparseWeights, words: &[u64], eq6: &[BinExt; 64], mut round: impl FnMut([BinExt; 2]) -> BinExt) -> (BinExt, BinExt) {
    assert_eq!(w.len(), words.len());
    assert!(w.len().is_power_of_two());
    if crate::slab::trace_enabled() {
        let (streams, entries, points, products) = w.counts();
        eprintln!("sparse weights: {streams} streams ({entries} table entries), {points} points, {products} products, {} entries", w.len());
    }
    #[cfg(feature = "vulkan")]
    let w = {
        let mut w = Some(w);
        if let Some(at_point) = gpu_rounds_on_streams(|| w.take().expect("weights").into_device(), words, eq6, &mut round) {
            return at_point;
        }
        w.expect("weights kept when no GPU backend applies")
    };
    let vars = words.len().trailing_zeros() as usize;
    cpu_rounds(&w.dense(), &word_values(words, eq6), vars, &mut round)
}

/// [`c02_rounds_on_weights`] sending each message on `tx` under `label`, appending the rounds as
/// sent and the challenges to `rounds` and `point`; returns `m` at the point.
pub fn prove_c02_rounds_on_weights(
    w: SparseWeights,
    words: &[u64],
    eq6: &[BinExt; 64],
    label: &[u8],
    tx: &mut Tx<'_>,
    rounds: &mut Vec<[BinExt; 2]>,
    point: &mut Vec<BinExt>,
) -> BinExt {
    c02_rounds_on_weights(w, words, eq6, |msg| {
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        r
    })
    .1
}

/// [`c02_rounds_on_words`] sending each message on `tx` under `label`, appending the rounds as
/// sent and the challenges to `rounds` and `point`; returns `m` at the point.
pub fn prove_c02_rounds_on_words(
    w: Vec<BinExt>,
    words: &[u64],
    eq6: &[BinExt; 64],
    label: &[u8],
    tx: &mut Tx<'_>,
    rounds: &mut Vec<[BinExt; 2]>,
    point: &mut Vec<BinExt>,
) -> BinExt {
    c02_rounds_on_words(w, words, eq6, |msg| {
        rounds.push(tx.send_pair(label, msg));
        let r = tx.draw_challenge();
        point.push(r);
        r
    })
    .1
}

fn cpu_rounds(w: &[BinExt], m: &[BinExt], rounds: usize, round: &mut impl FnMut([BinExt; 2]) -> BinExt) -> (BinExt, BinExt) {
    if rounds == 0 {
        return (w[0], m[0]);
    }
    let r = round(message(w, m));
    let (mut w, mut m) = (fold(w, r), fold(m, r));
    for _ in 1..rounds {
        let r = round(message(&w, &m));
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (w[0], m[0])
}
