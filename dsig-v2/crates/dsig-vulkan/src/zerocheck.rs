//! GPU-resident dense rounds of an outer zerocheck `sum_x e(x) (A(x) B(x) + C(x))`
//! (`dsig_slab::word_ops`'s `DenseRegion`), with an `eq` weight factored as
//! `e(pair k) = lo[k mod |lo|] hi[k / |lo|]` (`BlockWeight::Eq`) or a weight table `E` folded with
//! the tables (`BlockWeight::Table`, a weighted session).
//!
//! The tables `A | B | C` stay in VRAM: a session starts from the region's packed 64-bit words at
//! the point of their six bit rounds (`slab_word_values.comp` expands them, `8 B` an entry over
//! the bus) or from field tables, and each round is one dispatch of
//! `slab_zerocheck.comp` that folds the three tables by the round's challenge and returns
//! `[T0, Tinf] = [sum_k e_k (A_{2k} B_{2k} + C_{2k}), sum_k e_k (A_{2k} + A_{2k+1}) (B_{2k} + B_{2k+1})]`
//! of the folded tables (`80 B` back). The host keeps every scalar of the round message
//! (`T1` from the running claim, the factor `k`), so the messages are the CPU prover's. A weighted
//! session returns the message itself, `sum_k E_k(n) q_k(n)` at the nodes `n = 0..=3` (`160 B`).

use core::ops::Deref;

use dsig_binfield::{BIN_EXT_BYTES, BinExt};

use crate::wiring::BlockWords;
use crate::{Buffer, Device, Error, Kernel, Step, binexts_as_bytes, copy_bytes_to_binexts, to_u32, words_as_bytes};

const MODE_SUMS: u32 = 0;
const MODE_FOLD: u32 = 1;
const MODE_WEIGHT: u32 = 2;
const FLAG_C: u32 = 1;
const FLAG_SUMS: u32 = 2;
const FLAG_TABLE: u32 = 4;
/// Bytes of the sums at the front of the aux buffer (four for a weighted session); the challenge
/// follows them.
const SUMS_BYTES: u64 = 4 * BIN_EXT_BYTES as u64;
const MAX_GROUPS: usize = 1024;
/// Fewest chunks of pairs (subgroup work items) the chunked eq-weight sums keep the device busy with.
const MIN_CHUNKS: usize = 512;

/// A packed region's words on the device (one word a row a side), before its six bit rounds:
/// [`Self::bit_sums`] gives the 729 sums those rounds read (`word_bit_sums.comp`), and the region's
/// session then starts from the same words at the rounds' point ([`Self::start`],
/// [`Self::start_live`]), so they cross the bus once.
pub struct ZerocheckWords<D: Deref<Target = Device>> {
    dev: D,
    words: Buffer,
    rows: usize,
    has_c: bool,
}

/// The rows of a flat word system as `word_lane_rows.comp` evaluates them in every lane of a
/// segment: side `s` of row `i` is `consts[i][s]` XOR its terms `offsets[3 i + s] ..
/// offsets[3 i + s + 1]`, each `(word, form, mask low, mask high)`: a word of the lane under the
/// operation `form` names (the shader's header).
#[derive(Clone, Debug)]
pub struct LaneRows {
    /// Words of a lane the terms may read.
    pub word_count: usize,
    pub offsets: Vec<u32>,
    pub terms: Vec<[u32; 4]>,
    pub consts: Vec<[u64; 3]>,
}

impl<D: Deref<Target = Device>> ZerocheckWords<D> {
    /// The sides' words of `program`'s rows in the `lanes` lanes of `lane_stride` words of `words`,
    /// evaluated on the device: lane `l`'s row `i` at row `(l << row_vars) + i`, the rows past the
    /// program's zero.
    pub fn from_lanes(dev: D, words: BlockWords<'_>, program: &LaneRows, lane_stride: usize, lanes: usize, row_vars: usize) -> Result<Self, Error> {
        crate::sumcheck::check_sg32(&dev)?;
        let m = program.consts.len();
        let rows = lanes << row_vars;
        let ends_ok = program.offsets.len() == 3 * m + 1
            && program.offsets.windows(2).all(|w| w[0] <= w[1])
            && program.offsets.last().is_some_and(|&n| n as usize == program.terms.len());
        if m == 0
            || m > 1 << row_vars
            || !lanes.is_power_of_two()
            || !lane_stride.is_power_of_two()
            || rows < 2
            || program.word_count > lane_stride
            || words.len() < lanes * lane_stride
            || !ends_ok
            || program.terms.iter().any(|t| t[0] as usize >= program.word_count)
        {
            return Err(Error::Shape(format!("lane rows: {m} rows of 2^{row_vars} over {lanes} lanes of {lane_stride} words, {} given", words.len())));
        }
        let terms_at = program.offsets.len();
        let consts_at = terms_at + 4 * program.terms.len();
        let mut code = Vec::with_capacity(consts_at + 6 * m);
        code.extend_from_slice(&program.offsets);
        code.extend(program.terms.iter().flatten());
        code.extend(program.consts.iter().flatten().flat_map(|&c| [c as u32, (c >> 32) as u32]));
        let own = match words {
            BlockWords::Host(w) => Some(dev.buffer((w.len() * 8) as u64)?),
            BlockWords::Device(..) => None,
        };
        let (src, at): (&Buffer, usize) = match (&own, words) {
            (Some(b), _) => (b, 0),
            (None, BlockWords::Device(b, at, _)) => (b, at),
            (None, BlockWords::Host(_)) => unreachable!("host words have their buffer"),
        };
        to_u32(at + lanes * lane_stride, "segment end")?;
        let code_buf = dev.buffer((code.len() * 4) as u64)?;
        let sides = dev.buffer(3 * rows as u64 * 8)?;
        // A workgroup takes 256 lanes and `per` rows.
        let lane_groups = lanes.div_ceil(256);
        let per = (m * lane_groups).div_ceil(1 << 14);
        let groups = lane_groups * m.div_ceil(per);
        let mut steps = vec![Step::Upload(&code_buf, crate::u32s_as_bytes(&code)), Step::Zero(&sides, 3 * rows as u64 * 8)];
        if let (Some(b), BlockWords::Host(w)) = (&own, words) {
            steps.push(Step::Upload(b, words_as_bytes(w)));
        }
        steps.extend([
            Step::TimerStart,
            Step::Dispatch8(
                Kernel::WordLaneRows,
                vec![src, &code_buf, &sides],
                [
                    to_u32(at, "segment start")?,
                    to_u32(lanes, "lanes")?,
                    lane_stride.trailing_zeros(),
                    to_u32(row_vars, "row variables")?,
                    to_u32(m, "rows")?,
                    to_u32(terms_at, "terms")?,
                    to_u32(consts_at, "constants")?,
                    to_u32(per, "rows a workgroup")?,
                ],
                to_u32(groups, "workgroups")?,
            ),
            Step::TimerStop,
        ]);
        dev.run_with(&steps, |_| ())?;
        drop(steps);
        Ok(Self { dev, words: sides, rows, has_c: true })
    }

    /// The sides' words, `A` then `B` then `C`.
    pub fn download(&self) -> Result<Vec<u64>, Error> {
        let bytes = (if self.has_c { 3 } else { 2 }) * self.rows as u64 * 8;
        self.dev.run_with(&[Step::Download(&self.words, 0, bytes)], |s| crate::copy_bytes_to_words(s[0]))
    }
}

/// Points of `{0, 1, inf}^6` the bit sums are taken at.
pub const BIT_SUM_POINTS: usize = 729;

impl<D: Deref<Target = Device>> ZerocheckWords<D> {
    /// Upload the sides' words (`c` empty for a region without a `C` side).
    pub fn upload(dev: D, a: &[u64], b: &[u64], c: &[u64]) -> Result<Self, Error> {
        crate::sumcheck::check_sg32(&dev)?;
        let rows = a.len();
        let has_c = !c.is_empty();
        if b.len() != rows || (has_c && c.len() != rows) || rows < 2 || !rows.is_power_of_two() {
            return Err(Error::Shape(format!("GpuZerocheck sides of {rows}, {} and {} words", b.len(), c.len())));
        }
        let sides = if has_c { 3 } else { 2 };
        let words = dev.buffer((sides * rows) as u64 * 8)?;
        let mut steps = vec![Step::UploadAt(&words, 0, words_as_bytes(a)), Step::UploadAt(&words, (rows * 8) as u64, words_as_bytes(b))];
        if has_c {
            steps.push(Step::UploadAt(&words, (2 * rows * 8) as u64, words_as_bytes(c)));
        }
        dev.run_with(&steps, |_| ())?;
        drop(steps);
        Ok(Self { dev, words, rows, has_c })
    }

    /// The region's sums `acc[v] = sum_row e(row) (A_v(row) B_v(row) + C_v(row))` at every point
    /// `v = sum_k d_k 3^k` of `{0, 1, inf}^6` (digit `2` the point at infinity: the sum of the two
    /// halves for `A` and `B`, zero for `C`), with `e(row) = lo[row mod |lo|] hi[row / |lo|]` and,
    /// given `live = (mask, period_log)`, zero on the rows whose bit `row mod 2^period_log` of the
    /// mask is clear. `|lo|` is a power of two of at least 64 entries.
    pub fn bit_sums(&self, lo: &[BinExt], hi: &[BinExt], live: Option<(&[u64], u32)>) -> Result<Vec<BinExt>, Error> {
        if lo.len() < 64 || !lo.len().is_power_of_two() || lo.len() * hi.len() != self.rows {
            return Err(Error::Shape(format!("bit sums: factors of {} and {} entries for {} rows", lo.len(), hi.len(), self.rows)));
        }
        let mut flags = u32::from(self.has_c);
        let mask: &[u64] = match live {
            Some((mask, period_log)) => {
                if (1usize << period_log) > self.rows || mask.len() != (1usize << period_log).div_ceil(64) {
                    return Err(Error::Shape(format!("bit sums: a live mask of {} words for period 2^{period_log}", mask.len())));
                }
                flags |= 2 | (period_log << 8);
                mask
            }
            None => &[],
        };
        let fac = self.dev.buffer(((lo.len() + hi.len()) * BIN_EXT_BYTES + mask.len().max(1) * 8) as u64)?;
        let out_bytes = (BIT_SUM_POINTS * BIN_EXT_BYTES) as u64;
        let out = self.dev.buffer(out_bytes)?;
        let steps = [
            Step::UploadAt(&fac, 0, binexts_as_bytes(lo)),
            Step::UploadAt(&fac, (lo.len() * BIN_EXT_BYTES) as u64, binexts_as_bytes(hi)),
            Step::UploadAt(&fac, ((lo.len() + hi.len()) * BIN_EXT_BYTES) as u64, words_as_bytes(mask)),
            Step::Zero(&out, out_bytes),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::WordBitSums,
                vec![&self.words, &fac, &out],
                [to_u32(self.rows, "rows")?, lo.len().trailing_zeros(), flags, 0],
                hi.len().clamp(1, 1024) as u32,
            ),
            Step::TimerStop,
            Step::Download(&out, 0, out_bytes),
        ];
        self.dev.run_with(&steps, |slices| copy_bytes_to_binexts(slices[0]))
    }

    /// [`GpuZerocheck::start_words`] from these words.
    pub fn start(self, eq6: &[BinExt; 64]) -> Result<GpuZerocheck<D>, Error> {
        self.expand(eq6, None, false)
    }

    /// [`GpuZerocheck::start_words_live`] from these words.
    pub fn start_live(self, eq6: &[BinExt; 64], (lo, hi): (&[BinExt], &[BinExt]), live: &[u64], period_log: u32) -> Result<GpuZerocheck<D>, Error> {
        let rows = self.rows;
        if !lo.len().is_power_of_two() || lo.len() * hi.len() != rows || (1usize << period_log) > rows || live.len() != (1usize << period_log).div_ceil(64) {
            return Err(Error::Shape(format!(
                "GpuZerocheck live weight: factors of {} and {} entries, mask of {} words, period 2^{period_log}, {rows} rows",
                lo.len(),
                hi.len(),
                live.len()
            )));
        }
        let mut s = self.expand(eq6, None, true)?;
        let fac = s.dev.buffer(((lo.len() + hi.len()) * BIN_EXT_BYTES + live.len() * 8) as u64)?;
        let flags = period_log << 8;
        let groups = rows.div_ceil(128).min(4096) as u32;
        let steps = [
            Step::UploadAt(&fac, 0, binexts_as_bytes(lo)),
            Step::UploadAt(&fac, (lo.len() * BIN_EXT_BYTES) as u64, binexts_as_bytes(hi)),
            Step::UploadAt(&fac, ((lo.len() + hi.len()) * BIN_EXT_BYTES) as u64, words_as_bytes(live)),
            Step::TimerStart,
            Step::Dispatch(Kernel::SlabZerocheck, vec![&s.cur, &s.cur, &fac, &s.aux], [to_u32(rows, "rows")?, MODE_WEIGHT, lo.len().trailing_zeros(), flags], groups),
            Step::TimerStop,
        ];
        s.dev.run_with(&steps, |_| ())?;
        s.kernel_ms += s.dev.last_kernel_ms().unwrap_or(0.0);
        Ok(s)
    }

    /// The tables at `eq6` from the words (and a weight table `e` as the fourth side).
    fn expand(self, eq6: &[BinExt; 64], e: Option<&[BinExt]>, weighted: bool) -> Result<GpuZerocheck<D>, Error> {
        let Self { dev, words, rows: len, has_c } = self;
        let mut s = GpuZerocheck::alloc(dev, len, has_c, weighted)?;
        let sides = if has_c { 3 } else { 2 };
        let eq = s.dev.buffer(64 * BIN_EXT_BYTES as u64)?;
        let groups = len.div_ceil(256).min(4096) as u32;
        let n = to_u32(len, "rows")?;
        let mut steps = vec![Step::Upload(&eq, binexts_as_bytes(eq6))];
        if let Some(e) = e {
            steps.push(Step::UploadAt(&s.cur, (3 * len * BIN_EXT_BYTES) as u64, binexts_as_bytes(e)));
        }
        steps.push(Step::TimerStart);
        for side in 0..sides as u32 {
            steps.push(Step::Dispatch(Kernel::SlabWordValues, vec![&words, &eq, &s.cur], [n, side * n, side * n, 0], groups));
        }
        steps.push(Step::TimerStop);
        s.dev.run_with(&steps, |_| ())?;
        drop(steps);
        s.kernel_ms += s.dev.last_kernel_ms().unwrap_or(0.0);
        Ok(s)
    }
}

/// One region's tables on the device.
pub struct GpuZerocheck<D: Deref<Target = Device>> {
    dev: D,
    cur: Buffer,
    next: Buffer,
    wts: Buffer,
    wts_cap: usize,
    aux: Buffer,
    len: usize,
    has_c: bool,
    /// A weight table `E` is the fourth side of the tables.
    weighted: bool,
    kernel_ms: f64,
}

impl<D: Deref<Target = Device>> GpuZerocheck<D> {
    fn alloc(dev: D, len: usize, has_c: bool, weighted: bool) -> Result<Self, Error> {
        if !dev.info().has_subgroup_size_control_32 {
            return Err(Error::Unsupported("VK_EXT_subgroup_size_control (compute subgroup size 32) not supported on this GPU"));
        }
        if len < 2 || !len.is_power_of_two() {
            return Err(Error::Shape(format!("GpuZerocheck needs a power-of-two length >= 2, got {len}")));
        }
        let elem = BIN_EXT_BYTES as u64;
        let sides = if weighted { 4 } else { 3 };
        let cur = dev.buffer(sides * len as u64 * elem)?;
        let next = dev.buffer(sides * (len / 2) as u64 * elem)?;
        // `|lo| + |hi|` of a round's factors: at most 4,096 low entries and `pairs / |lo|` high ones.
        let wts_cap = if weighted { 1 } else { 4096 + len / 2 + 1 };
        let wts = dev.buffer(wts_cap as u64 * elem)?;
        let aux = dev.buffer(SUMS_BYTES + elem)?;
        Ok(Self { dev, cur, next, wts, wts_cap, aux, len, has_c, weighted, kernel_ms: 0.0 })
    }

    /// Tables from packed words, one word a row (`c` empty for a region without a `C` side), each
    /// entry `sum_b bit_b(word) eq6[b]`.
    pub fn start_words(dev: D, a: &[u64], b: &[u64], c: &[u64], eq6: &[BinExt; 64]) -> Result<Self, Error> {
        Self::start_words_in(dev, a, b, c, eq6, None, false)
    }

    /// [`Self::start_words`] with the weight table `e` (one entry a row): a weighted session,
    /// driven by [`Self::sums_weighted`] and [`Self::bind_weighted`].
    pub fn start_words_weighted(dev: D, a: &[u64], b: &[u64], c: &[u64], eq6: &[BinExt; 64], e: &[BinExt]) -> Result<Self, Error> {
        if e.len() != a.len() {
            return Err(Error::Shape(format!("GpuZerocheck weight of {} entries for {} rows", e.len(), a.len())));
        }
        Self::start_words_in(dev, a, b, c, eq6, Some(e), true)
    }

    /// [`Self::start_words_weighted`] with the weight `E_i = eq(tau, i)` on the rows whose bit
    /// `i mod 2^period_log` of `live` is set and zero on the others, built on the device from the
    /// factors `lo` (`eq` of the low `log2 |lo|` variables of `tau`) and `hi` (of the rest), so
    /// only the factors and the mask cross the bus.
    pub fn start_words_live(
        dev: D,
        a: &[u64],
        b: &[u64],
        c: &[u64],
        eq6: &[BinExt; 64],
        factors: (&[BinExt], &[BinExt]),
        live: &[u64],
        period_log: u32,
    ) -> Result<Self, Error> {
        ZerocheckWords::upload(dev, a, b, c)?.start_live(eq6, factors, live, period_log)
    }

    fn start_words_in(dev: D, a: &[u64], b: &[u64], c: &[u64], eq6: &[BinExt; 64], e: Option<&[BinExt]>, weighted: bool) -> Result<Self, Error> {
        ZerocheckWords::upload(dev, a, b, c)?.expand(eq6, e, weighted)
    }

    /// Tables of `rows` rows of 128 bits (two words a row) at their bit weights `bitw`, from the
    /// device buffer `words` holding the `A` rows and then the `B` rows; the `C` side is `A & B`
    /// (`dsig_slab::skip`'s row rounds).
    pub(crate) fn start_rows(dev: D, words: &Buffer, rows: usize, bitw: &[BinExt; 128]) -> Result<Self, Error> {
        let s = Self::alloc(dev, rows, true, false)?;
        let eq = s.dev.buffer(128 * BIN_EXT_BYTES as u64)?;
        let groups = rows.div_ceil(256).min(4096) as u32;
        let n = to_u32(rows, "rows")?;
        let steps = [
            Step::Upload(&eq, binexts_as_bytes(bitw)),
            Step::TimerStart,
            Step::Dispatch(Kernel::SlabWordValues, vec![words, &eq, &s.cur], [n, 0, 0, 1], groups),
            Step::Dispatch(Kernel::SlabWordValues, vec![words, &eq, &s.cur], [n, n, n, 1], groups),
            Step::Dispatch(Kernel::SlabWordValues, vec![words, &eq, &s.cur], [n, 2 * n, 0, 3], groups),
            Step::TimerStop,
        ];
        s.dev.run_with(&steps, |_| ())?;
        let mut s = s;
        s.kernel_ms += s.dev.last_kernel_ms().unwrap_or(0.0);
        Ok(s)
    }

    /// Tables from field elements (`c` empty for a region without a `C` side).
    pub fn start_fields(dev: D, a: &[BinExt], b: &[BinExt], c: &[BinExt]) -> Result<Self, Error> {
        let len = a.len();
        let has_c = !c.is_empty();
        if b.len() != len || (has_c && c.len() != len) {
            return Err(Error::Shape(format!("GpuZerocheck sides of {len}, {} and {} entries", b.len(), c.len())));
        }
        let s = Self::alloc(dev, len, has_c, false)?;
        let side = (len * BIN_EXT_BYTES) as u64;
        let mut steps = vec![Step::UploadAt(&s.cur, 0, binexts_as_bytes(a)), Step::UploadAt(&s.cur, side, binexts_as_bytes(b))];
        if has_c {
            steps.push(Step::UploadAt(&s.cur, 2 * side, binexts_as_bytes(c)));
        }
        s.dev.run_with(&steps, |_| ())?;
        Ok(s)
    }

    /// The tables' current length.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// GPU kernel milliseconds so far.
    pub fn kernel_ms(&self) -> f64 {
        self.kernel_ms
    }

    fn check_factors(&self, pairs: usize, lo: &[BinExt], hi: &[BinExt]) -> Result<u32, Error> {
        if !lo.len().is_power_of_two() || lo.len() * hi.len() != pairs || lo.len() + hi.len() > self.wts_cap {
            return Err(Error::Shape(format!("eq factors of {} and {} entries for {pairs} pairs", lo.len(), hi.len())));
        }
        Ok(lo.len().trailing_zeros())
    }

    /// One dispatch of `mode` over `pairs` pairs; with `sums`, the round's sums come back (two for
    /// an eq weight, whose factors `factors` gives, four for a weighted session).
    fn dispatch(&mut self, mode: u32, pairs: usize, r: BinExt, sums: bool, factors: Option<(&[BinExt], &[BinExt])>) -> Result<Option<Vec<BinExt>>, Error> {
        let (param, flags) = match factors {
            Some((lo, hi)) => (self.check_factors(pairs, lo, hi)?, FLAG_SUMS),
            None if sums => (0, FLAG_SUMS),
            None => (0, 0),
        };
        // An eq weight's sums go in chunks of `32 << chunk_log` pairs that share one high factor
        // (at least four subgroup steps, and enough chunks to fill the device).
        let total_sg = pairs.div_ceil(32);
        let chunk_log = match factors {
            Some(_) => {
                let mut c = (param as usize).saturating_sub(5).min(3);
                while c > 0 && (total_sg >> c) < MIN_CHUNKS {
                    c -= 1;
                }
                if c >= 2 && pairs.is_multiple_of(32 << c) { c } else { 0 }
            }
            None => 0,
        };
        let flags = flags | if self.has_c { FLAG_C } else { 0 } | if self.weighted { FLAG_TABLE } else { 0 } | ((chunk_log as u32) << 8);
        let count = if self.weighted { 4 } else { 2 };
        let groups = (total_sg >> chunk_log).div_ceil(4).clamp(1, MAX_GROUPS) as u32;
        let push = [to_u32(pairs, "pairs")?, mode, param, flags];
        let (src, dst) = (&self.cur, &self.next);
        let mut steps = vec![Step::Zero(&self.aux, SUMS_BYTES), Step::UploadAt(&self.aux, SUMS_BYTES, binexts_as_bytes(core::slice::from_ref(&r)))];
        if let Some((lo, hi)) = factors {
            steps.push(Step::UploadAt(&self.wts, 0, binexts_as_bytes(lo)));
            steps.push(Step::UploadAt(&self.wts, (lo.len() * BIN_EXT_BYTES) as u64, binexts_as_bytes(hi)));
        }
        steps.push(Step::TimerStart);
        steps.push(Step::Dispatch(Kernel::SlabZerocheck, vec![src, dst, &self.wts, &self.aux], push, groups));
        steps.push(Step::TimerStop);
        if flags & FLAG_SUMS != 0 {
            steps.push(Step::Download(&self.aux, 0, (count * BIN_EXT_BYTES) as u64));
        }
        let sums = self.dev.run_with(&steps, |slices| slices.first().map(|b| copy_bytes_to_binexts(b)))?;
        self.kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
        Ok(sums)
    }

    fn eq_session(&self) -> Result<(), Error> {
        if self.weighted {
            return Err(Error::Shape("a weighted GpuZerocheck takes no eq factors".into()));
        }
        Ok(())
    }

    fn weighted_session(&self) -> Result<(), Error> {
        if !self.weighted {
            return Err(Error::Shape("an eq-weight GpuZerocheck has no weight table".into()));
        }
        Ok(())
    }

    /// `[T0, Tinf]` of the current tables, `e_k = lo[k mod |lo|] hi[k / |lo|]`.
    pub fn sums(&mut self, lo: &[BinExt], hi: &[BinExt]) -> Result<[BinExt; 2], Error> {
        self.eq_session()?;
        let pairs = self.len / 2;
        let v = self.dispatch(MODE_SUMS, pairs, BinExt::ZERO, true, Some((lo, hi)))?.expect("sums requested");
        Ok([v[0], v[1]])
    }

    /// Fold the tables at `r` (`x_j <- x_{2j} + r (x_{2j} + x_{2j+1})`) and, given the next round's
    /// factors, return its `[T0, Tinf]`. The tables hold at least four entries.
    pub fn bind(&mut self, r: BinExt, next: Option<(&[BinExt], &[BinExt])>) -> Result<Option<[BinExt; 2]>, Error> {
        self.eq_session()?;
        Ok(self.fold(r, next.is_some(), next)?.map(|v| [v[0], v[1]]))
    }

    /// A weighted session's round message: `sum_k E_k(n) q_k(n)` at the nodes `n = 0..=3`, with
    /// `x(n) = x_{2k} + n (x_{2k} + x_{2k+1})` for each of `E`, `A`, `B`, `C` and `q = A B + C`.
    pub fn sums_weighted(&mut self) -> Result<[BinExt; 4], Error> {
        self.weighted_session()?;
        let pairs = self.len / 2;
        let v = self.dispatch(MODE_SUMS, pairs, BinExt::ZERO, true, None)?.expect("sums requested");
        Ok([v[0], v[1], v[2], v[3]])
    }

    /// Fold a weighted session's tables and weight at `r` and, with `next`, return the next
    /// round's message ([`Self::sums_weighted`]). The tables hold at least four entries.
    pub fn bind_weighted(&mut self, r: BinExt, next: bool) -> Result<Option<[BinExt; 4]>, Error> {
        self.weighted_session()?;
        Ok(self.fold(r, next, None)?.map(|v| [v[0], v[1], v[2], v[3]]))
    }

    fn fold(&mut self, r: BinExt, sums: bool, factors: Option<(&[BinExt], &[BinExt])>) -> Result<Option<Vec<BinExt>>, Error> {
        if self.len < 4 {
            return Err(Error::Shape(format!("GpuZerocheck folds tables of at least 4 entries, not {}", self.len)));
        }
        let out = self.dispatch(MODE_FOLD, self.len / 4, r, sums, factors)?;
        core::mem::swap(&mut self.cur, &mut self.next);
        self.len /= 2;
        Ok(out)
    }

    /// A weighted session's weight table `E`.
    pub fn weight(&self) -> Result<Vec<BinExt>, Error> {
        self.weighted_session()?;
        let side = (self.len * BIN_EXT_BYTES) as u64;
        self.dev.run_with(&[Step::Download(&self.cur, 3 * side, side)], |slices| copy_bytes_to_binexts(slices[0]))
    }

    /// The tables `[A, B, C]` (`C` empty without a `C` side).
    pub fn download(&self) -> Result<[Vec<BinExt>; 3], Error> {
        let side = (self.len * BIN_EXT_BYTES) as u64;
        let mut steps = vec![Step::Download(&self.cur, 0, side), Step::Download(&self.cur, side, side)];
        if self.has_c {
            steps.push(Step::Download(&self.cur, 2 * side, side));
        }
        self.dev.run_with(&steps, |slices| {
            let c = slices.get(2).map_or_else(Vec::new, |s| copy_bytes_to_binexts(s));
            [copy_bytes_to_binexts(slices[0]), copy_bytes_to_binexts(slices[1]), c]
        })
    }
}

/// Device bytes of a region's tables of `rows` rows on a device of `info` ([`GpuZerocheck::alloc`]):
/// three sides (four with a weight table) and their folded half, the round factors and the sums;
/// beside them while it starts, the bit point table, or a live weight's `factors` entries
/// (`|lo| + |hi|`) and mask ([`GpuZerocheck::start_rows`], [`ZerocheckWords::start_live`]).
pub fn session_bytes(info: &crate::DeviceInfo, rows: usize, weighted: bool, factors: usize) -> u64 {
    let b = |n: u64| crate::buffer_bytes(info, n);
    let elem = BIN_EXT_BYTES as u64;
    let sides = if weighted { 4 } else { 3 };
    let wts = if weighted { 1 } else { 4096 + rows / 2 + 1 } as u64;
    let start = b(128 * elem).max(b(factors as u64 * elem + (rows as u64).div_ceil(64) * 8));
    b(sides * rows as u64 * elem) + b(sides * (rows / 2) as u64 * elem) + b(wts * elem) + b(SUMS_BYTES + elem) + start
}

/// Device bytes of a packed region's words on a device of `info` ([`ZerocheckWords::upload`]),
/// with its bit sums' `factors` entries (`|lo| + |hi|`), mask and output
/// ([`ZerocheckWords::bit_sums`]).
pub fn words_bytes(info: &crate::DeviceInfo, rows: usize, has_c: bool, factors: usize) -> u64 {
    let b = |n: u64| crate::buffer_bytes(info, n);
    let elem = BIN_EXT_BYTES as u64;
    let sides = if has_c { 3 } else { 2 };
    b(sides * rows as u64 * 8) + b(factors as u64 * elem + (rows as u64).div_ceil(64).max(1) * 8) + b(BIT_SUM_POINTS as u64 * elem)
}
