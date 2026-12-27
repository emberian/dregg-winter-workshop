// SPDX-License-Identifier: AGPL-3.0-or-later
//! The last proof's interleaved BabyBear codes. The heap uses the verifier's
//! natural point indices. Each coset tile writes a strided slice of it. For a
//! large tree we merge adjacent tiles before writing the heap, then re-evaluate
//! just the groups of leaves containing queries after the challenge is known.

use crate::{Buffer, Device, Error, Kernel, Step, copy_bytes_to_u32s, tiles::run_in_jobs, u32s_as_bytes};

const P: u32 = 2_013_265_921;
const VARIABLE: usize = 54;
const LIMIT: u64 = 4032 << 20;
// Maximum log lengths of a tile and of the resident heap bottom.
const SIZE: (usize, usize) = (21, 24);

fn canonical(values: &[u32]) -> Result<(), Error> {
    if let Some(index) = values.iter().position(|v| *v >= P) {
        return Err(Error::NonCanonical {
            index,
            count: values.iter().filter(|v| **v >= P).count(),
        });
    }
    Ok(())
}

fn mul(x: u32, y: u32) -> u32 {
    (u64::from(x) * u64::from(y) % u64::from(P)) as u32
}

fn pow(mut x: u32, mut n: usize) -> u32 {
    let mut acc = 1;
    while n != 0 {
        if n & 1 != 0 {
            acc = mul(acc, x);
        }
        x = mul(x, x);
        n >>= 1;
    }
    acc
}

fn root(d: usize) -> u32 {
    pow(31, (P as usize - 1) >> d)
}

fn mont(x: u32) -> u32 {
    ((u64::from(x) << 32) % u64::from(P)) as u32
}

// Multiple proofs can share a Device. Retire idle buffers left by an earlier
// shape before growing the pool past the last proof's budget.
#[track_caller]
fn alloc(dev: &Device, bytes: usize) -> Result<Buffer, Error> {
    let size = crate::buffer_bytes(dev.info(), bytes as u64);
    let excess = (dev.meter().vram_bytes + size).saturating_sub(LIMIT);
    if excess != 0 {
        dev.eng.evict_pool(excess);
        let used = dev.meter().vram_bytes;
        if used + size > LIMIT {
            return Err(crate::VulkanError::OverEstimate {
                phase: "last proof",
                estimate: LIMIT,
                used,
                need: size,
            }
            .into());
        }
    }
    // A pooled buffer up to twice as large is normally acceptable. At k=18
    // even one such substitution can displace the last tile on the next proof.
    let raw = dev.eng.acquire_buffer(bytes as u64, core::panic::Location::caller(), true)?;
    Ok(Buffer { eng: dev.eng.clone(), raw })
}

fn dispatch<'a>(kernel: Kernel, buffers: Vec<&'a Buffer>, args: [usize; 8], count: usize) -> Step<'a> {
    let group = if matches!(
        kernel,
        Kernel::LastHash | Kernel::LastHashedR0 | Kernel::LastHashedRound | Kernel::LastHashedFold
    ) {
        64
    } else {
        128
    };
    Step::Dispatch8(kernel, buffers, args.map(|x| x as u32), count.div_ceil(group) as u32)
}

/// A commitment to the variable digits or to all six coordinates of folded
/// table entries. Only its cap crosses the bus before the query indices exist.
pub struct LastTree<'a> {
    dev: &'a Device,
    input: Buffer,
    digits: bool,
    log: usize,
    d: usize,
    width: usize,
    cut: usize,
    heap: Buffer,
    cap: Vec<u8>,
}

impl Device {
    /// Each group of 64 bytes supplies words 0..27 and 32..59. The other
    /// columns have their own fixed commitment in the circuit key.
    pub fn last_digits(&self, digits: &[u8], d: usize, cap: usize) -> Result<LastTree<'_>, Error> {
        if !digits.len().is_power_of_two() || digits.len() < 128 || digits.len() > 1 << 29 {
            return Err(Error::Shape("last-proof digit table".into()));
        }
        self.last_code(digits, true, digits.len().ilog2() as usize - 6, VARIABLE, (d, cap), SIZE)
    }

    /// Row-major cube values of the extension-field code, coordinate first.
    pub fn last_words(&self, values: &[u32], log: usize, d: usize, cap: usize) -> Result<LastTree<'_>, Error> {
        if !(1..=23).contains(&log) || !values.len().is_multiple_of(1 << log) || values.len() > 1 << 26 {
            return Err(Error::Shape("last-proof word table".into()));
        }
        canonical(values)?;
        self.last_code(u32s_as_bytes(values), false, log, values.len() >> log, (d, cap), SIZE)
    }

    fn last_code(
        &self,
        data: &[u8],
        digits: bool,
        log: usize,
        width: usize,
        (d, cap): (usize, usize),
        (max_tile, max_heap): (usize, usize),
    ) -> Result<LastTree<'_>, Error> {
        if !(1..=96).contains(&width) || d < log || d > 27 || d - log > 14 || cap > d.min(12) {
            return Err(Error::Shape("last-proof code dimension, rate or cap".into()));
        }
        // At most 2^24 bottom digests in the resident heap. Tiles share the
        // first low bits of the exponent. Siblings differ in those bits first.
        let cut = d.saturating_sub(max_heap);
        let tile_log = log.min(max_tile).min(d - cut);
        let tile = 1usize << tile_log;
        let tiles = 1usize << (d - tile_log);
        let batch = if cut != 0 || tile_log != log {
            1
        } else {
            ((1usize << 20) / (tile * width.next_power_of_two())).clamp(1, tiles)
        };
        let n = width << log;
        let bottom = 1usize << (d - cut);
        let input = alloc(self, data.len())?;
        let lo = alloc(self, n * 2)?;
        let hi = alloc(self, n * 2)?;
        let work = alloc(self, 4 * tile * width * batch)?;
        let heap = alloc(self, 64 * bottom)?;
        let stack = (0..if cut == 0 { 0 } else { cut + 1 })
            .map(|_| alloc(self, tile * 32))
            .collect::<Result<Vec<_>, _>>()?;

        // Reversed roots shared by every tile, followed by the powers of
        // its shift for each depth. Only one batch of factors is materialized.
        let mut roots = vec![mont(1)];
        for depth in 1..tile_log {
            let by = root(depth + 1);
            for j in 0..roots.len() {
                roots.push(mul(roots[j], by));
            }
        }
        let mut heads = Vec::with_capacity(tiles);
        for s in 0..tiles {
            let mut x = pow(root(d), s);
            let at = roots.len();
            roots.resize(at + tile_log, 0);
            for k in (at..at + tile_log).rev() {
                roots[k] = mont(x);
                x = mul(x, x);
            }
            heads.push(mont(x));
        }
        let factors = alloc(self, 4 * (roots.len() + tile * batch))?;
        let op = |kind, count, a, b, c, e| {
            dispatch(
                Kernel::LastTransform,
                vec![&lo, &hi, &work, &factors],
                [kind, count, width, n / 2, a, b, c, e],
                count,
            )
        };
        let mut steps = vec![Step::Upload(&input, data), Step::Upload(&factors, u32s_as_bytes(&roots))];
        if digits {
            steps.push(dispatch(
                Kernel::LastTransform,
                vec![&lo, &hi, &input, &factors],
                [0, n, width, n / 2, 0, 0, 0, 0],
                n,
            ));
        } else {
            steps.push(Step::Copy(&input, 0, &lo, 0, (n * 2) as u64));
            steps.push(Step::Copy(&input, (n * 2) as u64, &hi, 0, (n * 2) as u64));
        }
        for bit in (0..log).step_by(3) {
            let lanes = 1 << (log - bit).min(3);
            steps.push(op(1, n / lanes, width << bit, lanes, 0, 0));
        }
        for s in (0..tiles).step_by(batch) {
            let words = tile * width * batch;
            steps.push(op(2, words, 1 << (log - tile_log), heads[s] as usize, tile * width, 0));
            steps.push(op(3, (tile - 1) * batch, roots.len(), tile / 2 + s * tile_log, tile, tile_log));
            for depth in (0..tile_log).step_by(3) {
                let lanes = 1 << (tile_log - depth).min(3);
                steps.push(op(
                    4,
                    words / lanes,
                    (tile * width >> depth) / lanes,
                    lanes,
                    1 << depth,
                    roots.len(),
                ));
            }
            // Stack slots hold completed left subtrees. Slot cut is the
            // incoming right tile. The final merge scatters into heap order.
            let dest = [bottom + (s >> cut), tiles >> cut, tile_log];
            let mut level = 0;
            let location = |l: usize| {
                if l == cut {
                    (&heap, dest)
                } else {
                    (&stack[if s >> l & 1 == 0 { l } else { cut }], [0, 1, 0])
                }
            };
            let (out, [base, stride, rev]) = location(0);
            let count = tile * batch;
            steps.push(dispatch(
                Kernel::LastHash,
                vec![&work, &work, out],
                [count, width, 0, 0, 0, base, stride, rev],
                count,
            ));
            while level < cut && s >> level & 1 != 0 {
                let (out, [base, stride, rev]) = location(level + 1);
                steps.push(dispatch(
                    Kernel::LastHash,
                    vec![&stack[level], &stack[cut], out],
                    [tile, 0, 0, 0, 1, base, stride, rev],
                    tile,
                ));
                level += 1;
            }
        }
        for depth in (cap..d - cut).rev() {
            let size = 1 << depth;
            steps.push(dispatch(
                Kernel::LastHash,
                vec![&heap, &heap, &heap],
                [size, 0, 2 * size, 2 * size + 1, 2, size, 1, 0],
                size,
            ));
        }
        let bytes = 32u64 << cap;
        let (cap, _) = run_in_jobs(self, steps, vec![Step::Download(&heap, bytes, bytes)], |b| b[0].to_vec())?;
        Ok(LastTree {
            dev: self,
            input,
            digits,
            log,
            d,
            width,
            cut,
            heap,
            cap,
        })
    }
}

/// Multilinear equality at x, x^2, ..., in least-significant-bit order.
fn equality(mut x: u32, out: &mut [u32], scaled: bool) -> u32 {
    out[0] = if scaled { mont(1) } else { 1 };
    let mut h = 1;
    while h < out.len() {
        for j in 0..h {
            out[h + j] = mul(out[j], x);
            let diff = out[j].wrapping_sub(out[h + j]);
            out[j] = diff.min(diff.wrapping_add(P));
        }
        x = mul(x, x);
        h *= 2;
    }
    x
}

impl LastTree<'_> {
    pub fn cap(&self) -> &[u8] {
        &self.cap
    }

    fn sum(&self, params: [usize; 8], weights: &[u32], mut rows: usize, columns: usize) -> Result<Buffer, Error> {
        let w = alloc(self.dev, weights.len() * 4)?;
        let mut out = alloc(self.dev, 4 * rows * columns)?;
        self.dev.run_with(
            &[
                Step::Upload(&w, u32s_as_bytes(weights)),
                dispatch(Kernel::LastSum, vec![&self.input, &w, &out], params, params[1]),
            ],
            |_| (),
        )?;
        while rows > 1 {
            let terms = rows.min(256);
            rows /= terms;
            let next = alloc(self.dev, 4 * rows * columns)?;
            let count = rows * columns;
            self.dev.run_with(
                &[dispatch(
                    Kernel::LastSum,
                    vec![&out, &w, &next],
                    [0, count, params[2], rows, terms, 0, 0, 0],
                    count,
                )],
                |_| (),
            )?;
            out = next;
        }
        Ok(out)
    }

    /// For each of 2048 cells, six sums over the first rows of the digit table.
    pub fn along_rows(&self, weights: &[u32]) -> Result<Vec<u32>, Error> {
        let n = weights.len() / 6;
        if !self.digits || !n.is_power_of_two() || weights.len() != 6 * n || n * 2048 > self.input.size() as usize {
            return Err(Error::Shape("last-proof row weights".into()));
        }
        canonical(weights)?;
        let terms = n.min(256);
        let rows = n / terms;
        let out = self.sum([3, rows * 2048 * 6, 2048, rows, terms, 0, 0, 0], weights, rows, 2048 * 6)?;
        self.dev
            .run_with(&[Step::Download(&out, 0, out.size())], |b| copy_bytes_to_u32s(b[0]))
    }

    /// The 32 blocks per row, each dotted with 64 six-coordinate powers.
    pub fn blocks_at(&self, weights: &[u32]) -> Result<Vec<u32>, Error> {
        if !self.digits || weights.len() != 64 * 6 || self.log < 5 {
            return Err(Error::Shape("last-proof block weights".into()));
        }
        canonical(weights)?;
        let count = 1usize << self.log;
        let w = alloc(self.dev, weights.len() * 4)?;
        let out = alloc(self.dev, count * 24)?;
        let steps = [
            Step::Upload(&w, u32s_as_bytes(weights)),
            dispatch(Kernel::LastSum, vec![&self.input, &w, &out], [4, count, 32, 0, 0, 0, 0, 0], count),
            Step::Download(&out, 0, out.size()),
        ];
        self.dev.run_with(&steps, |b| copy_bytes_to_u32s(b[0]))
    }

    // Evaluate only the requested rows and the few leaves below their
    // resident ancestors. Each group is in natural index order.
    fn evaluate(&self, read: &[usize]) -> Result<Buffer, Error> {
        let terms = 1usize << self.log.min(11);
        let rows = (1usize << self.log) / terms;
        let queries = read.len() << self.cut;
        let pitch = terms + rows;
        let mut w = vec![0u32; pitch * queries.next_multiple_of(4)];
        for (i, point) in w.chunks_exact_mut(pitch).take(queries).enumerate() {
            let index = ((read[i >> self.cut] >> self.cut) << self.cut) + (i % (1 << self.cut));
            let (lo, hi) = point.split_at_mut(terms);
            let next = equality(pow(root(self.d), index), lo, !self.digits);
            equality(next, hi, true);
        }
        let count = queries.div_ceil(4) * rows * self.width;
        self.sum(
            [if self.digits { 1 } else { 2 }, count, self.width, rows, terms, queries, 0, 0],
            &w,
            rows,
            self.width * queries,
        )
    }

    /// Rows in draw order and the exact sibling frontier, identified by
    /// (query number, height above leaves). Duplicate draws are preserved.
    pub fn open(&self, read: &[usize], siblings: &[(usize, usize)]) -> Result<(Vec<u32>, Vec<[u8; 32]>), Error> {
        let height = self.d - (self.cap.len() / 32).ilog2() as usize;
        if read.is_empty()
            || read.len() > 254
            || read.iter().any(|i| *i >= 1 << self.d)
            || siblings.iter().any(|&(q, l)| q >= read.len() || l >= height)
        {
            return Err(Error::Shape("last-proof queries or siblings".into()));
        }
        let rows = self.evaluate(read)?;
        let count = read.len() << self.cut;
        let small = alloc(self.dev, count * 64)?;
        let mut steps = vec![];
        if self.cut > 0 {
            steps.push(dispatch(
                Kernel::LastHash,
                vec![&rows, &rows, &small],
                [count, self.width, 0, 0, 0, count, 1, 0],
                count,
            ));
            for l in 1..self.cut {
                let n = count >> l;
                steps.push(dispatch(
                    Kernel::LastHash,
                    vec![&small, &small, &small],
                    [n, 0, 2 * n, 2 * n + 1, 2, n, 1, 0],
                    n,
                ));
            }
        }
        let mut offsets = [vec![], vec![]];
        let positions: Vec<_> = siblings
            .iter()
            .map(|&(q, l)| {
                let lower = l < self.cut;
                let index = if lower {
                    let i = (q << self.cut) + (read[q] % (1 << self.cut));
                    (count >> l) + ((i >> l) ^ 1)
                } else {
                    (1usize << (self.d - l)) + ((read[q] >> l) ^ 1)
                };
                let group = usize::from(lower);
                let at = offsets[group].len();
                offsets[group].push((index * 32) as u64);
                (group, at)
            })
            .collect();
        let row_bytes = (self.width * 4) as u64;
        let row_offsets: Vec<_> = read
            .iter()
            .enumerate()
            .map(|(q, &i)| ((q << self.cut) + (i % (1 << self.cut))) as u64 * row_bytes)
            .collect();
        steps.push(Step::DownloadGather(&rows, &row_offsets, row_bytes));
        let mut chunks = [0; 2];
        let mut next = 1;
        for (j, buf) in [&self.heap, &small].into_iter().enumerate() {
            if !offsets[j].is_empty() {
                chunks[j] = next;
                next += 1;
                steps.push(Step::DownloadGather(buf, &offsets[j], 32));
            }
        }
        self.dev.run_with(&steps, |b| {
            let nodes = positions
                .iter()
                .map(|&(g, i)| b[chunks[g]][i * 32..i * 32 + 32].try_into().unwrap())
                .collect();
            (copy_bytes_to_u32s(b[0]), nodes)
        })
    }
}

impl LastTree<'_> {
    /// Continue the cells check after three rounds on digit classes. The
    /// first eight weights, high halves of equality tables, and challenges
    /// have a Montgomery factor, the low halves and polynomial do not.
    /// Stop once the remaining table fits in 96 KiB of host cache.
    /// The returned entries retain the Montgomery factor for the CPU folds.
    pub fn reduce_cells(
        &self,
        first: &[u32; 48],
        mut equality: impl FnMut(usize) -> (Vec<u32>, Vec<u32>),
        mut bind: impl FnMut(&[u32; 30]) -> [u32; 6],
    ) -> Result<Vec<u32>, Error> {
        if !self.digits || self.log < 11 {
            return Err(Error::Shape("cells need at least 2^17 digits".into()));
        }
        canonical(first)?;
        let dev = self.dev;
        let mut current = None;
        let mut n = self.input.size() as usize / 8;
        while n > 4096 {
            let pairs = n / 2;
            let packed = usize::from(current.is_none());
            let input = current.as_ref().unwrap_or(&self.input);
            let (lo, hi) = equality(pairs.ilog2() as usize);
            if !lo.len().is_multiple_of(6) || !hi.len().is_multiple_of(6) || (lo.len() / 6).checked_mul(hi.len() / 6) != Some(pairs) {
                return Err(Error::Shape("split equality".into()));
            }
            canonical(&lo)?;
            canonical(&hi)?;
            let weights = [first.as_slice(), lo.as_slice(), hi.as_slice()].concat();
            let w = alloc(dev, weights.len() * 4)?;
            let threads = pairs.min(1 << 17);
            let parts = alloc(dev, threads * 120)?;
            let groups = threads / 256;
            let partial = alloc(dev, groups * 120)?;
            let out = alloc(dev, 120)?;
            let steps = [
                Step::Upload(&w, u32s_as_bytes(&weights)),
                dispatch(
                    Kernel::LastCells,
                    vec![input, &w, &parts],
                    [0, packed, pairs, threads, lo.len() / 6, 0, 0, 0],
                    threads,
                ),
                dispatch(
                    Kernel::LastSum,
                    vec![&parts, &w, &partial],
                    [0, groups * 30, 30, groups, 256, 0, 0, 0],
                    groups * 30,
                ),
                dispatch(Kernel::LastSum, vec![&partial, &w, &out], [0, 30, 30, 1, groups, 0, 0, 0], 30),
                Step::Download(&out, 0, 120),
            ];
            let coeffs = dev.run_with(&steps, |b| copy_bytes_to_u32s(b[0]))?;
            let r = bind(coeffs.as_slice().try_into().unwrap());
            canonical(&r)?;
            let next = alloc(dev, pairs * 24)?;
            dev.run_with(
                &[
                    Step::UploadAt(&w, 48 * 4, u32s_as_bytes(&r)),
                    dispatch(
                        Kernel::LastCells,
                        vec![input, &w, &next],
                        [1, packed, pairs, pairs, 0, 0, 0, 0],
                        pairs,
                    ),
                ],
                |_| (),
            )?;
            current = Some(next);
            n = pairs;
        }
        let result = current.unwrap();
        dev.run_with(&[Step::Download(&result, 0, result.size())], |b| copy_bytes_to_u32s(b[0]))
    }

    /// Run all `k` row-variable rounds of `Dsig.LastProof.Hashed` on the GPU, reusing the
    /// VRAM-resident digit table.
    ///
    /// - `lam_mont`: `factor(lam)` (6 u32s)
    /// - `eqw_plain`: `eq_table(&tau[k..k+5])[0..26]` in plain form (26 * 6 u32s)
    /// - `col_w_plain`: column sums `Σ_{y=0..5} eqw[x + 5*y]` in plain form (5 * 6 u32s)
    /// - `eqp_mont`: `eq_table(&tau[k+5..])` in Montgomery form (64 * 6 u32s)
    /// - `row_eq`: given `bits = k - 1 - m`, returns `(eqr_lo_mont, eqr_hi_mont)` for `eq_table(rev(tau[m+1..k]))`
    /// - `eq_bound`: given the challenges bound so far (`&[[u32; 6]]`, plain), returns `eq_table(rev(at))` scaled by `R^2` (`2^m * 6` u32s)
    /// - `bind`: given the round's 6 plain `E` values (`36` u32s), sends them on the
    ///   transcript and returns the round challenge `x_m` in plain form (`6` u32s)
    /// - `on_stage`: reports `(stage_index, seconds)` for the four timing buckets (`[r0, r1, others, fold]`).
    #[allow(clippy::too_many_arguments)]
    pub fn reduce_hashed(
        &self,
        lam_mont: &[u32; 6],
        eqw_plain: &[u32; 26 * 6],
        col_w_plain: &[u32; 5 * 6],
        eqp_mont: &[u32; 64 * 6],
        row_eq: impl FnMut(usize) -> (Vec<u32>, Vec<u32>),
        eq_bound: impl FnMut(&[[u32; 6]]) -> Vec<u32>,
        bind: impl FnMut(&[u32; 36]) -> [u32; 6],
        on_stage: impl FnMut(usize, f64),
    ) -> Result<(), Error> {
        if !self.digits || self.log < 6 {
            return Err(Error::Shape("hashed sumcheck needs a digit table of at least 2^1 rows".into()));
        }
        let k = self.log - 5;
        // Materialize the 28-word Montgomery Bound buffer once rows <= 2^15 (~1,344 MiB),
        // keeping total device memory (~2.88 GiB at k=18) well below the 4032 MiB budget.
        let cut = k.saturating_sub(15).clamp(1, k);
        self.reduce_hashed_with_cut(cut, lam_mont, eqw_plain, col_w_plain, eqp_mont, row_eq, eq_bound, bind, on_stage)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn reduce_hashed_with_cut(
        &self,
        cut: usize,
        lam_mont: &[u32; 6],
        eqw_plain: &[u32; 26 * 6],
        col_w_plain: &[u32; 5 * 6],
        eqp_mont: &[u32; 64 * 6],
        mut row_eq: impl FnMut(usize) -> (Vec<u32>, Vec<u32>),
        mut eq_bound: impl FnMut(&[[u32; 6]]) -> Vec<u32>,
        mut bind: impl FnMut(&[u32; 36]) -> [u32; 6],
        mut on_stage: impl FnMut(usize, f64),
    ) -> Result<(), Error> {
        if !self.digits || self.log < 6 {
            return Err(Error::Shape("hashed sumcheck needs a digit table of at least 2^1 rows".into()));
        }
        let k = self.log - 5;
        if !(1..=k).contains(&cut) {
            return Err(Error::Shape("hashed sumcheck cut out of range".into()));
        }
        canonical(lam_mont)?;
        canonical(eqw_plain)?;
        canonical(col_w_plain)?;
        canonical(eqp_mont)?;
        let dev = self.dev;
        let mut bound: Option<Buffer> = None;
        let mut challenges: Vec<[u32; 6]> = Vec::with_capacity(k);

        for m in 0..k {
            let t_round = std::time::Instant::now();
            let bits = k - 1 - m;
            let half = 1usize << bits;
            let (eqr_lo, eqr_hi) = row_eq(bits);
            if !eqr_lo.len().is_multiple_of(6)
                || !eqr_hi.len().is_multiple_of(6)
                || (eqr_lo.len() / 6).checked_mul(eqr_hi.len() / 6) != Some(half)
            {
                return Err(Error::Shape("hashed split row equality".into()));
            }
            canonical(&eqr_lo)?;
            canonical(&eqr_hi)?;

            let wg = half.min(4096);
            let low = eqr_lo.len() / 6;
            let parts = alloc(dev, wg * 36 * 4)?;
            let mut steps = Vec::with_capacity(6);
            let weights: Vec<u32>;
            let w_buf;
            let partial_buf;
            let out_buf;

            if m == 0 {
                let mut w = Vec::with_capacity(6 * (1 + 26 + 64) + eqr_lo.len() + eqr_hi.len());
                w.extend_from_slice(lam_mont);
                w.extend_from_slice(eqw_plain);
                w.extend_from_slice(eqp_mont);
                w.extend_from_slice(&eqr_lo);
                w.extend_from_slice(&eqr_hi);
                weights = w;
                w_buf = alloc(dev, weights.len() * 4)?;
                steps.push(Step::Upload(&w_buf, u32s_as_bytes(&weights)));
                steps.push(dispatch(
                    Kernel::LastHashedR0,
                    vec![&self.input, &w_buf, &parts],
                    [half, low, wg, 0, 0, 0, 0, 0],
                    wg * 64,
                ));
            } else {
                let mode = usize::from(bound.is_some());
                let eq_m = if mode == 0 { eq_bound(&challenges) } else { Vec::new() };
                let num_terms = if mode == 0 { 1usize << m } else { 0 };
                if eq_m.len() != num_terms * 6 {
                    return Err(Error::Shape("hashed packed equality length".into()));
                }
                canonical(&eq_m)?;
                let mut w = Vec::with_capacity(6 * (1 + 26 + 5 + 64) + eq_m.len() + eqr_lo.len() + eqr_hi.len());
                w.extend_from_slice(lam_mont);
                w.extend_from_slice(eqw_plain);
                w.extend_from_slice(col_w_plain);
                w.extend_from_slice(eqp_mont);
                w.extend_from_slice(&eq_m);
                w.extend_from_slice(&eqr_lo);
                w.extend_from_slice(&eqr_hi);
                weights = w;
                w_buf = alloc(dev, weights.len() * 4)?;
                let b_ref = bound.as_ref().unwrap_or(&self.input);
                steps.push(Step::Upload(&w_buf, u32s_as_bytes(&weights)));
                steps.push(dispatch(
                    Kernel::LastHashedRound,
                    vec![&self.input, b_ref, &w_buf, &parts],
                    [mode, half, num_terms, 2 * half, low, wg, 0, 0],
                    wg * 64,
                ));
            }

            let values_words = if wg == 1 {
                steps.push(Step::Download(&parts, 0, 36 * 4));
                dev.run_with(&steps, |b| copy_bytes_to_u32s(b[0]))?
            } else if wg <= 256 {
                out_buf = alloc(dev, 36 * 4)?;
                steps.push(dispatch(
                    Kernel::LastSum,
                    vec![&parts, &w_buf, &out_buf],
                    [0, 36, 36, 1, wg, 0, 0, 0],
                    36,
                ));
                steps.push(Step::Download(&out_buf, 0, 36 * 4));
                dev.run_with(&steps, |b| copy_bytes_to_u32s(b[0]))?
            } else {
                let groups = wg / 256;
                partial_buf = alloc(dev, groups * 36 * 4)?;
                out_buf = alloc(dev, 36 * 4)?;
                steps.push(dispatch(
                    Kernel::LastSum,
                    vec![&parts, &w_buf, &partial_buf],
                    [0, groups * 36, 36, groups, 256, 0, 0, 0],
                    groups * 36,
                ));
                steps.push(dispatch(
                    Kernel::LastSum,
                    vec![&partial_buf, &w_buf, &out_buf],
                    [0, 36, 36, 1, groups, 0, 0, 0],
                    36,
                ));
                steps.push(Step::Download(&out_buf, 0, 36 * 4));
                dev.run_with(&steps, |b| copy_bytes_to_u32s(b[0]))?
            };
            drop(parts);
            let x_plain = bind(values_words.as_slice().try_into().unwrap());
            canonical(&x_plain)?;
            challenges.push(x_plain);
            let x_mont = x_plain.map(mont);
            on_stage(m.min(2), t_round.elapsed().as_secs_f64());

            // Fold or materialize the Bound table for remaining rounds (not needed after the final round m == k - 1).
            if m + 1 < k {
                let t_fold = std::time::Instant::now();
                if bound.is_none() && m + 1 == cut {
                    let rows = half;
                    let num_terms = 1usize << (m + 1);
                    let eq_m = eq_bound(&challenges);
                    if eq_m.len() != num_terms * 6 {
                        return Err(Error::Shape("hashed bound equality length".into()));
                    }
                    canonical(&eq_m)?;
                    let b_buf = alloc(dev, (rows + 2) * 28 * 384 * 4)?;
                    let fw = alloc(dev, eq_m.len() * 4)?;
                    let groups = (rows + 2) * 28;
                    dev.run_with(
                        &[
                            Step::Upload(&fw, u32s_as_bytes(&eq_m)),
                            dispatch(
                                Kernel::LastHashedFold,
                                vec![&self.input, &b_buf, &fw],
                                [0, rows, num_terms, 0, 0, 0, 0, 0],
                                groups * 64,
                            ),
                        ],
                        |_| (),
                    )?;
                    bound = Some(b_buf);
                } else if let Some(b_buf) = &bound {
                    debug_assert!(half >= 2);
                    let fw = alloc(dev, 6 * 4)?;
                    dev.run_with(
                        &[
                            Step::Upload(&fw, u32s_as_bytes(&x_mont)),
                            dispatch(
                                Kernel::LastHashedFold,
                                vec![&self.input, b_buf, &fw],
                                [2, 0, 0, half, 0, 0, 0, 0],
                                2 * 28 * 64,
                            ),
                            dispatch(
                                Kernel::LastHashedFold,
                                vec![&self.input, b_buf, &fw],
                                [1, 0, 0, half, 0, 0, 0, 0],
                                half * 28 * 64,
                            ),
                        ],
                        |_| (),
                    )?;
                }
                on_stage(3, t_fold.elapsed().as_secs_f64());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tiled_openings_match_the_full_heap() {
        let dev = match Device::open_lastproof() {
            Ok(dev) => dev,
            Err(e) if std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none() => {
                eprintln!("skipping the last-proof GPU test because Vulkan is unavailable ({e})");
                return;
            }
            Err(e) => panic!("last-proof GPU gate requires Vulkan ({e})"),
        };
        drop(dev.buffer(32768).unwrap());
        let digits: Vec<u8> = (0..64 * 256).map(|i| ((i * 71 + i / 29) % 5) as u8).collect();
        let full = dev.last_digits(&digits, 12, 4).unwrap();
        assert_eq!(full.input.capacity(), digits.len() as u64);
        let read = [0, 7, 8, 8, 123, 4094, 4095];
        let siblings: Vec<_> = (0..read.len()).flat_map(|q| (0..8).map(move |l| (q, l))).collect();
        let want = full.open(&read, &siblings).unwrap();
        for cut in 0..=3 {
            let tree = dev.last_code(&digits, true, 8, VARIABLE, (12, 4), (6, 12 - cut)).unwrap();
            assert_eq!(tree.cap(), full.cap());
            assert_eq!(tree.open(&read, &siblings).unwrap(), want);
        }
        assert!(full.open(&[4096], &[]).is_err());
        assert!(full.open(&read, &[(0, 8)]).is_err());
        assert!(matches!(dev.last_words(&[P; 8], 2, 4, 1), Err(Error::NonCanonical { .. })));
    }
}
