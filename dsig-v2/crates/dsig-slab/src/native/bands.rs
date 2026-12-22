//! Sums `sum_i eq(K, k_i) eq(X, x_i)` whose indices both run in steps of a power of two.
//!
//! An *axis* is a point: coordinates that an index is read against, zero past the ones given (an
//! index has no bits there). A *side* `(axis, base, window)` reads an index `k` against the axis's
//! coordinates from `base` on; its window is the six coordinates from `window >= base`. A *band*
//! joins two sides, and a *piece* `(k, x, m)` of it is
//! `sum_{i < m} eq(K, k + i 2^(wK - bK)) eq(X, x + i 2^(wX - bX))` for steps that leave neither
//! window: its two factors outside the windows are one value each, and its factor inside them is a
//! difference (a sum, in characteristic two) of two entries of the band's table of prefix sums
//! `sum_{y < m} eq(K window, y) eq(X window, y + d)`. So a run of up to 64 terms costs a few
//! products, taken in batches by the field's slice kernels. A *cast* piece is a sum over a range
//! of `k` at one `x`: the range's sum is found once.
//!
//! Each piece adds to a *group*, and [`Bands::eval`] returns the groups' sums.
use std::collections::HashMap;

use dsig_binfield::ChallengeField;
use dsig_field::par;

use super::{Eq, eq_below};

/// A side of a band: the axis, the first coordinate its indices are read against, and the first
/// of its window's six.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Side {
    pub axis: u32,
    pub base: u32,
    pub window: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Band {
    k: Side,
    x: Side,
    /// Whether its pieces are casts: `k` indexes the coordinates `base .. window` only, `m` names a
    /// range over the ones from `window` on, and `x` is read whole.
    cast: bool,
}

#[derive(Clone, Copy, Debug)]
struct Piece {
    k: u64,
    x: u64,
    m: u32,
}

/// `sum_{start <= k < end} eq(axis[from ..], k)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Range {
    axis: u32,
    from: u32,
    start: u64,
    end: u64,
}

/// Pieces `start .. end` of one band and one group.
#[derive(Clone, Copy, Debug)]
struct Seg {
    group: u32,
    band: u32,
    start: usize,
    end: usize,
}

/// The program: pieces by group and band.
#[derive(Clone, Debug, Default)]
pub(crate) struct Bands {
    groups: usize,
    bands: Vec<Band>,
    /// Per band, the differences `d` its pieces read the table at.
    shifts: Vec<u64>,
    segs: Vec<Seg>,
    pieces: Vec<Piece>,
    ranges: Vec<Range>,
}

/// Collects a [`Bands`].
#[derive(Default)]
pub(crate) struct Builder {
    groups: usize,
    bands: Vec<Band>,
    band_ids: HashMap<Band, u32>,
    /// The pieces of each `(group, band)`.
    lists: Vec<((u32, u32), Vec<Piece>)>,
    list_ids: HashMap<(u32, u32), usize>,
    /// The list written last.
    last: Option<((u32, Band), usize)>,
    ranges: Vec<Range>,
    range_ids: HashMap<Range, u32>,
}

/// The most pieces one task evaluates, and one batch of the slice kernels.
const TASK: usize = 1 << 12;
const BATCH: usize = 256;

impl Builder {
    /// A new group.
    pub(crate) fn group(&mut self) -> u32 {
        self.groups += 1;
        self.groups as u32 - 1
    }

    fn list(&mut self, group: u32, band: Band) -> &mut Vec<Piece> {
        let at = match self.last {
            Some((key, at)) if key == (group, band) => at,
            _ => {
                let bands = &mut self.bands;
                let b = *self.band_ids.entry(band).or_insert_with(|| {
                    bands.push(band);
                    bands.len() as u32 - 1
                });
                let lists = &mut self.lists;
                let at = *self.list_ids.entry((group, b)).or_insert_with(|| {
                    lists.push(((group, b), Vec::new()));
                    lists.len() - 1
                });
                self.last = Some(((group, band), at));
                at
            }
        };
        &mut self.lists[at].1
    }

    /// Add `sum_{i < count} eq(K, k + i 2^(k_window - k_base)) eq(X, x + i stride)` to `group`, `K` the
    /// axis `kx.0` from `kx.1` and `X` the axis `xx.0` from `xx.1`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn progression(&mut self, group: u32, kx: (u32, u32), k_window: u32, k: u64, xx: (u32, u32), x: u64, stride: u64, count: u64) {
        let ks = Side { axis: kx.0, base: kx.1, window: k_window };
        let ku = k_window - kx.1;
        if count == 0 {
            return;
        }
        if stride == 0 && count > 1 {
            let start = k >> ku;
            let range = Range { axis: kx.0, from: k_window, start, end: start + count };
            let ranges = &mut self.ranges;
            let m = *self.range_ids.entry(range).or_insert_with(|| {
                ranges.push(range);
                ranges.len() as u32 - 1
            });
            let xs = Side { axis: xx.0, base: xx.1, window: xx.1 };
            self.list(group, Band { k: ks, x: xs, cast: true }).push(Piece { k: k & ((1 << ku) - 1), x, m });
            return;
        }
        if count > 1 && !stride.is_power_of_two() {
            // Term by term, each at its own window.
            let kw = Side { window: kx.1, ..ks };
            let xs = Side { axis: xx.0, base: xx.1, window: xx.1 };
            let list = self.list(group, Band { k: kw, x: xs, cast: false });
            list.extend((0..count).map(|i| Piece { k: k + (i << ku), x: x + i * stride, m: 1 }));
            return;
        }
        // One term is a band of any step: at the window of the base, no low factor is read.
        let (ks, ku, xu) = if count == 1 { (Side { window: kx.1, ..ks }, 0, 0) } else { (ks, ku, stride.trailing_zeros()) };
        let xs = Side { axis: xx.0, base: xx.1, window: xx.1 + xu };
        let list = self.list(group, Band { k: ks, x: xs, cast: false });
        let mut i = 0;
        while i < count {
            let (k, x) = (k + (i << ku), x + (i << xu));
            let m = (64 - (k >> ku & 63)).min(64 - (x >> xu & 63)).min(count - i);
            list.push(Piece { k, x, m: m as u32 });
            i += m;
        }
    }

    pub(crate) fn finish(mut self) -> Bands {
        self.lists.sort_unstable_by_key(|&(key, _)| key);
        let mut out = Bands {
            groups: self.groups,
            shifts: vec![0; self.bands.len()],
            bands: self.bands,
            segs: Vec::new(),
            pieces: Vec::with_capacity(self.lists.iter().map(|(_, l)| l.len()).sum()),
            ranges: self.ranges,
        };
        for ((group, band), list) in self.lists {
            let b = out.bands[band as usize];
            if !b.cast {
                out.shifts[band as usize] |= list.iter().fold(0, |s, p| s | 1 << b.shift(p));
            }
            // A task's worth at a time.
            for part in list.chunks(TASK) {
                let start = out.pieces.len();
                out.pieces.extend_from_slice(part);
                out.segs.push(Seg { group, band, start, end: out.pieces.len() });
            }
        }
        out
    }
}

impl Band {
    /// The window positions of a piece's first term.
    #[inline(always)]
    fn at(&self, p: &Piece) -> (usize, usize) {
        ((p.k >> (self.k.window - self.k.base)) as usize & 63, (p.x >> (self.x.window - self.x.base)) as usize & 63)
    }

    #[inline(always)]
    fn shift(&self, p: &Piece) -> usize {
        let (ok, ox) = self.at(p);
        ox.wrapping_sub(ok) & 63
    }
}

/// Coordinates `from .. to` of `axis`, zero past its end.
fn coords<E: ChallengeField>(axis: &[E], from: usize, to: usize) -> Vec<E> {
    (from..to).map(|i| axis.get(i).copied().unwrap_or(E::ZERO)).collect()
}

/// One factor of a batch: a table and where a piece reads it.
struct Factor<'t, E> {
    table: &'t [E],
    of_x: bool,
    shift: u32,
}

/// A band ready to evaluate: its table of prefix sums (65 entries a difference), and its factors.
struct Ready<'t, E> {
    prefix: Vec<E>,
    factors: Vec<Factor<'t, E>>,
}

impl Bands {
    /// The pieces and bands (for the trace).
    pub(crate) fn size(&self) -> (usize, usize) {
        (self.pieces.len(), self.bands.len())
    }

    /// Every group's sum at the axes `axes`.
    pub(crate) fn eval<E: ChallengeField>(&self, axes: &[&[E]]) -> Vec<E> {
        // The `eq` tables the bands read, each once: coordinates `from .. to` of an axis.
        let mut wanted: Vec<(u32, u32, u32)> = Vec::new();
        let outer = |s: Side| {
            let end = axes[s.axis as usize].len() as u32;
            let after = (s.window + 6).min(end.max(s.window));
            [(s.axis, s.base, s.window), (s.axis, after, end.max(after))]
        };
        let whole = |s: Side| (s.axis, s.base, (axes[s.axis as usize].len() as u32).max(s.base));
        let reads = |b: &Band| if b.cast { [outer(b.k)[0], (0, 0, 0), whole(b.x), (0, 0, 0)] } else { [outer(b.k)[0], outer(b.k)[1], outer(b.x)[0], outer(b.x)[1]] };
        for b in &self.bands {
            wanted.extend(reads(b).iter().filter(|(_, from, to)| from < to));
        }
        wanted.sort_unstable();
        wanted.dedup();
        let tables: Vec<Eq<E>> =
            par::map_range(wanted.len(), 1, |i| Eq::new(&coords(axes[wanted[i].0 as usize], wanted[i].1 as usize, wanted[i].2 as usize)));
        let ranges: Vec<E> = par::map_range(self.ranges.len(), 64, |i| {
            let r = &self.ranges[i];
            let bits = super::clog(r.end + 1).max(1) as usize;
            let axis = axes[r.axis as usize];
            let point = coords(axis, r.from as usize, axis.len().max(r.from as usize + bits));
            eq_below(&point, r.end) ^ eq_below(&point, r.start)
        });
        let ready: Vec<Ready<'_, E>> = par::map_range(self.bands.len(), 1, |i| {
            let b = &self.bands[i];
            let mut factors = Vec::new();
            for (j, key) in reads(b).iter().enumerate().filter(|(_, (_, from, to))| from < to) {
                let of_x = j >= 2;
                let s = if of_x { b.x } else { b.k };
                let t = &tables[wanted.binary_search(key).expect("every table read was made")];
                factors.extend(t.parts.iter().map(|(shift, table)| Factor { table: &table[..], of_x, shift: key.1 - s.base + shift }));
            }
            let mut prefix = Vec::new();
            if !b.cast {
                let ek = dsig_binfield::poly::eq_table(&coords(axes[b.k.axis as usize], b.k.window as usize, b.k.window as usize + 6));
                let ex = dsig_binfield::poly::eq_table(&coords(axes[b.x.axis as usize], b.x.window as usize, b.x.window as usize + 6));
                let twice: Vec<E> = ex.iter().chain(&ex).copied().collect();
                prefix = vec![E::ZERO; 65 * 64];
                let mut terms = [E::ZERO; 64];
                for d in (0..64).filter(|d| self.shifts[i] >> d & 1 == 1) {
                    E::mul_slice(&ek, &twice[d..d + 64], &mut terms);
                    let row = &mut prefix[65 * d..65 * d + 65];
                    let mut acc = E::ZERO;
                    for (out, &x) in row[1..].iter_mut().zip(&terms) {
                        acc ^= x;
                        *out = acc;
                    }
                }
            }
            Ready { prefix, factors }
        });
        // Tasks of about TASK pieces: whole segments, in order.
        let mut tasks = vec![0usize];
        let mut held = 0;
        for (j, s) in self.segs.iter().enumerate() {
            if held > 0 && held + s.end - s.start > TASK {
                tasks.push(j);
                held = 0;
            }
            held += s.end - s.start;
        }
        tasks.push(self.segs.len());
        let sums: Vec<Vec<E>> = par::map_range(tasks.len() - 1, 1, |t| {
            let mut buf = Buffers::new();
            self.segs[tasks[t]..tasks[t + 1]]
                .iter()
                .map(|s| self.segment(s, &ready[s.band as usize], &ranges, &mut buf))
                .collect()
        });
        let mut out = vec![E::ZERO; self.groups];
        for (s, v) in self.segs.iter().zip(sums.into_iter().flatten()) {
            out[s.group as usize] ^= v;
        }
        out
    }

    fn segment<E: ChallengeField>(&self, s: &Seg, r: &Ready<'_, E>, ranges: &[E], buf: &mut Buffers<E>) -> E {
        let band = &self.bands[s.band as usize];
        let mut total = E::ZERO;
        for part in self.pieces[s.start..s.end].chunks(BATCH) {
            let n = part.len();
            let Buffers { acc, next, col } = buf;
            if band.cast {
                acc.iter_mut().zip(part).for_each(|(a, p)| *a = ranges[p.m as usize]);
            } else {
                for (a, p) in acc.iter_mut().zip(part) {
                    let (ok, ox) = band.at(p);
                    let row = 65 * (ox.wrapping_sub(ok) & 63) + ok;
                    *a = r.prefix[row] ^ r.prefix[row + p.m as usize];
                }
            }
            let Some((last, rest)) = r.factors.split_last() else {
                total = acc[..n].iter().fold(total, |v, &x| v ^ x);
                continue;
            };
            for f in rest {
                f.read(part, col);
                E::mul_slice(&acc[..n], &col[..n], &mut next[..n]);
                core::mem::swap(acc, next);
            }
            last.read(part, col);
            total ^= E::dot(&acc[..n], &col[..n]);
        }
        total
    }
}

impl<E: ChallengeField> Factor<'_, E> {
    #[inline]
    fn read(&self, part: &[Piece], col: &mut [E]) {
        let mask = self.table.len() - 1;
        if self.of_x {
            col.iter_mut().zip(part).for_each(|(c, p)| *c = self.table[(p.x >> self.shift) as usize & mask]);
        } else {
            col.iter_mut().zip(part).for_each(|(c, p)| *c = self.table[(p.k >> self.shift) as usize & mask]);
        }
    }
}

struct Buffers<E> {
    acc: Vec<E>,
    next: Vec<E>,
    col: Vec<E>,
}

impl<E: ChallengeField> Buffers<E> {
    fn new() -> Self {
        Self { acc: vec![E::ZERO; BATCH], next: vec![E::ZERO; BATCH], col: vec![E::ZERO; BATCH] }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::eq_at;
    use crate::native::tests::rand;
    use dsig_binfield::BinExt;
    use dsig_field::rng::XofRng;

    /// Progressions of every kind (steps of one, of a power of two and of neither, no step, one
    /// term), at bases that cross windows, against their sums term by term, several to a group.
    #[test]
    fn progressions_are_their_sums() {
        let mut rng = XofRng::from_seed([0x62; 32]);
        for (nk, nx) in [(20usize, 22usize), (9, 13), (3, 18), (0, 5)] {
            let (k_axis, x_axis) = (rand(&mut rng, nk), rand(&mut rng, nx));
            let mut b = Builder::default();
            let groups: Vec<u32> = (0..3).map(|_| b.group()).collect();
            let mut want = [BinExt::ZERO; 3];
            for t in 0..400u64 {
                let kb = (rng.next_u64() % (nk as u64 + 1).min(4)) as u32;
                let kw = kb + (rng.next_u64() % 3) as u32;
                let xb = (rng.next_u64() % (nx as u64).min(5)) as u32;
                let stride = [0u64, 1, 2, 8, 64, 3, 5][(t % 7) as usize];
                let (ku, xs) = (kw - kb, nx as u32 - xb);
                let max_k = (1u64 << (nk as u32).saturating_sub(kb)).div_ceil(1 << ku);
                let max_x = if stride == 0 { u64::MAX } else { ((1u64 << xs) - 1) / stride + 1 };
                let count = 1 + rng.next_u64() % 200.min(max_k).min(max_x);
                let k = (rng.next_u64() % (max_k - count + 1)) << ku;
                let x = rng.next_u64() % ((1u64 << xs) - (count - 1) * stride);
                let g = (t % 3) as usize;
                b.progression(groups[g], (0, kb), kw, k, (1, xb), x, stride, count);
                for i in 0..count {
                    want[g] ^= eq_at(&coords(&k_axis, kb as usize, nk.max(kb as usize)), k + (i << ku)) * eq_at(&x_axis[xb as usize..], x + i * stride);
                }
            }
            assert_eq!(b.finish().eval(&[&k_axis, &x_axis]), want, "{nk} {nx}");
        }
    }
}
