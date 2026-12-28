// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rows of a code of many words, made in the order they are hashed and not kept.
//!
//! A row has one symbol of each word, and the words lie side by side everywhere: the coefficients, what the transforms are half way, and the
//! rows. So a vector is sixteen words at one place, a transform's factors are constants of a whole vector, nothing is ever turned from rows
//! to columns, and a row is a message as it lies.
//!
//! The values on a coset `x <w>` are found by halving `X^m - c^2 = (X^m - c) (X^m + c)`, from `X^dim - x^dim` down to the points. The factor
//! of block `b` at depth `l` is `x^(dim / 2^(l + 1)) ζ(b)`, `ζ(b)` the root whose exponent has the bits of `b` reversed after the point: the
//! shift is in the factors and costs no product of its own. The first half of the depths is made a column at a time, each column in the second
//! cache, and written past the caches; the second half a block at a time, all its words, and its rows hashed there.

use crate::field::{Fixed, P, mul, pow, reversed, root};
use dsig_field::arena::{self, Buf};
use rayon::prelude::*;

/// Words of a vector in memory: a cache line.
pub const LINE: usize = 16;
#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct Line(pub [u32; LINE]);
const NOTHING: Line = Line([0; LINE]);

/// `⌊w 2^32 / p⌋` and `w`: the first where a product of 64-bit lanes reads it.
#[derive(Clone, Copy, Default)]
#[repr(C, align(8))]
struct Factor {
    q: u32,
    w: u32,
}

/// `p^-1` modulo `2^32`.
const INVERSE: u32 = 0x8800_0001;

/// Residues side by side.
trait Lanes: Copy {
    unsafe fn load(p: *const u32) -> Self;
    unsafe fn store(self, p: *mut u32);
    /// To whole lines, past the caches where the processor can.
    #[inline(always)]
    unsafe fn stream(self, p: *mut u32) {
        unsafe { self.store(p) }
    }
    /// `p` will be read soon.
    #[inline(always)]
    unsafe fn soon(_: *const u32) {}
    fn add(self, o: Self) -> Self;
    fn sub(self, o: Self) -> Self;
    /// The sum and the difference as words below `2 p`, which is all `times` asks of what it takes.
    fn add_loose(self, o: Self) -> Self;
    fn sub_loose(self, o: Self) -> Self;
    /// Any word by a fixed factor, to a residue.
    fn times(self, f: &Factor) -> Self;
}

/// Without vectors of the processor's, or with those the compiler finds.
#[derive(Clone, Copy)]
struct Plain([u32; 8]);
impl Lanes for Plain {
    #[inline(always)]
    unsafe fn load(p: *const u32) -> Self {
        Plain(unsafe { p.cast::<[u32; 8]>().read() })
    }
    #[inline(always)]
    unsafe fn store(self, p: *mut u32) {
        unsafe { p.cast::<[u32; 8]>().write(self.0) }
    }
    #[inline(always)]
    fn add(mut self, o: Self) -> Self {
        for i in 0..8 {
            let s = self.0[i].wrapping_add(o.0[i]);
            self.0[i] = s.min(s.wrapping_sub(P));
        }
        self
    }
    #[inline(always)]
    fn sub(mut self, o: Self) -> Self {
        for i in 0..8 {
            let d = self.0[i].wrapping_sub(o.0[i]);
            self.0[i] = d.min(d.wrapping_add(P));
        }
        self
    }
    #[inline(always)]
    fn add_loose(mut self, o: Self) -> Self {
        for i in 0..8 {
            self.0[i] = self.0[i].wrapping_add(o.0[i]);
        }
        self
    }
    #[inline(always)]
    fn sub_loose(mut self, o: Self) -> Self {
        for i in 0..8 {
            self.0[i] = self.0[i].wrapping_sub(o.0[i]).wrapping_add(P);
        }
        self
    }
    #[inline(always)]
    fn times(mut self, f: &Factor) -> Self {
        for i in 0..8 {
            let high = ((self.0[i] as u64 * f.q as u64) >> 32) as u32;
            let t = self.0[i].wrapping_mul(f.w).wrapping_sub(high.wrapping_mul(P));
            self.0[i] = t.min(t.wrapping_sub(P));
        }
        self
    }
}

/// To be called only where the processor has what the type is named for.
#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::{Factor, Lanes, P};
    use std::arch::x86_64::*;

    #[derive(Clone, Copy)]
    pub struct Avx2(__m256i);
    impl Lanes for Avx2 {
        #[inline(always)]
        unsafe fn load(p: *const u32) -> Self {
            Avx2(unsafe { _mm256_loadu_si256(p.cast()) })
        }
        #[inline(always)]
        unsafe fn store(self, p: *mut u32) {
            unsafe { _mm256_storeu_si256(p.cast(), self.0) }
        }
        #[inline(always)]
        unsafe fn soon(p: *const u32) {
            unsafe { _mm_prefetch::<_MM_HINT_T1>(p.cast()) }
        }
        #[inline(always)]
        fn add(self, o: Self) -> Self {
            unsafe {
                let s = _mm256_add_epi32(self.0, o.0);
                Avx2(_mm256_min_epu32(s, _mm256_sub_epi32(s, _mm256_set1_epi32(P as i32))))
            }
        }
        #[inline(always)]
        fn sub(self, o: Self) -> Self {
            unsafe {
                let d = _mm256_sub_epi32(self.0, o.0);
                Avx2(_mm256_min_epu32(d, _mm256_add_epi32(d, _mm256_set1_epi32(P as i32))))
            }
        }
        #[inline(always)]
        fn add_loose(self, o: Self) -> Self {
            Avx2(unsafe { _mm256_add_epi32(self.0, o.0) })
        }
        #[inline(always)]
        fn sub_loose(self, o: Self) -> Self {
            Avx2(unsafe { _mm256_add_epi32(_mm256_sub_epi32(self.0, o.0), _mm256_set1_epi32(P as i32)) })
        }
        #[inline(always)]
        fn times(self, f: &Factor) -> Self {
            unsafe {
                let (p, q, w) = (_mm256_set1_epi32(P as i32), _mm256_set1_epi32(f.q as i32), _mm256_set1_epi32(f.w as i32));
                let even = _mm256_srli_epi64(_mm256_mul_epu32(self.0, q), 32);
                let odd = _mm256_mul_epu32(_mm256_srli_epi64(self.0, 32), q);
                let high = _mm256_blend_epi32(even, odd, 0b1010_1010);
                let t = _mm256_sub_epi32(_mm256_mullo_epi32(self.0, w), _mm256_mullo_epi32(high, p));
                Avx2(_mm256_min_epu32(t, _mm256_sub_epi32(t, p)))
            }
        }
    }

    #[derive(Clone, Copy)]
    pub struct Avx512(__m512i);
    impl Lanes for Avx512 {
        #[inline(always)]
        unsafe fn load(p: *const u32) -> Self {
            Avx512(unsafe { _mm512_loadu_si512(p.cast()) })
        }
        #[inline(always)]
        unsafe fn store(self, p: *mut u32) {
            unsafe { _mm512_storeu_si512(p.cast(), self.0) }
        }
        #[inline(always)]
        unsafe fn stream(self, p: *mut u32) {
            unsafe { _mm512_stream_si512(p.cast(), self.0) }
        }
        #[inline(always)]
        unsafe fn soon(p: *const u32) {
            unsafe { _mm_prefetch::<_MM_HINT_T1>(p.cast()) }
        }
        #[inline(always)]
        fn add(self, o: Self) -> Self {
            unsafe {
                let s = _mm512_add_epi32(self.0, o.0);
                Avx512(_mm512_min_epu32(s, _mm512_sub_epi32(s, _mm512_set1_epi32(P as i32))))
            }
        }
        #[inline(always)]
        fn sub(self, o: Self) -> Self {
            unsafe {
                let d = _mm512_sub_epi32(self.0, o.0);
                Avx512(_mm512_min_epu32(d, _mm512_add_epi32(d, _mm512_set1_epi32(P as i32))))
            }
        }
        #[inline(always)]
        fn add_loose(self, o: Self) -> Self {
            Avx512(unsafe { _mm512_add_epi32(self.0, o.0) })
        }
        #[inline(always)]
        fn sub_loose(self, o: Self) -> Self {
            Avx512(unsafe { _mm512_add_epi32(_mm512_sub_epi32(self.0, o.0), _mm512_set1_epi32(P as i32)) })
        }
        #[inline(always)]
        fn times(self, f: &Factor) -> Self {
            unsafe {
                let p = _mm512_set1_epi32(P as i32);
                // Its low half is `q`, all a product of 64-bit lanes reads.
                let q = _mm512_set1_epi64((f as *const Factor).cast::<i64>().read());
                let even = _mm512_mul_epu32(self.0, q);
                let odd = _mm512_mul_epu32(_mm512_shuffle_epi32::<0b11_11_01_01>(self.0), q);
                // The high halves: the even lanes' a place down, the odd lanes' where they are.
                let high = _mm512_mask_shuffle_epi32::<0b11_11_01_01>(odd, 0x5555, even);
                let t = _mm512_sub_epi32(_mm512_mullo_epi32(self.0, _mm512_set1_epi32(f.w as i32)), _mm512_mullo_epi32(high, p));
                Avx512(_mm512_min_epu32(t, _mm512_sub_epi32(t, p)))
            }
        }
    }

    /// `from` to `to`, past the caches.
    #[target_feature(enable = "avx2")]
    pub unsafe fn stream(from: &super::Line, to: *mut super::Line) {
        unsafe {
            let (p, to) = (from.0.as_ptr().cast::<__m256i>(), to.cast::<__m256i>());
            _mm256_stream_si256(to, _mm256_load_si256(p));
            _mm256_stream_si256(to.add(1), _mm256_load_si256(p.add(1)));
        }
    }
}

/// What the kernels are compiled for.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Machine {
    Plain,
    #[cfg(target_arch = "x86_64")]
    Avx2,
    #[cfg(target_arch = "x86_64")]
    Avx512,
}

fn machine() -> Machine {
    #[cfg(target_arch = "x86_64")]
    {
        if crate::field::has_512() {
            return Machine::Avx512;
        }
        if is_x86_feature_detected!("avx2") {
            return Machine::Avx2;
        }
    }
    Machine::Plain
}

/// Where the places of a transform are: the first at `at`, each `by` words after the one before.
#[derive(Clone, Copy)]
struct Places<T> {
    at: T,
    by: usize,
}

/// `K` depths together, from depth `l`, on `2^log` places of `V`: each `2^K` places that meet are read and written once. The factors of depth
/// `l` lie from index `2^l`. What lies `ahead` words after a place read is read next. `PAST`: written past the caches.
#[inline(always)]
unsafe fn sweep<V: Lanes, const K: usize, const PAST: bool>(
    from: Places<*const u32>,
    to: Places<*mut u32>,
    log: usize,
    l: usize,
    factors: &[Factor],
    ahead: Option<usize>,
) {
    let far = 1usize << (log - l - K);
    debug_assert!(factors.len() >= 1 << (l + K));
    for b in 0..1usize << l {
        let first = b << (log - l);
        // The factors of these depths under block `b`.
        let mut f = [Factor::default(); 16];
        for d in 0..K {
            for s in 0..1usize << d {
                f[(1 << d) + s] = unsafe { *factors.get_unchecked((1 << (l + d)) + (b << d) + s) };
            }
        }
        for i in 0..far {
            unsafe {
                let mut x = [V::load(from.at.add((first + i) * from.by)); 16];
                for m in 0..1 << K {
                    let p = from.at.add((first + i + m * far) * from.by);
                    x[m] = V::load(p);
                    if let Some(ahead) = ahead {
                        V::soon(p.wrapping_add(ahead));
                    }
                }
                for d in 0..K {
                    let half = 1usize << (K - 1 - d);
                    for s in 0..1usize << d {
                        for m in 2 * half * s..2 * half * s + half {
                            let (u, v) = (x[m], x[m + half].times(&f[(1 << d) + s]));
                            // Those the next depth multiplies need not be residues.
                            (x[m], x[m + half]) = if m & half / 2 != 0 { (u.add_loose(v), u.sub_loose(v)) } else { (u.add(v), u.sub(v)) };
                        }
                    }
                }
                for m in 0..1 << K {
                    let p = to.at.add((first + i + m * far) * to.by);
                    if PAST { x[m].stream(p) } else { x[m].store(p) }
                }
            }
        }
    }
}

/// All `log` depths, at most `most` a sweep: from `from`, through `within`, and with the last sweep to `to`.
#[inline(always)]
unsafe fn transform<V: Lanes, const PAST: bool>(
    from: Places<*const u32>,
    within: Places<*mut u32>,
    to: Places<*mut u32>,
    log: usize,
    most: usize,
    factors: &[Factor],
    ahead: usize,
) {
    let (mut l, mut from) = (0, from);
    while l < log {
        let left = log - l;
        // None of one depth after a full one.
        let k = if left > most && left < 2 * most { left.div_ceil(2) } else { left.min(most) };
        let ahead = (l == 0).then_some(ahead);
        unsafe {
            match (k, k == left) {
                (1, true) => sweep::<V, 1, PAST>(from, to, log, l, factors, ahead),
                (2, true) => sweep::<V, 2, PAST>(from, to, log, l, factors, ahead),
                (3, true) => sweep::<V, 3, PAST>(from, to, log, l, factors, ahead),
                (_, true) => sweep::<V, 4, PAST>(from, to, log, l, factors, ahead),
                (2, _) => sweep::<V, 2, false>(from, within, log, l, factors, ahead),
                (3, _) => sweep::<V, 3, false>(from, within, log, l, factors, ahead),
                _ => sweep::<V, 4, false>(from, within, log, l, factors, ahead),
            }
        }
        from = Places { at: within.at, by: within.by };
        l += k;
    }
}

/// `transform` of places `wide` words wide, eight or sixteen. `past`: `to` is of whole lines, is not `within`, and is better written past the caches.
#[allow(clippy::too_many_arguments)]
unsafe fn transformed(
    on: Machine,
    wide: usize,
    from: Places<*const u32>,
    within: Places<*mut u32>,
    to: Places<*mut u32>,
    past: bool,
    log: usize,
    factors: &[Factor],
) {
    // What a transform reads next lies after what it reads.
    let ahead = from.by << log;
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512f,avx512vl,avx512dq,avx512bw,avx2")]
    #[allow(clippy::too_many_arguments)]
    unsafe fn avx512(
        wide: usize,
        from: Places<*const u32>,
        within: Places<*mut u32>,
        to: Places<*mut u32>,
        past: bool,
        log: usize,
        factors: &[Factor],
        ahead: usize,
    ) {
        unsafe {
            match (wide == LINE, past) {
                (true, true) => transform::<x86::Avx512, true>(from, within, to, log, 4, factors, ahead),
                (true, false) => transform::<x86::Avx512, false>(from, within, to, log, 4, factors, ahead),
                _ => transform::<x86::Avx2, false>(from, within, to, log, 4, factors, ahead),
            }
        }
    }
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    unsafe fn avx2(from: Places<*const u32>, within: Places<*mut u32>, to: Places<*mut u32>, log: usize, factors: &[Factor], ahead: usize) {
        unsafe { transform::<x86::Avx2, false>(from, within, to, log, 3, factors, ahead) }
    }
    unsafe {
        #[cfg(target_arch = "x86_64")]
        if on == Machine::Avx512 {
            return avx512(wide, from, within, to, past, log, factors, ahead);
        }
        // Half a line at a time, so a line that is to be written past the caches is written when both halves are made.
        let made = if past { within } else { to };
        for half in (0..wide).step_by(8) {
            let from = Places { at: from.at.add(half), ..from };
            let (within, to) = (Places { at: within.at.add(half), ..within }, Places { at: made.at.add(half), ..made });
            match on {
                Machine::Plain => transform::<Plain, false>(from, within, to, log, 2, factors, ahead),
                #[cfg(target_arch = "x86_64")]
                _ => avx2(from, within, to, log, factors, ahead),
            }
        }
        if past {
            for i in 0..1usize << log {
                let (from, to) = (made.at.add(i * made.by).cast::<Line>(), to.at.add(i * to.by).cast::<Line>());
                match on {
                    Machine::Plain => *to = *from,
                    #[cfg(target_arch = "x86_64")]
                    _ => x86::stream(&*from, to),
                }
            }
        }
    }
}

/// `a[i + half] -= a[i]` for each `i` whose bit is clear, for every bit of a place among `a.len() / by`: values on a cube to the coefficients
/// of its monomials.
fn differences(a: &mut [u32], by: usize) {
    crate::field::wide(
        #[inline(always)]
        || {
            let mut half = by;
            while half < a.len() {
                for b in a.chunks_exact_mut(2 * half) {
                    let (lo, hi) = b.split_at_mut(half);
                    for (h, l) in hi.iter_mut().zip(lo.iter()) {
                        let d = h.wrapping_sub(*l);
                        *h = d.min(d.wrapping_add(P));
                    }
                }
                half *= 2;
            }
        },
    )
}

/// The factors of `depths` depths into `out[1..]`, from the shift at the deepest.
fn factors(zeta: &[u32], depths: usize, deepest: u32, out: &mut [Factor]) {
    let mut by = deepest;
    let r = Fixed::new(((1u64 << 32) % P as u64) as u32);
    for d in (0..depths).rev() {
        let f = Fixed::new(by);
        crate::field::wide(
            #[inline(always)]
            || {
                for (o, z) in out[1 << d..2 << d].iter_mut().zip(zeta) {
                    let w = f.times(*z);
                    // `w 2^32 = q p + r`, so `q = -r / p` modulo `2^32`.
                    *o = Factor { q: 0u32.wrapping_sub(r.times(w).wrapping_mul(INVERSE)), w };
                }
            },
        );
        by = mul(by, by);
    }
}

/// Memory shared by threads that write places of their own.
pub(crate) struct Shared<T>(pub(crate) *mut T);
unsafe impl<T> Sync for Shared<T> {}
impl<T> Shared<T> {
    pub(crate) fn at(&self, i: usize) -> *mut T {
        unsafe { self.0.add(i) }
    }
}

/// Words by their coefficients: polynomials of degree below `2^log`, as many as `words`, made up with zeros to eights.
///
/// Place `i = r 2^low + c` of the words is `r` of `2^high`, and `c`. The words are cut in sixteens, the last maybe an eight, a *block* being
/// the places of one `r`, sixteen after sixteen, each of them a run over `c`. Line `q` of a block for every `r` is a *column*, and the
/// coefficients lie column after column.
pub struct Words {
    words: usize,
    log: usize,
    high: usize,
    low: usize,
    columns: Buf<Line>,
}

impl Words {
    /// `row(j, out)` gives the words' entries at `j`, as values on the cube whose monomials' coefficients the words are.
    pub fn new(words: usize, log: usize, row: impl Fn(usize, &mut [u32]) + Sync) -> Words {
        // The lower half holds whole lines of an eight.
        let high = log / 2;
        let low = log - high;
        assert!(words > 0 && low > 0, "a code of one place");
        let mut of = Words { words, log, high, low, columns: Buf::empty() };
        let lines = of.lines();
        // SAFETY: line `q` of block `r` is written for each, below, before any is read.
        of.columns = unsafe { arena::uninit(lines << high) };
        let to = Shared(of.columns.as_mut_ptr());
        (0..1usize << high).into_par_iter().for_each_init(
            || (vec![NOTHING; lines], vec![0u32; words]),
            |(block, entries), r| {
                let flat = flat(block);
                for c in 0..1usize << low {
                    row((r << low) + c, entries);
                    for (from, by, part) in of.parts() {
                        let n = part.len();
                        flat[from + c * by..][..n].copy_from_slice(&entries[part]);
                    }
                }
                for (from, by, _) in of.parts() {
                    differences(&mut flat[from..from + (by << low)], by);
                }
                for (q, line) in block.iter().enumerate() {
                    unsafe { *to.at((q << high) + r) = *line };
                }
            },
        );
        of.columns.par_chunks_exact_mut(1 << high).for_each(|column| differences(self::flat(column), LINE));
        of
    }

    /// Lines of a block.
    fn lines(&self) -> usize {
        (self.words.div_ceil(8) << self.low) / 2
    }

    /// The parts of a block: where each begins, how many words apart its places are, and which words it has.
    fn parts(&self) -> impl Iterator<Item = (usize, usize, std::ops::Range<usize>)> + use<> {
        let (words, low) = (self.words, self.low);
        (0..words).step_by(LINE).map(move |w| {
            let n = (words - w).min(LINE);
            (w << low, if n > 8 { LINE } else { 8 }, w..w + n)
        })
    }

    /// The digests of the rows of the code on `2^d` points, that at the point `t` of coset `j` in place `j dim + t'`, `t'` the bits of `t`
    /// reversed; and the seconds the transforms and the digests took, the second with the lower half of the transforms.
    pub fn leaves(&self, d: usize, spent: &mut [f64; 2]) -> Buf<[u8; 32]> {
        let (log, high, low, lines) = (self.log, self.high, self.low, self.lines());
        let (dim, on) = (1usize << log, machine());
        assert!(d >= log);
        // SAFETY: each coset writes its leaves below; `hash::scattered` writes every digest it is given room for.
        let mut leaves: Buf<[u8; 32]> = unsafe { arena::uninit(1 << d) };
        // `ζ`, for as many blocks as half the places of a half have.
        let mut zeta = vec![1u32];
        while zeta.len() < 1 << (low - 1) {
            let by = root(zeta.len().trailing_zeros() as usize + 2);
            zeta.extend(zeta.clone().iter().map(|z| mul(*z, by)));
        }
        let finish = |x: u32, b: usize, below: &mut [Factor], block: &mut [Line], leaves: &mut [[u8; 32]]| {
            factors(&zeta, low, mul(x, pow(root(log), reversed(b, high) as u64)), below);
            let flat = flat(block);
            for (from, by, _) in self.parts() {
                let part = unsafe { flat.as_mut_ptr().add(from) };
                let there = Places { at: part, by };
                unsafe { transformed(on, by, Places { at: part, by }, there, there, false, low, below) };
            }
            let flat = &*flat;
            // Half `h` of the blocks of the message of row `c`: the part it is in, and where.
            let whole = self.words / LINE * 2;
            let half = |c: usize, h: usize| {
                let by = if h < whole || self.words % LINE > 8 { LINE } else { 8 };
                &flat[((h / 2 * LINE) << low) + c * by + h % 2 * 8..][..8]
            };
            crate::hash::scattered(|c, h| half(c, h).as_ptr().cast(), 4 * self.words, leaves);
        };

        // A late opening round can have 16,384 cosets of only 128 points.
        // Share the two parallel passes across nearby cosets, keeping the
        // intermediate lines in cache. Large transforms still stream one at a time.
        let stride = lines << high;
        const LOCAL_LINES: usize = (16 << 20) / size_of::<Line>();
        let batch = (LOCAL_LINES / stride).min(1 << (d - log));
        if batch > 1 && high != 0 {
            // SAFETY: column q of coset j writes only line q of each of its
            // blocks. The second pass reads exactly the initialized cosets.
            let mut half: Buf<Line> = unsafe { arena::uninit(stride * batch) };
            for (group, leaves) in leaves.chunks_mut(dim * batch).enumerate() {
                let clock = std::time::Instant::now();
                let count = leaves.len() / dim;
                let half = &mut half[..count * stride];
                let shifts: Vec<_> = (0..count).map(|j| pow(root(d), (group * batch + j) as u64)).collect();
                let mut above = vec![Factor::default(); count << high];
                for (f, &x) in above.chunks_exact_mut(1 << high).zip(&shifts) {
                    factors(&zeta, high, pow(x, 1 << low), f);
                }
                let to = Shared(half.as_mut_ptr());
                (0..count * lines).into_par_iter().for_each_init(
                    || vec![NOTHING; 1 << high],
                    |column, i| unsafe {
                        let (j, q) = (i / lines, i % lines);
                        let from = Places { at: self.columns[q << high..].as_ptr().cast(), by: LINE };
                        let within = Places { at: column.as_mut_ptr().cast(), by: LINE };
                        let out = Places { at: to.at(j * stride + q).cast(), by: lines * LINE };
                        transformed(on, LINE, from, within, out, false, high, &above[j << high..]);
                    },
                );
                spent[0] += clock.elapsed().as_secs_f64();
                let clock = std::time::Instant::now();
                half.par_chunks_exact_mut(lines).zip(leaves.par_chunks_exact_mut(1 << low)).enumerate().for_each_init(
                    || vec![Factor::default(); 1 << low],
                    |below, (i, (block, leaves))| finish(shifts[i >> high], i % (1 << high), below, block, leaves),
                );
                spent[1] += clock.elapsed().as_secs_f64();
            }
            return leaves;
        }

        // SAFETY: the first half of a coset's depths writes line `q` of block `b` for each, and the second reads what it wrote.
        let mut half: Buf<Line> = unsafe { arena::uninit(lines << high) };
        for (j, leaves) in leaves.chunks_exact_mut(dim).enumerate() {
            let x = pow(root(d), j as u64);
            let clock = std::time::Instant::now();
            let mut above = vec![Factor::default(); 1 << high];
            factors(&zeta, high, pow(x, 1 << low), &mut above);
            let to = Shared(half.as_mut_ptr());
            self.columns.par_chunks_exact(1 << high).enumerate().for_each_init(
                || vec![NOTHING; 1 << high],
                |column, (q, from)| unsafe {
                    let (from, to) = (from.as_ptr().cast::<u32>(), to.at(q).cast::<u32>());
                    if high == 0 {
                        return from.copy_to_nonoverlapping(to, LINE);
                    }
                    let within = Places { at: column.as_mut_ptr().cast(), by: LINE };
                    transformed(on, LINE, Places { at: from, by: LINE }, within, Places { at: to, by: lines * LINE }, true, high, &above);
                    #[cfg(target_arch = "x86_64")]
                    std::arch::x86_64::_mm_sfence();
                },
            );
            spent[0] += clock.elapsed().as_secs_f64();
            let clock = std::time::Instant::now();
            half.par_chunks_exact_mut(lines).zip(leaves.par_chunks_exact_mut(1 << low)).enumerate().for_each_init(
                || vec![Factor::default(); 1 << low],
                |below, (b, (block, leaves))| finish(x, b, below, block, leaves),
            );
            spent[1] += clock.elapsed().as_secs_f64();
        }
        leaves
    }

    /// The words' values at each of `points`, one after another.
    pub fn at(&self, points: &[u32]) -> Vec<Vec<u32>> {
        let (high, low) = (self.high, self.low);
        // The powers for the places in a column, and for the columns.
        let powers = |x: u32, n: usize| std::iter::successors(Some(1u32), |y| Some(mul(*y, x))).take(n).collect::<Vec<u32>>();
        let by: Vec<(Vec<u32>, Vec<u32>)> = points.iter().map(|x| (powers(pow(*x, 1 << low), 1 << high), powers(*x, 1 << low))).collect();
        let none = || vec![vec![0u32; self.words.next_multiple_of(8)]; points.len()];
        // Which words a column has, and at which place.
        let of = |q: usize| {
            let part = (q * LINE >> low) / LINE * LINE;
            let within = q * LINE - (part << low);
            if self.words - part > 8 { [(part, within / LINE), (part + 8, within / LINE)] } else { [(part, within / 8), (part, within / 8 + 1)] }
        };
        self.columns
            .par_chunks_exact(1 << high)
            .enumerate()
            .fold(none, |mut sums, (q, column)| {
                for (sums, by) in sums.chunks_mut(4).zip(by.chunks(4)) {
                    let across: [&[u32]; 4] = std::array::from_fn(|i| &by.get(i).unwrap_or(&by[0]).0[..]);
                    let lines = crate::lanes::combined(column, across);
                    for ((sums, (_, along)), line) in sums.iter_mut().zip(by).zip(lines) {
                        for (half, (w, c)) in line.chunks_exact(8).zip(of(q)) {
                            if w < sums.len() {
                                sums[w..w + 8].iter_mut().zip(half).for_each(|(s, x)| *s = crate::field::add(*s, mul(*x, along[c])));
                            }
                        }
                    }
                }
                sums
            })
            .reduce(none, |mut a, b| {
                a.iter_mut().flatten().zip(b.iter().flatten()).for_each(|(a, b)| *a = crate::field::add(*a, *b));
                a
            })
    }
}

/// The words of lines.
pub fn flat(lines: &mut [Line]) -> &mut [u32] {
    unsafe { std::slice::from_raw_parts_mut(lines.as_mut_ptr().cast(), LINE * lines.len()) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    #[test]
    fn a_leaf_is_the_digest_of_the_words_at_its_point() {
        // At (7, 16) the 96-word case spans a full batch and a short tail.
        for (log, d) in [(1usize, 2usize), (2, 4), (3, 3), (5, 7), (7, 16), (8, 9), (11, 12)] {
            for words in [1usize, 8, 10, 16, 22, 26, 54, 96] {
                let entry = |w: usize, j: usize| (((w * 7919 + j + 1) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 33) as u32 % P;
                let code = Words::new(words, log, |j, out| out.iter_mut().enumerate().for_each(|(w, o)| *o = entry(w, j)));
                let leaves = code.leaves(d, &mut [0.0; 2]);
                let points: Vec<usize> = (0..1 << d).step_by(((1 << d) / 13).max(1)).collect();
                let rows = code.at(&points.iter().map(|i| pow(root(d), *i as u64)).collect::<Vec<_>>());
                for (i, row) in points.iter().zip(&rows) {
                    // The values on the cube against `eq` of the point's powers.
                    let y = pow(root(d), *i as u64);
                    let eq = |j: usize| (0..log).fold(1, |e, b| {
                        let y = pow(y, 1 << b);
                        mul(e, if j >> b & 1 == 1 { y } else { crate::field::sub(1, y) })
                    });
                    if log < 9 {
                        let want: Vec<u32> = (0..words).map(|w| (0..1 << log).fold(0, |s, j| crate::field::add(s, mul(entry(w, j), eq(j))))).collect();
                        assert_eq!(row[..words], want, "{log} {d} {words} {i}");
                    }
                    let bytes: Vec<u8> = row[..words].iter().flat_map(|x| x.to_le_bytes()).collect();
                    let cosets = 1 << (d - log);
                    let leaf = leaves[((i % cosets) << log) + reversed(i / cosets, log)];
                    assert_eq!(leaf, <[u8; 32]>::from(Sha256::digest(&bytes)), "{log} {d} {words} {i}");
                }
            }
        }
    }

    #[test]
    fn every_machine_makes_the_same() {
        let log = 9;
        let mut f = vec![Factor::default(); 1 << log];
        let mut zeta = vec![1u32];
        while zeta.len() < 1 << (log - 1) {
            let by = root(zeta.len().trailing_zeros() as usize + 2);
            zeta.extend(zeta.clone().iter().map(|z| mul(*z, by)));
        }
        factors(&zeta, log, 12_345, &mut f);
        let from: Vec<u32> = (0..16u64 << log).map(|i| if i % 5 == 0 { P - 1 } else { (i * 0x9E37_79B9 % P as u64) as u32 }).collect();
        let made = |on: Machine| {
            let mut to = vec![0; from.len()];
            let there = Places { at: to.as_mut_ptr(), by: LINE };
            unsafe { transformed(on, LINE, Places { at: from.as_ptr(), by: LINE }, there, there, false, log, &f) };
            to
        };
        assert!(made(machine()) == made(Machine::Plain));
        #[cfg(target_arch = "x86_64")]
        if is_x86_feature_detected!("avx2") {
            assert!(made(Machine::Avx2) == made(Machine::Plain));
        }
    }

    /// Nanoseconds of the best of nine runs of `f`, over `n`.
    fn best(n: usize, mut f: impl FnMut()) -> f64 {
        let once = |f: &mut dyn FnMut()| {
            let t = std::time::Instant::now();
            f();
            t.elapsed().as_secs_f64()
        };
        (0..9).map(|_| once(&mut f)).fold(f64::MAX, f64::min) * 1e9 / n as f64
    }

    /// What `docs/notes/prover-ceiling.md` divides by: one thread, the vectors this machine has.
    #[test]
    #[ignore = "measurement: run alone on one isolated core"]
    fn peaks() {
        for log in [8usize, 11, 14] {
            let f = vec![Factor { q: 1 << 30, w: 503_316_480 }; 1 << log];
            let mut a = vec![NOTHING; 1 << log];
            let p = Places { at: a.as_mut_ptr().cast::<u32>(), by: LINE };
            let runs = 1 << (18 - log);
            let ns = best(runs * 8 * log << log, || (0..runs).for_each(|_| unsafe { transformed(machine(), LINE, Places { at: p.at, by: LINE }, p, p, false, log, &f) }));
            println!("{:?}, 2^{log} vectors of sixteen: {ns:.4} ns a butterfly", machine());
        }
        let n = 1 << 24;
        let mut a = vec![NOTHING; n];
        for (i, a) in a.iter_mut().enumerate() {
            a.0[0] = i as u32;
        }
        #[cfg(target_arch = "x86_64")]
        if machine() == Machine::Avx512 {
            use std::arch::x86_64::*;
            #[target_feature(enable = "avx512f")]
            unsafe fn under(a: &[Line]) -> i32 {
                let mut s = _mm512_setzero_si512();
                for a in a {
                    s = _mm512_xor_si512(s, unsafe { _mm512_load_si512(a.0.as_ptr().cast()) });
                }
                _mm512_reduce_add_epi32(s)
            }
            #[target_feature(enable = "avx512f")]
            unsafe fn over(a: &mut [Line]) {
                let x = _mm512_set1_epi32(1);
                for a in a {
                    unsafe { _mm512_stream_si512(a.0.as_mut_ptr().cast(), x) };
                }
            }
            let read = best(64 * n, || _ = std::hint::black_box(unsafe { under(&a) }));
            let write = best(64 * n, || unsafe { over(&mut a) });
            println!("memory: {:.1} GB/s read, {:.1} GB/s written past the caches", 1.0 / read, 1.0 / write);
        }
        for len in [64usize, 216, 384] {
            let (m, mut out) = (vec![1u8; len << 10], vec![[0u8; 32]; 1 << 10]);
            let blocks = 20 * (len + 9).div_ceil(64) << 10;
            println!("SHA-256 of {len} bytes: {:.2} ns a block", best(blocks, || (0..20).for_each(|_| crate::hash::digests(&m, len, &mut out))));
        }
    }
}
