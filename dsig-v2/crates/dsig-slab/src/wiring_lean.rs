//! The wiring verifier's evaluator: the Lean definition compiled to C
//! (`dsig-v2/lean/Dsig/Verifier/WiringC.lean`, linked by `build.rs`). [`Wiring`]'s receiver draws
//! its `mu` challenges from [`Arena::mu`] and checks the target ([`Arena::target`]) and every
//! touched block's `W~` ([`Arena::weight`]) through it; a failed evaluation is a refusal.
//! `Dsig.Verifier.WiringCEval` proves the compiled `muOf`, target and weight equal to
//! `Dsig.Verifier.WiringSpec`'s for words that satisfy `WordsOk` and decode to a wiring with `ok`
//! (`Wiring::check_evaluable` and `validate_bounds` check those in Rust).
//!
//! What binds the words to the transcript today: the receiver absorbs
//! `Wiring::bind_explicit`'s byte string of the nine lists (the flat lists' bytes for a flat
//! wiring; for a generated one, the 32-byte statement key from which it derives the lists), and
//! the evaluator reads [`words`], built by Rust from the same `Wiring` value. Both are functions of
//! that one value, but nothing proved relates the absorbed bytes to the evaluated words. The
//! intended end is that the transcript absorbs exactly the words the evaluator reads, so that "it
//! evaluates what it absorbed" holds by construction; that changes proof bytes and the semantic
//! VM's child-verifier book (`panzk/lean/PanZk/Zkvm/TransparentWiring.lean`, `compactBytes`, and
//! its fixture), and is that lane's change.
//!
//! The compiled code works on `u64` handles and on tokens of a scratch list. This module supplies
//! the operations it calls (`sw_mul`, `sw_add`, `sw_zero`, `sw_one`, `sw_is_zero`, `sw_coord`,
//! `sw_eq`, `sw_word`, `sw_push`, `sw_get`) over an [`Arena`] whose address every call carries as its
//! first argument, so the code keeps no global or thread-local state.
//! `Dsig.Verifier.WiringCSound` relates the compiled kernels to the sums of
//! `Dsig.Verifier.WiringSums` at the instance whose operations are the field's own and whose
//! scratch list is a list; what this module must do for that to describe a run is:
//!
//! * `sw_mul`, `sw_add`: the product and the sum in `GF(2^320)` (a handle of an equal value
//!   when an operand is zero: values never change, so any handle of the value will do);
//!   `sw_zero`, `sw_one`: its constants; `sw_is_zero(h)`: whether `h`'s value is zero (the compiled
//!   code skips a product then; the model's test is equality with zero, `mulz_def`);
//!   `sw_coord(i)`: coordinate `i` of the point, zero past it; `sw_word(i)`: word `i`
//!   of the statement ([`words`]), zero past it;
//! * `sw_eq(b, n, i)`: `prod_{u < n} (bit u of i ? x_{b+u} : 1 + x_{b+u})`, coordinates past the
//!   point reading zero (served from a table of the run once it has been read a few times);
//! * the scratch list only grows: `sw_push(t, h)` appends `h` when `t` is the list's length and
//!   returns the new length; `sw_get(t, i)` is entry `i` when `i < t <= length`. A push through
//!   a token that is not the current length, a read at or past its token, or a handle that names
//!   no value marks the evaluation [`Arena::failed`], and a failed evaluation has no result.
//!   So a result is what the Lean functions mean: they never see an entry other than the one
//!   pushed at that index.
use dsig_binfield::BinExt;
use dsig_binfield::poly::eq_table;

use crate::wiring::Wiring;

unsafe extern "C" {
    #[cfg(test)]
    fn sw_strided_side(
        cx: u64, t: u64, rkb: u64, k: u64, rbb: u64, b: u64, wb: u64, n: u64, start: u64, stride: u64, count: u64, width: u64,
    ) -> u64;
    fn sw_wiring_mu(cx: u64) -> u64;
    fn sw_wiring_weight(cx: u64, t: u64, mu: u64, n: u64) -> u64;
    fn sw_wiring_target(cx: u64, t: u64, mu: u64) -> u64;
}

/// `sw_eq` reads of up to this many coordinates are served from one table; longer reads
/// multiply two.
const EQ_BITS: u64 = 12;
/// A run of coordinates gets its table when it has been read this many times.
const EQ_TABLE_AFTER: u8 = 3;
const NONE: u32 = u32::MAX;

/// The values of one evaluation: the point (handles `0 .. coords`), zero and one, then every
/// value the compiled code makes; its scratch list of handles; and the statement's words.
#[derive(Default)]
pub(crate) struct Arena {
    vals: Vec<BinExt>,
    coords: usize,
    scratch: Vec<u64>,
    failed: bool,
    words: Vec<u64>,
    /// The first handle of the table of `eq(x[b .. b + n], .)` at `b * (EQ_BITS + 1) + n`.
    eq: Vec<u32>,
    /// How often that run has been read without a table.
    eq_reads: Vec<u8>,
    /// The operations the compiled code called since the counts were last cleared.
    #[cfg(test)]
    pub(crate) counts: Counts,
}

/// Calls of each operation (tests).
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Counts {
    pub mul: u64,
    pub add: u64,
    /// `sw_eq` calls, then those that built a table and those that multiplied coordinates.
    pub eq: u64,
    pub eq_tables: u64,
    pub eq_products: u64,
    pub push: u64,
    pub get: u64,
    pub word: u64,
    pub is_zero: u64,
}

impl Arena {
    fn reset(&mut self, point: impl IntoIterator<Item = BinExt>) {
        self.vals.clear();
        self.vals.extend(point);
        self.coords = self.vals.len();
        self.vals.push(BinExt::ZERO);
        self.vals.push(BinExt::ONE);
        self.scratch.clear();
        self.failed = false;
        self.eq.clear();
        self.eq.resize(self.coords * (EQ_BITS as usize + 1) + 1, NONE);
        self.eq_reads.clear();
        self.eq_reads.resize(self.eq.len(), 0);
    }
    /// `prod_{u < n} (bit u of i ? x_{b+u} : 1 + x_{b+u})`, coordinates past the point reading
    /// zero: from the run's table once it has one, else the product.
    fn eq(&mut self, b: u64, n: u64, i: u64) -> u64 {
        if n > 64 {
            self.failed = true;
            return self.zero();
        }
        if n > EQ_BITS {
            // The high coordinates first: at a block's point they hold its selector bits, so for
            // a position outside the block the factor is exactly zero and so is the product.
            let hi = self.eq(b.wrapping_add(EQ_BITS), n - EQ_BITS, i >> EQ_BITS);
            let hv = self.get(hi);
            if hv == BinExt::ZERO {
                return self.zero();
            }
            let lo = self.eq(b, EQ_BITS, i);
            let v = self.get(lo) * hv;
            return self.push(v);
        }
        let i = i & ((1u64 << n) - 1);
        let slot = b.checked_add(n).filter(|&e| e <= self.coords as u64).map(|_| b as usize * (EQ_BITS as usize + 1) + n as usize);
        if let Some(s) = slot {
            if self.eq[s] != NONE {
                return self.eq[s] as u64 + i;
            }
            self.eq_reads[s] = self.eq_reads[s].saturating_add(1);
            if self.eq_reads[s] >= EQ_TABLE_AFTER && self.vals.len() + (1usize << n) < NONE as usize {
                #[cfg(test)]
                {
                    self.counts.eq_tables += 1;
                }
                let start = self.vals.len();
                let table = eq_table(&self.vals[b as usize..(b + n) as usize]);
                self.vals.extend(table);
                self.eq[s] = start as u32;
                return start as u64 + i;
            }
        }
        #[cfg(test)]
        {
            self.counts.eq_products += 1;
        }
        let mut v = BinExt::ONE;
        for u in 0..n {
            let x = self.coord(b.wrapping_add(u));
            v = v * if (i >> u) & 1 == 1 { x } else { BinExt::ONE ^ x };
        }
        self.push(v)
    }
    /// The value of the scratch list's last entry after a kernel returned the token `t`; `None`
    /// when the evaluation failed.
    fn result(&mut self, t: u64) -> Option<BinExt> {
        if self.failed || t == 0 || t != self.scratch.len() as u64 {
            return None;
        }
        let top = self.scratch[t as usize - 1];
        let v = self.get(top);
        (!self.failed).then_some(v)
    }
    fn zero(&self) -> u64 {
        self.coords as u64
    }
    fn push(&mut self, e: BinExt) -> u64 {
        self.vals.push(e);
        (self.vals.len() - 1) as u64
    }
    /// The value of handle `h`; a handle that names no value fails the evaluation.
    fn get(&mut self, h: u64) -> BinExt {
        match self.vals.get(h as usize) {
            Some(&e) => e,
            None => {
                self.failed = true;
                BinExt::ZERO
            }
        }
    }
    fn coord(&self, i: u64) -> BinExt {
        if (i as usize) < self.coords { self.vals[i as usize] } else { BinExt::ZERO }
    }
}

/// The arena a compiled call was given.
///
/// # Safety
/// `cx` is the address a wrapper of this module passed for the duration of its call into the
/// compiled code, and nothing else borrows the arena meanwhile.
unsafe fn arena<'a>(cx: u64) -> &'a mut Arena {
    unsafe { &mut *(cx as usize as *mut Arena) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_mul(cx: u64, a: u64, b: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    #[cfg(test)]
    {
        ar.counts.mul += 1;
    }
    let (x, y) = (ar.get(a), ar.get(b));
    if x == BinExt::ZERO || y == BinExt::ZERO {
        return ar.zero();
    }
    ar.push(x * y)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_add(cx: u64, a: u64, b: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    #[cfg(test)]
    {
        ar.counts.add += 1;
    }
    let (x, y) = (ar.get(a), ar.get(b));
    if x == BinExt::ZERO {
        return b;
    }
    if y == BinExt::ZERO {
        return a;
    }
    ar.push(x ^ y)
}

/// Whether `h` is zero: the operation `isZero` of `WiringC.Ops`, true only for a zero value. A
/// handle that names no value fails the evaluation and reads as nonzero.
#[unsafe(no_mangle)]
unsafe extern "C" fn sw_is_zero(cx: u64, h: u64) -> u8 {
    let ar = unsafe { arena(cx) };
    #[cfg(test)]
    {
        ar.counts.is_zero += 1;
    }
    if h == ar.zero() {
        return 1;
    }
    match ar.vals.get(h as usize) {
        Some(&v) => u8::from(v == BinExt::ZERO),
        None => {
            ar.failed = true;
            0
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_zero(cx: u64) -> u64 {
    unsafe { arena(cx) }.zero()
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_one(cx: u64) -> u64 {
    unsafe { arena(cx) }.zero() + 1
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_coord(cx: u64, i: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    if (i as usize) < ar.coords { i } else { ar.zero() }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_eq(cx: u64, b: u64, n: u64, i: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    #[cfg(test)]
    {
        ar.counts.eq += 1;
    }
    ar.eq(b, n, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_word(cx: u64, i: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    #[cfg(test)]
    {
        ar.counts.word += 1;
    }
    ar.words.get(i as usize).copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_push(cx: u64, t: u64, h: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    #[cfg(test)]
    {
        ar.counts.push += 1;
    }
    if t != ar.scratch.len() as u64 || (h as usize) >= ar.vals.len() {
        ar.failed = true;
        return ar.scratch.len() as u64;
    }
    ar.scratch.push(h);
    ar.scratch.len() as u64
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_get(cx: u64, t: u64, i: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    #[cfg(test)]
    {
        ar.counts.get += 1;
    }
    if i >= t || t > ar.scratch.len() as u64 {
        ar.failed = true;
        return ar.zero();
    }
    ar.scratch[i as usize]
}

/// `sum_{k < count} sum_{b < width} eq(r_k, k) eq(r_b, b) eq(rho, start + k stride + b)`
/// (`Dsig.Verifier.WiringSums.stridedSide`), by the compiled `WiringC.stridedSide`; `None` when
/// the point has more than 64 coordinates in `rho` or the evaluation failed.
#[cfg(test)]
pub(crate) fn strided_side(
    arena: &mut Arena,
    r_k: &[BinExt],
    count: usize,
    r_b: &[BinExt],
    width: usize,
    rho: &[BinExt],
    start: usize,
    stride: usize,
) -> Option<BinExt> {
    if rho.len() > 64 {
        return None;
    }
    arena.reset(r_k.iter().chain(r_b).chain(rho).copied());
    let (k, b, n) = (r_k.len() as u64, r_b.len() as u64, rho.len() as u64);
    let cx = arena as *mut Arena as usize as u64;
    // SAFETY: the compiled code reaches the arena only through the operations above, each given
    // `cx`; `arena` is not otherwise used until the call returns.
    let t = unsafe { sw_strided_side(cx, 0, 0, k, k, b, k + b, n, start as u64, stride as u64, count as u64, width as u64) };
    arena.result(t)
}

/// The words of a wiring statement, in the layout `WiringC`'s module doc fixes (`bit_vars`, the
/// nine counts, the records list after list, then every slice's values): what the compiled
/// evaluator reads through `sw_word`, and what `Dsig.Verifier.WiringCEval.decode` reads back as
/// the `Wiring` of `Dsig.Verifier.WiringSpec`.
pub(crate) fn words(w: &Wiring, bit_vars: usize) -> Vec<u64> {
    let counts = [
        w.equal.len(),
        w.fixed.len(),
        w.word_copies.len(),
        w.fixed_words.len(),
        w.subword_copies.len(),
        w.subword_fixed.len(),
        w.strided_copies.len(),
        w.strided_zeros.len(),
        w.fixed_word_slices.len(),
    ];
    let records = 2 * (counts[0] + counts[1] + counts[2] + counts[3]) + 3 * (counts[4] + counts[5]) + 6 * counts[6] + 4 * (counts[7] + counts[8]);
    let values: usize = w.fixed_word_slices.iter().map(|s| s.values.len()).sum();
    let mut out = Vec::with_capacity(10 + records + values);
    out.push(bit_vars as u64);
    out.extend(counts.iter().map(|&c| c as u64));
    out.extend(w.equal.iter().flat_map(|&(p, q)| [p as u64, q as u64]));
    out.extend(w.fixed.iter().flat_map(|&(p, c)| [p as u64, c as u64]));
    out.extend(w.word_copies.iter().flat_map(|&(p, q)| [p as u64, q as u64]));
    out.extend(w.fixed_words.iter().flat_map(|&(p, v)| [p as u64, v]));
    out.extend(w.subword_copies.iter().flat_map(|&(p, q, len)| [p as u64, q as u64, len as u64]));
    out.extend(w.subword_fixed.iter().flat_map(|&(p, v, len)| [p as u64, v, len as u64]));
    out.extend(
        w.strided_copies.iter().flat_map(|s| [s.src_bit, s.src_stride, s.dst_bit, s.dst_stride, s.count, s.bit_width].map(|x| x as u64)),
    );
    out.extend(w.strided_zeros.iter().flat_map(|s| [s.start_bit, s.stride, s.count, s.bit_width].map(|x| x as u64)));
    let mut at = 10 + records;
    for s in &w.fixed_word_slices {
        out.extend([s.start_bit as u64, s.stride_words as u64, s.values.len() as u64, at as u64]);
        at += s.values.len();
    }
    debug_assert_eq!(out.len(), 10 + records);
    out.extend(w.fixed_word_slices.iter().flat_map(|s| s.values.iter().copied()));
    out
}

impl Arena {
    /// An arena for the statement whose words are `words` ([`words`]).
    pub(crate) fn for_statement(words: Vec<u64>) -> Self {
        Self { words, ..Self::default() }
    }

    /// The number of challenges the statement's wiring draws (`WiringC.muOf`,
    /// `WiringSpec.Wiring.mu`); `None` when its blocks cannot be placed.
    pub(crate) fn mu(&mut self) -> Option<usize> {
        self.reset([]);
        let cx = self as *mut Arena as usize as u64;
        // SAFETY: as in `strided_side`.
        let mu = unsafe { sw_wiring_mu(cx) };
        (mu < 64).then_some(mu as usize)
    }

    /// `W~(rho)` at the constraint point `r` (`WiringC.evalAt false`,
    /// `WiringSpec.Wiring.weightAt`); `None` when `r` is not `mu` challenges, `rho` has more
    /// than 64 coordinates or the evaluation failed.
    pub(crate) fn weight(&mut self, mu: usize, r: &[BinExt], rho: &[BinExt]) -> Option<BinExt> {
        if r.len() != mu || rho.len() > 64 {
            return None;
        }
        self.reset(r.iter().chain(rho).copied());
        let cx = self as *mut Arena as usize as u64;
        // SAFETY: as in `strided_side`.
        let t = unsafe { sw_wiring_weight(cx, 0, mu as u64, rho.len() as u64) };
        self.result(t)
    }

    /// The target at the constraint point `r` (`WiringC.evalAt true`,
    /// `WiringSpec.Wiring.target`).
    pub(crate) fn target(&mut self, mu: usize, r: &[BinExt]) -> Option<BinExt> {
        if r.len() != mu {
            return None;
        }
        self.reset(r.iter().copied());
        let cx = self as *mut Arena as usize as u64;
        // SAFETY: as in `strided_side`.
        let t = unsafe { sw_wiring_target(cx, 0, mu as u64) };
        self.result(t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::poly::eq_at_index;
    use dsig_field::rng::XofRng;

    fn ceil_log2(n: usize) -> usize {
        n.max(1).next_power_of_two().trailing_zeros() as usize
    }

    /// The compiled strided side against the sum it is named for, term by term, on strides with
    /// and without a power-of-two factor, runs that stay in a block and runs that cross into the
    /// next, and counts that are and are not powers of two.
    #[test]
    fn compiled_strided_side_is_the_plain_sum() {
        let mut rng = XofRng::from_seed([0x5a; 32]);
        let mut rand = |n: usize| -> Vec<BinExt> {
            (0..n).map(|_| BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())))).collect()
        };
        let mut arena = Arena::default();
        let mut cases = 0;
        for width in [1usize, 2, 3, 5, 8, 13, 16, 64, 100] {
            for stride in [0usize, 1, 3, 7, 16, 48, 64, 128, 192, 320, 1024, 3 << 9] {
                for count in [1usize, 2, 3, 5, 8, 13] {
                    for start in [0usize, 1, 7, 60, 63, 64, 100, 127, 4096 + 33] {
                        let (r_k, r_b) = (rand(ceil_log2(count)), rand(ceil_log2(width)));
                        let rho = rand(ceil_log2(start + (count - 1) * stride + width) + 1);
                        let (ek, eb) = (eq_table(&r_k), eq_table(&r_b));
                        let mut want = BinExt::ZERO;
                        for k in 0..count {
                            for b in 0..width {
                                want ^= ek[k] * eb[b] * eq_at_index(&rho, start + k * stride + b);
                            }
                        }
                        let got = strided_side(&mut arena, &r_k, count, &r_b, width, &rho, start, stride);
                        assert_eq!(got, Some(want), "width {width} stride {stride} count {count} start {start}");
                        cases += 1;
                    }
                }
            }
        }
        assert_eq!(cases, 9 * 12 * 6 * 9);
    }

    /// The scratch list refuses a push through a token that is not its length and a read at or
    /// past the reader's token.
    #[test]
    fn a_stale_token_or_an_unwritten_entry_fails_the_evaluation() {
        let mut arena = Arena::default();
        let cx = &mut arena as *mut Arena as usize as u64;
        let fresh = |arena: &mut Arena| arena.reset([BinExt::ONE]);
        // SAFETY: `cx` is the arena's address and nothing else uses the arena during the calls.
        unsafe {
            fresh(&mut arena);
            let (zero, one) = (sw_zero(cx), sw_one(cx));
            let t1 = sw_push(cx, 0, zero);
            assert_eq!((t1, arena.failed), (1, false));
            assert_eq!((sw_get(cx, t1, 0), arena.failed), (zero, false));
            sw_push(cx, 0, one);
            assert!(arena.failed, "a second push through the token 0");

            fresh(&mut arena);
            let t1 = sw_push(cx, 0, sw_one(cx));
            sw_get(cx, t1, 1);
            assert!(arena.failed, "a read at the reader's token");

            fresh(&mut arena);
            let t1 = sw_push(cx, 0, sw_one(cx));
            sw_push(cx, t1, sw_one(cx));
            sw_get(cx, 3, 1);
            assert!(arena.failed, "a read through a token past the list");

            fresh(&mut arena);
            sw_push(cx, 0, 1 << 40);
            assert!(arena.failed, "a handle that names no value");
        }
    }
}
