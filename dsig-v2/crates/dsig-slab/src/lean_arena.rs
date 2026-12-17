//! One evaluation of compiled Lean scalar code over `GF(2^320)` handles and a scratch list: the
//! state and the operations that `Dsig.Verifier.WiringC` (`sw_*`, [`crate::wiring_lean`]) and
//! `Dsig.Verifier.ClaimBatchC` (`cb_*`, the claim batch's) call. Each module's
//! `extern "C"` operation is one call of the method of the same name here, given the [`Arena`]
//! whose address every call carries as its first argument, so the code keeps no global or
//! thread-local state.
//!
//! The Lean proofs (`Dsig.Verifier.WiringCSound`, `Dsig.Verifier.ClaimBatchCSound`) relate the
//! compiled code to its specification at the instance whose operations are the field's own and
//! whose scratch list is a list; what these operations must do for that to describe a run is:
//!
//! * `mul`, `add`: the product and the sum in `GF(2^320)` (a handle of an equal value when an
//!   operand is zero: values never change, so any handle of the value will do); `zero`, `one`:
//!   its constants; `is_zero(h)`: whether `h`'s value is zero (the compiled code skips a product
//!   then; the models' test is equality with zero); `coord(i)`: coordinate `i` of the point, zero
//!   past it; `word(i)`: word `i` of the statement, zero past it;
//! * `add_eq_mul(a, h, b, n, i)`: `a + h · eq(b, n, i)` as one value (the wiring evaluator's
//!   `addEqMul`); `a` itself when `h` or the `eq` factor is zero;
//! * `eq(b, n, i)`: `prod_{u < n} (bit u of i ? x_{b+u} : 1 + x_{b+u})`, coordinates past the
//!   point reading zero (served from a table of the run once it has been read a few times);
//! * the scratch list only grows: `push(t, h)` appends `h` when `t` is the list's length and
//!   returns the new length; `get(t, i)` is entry `i` when `i < t <= length`. A push through a
//!   token that is not the current length, a read at or past its token, or a handle that names no
//!   value marks the evaluation [`Arena::failed`], and a failed evaluation has no result. So a
//!   result is what the Lean functions mean: they never see an entry other than the one pushed at
//!   that index.
use dsig_binfield::BinExt;
use dsig_binfield::poly::eq_table;

/// `eq` reads of up to this many coordinates are served from one table; longer reads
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
    pub(crate) failed: bool,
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
    /// `eq` calls, then those that built a table and those that multiplied coordinates.
    pub eq: u64,
    pub eq_tables: u64,
    pub eq_products: u64,
    pub push: u64,
    pub get: u64,
    pub word: u64,
    pub is_zero: u64,
    pub add_eq_mul: u64,
}

impl Arena {
    /// An arena for the statement whose words are `words`.
    pub(crate) fn for_statement(words: Vec<u64>) -> Self {
        Self { words, ..Self::default() }
    }

    /// Start an evaluation at `point`: its coordinates, then zero and one; an empty scratch list.
    pub(crate) fn reset(&mut self, point: impl IntoIterator<Item = BinExt>) {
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

    /// The address the compiled code is given for this arena.
    pub(crate) fn cx(&mut self) -> u64 {
        self as *mut Arena as usize as u64
    }

    /// The value of the scratch list's last entry after a kernel returned the token `t`; `None`
    /// when the evaluation failed.
    pub(crate) fn result(&mut self, t: u64) -> Option<BinExt> {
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

    fn coord_value(&self, i: u64) -> BinExt {
        if (i as usize) < self.coords { self.vals[i as usize] } else { BinExt::ZERO }
    }

    /// `prod_{u < n} (bit u of i ? x_{b+u} : 1 + x_{b+u})`, coordinates past the point reading
    /// zero: from the run's table once it has one, else the product.
    fn eq_at(&mut self, b: u64, n: u64, i: u64) -> u64 {
        if n > 64 {
            self.failed = true;
            return self.zero();
        }
        if n > EQ_BITS {
            // The high coordinates first: at a block's point they hold its selector bits, so for
            // a position outside the block the factor is exactly zero and so is the product.
            let hi = self.eq_at(b.wrapping_add(EQ_BITS), n - EQ_BITS, i >> EQ_BITS);
            let hv = self.get(hi);
            if hv == BinExt::ZERO {
                return self.zero();
            }
            let lo = self.eq_at(b, EQ_BITS, i);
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
            let x = self.coord_value(b.wrapping_add(u));
            v = v * if (i >> u) & 1 == 1 { x } else { BinExt::ONE ^ x };
        }
        self.push(v)
    }

    /// The operation `mul`.
    pub(crate) fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        #[cfg(test)]
        {
            self.counts.mul += 1;
        }
        let (x, y) = (self.get(a), self.get(b));
        if x == BinExt::ZERO || y == BinExt::ZERO {
            return self.zero();
        }
        self.push(x * y)
    }

    /// The operation `add`.
    pub(crate) fn op_add(&mut self, a: u64, b: u64) -> u64 {
        #[cfg(test)]
        {
            self.counts.add += 1;
        }
        let (x, y) = (self.get(a), self.get(b));
        if x == BinExt::ZERO {
            return b;
        }
        if y == BinExt::ZERO {
            return a;
        }
        self.push(x ^ y)
    }

    /// The value `eq(b, n, i)` without making a handle for it when `n` is above `EQ_BITS`: the high
    /// coordinates first, zero without the low read when they give zero.
    fn eq_value(&mut self, b: u64, n: u64, i: u64) -> BinExt {
        if n > EQ_BITS && n <= 64 {
            let hi = self.eq_at(b.wrapping_add(EQ_BITS), n - EQ_BITS, i >> EQ_BITS);
            let hv = self.get(hi);
            if hv == BinExt::ZERO {
                return BinExt::ZERO;
            }
            let lo = self.eq_at(b, EQ_BITS, i);
            return self.get(lo) * hv;
        }
        let h = self.eq_at(b, n, i);
        self.get(h)
    }

    /// The operation `addEqMul`: `a + h · eq(b, n, i)` as one value; `a` when `h` or the `eq` factor
    /// is zero (`eq` is not read when `h` is zero).
    pub(crate) fn op_add_eq_mul(&mut self, a: u64, h: u64, b: u64, n: u64, i: u64) -> u64 {
        #[cfg(test)]
        {
            self.counts.add_eq_mul += 1;
        }
        let av = self.get(a);
        let hv = self.get(h);
        if hv == BinExt::ZERO {
            return a;
        }
        let e = self.eq_value(b, n, i);
        if e == BinExt::ZERO {
            return a;
        }
        self.push(av ^ hv * e)
    }

    /// The operation `isZero`, true only for a zero value. A handle that names no value fails the
    /// evaluation and reads as nonzero.
    pub(crate) fn op_is_zero(&mut self, h: u64) -> u8 {
        #[cfg(test)]
        {
            self.counts.is_zero += 1;
        }
        if h == self.zero() {
            return 1;
        }
        match self.vals.get(h as usize) {
            Some(&v) => u8::from(v == BinExt::ZERO),
            None => {
                self.failed = true;
                0
            }
        }
    }

    /// The operation `zero`.
    pub(crate) fn op_zero(&self) -> u64 {
        self.zero()
    }

    /// The operation `one`.
    pub(crate) fn op_one(&self) -> u64 {
        self.zero() + 1
    }

    /// The operation `coord`.
    pub(crate) fn op_coord(&self, i: u64) -> u64 {
        if (i as usize) < self.coords { i } else { self.zero() }
    }

    /// The operation `eq`.
    pub(crate) fn op_eq(&mut self, b: u64, n: u64, i: u64) -> u64 {
        #[cfg(test)]
        {
            self.counts.eq += 1;
        }
        self.eq_at(b, n, i)
    }

    /// The operation `word`.
    pub(crate) fn op_word(&mut self, i: u64) -> u64 {
        #[cfg(test)]
        {
            self.counts.word += 1;
        }
        self.words.get(i as usize).copied().unwrap_or(0)
    }

    /// The operation `push`.
    pub(crate) fn op_push(&mut self, t: u64, h: u64) -> u64 {
        #[cfg(test)]
        {
            self.counts.push += 1;
        }
        if t != self.scratch.len() as u64 || (h as usize) >= self.vals.len() {
            self.failed = true;
            return self.scratch.len() as u64;
        }
        self.scratch.push(h);
        self.scratch.len() as u64
    }

    /// The operation `get`.
    pub(crate) fn op_get(&mut self, t: u64, i: u64) -> u64 {
        #[cfg(test)]
        {
            self.counts.get += 1;
        }
        if i >= t || t > self.scratch.len() as u64 {
            self.failed = true;
            return self.zero();
        }
        self.scratch[i as usize]
    }
}

/// The arena a compiled call was given.
///
/// # Safety
/// `cx` is the address a wrapper passed ([`Arena::cx`]) for the duration of its call into the
/// compiled code, and nothing else borrows the arena meanwhile.
pub(crate) unsafe fn arena<'a>(cx: u64) -> &'a mut Arena {
    unsafe { &mut *(cx as usize as *mut Arena) }
}

/// The operations a compiled module calls, as `extern "C"` functions named `<prefix>_mul`, ...,
/// `<prefix>_get`, each one call of the [`Arena`] method of the same name.
macro_rules! arena_ops {
    ($mul:ident, $add:ident, $is_zero:ident, $zero:ident, $one:ident, $coord:ident, $eq:ident, $word:ident, $push:ident, $get:ident) => {
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $mul(cx: u64, a: u64, b: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_mul(a, b)
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $add(cx: u64, a: u64, b: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_add(a, b)
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $is_zero(cx: u64, h: u64) -> u8 {
            unsafe { $crate::lean_arena::arena(cx) }.op_is_zero(h)
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $zero(cx: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_zero()
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $one(cx: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_one()
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $coord(cx: u64, i: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_coord(i)
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $eq(cx: u64, b: u64, n: u64, i: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_eq(b, n, i)
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $word(cx: u64, i: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_word(i)
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $push(cx: u64, t: u64, h: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_push(t, h)
        }
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $get(cx: u64, t: u64, i: u64) -> u64 {
            unsafe { $crate::lean_arena::arena(cx) }.op_get(t, i)
        }
    };
}
pub(crate) use arena_ops;
