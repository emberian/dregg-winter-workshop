//! The wiring sums computed by the Lean definition compiled to C
//! (`dsig-v2/lean/Dsig/Verifier/WiringC.lean`, linked by `build.rs`).
//!
//! The compiled code works on `u64` handles and on tokens of a scratch list. This module supplies
//! the operations it calls (`sw_mul`, `sw_add`, `sw_zero`, `sw_one`, `sw_coord`, `sw_eq`,
//! `sw_word`, `sw_push`, `sw_get`) over an [`Arena`] whose address every call carries as its
//! first argument, so the code keeps no global or thread-local state.
//! `Dsig.Verifier.WiringCSound` relates the compiled kernels to the sums of
//! `Dsig.Verifier.WiringSums` at the instance whose operations are the field's own and whose
//! scratch list is a list; what this module must do for that to describe a run is:
//!
//! * `sw_mul`, `sw_add`: the product and the sum in `GF(2^320)`; `sw_zero`, `sw_one`: its
//!   constants; `sw_coord(i)`: coordinate `i` of the point, zero past it;
//! * `sw_eq(b, n, i)`: `prod_{u < n} (bit u of i ? x_{b+u} : 1 + x_{b+u})`, coordinates past the
//!   point reading zero;
//! * the scratch list only grows: `sw_push(t, h)` appends `h` when `t` is the list's length and
//!   returns the new length; `sw_get(t, i)` is entry `i` when `i < t <= length`. A push through
//!   a token that is not the current length, a read at or past its token, or a handle that names
//!   no value marks the evaluation [`Arena::failed`], and a failed evaluation has no result.
//!   So a result is what the Lean functions mean: they never see an entry other than the one
//!   pushed at that index.
use dsig_binfield::BinExt;

unsafe extern "C" {
    fn sw_strided_side(
        cx: u64, t: u64, rkb: u64, k: u64, rbb: u64, b: u64, wb: u64, n: u64, start: u64, stride: u64, count: u64, width: u64,
    ) -> u64;
}

/// The values of one evaluation: the point (handles `0 .. coords`), zero and one, then every
/// value the compiled code makes; and its scratch list of handles.
#[derive(Default)]
pub(crate) struct Arena {
    vals: Vec<BinExt>,
    coords: usize,
    scratch: Vec<u64>,
    failed: bool,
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
    let v = ar.get(a) * ar.get(b);
    ar.push(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_add(cx: u64, a: u64, b: u64) -> u64 {
    let ar = unsafe { arena(cx) };
    let v = ar.get(a) ^ ar.get(b);
    ar.push(v)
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
    if n > 64 {
        ar.failed = true;
        return ar.zero();
    }
    let mut v = BinExt::ONE;
    for u in 0..n {
        let x = ar.coord(b.wrapping_add(u));
        v = v * if (i >> u) & 1 == 1 { x } else { BinExt::ONE ^ x };
    }
    ar.push(v)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_word(_cx: u64, _i: u64) -> u64 {
    0
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sw_push(cx: u64, t: u64, h: u64) -> u64 {
    let ar = unsafe { arena(cx) };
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
    if i >= t || t > ar.scratch.len() as u64 {
        ar.failed = true;
        return ar.zero();
    }
    ar.scratch[i as usize]
}

/// `sum_{k < count} sum_{b < width} eq(r_k, k) eq(r_b, b) eq(rho, start + k stride + b)`
/// (`Dsig.Verifier.WiringSums.stridedSide`), by the compiled `WiringC.stridedSide`; `None` when
/// the point has more than 64 coordinates in `rho` or the evaluation failed.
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
    if arena.failed || t == 0 || t != arena.scratch.len() as u64 {
        return None;
    }
    let top = arena.scratch[t as usize - 1];
    let v = arena.get(top);
    (!arena.failed).then_some(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::poly::{eq_at_index, eq_table};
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
