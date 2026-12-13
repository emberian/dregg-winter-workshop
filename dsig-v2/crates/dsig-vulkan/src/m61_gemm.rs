//! Batched `16 x 16` tiled matrix multiplication modulo the Mersenne prime `M61 = 2^61 - 1`.
//!
//! The shader splits every canonical input `x < M61` into `x = lo + 2^31 hi`, with
//! `lo <= 2^31 - 1` and `hi <= 2^30 - 1`. Each logical product owns three `u64` accumulators:
//! `lo*lo`, `lo*other_hi + hi*other_lo`, and `hi*hi`. At `K_TILE = 2`, their exact maxima are
//! respectively `2*(2^31-1)^2 < 2^63`, `4*(2^31-1)*(2^30-1) < 2^63`, and
//! `2*(2^30-1)^2 < 2^61`. Folding after every two K steps is therefore overflow-free for
//! arbitrary K, including all three products of replicated `A0*B0 + A0*B1 + A1*B0`.
//! Reduction uses only `2^61 == 1 (mod M61)`; it needs neither `u128` nor division.
//!
//! Inputs are shape- and canonicality-checked before upload. No error causes CPU evaluation:
//! callers explicitly choose either these [`Device`] methods or the independent [`crate::cpu`]
//! reference functions.

use crate::{Device, Error, Kernel, Step, copy_bytes_to_words, to_u32, words_as_bytes};

/// Mersenne-61 prime `2^61 - 1`.
pub const M61_PRIME: u64 = (1u64 << 61) - 1;
/// Output tile width and height of the compute shader.
pub const M61_GEMM_TILE: usize = 16;
/// Number of products accumulated in each `u64` limb before its exact modular fold.
pub const M61_GEMM_K_TILE: usize = 2;

const MODE_SINGLE: u32 = 0;
const MODE_REPLICATED: u32 = 1;
const MODE_SUM2: u32 = 2;
const MODE_YTRANS: u32 = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
enum GemmMode {
    Single,
    Replicated,
    Sum2,
}

pub(crate) fn check_gemm_shape(
    m: usize,
    k: usize,
    n: usize,
    a_len: usize,
    b_len: usize,
    ytrans: bool,
) -> Result<(), Error> {
    let a_want = m.checked_mul(k).ok_or_else(|| Error::Shape("M*K overflows usize".into()))?;
    let b_want = k.checked_mul(n).ok_or_else(|| Error::Shape("K*N overflows usize".into()))?;
    if a_len != a_want {
        return Err(Error::Shape(format!("A has {a_len} words, expected {a_want} for {m}x{k}")));
    }
    if b_len != b_want {
        let layout = if ytrans { "NxK transposed" } else { "KxN" };
        return Err(Error::Shape(format!("B has {b_len} words, expected {b_want} for {n}x{k} {layout}")));
    }
    m.checked_mul(n).ok_or_else(|| Error::Shape("M*N overflows usize".into()))?;
    Ok(())
}

impl Device {
    /// `C = A * B mod (2^61 - 1)` for row-major `A` (`m x k`) and `B` (`k x n`, or `n x k`
    /// when `ytrans`). Every input word must be canonical (`< 2^61 - 1`).
    pub fn m61_gemm_words(
        &self,
        m: usize,
        k: usize,
        n: usize,
        a: &[u64],
        b: &[u64],
        ytrans: bool,
    ) -> Result<Vec<u64>, Error> {
        self.m61_gemm_impl(m, k, n, a, b, None, ytrans, GemmMode::Single)
    }

    /// Replicated-share `C = A0*B0 + A0*B1 + A1*B0 mod (2^61 - 1)` without materializing a
    /// reconstructed matrix. `A0,A1` are `m x k`; `B0,B1` use the layout selected by `ytrans`.
    pub fn m61_gemm2_words(
        &self,
        m: usize,
        k: usize,
        n: usize,
        a0: &[u64],
        b0: &[u64],
        a1: &[u64],
        b1: &[u64],
        ytrans: bool,
    ) -> Result<Vec<u64>, Error> {
        self.m61_gemm_impl(m, k, n, a0, b0, Some((a1, b1)), ytrans, GemmMode::Replicated)
    }

    /// Independent two-product `C = X1*A + X2*B mod (2^61 - 1)`, matching dark-3pc-core's
    /// `gemm2_m61` on an explicitly attached device.
    pub fn m61_gemm_sum2_words(
        &self,
        m: usize,
        k: usize,
        n: usize,
        x1: &[u64],
        a: &[u64],
        x2: &[u64],
        b: &[u64],
        ytrans: bool,
    ) -> Result<Vec<u64>, Error> {
        self.m61_gemm_impl(m, k, n, x1, a, Some((x2, b)), ytrans, GemmMode::Sum2)
    }

    fn m61_gemm_impl(
        &self,
        m: usize,
        k: usize,
        n: usize,
        a0: &[u64],
        b0: &[u64],
        second: Option<(&[u64], &[u64])>,
        ytrans: bool,
        mode: GemmMode,
    ) -> Result<Vec<u64>, Error> {
        check_gemm_shape(m, k, n, a0.len(), b0.len(), ytrans)?;
        crate::cpu::validate_canonical_m61(a0)?;
        crate::cpu::validate_canonical_m61(b0)?;
        let empty = &[][..];
        let (a1, b1) = second.unwrap_or((empty, empty));
        if second.is_some() {
            check_gemm_shape(m, k, n, a1.len(), b1.len(), ytrans)?;
            crate::cpu::validate_canonical_m61(a1)?;
            crate::cpu::validate_canonical_m61(b1)?;
        }

        let out_words = m.checked_mul(n).ok_or_else(|| Error::Shape("M*N overflows usize".into()))?;
        let out_bytes = u64::try_from(out_words)
            .ok()
            .and_then(|w| w.checked_mul(8))
            .ok_or_else(|| Error::Shape("output byte length overflows u64".into()))?;
        let a0_buf = self.buffer(words_as_bytes(a0).len() as u64)?;
        let b0_buf = self.buffer(words_as_bytes(b0).len() as u64)?;
        let a1_buf = self.buffer(words_as_bytes(a1).len() as u64)?;
        let b1_buf = self.buffer(words_as_bytes(b1).len() as u64)?;
        let out = self.buffer(out_bytes)?;
        let groups = m
            .div_ceil(M61_GEMM_TILE)
            .checked_mul(n.div_ceil(M61_GEMM_TILE))
            .ok_or_else(|| Error::Shape("workgroup count overflows usize".into()))?;
        let shader_mode = match mode {
            GemmMode::Single => MODE_SINGLE,
            GemmMode::Replicated => MODE_REPLICATED,
            GemmMode::Sum2 => MODE_SUM2,
        } | if ytrans { MODE_YTRANS } else { 0 };
        let steps = [
            Step::Upload(&a0_buf, words_as_bytes(a0)),
            Step::Upload(&b0_buf, words_as_bytes(b0)),
            Step::Upload(&a1_buf, words_as_bytes(a1)),
            Step::Upload(&b1_buf, words_as_bytes(b1)),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::M61Gemm,
                vec![&a0_buf, &b0_buf, &a1_buf, &b1_buf, &out],
                [to_u32(m, "M")?, to_u32(n, "N")?, to_u32(k, "K")?, shader_mode],
                to_u32(groups, "M61 GEMM workgroups")?,
            ),
            Step::TimerStop,
            Step::Download(&out, 0, out_bytes),
        ];
        self.run_with(&steps, |slices| copy_bytes_to_words(slices[0]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn words(count: usize, seed: u64) -> Vec<u64> {
        let mut rng = SplitMix64::new(seed);
        (0..count).map(|_| rng.next_u64() % M61_PRIME).collect()
    }

    #[test]
    fn m61_gemm_gpu_matches_cpu_in_every_mode_and_layout() {
        let dev = match Device::open() {
            Ok(dev) => dev,
            Err(e) => {
                eprintln!("skipped: no Vulkan device ({e})");
                return;
            }
        };
        for &(m, k, n) in &[(1usize, 1usize, 1usize), (3, 5, 7), (17, 33, 19)] {
            for ytrans in [false, true] {
                let a0 = words(m * k, 11);
                let a1 = words(m * k, 12);
                let b0 = words(k * n, 13);
                let b1 = words(k * n, 14);
                let single = dev.m61_gemm_words(m, k, n, &a0, &b0, ytrans).unwrap();
                assert_eq!(single, crate::cpu::m61_gemm_words(m, k, n, &a0, &b0, ytrans).unwrap());
                let replicated = dev.m61_gemm2_words(m, k, n, &a0, &b0, &a1, &b1, ytrans).unwrap();
                assert_eq!(
                    replicated,
                    crate::cpu::m61_gemm2_words(m, k, n, &a0, &b0, &a1, &b1, ytrans).unwrap()
                );
                let sum2 = dev.m61_gemm_sum2_words(m, k, n, &a0, &b0, &a1, &b1, ytrans).unwrap();
                assert_eq!(
                    sum2,
                    crate::cpu::m61_gemm_sum2_words(m, k, n, &a0, &b0, &a1, &b1, ytrans).unwrap()
                );
            }
        }
    }

    #[test]
    fn m61_cpu_references_match_naive_u128_and_reject_noncanonical() {
        let (m, k, n) = (3usize, 5usize, 4usize);
        let mut a0 = words(m * k, 21);
        let a1 = words(m * k, 22);
        let b0 = words(k * n, 23);
        let b1 = words(k * n, 24);
        a0[0] = M61_PRIME - 1;
        for ytrans in [false, true] {
            let got = crate::cpu::m61_gemm2_words(m, k, n, &a0, &b0, &a1, &b1, ytrans).unwrap();
            for i in 0..m {
                for j in 0..n {
                    let mut want = 0u128;
                    for t in 0..k {
                        let b0v = if ytrans { b0[j * k + t] } else { b0[t * n + j] };
                        let b1v = if ytrans { b1[j * k + t] } else { b1[t * n + j] };
                        let av0 = a0[i * k + t] as u128;
                        let av1 = a1[i * k + t] as u128;
                        want = (want + av0 * b0v as u128 + av0 * b1v as u128 + av1 * b0v as u128)
                            % M61_PRIME as u128;
                    }
                    assert_eq!(got[i * n + j], want as u64);
                }
            }
        }
        a0[2] = M61_PRIME;
        assert!(matches!(
            crate::cpu::m61_gemm_words(m, k, n, &a0, &b0, false),
            Err(Error::NonCanonical { index: 2, count: 1 })
        ));
        // Words in `[p61, M61)` are canonical Mersenne-61 elements (`p61 = 2^61 - 2^54 + 1` is
        // the other field of this crate) and must be accepted.
        a0[2] = dsig_field::fp::P;
        a0[3] = M61_PRIME - 2;
        assert!(crate::cpu::m61_gemm_words(m, k, n, &a0, &b0, false).is_ok());
    }
}
