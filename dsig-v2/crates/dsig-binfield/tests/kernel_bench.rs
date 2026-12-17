//! Time the field kernels the prover's inner loops are built from, on one thread, beside a
//! `GF(2^128)` multiply written to the same standard (what a 128-bit challenge field would cost on
//! the same machine).
//!
//!     cargo test --locked -p dsig-binfield --test kernel_bench -- --ignored --nocapture
//!
//! `KERNEL_BENCH=<substring>` keeps the rows whose name contains it. `DSIG_CLMUL=<tier>` runs the
//! field on a narrower tier of the same CPU (the first line lists them). A row is nanoseconds per
//! operation: the fastest of nine trials of at least 20 ms each over tables of 1,024 elements
//! (they stay in the first two cache levels, so a row is the kernel's arithmetic and not memory).
//! "each" rows call the operator once per element, as generic prover code does; "slice" rows call
//! a slice kernel once. Every `GF(2^128)` kernel is checked against a table-free reference before
//! it is timed. Pin the test to a quiet core and say which machine and tier a number is from.

use std::hint::black_box;
use std::time::Instant;

use dsig_binfield::clmul::{clmul_imul, clmul_tier, clmul_tiers, clmul_u64, gf64_mul_add_slice};
use dsig_binfield::ext::{
    dot, dot_gf64, fold_gf64_slice, fold_slice, mul_add_slice, mul_gf64_add_slice, mul_slice, scale_slice,
};
use dsig_binfield::pcs::lane_evals;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::rng::SplitMix64;

const N: usize = 1024;

/// `GF(2^128) = GF(2)[x] / (x^128 + x^7 + x^2 + x + 1)`, an element as `[low, high]` words: three
/// carryless products (Karatsuba) and two for the reduction; sums of products are reduced once.
mod f128 {
    pub type F = [u64; 2];
    const R: u64 = 0x87;

    /// The 256-bit product as `(low, high)` halves.
    #[inline(always)]
    pub fn wide(a: F, b: F, clmul: impl Fn(u64, u64) -> u128) -> (u128, u128) {
        let (lo, hi) = (clmul(a[0], b[0]), clmul(a[1], b[1]));
        let mid = clmul(a[0] ^ a[1], b[0] ^ b[1]) ^ lo ^ hi;
        (lo ^ (mid << 64), hi ^ (mid >> 64))
    }

    #[inline(always)]
    pub fn reduce((p_lo, p_hi): (u128, u128), clmul: impl Fn(u64, u64) -> u128) -> F {
        let u = clmul((p_hi >> 64) as u64, R);
        let w = clmul(p_hi as u64 ^ (u >> 64) as u64, R);
        let r = p_lo ^ (u << 64) ^ w;
        [r as u64, (r >> 64) as u64]
    }

    pub fn mul_reference(a: F, b: F) -> F {
        reduce(wide(a, b, super::clmul_imul), super::clmul_imul)
    }

    pub fn dot_reference(a: &[F], b: &[F]) -> F {
        let mut acc = (0u128, 0u128);
        for (x, y) in a.iter().zip(b) {
            let p = wide(*x, *y, super::clmul_imul);
            acc = (acc.0 ^ p.0, acc.1 ^ p.1);
        }
        reduce(acc, super::clmul_imul)
    }

    /// The kernels of one machine: `out[i] = a[i] b[i]`, `sum_i a[i] b[i]`, and one product
    /// behind a call (as an operator that dispatches at run time pays).
    #[derive(Clone, Copy)]
    pub struct Kernels {
        pub name: &'static str,
        pub mul_slice: unsafe fn(&[F], &[F], &mut [F]),
        pub dot: unsafe fn(&[F], &[F]) -> F,
        pub mul_one: unsafe fn(&F, &F) -> F,
    }

    #[cfg(target_arch = "x86_64")]
    macro_rules! x86_kernels {
        ($m:ident, $feat:literal, $v:ty, $lanes:literal, $load:ident, $store:ident, $clmul:ident, $xor:ident,
         $shuf:ident, $unpacklo:ident, $unpackhi:ident, $zero:ident, $r:expr) => {
            pub mod $m {
                use super::F;
                use core::arch::x86_64::*;

                #[inline]
                #[target_feature(enable = $feat)]
                fn wide(a: $v, b: $v) -> ($v, $v) {
                    let lo = $clmul::<0x00>(a, b);
                    let hi = $clmul::<0x11>(a, b);
                    let cross = $clmul::<0x00>($xor(a, $shuf::<0x4E>(a)), $xor(b, $shuf::<0x4E>(b)));
                    let mid = $xor($xor(cross, lo), hi);
                    let z = $zero();
                    ($xor(lo, $unpacklo(z, mid)), $xor(hi, $unpackhi(mid, z)))
                }

                #[inline]
                #[target_feature(enable = $feat)]
                fn reduce(p_lo: $v, p_hi: $v) -> $v {
                    let (r, z) = ($r, $zero());
                    let u = $clmul::<0x01>(p_hi, r);
                    let w = $clmul::<0x00>($xor(p_hi, $unpackhi(u, z)), r);
                    $xor($xor(p_lo, $unpacklo(z, u)), w)
                }

                #[target_feature(enable = $feat)]
                pub unsafe fn mul_slice(a: &[F], b: &[F], out: &mut [F]) {
                    assert!(a.len() == out.len() && b.len() == out.len() && out.len() % $lanes == 0);
                    for i in (0..out.len()).step_by($lanes) {
                        // SAFETY: `$lanes` whole elements at `i` in each slice.
                        unsafe {
                            let (x, y) = ($load(a.as_ptr().add(i).cast()), $load(b.as_ptr().add(i).cast()));
                            let (lo, hi) = wide(x, y);
                            $store(out.as_mut_ptr().add(i).cast(), reduce(lo, hi));
                        }
                    }
                }

                #[target_feature(enable = $feat)]
                pub unsafe fn dot(a: &[F], b: &[F]) -> F {
                    assert!(a.len() == b.len() && a.len() % $lanes == 0);
                    let (mut lo, mut hi) = ($zero(), $zero());
                    for i in (0..a.len()).step_by($lanes) {
                        // SAFETY: `$lanes` whole elements at `i` in each slice.
                        let (x, y) = unsafe { ($load(a.as_ptr().add(i).cast()), $load(b.as_ptr().add(i).cast())) };
                        let (l, h) = wide(x, y);
                        lo = $xor(lo, l);
                        hi = $xor(hi, h);
                    }
                    let mut lanes = [[0u64; 2]; $lanes];
                    // SAFETY: `lanes` is one vector wide.
                    unsafe { $store(lanes.as_mut_ptr().cast(), reduce(lo, hi)) };
                    lanes.iter().fold([0u64; 2], |s, l| [s[0] ^ l[0], s[1] ^ l[1]])
                }
            }
        };
    }

    #[cfg(target_arch = "x86_64")]
    x86_kernels!(
        xmm, "pclmulqdq", __m128i, 1, _mm_loadu_si128, _mm_storeu_si128, _mm_clmulepi64_si128, _mm_xor_si128,
        _mm_shuffle_epi32, _mm_unpacklo_epi64, _mm_unpackhi_epi64, _mm_setzero_si128, _mm_set_epi64x(0, 0x87)
    );
    #[cfg(target_arch = "x86_64")]
    x86_kernels!(
        ymm, "avx2,vpclmulqdq", __m256i, 2, _mm256_loadu_si256, _mm256_storeu_si256, _mm256_clmulepi64_epi128,
        _mm256_xor_si256, _mm256_shuffle_epi32, _mm256_unpacklo_epi64, _mm256_unpackhi_epi64, _mm256_setzero_si256,
        _mm256_set_epi64x(0, 0x87, 0, 0x87)
    );
    #[cfg(target_arch = "x86_64")]
    x86_kernels!(
        zmm, "avx512f,vpclmulqdq", __m512i, 4, _mm512_loadu_si512, _mm512_storeu_si512, _mm512_clmulepi64_epi128,
        _mm512_xor_si512, _mm512_shuffle_epi32, _mm512_unpacklo_epi64, _mm512_unpackhi_epi64, _mm512_setzero_si512,
        _mm512_set_epi64(0, 0x87, 0, 0x87, 0, 0x87, 0, 0x87)
    );

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "pclmulqdq")]
    unsafe fn mul_one_x86(a: &F, b: &F) -> F {
        let mut out = [[0u64; 2]];
        // SAFETY: the caller detected PCLMULQDQ.
        unsafe { xmm::mul_slice(core::slice::from_ref(a), core::slice::from_ref(b), &mut out) };
        out[0]
    }

    #[cfg(target_arch = "aarch64")]
    pub mod pmull {
        use super::{F, reduce, wide};
        use core::arch::aarch64::vmull_p64;

        #[target_feature(enable = "neon,aes")]
        pub unsafe fn mul_slice(a: &[F], b: &[F], out: &mut [F]) {
            assert!(a.len() == out.len() && b.len() == out.len());
            for i in 0..out.len() {
                out[i] = reduce(wide(a[i], b[i], |x, y| vmull_p64(x, y)), |x, y| vmull_p64(x, y));
            }
        }

        #[target_feature(enable = "neon,aes")]
        pub unsafe fn dot(a: &[F], b: &[F]) -> F {
            let mut acc = (0u128, 0u128);
            for (x, y) in a.iter().zip(b) {
                let p = wide(*x, *y, |x, y| vmull_p64(x, y));
                acc = (acc.0 ^ p.0, acc.1 ^ p.1);
            }
            reduce(acc, |x, y| vmull_p64(x, y))
        }

        #[target_feature(enable = "neon,aes")]
        pub unsafe fn mul_one(a: &F, b: &F) -> F {
            reduce(wide(*a, *b, |x, y| vmull_p64(x, y)), |x, y| vmull_p64(x, y))
        }
    }

    fn portable_mul_slice(a: &[F], b: &[F], out: &mut [F]) {
        for i in 0..out.len() {
            out[i] = mul_reference(a[i], b[i]);
        }
    }

    fn portable_mul_one(a: &F, b: &F) -> F {
        mul_reference(*a, *b)
    }

    /// The widest kernels this CPU runs.
    pub fn kernels() -> Kernels {
        #[cfg(target_arch = "x86_64")]
        {
            let pclmul = std::arch::is_x86_feature_detected!("pclmulqdq");
            let vpclmul = std::arch::is_x86_feature_detected!("vpclmulqdq");
            if vpclmul && std::arch::is_x86_feature_detected!("avx512f") {
                return Kernels { name: "4 per zmm", mul_slice: zmm::mul_slice, dot: zmm::dot, mul_one: mul_one_x86 };
            }
            if vpclmul && std::arch::is_x86_feature_detected!("avx2") {
                return Kernels { name: "2 per ymm", mul_slice: ymm::mul_slice, dot: ymm::dot, mul_one: mul_one_x86 };
            }
            if pclmul {
                return Kernels { name: "1 per xmm", mul_slice: xmm::mul_slice, dot: xmm::dot, mul_one: mul_one_x86 };
            }
        }
        #[cfg(target_arch = "aarch64")]
        if std::arch::is_aarch64_feature_detected!("aes") {
            return Kernels { name: "pmull", mul_slice: pmull::mul_slice, dot: pmull::dot, mul_one: pmull::mul_one };
        }
        Kernels { name: "portable", mul_slice: portable_mul_slice, dot: dot_reference, mul_one: portable_mul_one }
    }
}

/// Nanoseconds per operation of `pass`, which performs `ops` of them.
fn time(ops: usize, mut pass: impl FnMut()) -> f64 {
    let mut reps = 1usize;
    loop {
        let start = Instant::now();
        for _ in 0..reps {
            pass();
        }
        if start.elapsed().as_millis() >= 20 {
            break;
        }
        reps *= 2;
    }
    let mut best = f64::INFINITY;
    for _ in 0..9 {
        let start = Instant::now();
        for _ in 0..reps {
            pass();
        }
        best = best.min(start.elapsed().as_nanos() as f64 / (reps * ops) as f64);
    }
    best
}

struct Report {
    filter: Option<String>,
    rows: Vec<(&'static str, f64)>,
}

impl Report {
    fn row(&mut self, name: &'static str, ops: usize, pass: impl FnMut()) {
        if self.filter.as_ref().is_some_and(|f| !name.contains(f.as_str())) {
            return;
        }
        let ns = time(ops, pass);
        println!("{name:<44} {ns:9.2} ns");
        self.rows.push((name, ns));
    }

    fn get(&self, name: &str) -> Option<f64> {
        self.rows.iter().find(|(n, _)| *n == name).map(|(_, ns)| *ns)
    }

    fn ratio(&self, what: &str, num: &str, den: &str) {
        if let (Some(a), Some(b)) = (self.get(num), self.get(den)) {
            println!("{what:<44} {:9.2} x", a / b);
        }
    }
}

#[test]
#[ignore = "a measurement: run with --ignored --nocapture on a quiet core"]
fn kernel_bench() {
    let mut rng = SplitMix64::new(0x6b65726e);
    let ext = |rng: &mut SplitMix64| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
    let ea: Vec<BinExt> = (0..N).map(|_| ext(&mut rng)).collect();
    let eb: Vec<BinExt> = (0..N).map(|_| ext(&mut rng)).collect();
    let mut eo = vec![BinExt::ZERO; N];
    let ga: Vec<GF2_64> = (0..N).map(|_| GF2_64(rng.next_u64())).collect();
    let gb: Vec<GF2_64> = (0..N).map(|_| GF2_64(rng.next_u64())).collect();
    let mut go = vec![GF2_64::ZERO; N];
    let mut wide = vec![0u128; N];
    let fa: Vec<f128::F> = (0..N).map(|_| [rng.next_u64(), rng.next_u64()]).collect();
    let fb: Vec<f128::F> = (0..N).map(|_| [rng.next_u64(), rng.next_u64()]).collect();
    let mut fo = vec![[0u64; 2]; N];
    let s = ext(&mut rng);

    let k = f128::kernels();
    // The `GF(2^128)` kernels against the table-free reference, and the reference against the field
    // laws a wrong reduction breaks: `x^127 * x = x^7 + x^2 + x + 1`, and associativity.
    assert_eq!(f128::mul_reference([0, 1 << 63], [2, 0]), [0x87, 0]);
    for i in 0..N - 2 {
        let (a, b, c) = (fa[i], fb[i], fa[i + 1]);
        assert_eq!(f128::mul_reference(f128::mul_reference(a, b), c), f128::mul_reference(a, f128::mul_reference(b, c)));
    }
    // SAFETY: `kernels` detected the features of the kernels it returns.
    unsafe {
        (k.mul_slice)(&fa, &fb, &mut fo);
        for i in 0..N {
            assert_eq!(fo[i], f128::mul_reference(fa[i], fb[i]), "GF(2^128) slice kernel, element {i}");
            assert_eq!((k.mul_one)(&fa[i], &fb[i]), fo[i], "GF(2^128) single product, element {i}");
        }
        assert_eq!((k.dot)(&fa, &fb), f128::dot_reference(&fa, &fb), "GF(2^128) inner product");
    }

    println!(
        "arch {}, tier {} of {:?} (DSIG_CLMUL chooses), GF(2^128) reference {}",
        std::env::consts::ARCH,
        clmul_tier(),
        clmul_tiers(),
        k.name
    );
    let mut r = Report { filter: std::env::var("KERNEL_BENCH").ok(), rows: Vec::new() };

    r.row("clmul 64x64, each", N, || {
        let (a, b) = (black_box(&ga), black_box(&gb));
        for i in 0..N {
            wide[i] = clmul_u64(a[i].0, b[i].0);
        }
        black_box(&mut wide);
    });
    r.row("GF(2^64) a*b, each", N, || {
        let (a, b) = (black_box(&ga), black_box(&gb));
        for i in 0..N {
            go[i] = a[i] * b[i];
        }
        black_box(&mut go);
    });
    r.row("GF(2^64) dst += s*src, slice", N, || {
        gf64_mul_add_slice(black_box(&mut go), black_box(&ga), gb[0]);
    });

    r.row("GF(2^128) a*b, each (behind a call)", N, || {
        let (a, b) = (black_box(&fa), black_box(&fb));
        for i in 0..N {
            // SAFETY: as above.
            fo[i] = unsafe { (k.mul_one)(&a[i], &b[i]) };
        }
        black_box(&mut fo);
    });
    r.row("GF(2^128) a*b, slice", N, || {
        // SAFETY: as above.
        unsafe { (k.mul_slice)(black_box(&fa), black_box(&fb), &mut fo) };
        black_box(&mut fo);
    });
    r.row("GF(2^128) sum a*b, slice", N, || {
        // SAFETY: as above.
        black_box(unsafe { (k.dot)(black_box(&fa), black_box(&fb)) });
    });

    r.row("GF(2^320) a*b, each", N, || {
        let (a, b) = (black_box(&ea), black_box(&eb));
        for i in 0..N {
            eo[i] = a[i] * b[i];
        }
        black_box(&mut eo);
    });
    r.row("GF(2^320) x = x*b, chained", N, || {
        let b = black_box(&eb);
        let mut x = ea[0];
        for y in b {
            x = x * *y;
        }
        black_box(x);
    });
    r.row("GF(2^320) acc += a*b, each", N, || {
        let (a, b) = (black_box(&ea), black_box(&eb));
        let mut acc = BinExt::ZERO;
        for i in 0..N {
            acc += a[i] * b[i];
        }
        black_box(acc);
    });
    r.row("GF(2^320) a*b, slice", N, || {
        mul_slice(black_box(&ea), black_box(&eb), &mut eo);
        black_box(&mut eo);
    });
    r.row("GF(2^320) s*b, slice", N, || {
        scale_slice(s, black_box(&eb), &mut eo);
        black_box(&mut eo);
    });
    r.row("GF(2^320) dst += s*b, slice", N, || {
        mul_add_slice(s, black_box(&eb), &mut eo);
        black_box(&mut eo);
    });
    r.row("GF(2^320) sum a*b, slice", N, || {
        black_box(dot(black_box(&ea), black_box(&eb)));
    });
    r.row("GF(2^320) a^2, each", N, || {
        let a = black_box(&ea);
        for i in 0..N {
            eo[i] = a[i].square();
        }
        black_box(&mut eo);
    });
    r.row("GF(2^320) fold pairs, slice", N / 2, || {
        fold_slice(black_box(&ea), s, &mut eo[..N / 2]);
        black_box(&mut eo);
    });

    r.row("GF(2^320) a*g, g in GF(2^64), each", N, || {
        let (a, g) = (black_box(&ea), black_box(&ga));
        for i in 0..N {
            eo[i] = a[i].mul_gf64(g[i]);
        }
        black_box(&mut eo);
    });
    r.row("GF(2^320) dst += s*g, slice", N, || {
        mul_gf64_add_slice(s, black_box(&ga), &mut eo);
        black_box(&mut eo);
    });
    r.row("GF(2^320) sum a*g, slice", N, || {
        black_box(dot_gf64(black_box(&ea), black_box(&ga)));
    });
    r.row("GF(2^320) fold GF(2^64) pairs, slice", N / 2, || {
        fold_gf64_slice(black_box(&ga), s, &mut eo[..N / 2]);
        black_box(&mut eo);
    });

    // A packed bit table against the equality weights of 12 challenges: per committed bit.
    let words: Vec<u64> = (0..1usize << 12).map(|_| rng.next_u64()).collect();
    let z_hi: Vec<BinExt> = (0..12).map(|_| ext(&mut rng)).collect();
    r.row("bit * GF(2^320) weight, 64 lane sums, per bit", 64 << 12, || {
        black_box(lane_evals(words.len(), |y| black_box(&words)[y], &z_hi));
    });

    println!();
    r.ratio("320 over 128: a*b, slice", "GF(2^320) a*b, slice", "GF(2^128) a*b, slice");
    r.ratio("320 over 128: sum a*b, slice", "GF(2^320) sum a*b, slice", "GF(2^128) sum a*b, slice");
    r.ratio("320 over 128: a*b, each", "GF(2^320) a*b, each", "GF(2^128) a*b, each (behind a call)");
    r.ratio("each over slice: GF(2^320) a*b", "GF(2^320) a*b, each", "GF(2^320) a*b, slice");
    r.ratio("each over slice: GF(2^320) a*g", "GF(2^320) a*g, g in GF(2^64), each", "GF(2^320) dst += s*g, slice");
    r.ratio("a*g over a*b, slice", "GF(2^320) dst += s*g, slice", "GF(2^320) dst += s*b, slice");
}
