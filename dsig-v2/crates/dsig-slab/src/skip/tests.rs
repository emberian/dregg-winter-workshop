use super::*;
use crate::hidden::{Algebra, Plain, verify_rounds};
use dsig_binfield::BinTranscript;
use dsig_field::rng::SplitMix64;

fn ext(rng: &mut SplitMix64) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64::new(rng.next_u64())))
}

/// Words of rows of every kind the kernel treats apart: dense, sparse, zero, one bit, all ones.
fn rows(rng: &mut SplitMix64, n: usize) -> Vec<u64> {
    (0..n)
        .map(|x| match rng.next_u64() % 8 {
            0 => 0,
            1 => 1u64 << (rng.next_u64() % 64),
            2 => u64::MAX,
            3 => rng.next_u64() & rng.next_u64() & rng.next_u64(),
            _ => rng.next_u64() ^ (x as u64),
        })
        .collect()
}

#[test]
fn the_emitted_parameters_load_and_changed_ones_do_not() {
    let d = domain();
    assert_eq!(d.unit[0], BinExt::ONE);
    let mut bad = PARAMS.to_vec();
    bad[12] ^= 1;
    assert!(SkipDomain::from_params(&bad).is_none(), "theta is checked against the AES polynomial");
    let mut bad = PARAMS.to_vec();
    bad[20] ^= 1;
    assert!(SkipDomain::from_params(&bad).is_none(), "a pinned coordinate is checked against its generator");
    let mut bad = PARAMS.to_vec();
    bad[8] = 64;
    assert!(SkipDomain::from_params(&bad).is_none(), "the row width is bound");
    let mut bad = PARAMS.to_vec();
    bad[4] = 1;
    assert!(SkipDomain::from_params(&bad).is_none(), "the version is bound");
    let mut bad = PARAMS.to_vec();
    bad[21] ^= 1;
    assert!(SkipDomain::from_params(&bad).is_none(), "a pinned coordinate is checked against its generator");
    assert!(SkipDomain::from_params(&PARAMS[..PARAMS.len() - 1]).is_none());
}

/// `iota` carries the AES field's product to the product of `GF(2^64)`.
#[test]
fn the_byte_embedding_is_multiplicative() {
    let d = domain();
    for a in 0..256usize {
        for b in [1usize, 2, 3, 0x1b, 0x53, 0x80, 0xff, (a * 7 + 1) & 0xff] {
            let prod = gf8_mul(a as u8, b as u8) as usize;
            assert_eq!(GF2_64::new(d.iota[a]) * GF2_64::new(d.iota[b]), GF2_64::new(d.iota[prod]));
            assert_eq!(d.iota[a] ^ d.iota[b], d.iota[a ^ b]);
        }
    }
}

/// The table extension of a row is the interpolating polynomial's values on the coset, and the
/// weights of a point interpolate.
#[test]
fn the_extension_table_is_the_interpolation() {
    let d = domain();
    let mut rng = SplitMix64::new(11);
    let coset: Vec<[BinExt; BITS]> = (0..BITS).map(|i| d.bit_weights(d.point(BITS + i))).collect();
    let mut cases = vec![[0u64, 0], [1, 0], [0, 1], [1 << 63, 0], [0, 1 << 63], [u64::MAX, u64::MAX], [0xff, 0xff00], [0x8000_0000_0000_0001, 3]];
    cases.extend((0..BITS).map(|j| if j < 64 { [1u64 << j, 0] } else { [0, 1u64 << (j - 64)] }));
    cases.extend((0..200).map(|_| [rng.next_u64(), rng.next_u64()]));
    for p in cases {
        let bytes = d.extend(&p);
        for i in 0..BITS {
            let by_def = (0..BITS).filter(|j| (p[j / 64] >> (j % 64)) & 1 == 1).fold(BinExt::ZERO, |acc, j| acc ^ coset[i][j]);
            assert_eq!(BinExt::from_gf64(GF2_64::new(d.iota[bytes[i] as usize])), by_def, "row {p:x?} point {i}");
        }
    }
    // The weights at a point of the domain select it; at any point they sum to one and
    // interpolate a polynomial of degree below their count.
    for j in [0usize, 5, 63, 64, 127] {
        let w = d.bit_weights(d.point(j));
        assert!((0..BITS).all(|k| w[k] == if k == j { BinExt::ONE } else { BinExt::ZERO }));
    }
    for n in [BITS, 2 * BITS] {
        let coeffs: Vec<BinExt> = (0..n).map(|_| ext(&mut rng)).collect();
        let eval = |z: BinExt| coeffs.iter().rev().fold(BinExt::ZERO, |acc, &c| acc * z + c);
        let z = ext(&mut rng);
        let mut w = vec![BinExt::ZERO; n];
        d.lagrange_into(n, z, &mut w);
        assert_eq!(w.iter().fold(BinExt::ZERO, |acc, &x| acc ^ x), BinExt::ONE);
        let interpolated = (0..n).fold(BinExt::ZERO, |acc, j| acc ^ (w[j] * eval(d.point(j))));
        assert_eq!(interpolated, eval(z), "{n} points");
    }
}

fn tau_of(d: &SkipDomain, v: usize, rng: &mut SplitMix64) -> Vec<BinExt> {
    let drawn: Vec<BinExt> = (0..v - v.min(PINNED)).map(|_| ext(rng)).collect();
    d.tau(v, &drawn)
}

/// The kernel's sums are the definition's, for every size from one row up, and the portable
/// block is the vector one.
#[test]
fn the_kernel_computes_the_weighted_products() {
    let d = domain();
    let mut rng = SplitMix64::new(5);
    for v in 0..=11usize {
        let tau = tau_of(d, v, &mut rng);
        let (a, b) = (rows(&mut rng, WORDS << v), rows(&mut rng, WORDS << v));
        let c: Vec<u64> = a.iter().zip(&b).map(|(x, y)| x & y).collect();
        assert_eq!(d.products(&tau, &a, &b), d.products_by_definition(&tau, &a, &b, &c), "{v} row variables");
    }
    for n in [1usize, 7, 8, 9, 64, 65, 200, 256] {
        let (a, b) = (rows(&mut rng, WORDS * n), rows(&mut rng, WORDS * n));
        let (mut x, mut y) = ([BinExt::ZERO; BITS], [BinExt::ZERO; BITS]);
        d.block(&a, &b, &mut x);
        d.block_portable(&a, &b, &mut y);
        assert_eq!(x, y, "{n} rows");
    }
}

/// One run of the reduction on regions of the given row variables with `C = A & B`; `change`
/// flips one bit of region 0's `A` where `B` is set; `zero` sets that drawn coordinate of `tau` to
/// zero (the prover then runs those rounds one at a time). Returns whether the receiver's checks
/// hold, written out here as `ArxC.receive` makes them (`Dsig.Compiler.ArxSkipSound`'s `qAt` and
/// `finCheck`): `Q(lambda)` from the sent values and the point weights on `Lambda`, the row rounds
/// of degree three, and `reduced + sum_m eq(tau, r) alpha^m prod_{q >= v_m} (1 + r_q)
/// (A_m B_m + C_m) = 0` on the sent finals.
fn run(vars: &[usize], seed: u64, change: bool, zero: Option<usize>) -> bool {
    let d = domain();
    let mut rng = SplitMix64::new(seed);
    let mut tau = tau_of(d, vars[0], &mut rng);
    if let Some(q) = zero {
        assert!(q >= PINNED.min(vars[0]), "a drawn coordinate");
        tau[q] = BinExt::ZERO;
    }
    let alpha = ext(&mut rng);
    let mut regions = Vec::new();
    let mut tables = Vec::new();
    for (m, &v) in vars.iter().enumerate() {
        let (mut a, b) = (rows(&mut rng, WORDS << v), rows(&mut rng, WORDS << v));
        let c: Vec<u64> = a.iter().zip(&b).map(|(x, y)| x & y).collect();
        if change && m == 0 {
            // A bit of A where B is set, so the row's product changes.
            let x = (0..a.len()).find(|&x| b[x] != 0).expect("a row with a set bit");
            a[x] ^= 1 << b[x].trailing_zeros();
        }
        tables.push((a.clone(), b.clone(), c));
        regions.push(SkipRegion { a: dsig_field::arena::copied(&a), b: dsig_field::arena::copied(&b) });
    }
    let mut tp = BinTranscript::new(b"skip-test");
    let mut tx = Tx::plain(&mut tp);
    let (proof, out) = prove(&tau, alpha, regions, b"skip", b"rows", &mut tx);
    let finals: Vec<Vec<BinExt>> = out.finals.iter().map(|f| tx.send(b"finals", f)).collect();

    let mut tv = BinTranscript::new(b"skip-test");
    let mut alg = Plain;
    assert_eq!(proof.skip.len(), BITS);
    let sent = alg.recv(&mut tv, b"skip", &proof.skip);
    let lambda = tv.challenge_ext();
    let q_at_lambda = dot(&sent, &d.point_weights(lambda)[BITS..]);
    let Some((point, reduced)) = verify_rounds(&mut alg, &mut tv, b"rows", q_at_lambda, &proof.rows, vars[0], 3)
    else {
        return false;
    };
    assert_eq!((lambda, &point), (out.lambda, &out.point));
    let eq_tau = dsig_binfield::poly::eq_eval(&tau, &point);
    let mut power = BinExt::ONE;
    let mut sum = reduced;
    for (f, &v) in finals.iter().zip(vars) {
        let f = alg.recv(&mut tv, b"finals", f);
        let zero_ext = point[v..].iter().fold(BinExt::ONE, |acc, &r| acc * (BinExt::ONE + r));
        sum += eq_tau * power * zero_ext * ((f[0] * f[1]) + f[2]);
        power *= alpha;
    }
    let rows_ok = sum == BinExt::ZERO;
    // The finals are the tables' extensions at (lambda, point).
    let bitw = d.bit_weights(lambda);
    let at = |p: [u64; 2]| (0..BITS).filter(|j| (p[j / 64] >> (j % 64)) & 1 == 1).fold(BinExt::ZERO, |acc, j| acc ^ bitw[j]);
    let row = |t: &[u64], x: usize| [t[WORDS * x], t[WORDS * x + 1]];
    let mut finals_ok = true;
    for (m, (a, b, c)) in tables.iter().enumerate() {
        let eq = eq_table(&point[..vars[m]]);
        let ext_at = |t: &[u64]| (0..eq.len()).fold(BinExt::ZERO, |acc, x| acc ^ (eq[x] * at(row(t, x))));
        finals_ok &= finals[m] == [ext_at(a), ext_at(b), ext_at(c)];
    }
    rows_ok && finals_ok
}

#[test]
fn the_reduction_accepts_rows_that_satisfy_the_relation() {
    for (seed, vars) in [
        (1, vec![0]),
        (2, vec![1]),
        (3, vec![5]),
        (4, vec![9]),
        (5, vec![12]),
        (6, vec![10, 9, 3]),
        (7, vec![9, 9]),
        (8, vec![4, 0]),
        (9, vec![13, 2, 1, 0]),
        (10, vec![2]),
        (11, vec![3]),
        (12, vec![4]),
        (13, vec![6, 5, 4]),
        (14, vec![7, 7, 6]),
        (15, vec![8, 3, 2]),
    ] {
        assert!(run(&vars, seed, false, None), "regions {vars:?}");
    }
    // A drawn coordinate of zero: a round whose `t1` the claim does not give.
    for (seed, vars, q) in [(21, vec![12], 8), (22, vec![11, 10], 9), (23, vec![13, 5], 12)] {
        assert!(run(&vars, seed, false, Some(q)), "regions {vars:?}, zero at {q}");
    }
}

#[test]
fn a_row_whose_product_differs_from_its_c_side_is_not_accepted() {
    for (seed, vars) in [(11, vec![0]), (12, vec![5]), (13, vec![9]), (14, vec![10, 9, 3]), (15, vec![12, 4])] {
        assert!(!run(&vars, seed, true, None), "regions {vars:?}");
    }
}

/// Timing of the kernel alone, per row. `cargo test -p dsig-slab --lib skip::tests::kernel_time -- --ignored --nocapture`
#[test]
#[ignore = "measurement"]
fn kernel_time() {
    let d = domain();
    let mut rng = SplitMix64::new(3);
    let v = 20usize;
    let tau = tau_of(d, v, &mut rng);
    let a: Vec<u64> = (0..WORDS << v).map(|_| rng.next_u64()).collect();
    let b: Vec<u64> = (0..WORDS << v).map(|_| rng.next_u64()).collect();
    for _ in 0..3 {
        let t = std::time::Instant::now();
        let out = d.products(&tau, &a, &b);
        let s = t.elapsed().as_secs_f64();
        println!("skip kernel: 2^{v} rows in {:.1} ms, {:.2} ns per row, threads {} ({:?})", s * 1e3, s / (1u64 << v) as f64 * 1e9, par::threads(), out[0].0[0]);
    }
}

/// Inside a GPU scope the regions of at least `SKIP_GPU_MIN_ROWS` rows take their products on the
/// coset and their row rounds from the device (the rounds one at a time, the tables back on the
/// host at `ZEROCHECK_CPU_TAIL_ROWS`, a zero drawn coordinate sending them back at once): every
/// message, the point and the finals are the CPU prover's.
#[cfg(feature = "vulkan")]
#[test]
fn the_gpu_prover_sends_the_cpu_messages() {
    use crate::gpu::{GpuService, SKIP_GPU_MIN_ROWS, try_with_gpu};
    let service = GpuService::start().expect("a Vulkan device for the GPU prover");
    let d = domain();
    let big = SKIP_GPU_MIN_ROWS.trailing_zeros() as usize;
    for (seed, vars, zero) in [(41u64, vec![big + 1, big, 9], None), (42, vec![19, big], Some(PINNED)), (43, vec![big], Some(big - 3))] {
        let mut rng = SplitMix64::new(seed);
        let mut tau = tau_of(d, vars[0], &mut rng);
        if let Some(q) = zero {
            tau[q] = BinExt::ZERO;
        }
        let alpha = ext(&mut rng);
        let words: Vec<(Vec<u64>, Vec<u64>)> = vars.iter().map(|&v| (rows(&mut rng, WORDS << v), rows(&mut rng, WORDS << v))).collect();
        let regions = || -> Vec<SkipRegion> {
            words.iter().map(|(a, b)| SkipRegion { a: dsig_field::arena::copied(a), b: dsig_field::arena::copied(b) }).collect()
        };
        let prove_once = |regions: Vec<SkipRegion>| {
            let mut tp = BinTranscript::new(b"skip-gpu-test");
            let mut tx = Tx::plain(&mut tp);
            let (proof, out) = prove(&tau, alpha, regions, b"skip", b"rows", &mut tx);
            (proof, out.lambda, out.point, out.finals, tp.challenge_ext())
        };
        let cpu = prove_once(regions());
        let (gpu, stats) = try_with_gpu(&service.client(), || prove_once(regions())).expect("a GPU scope");
        let on_gpu = vars.iter().filter(|&&v| v >= big).count();
        assert_eq!(stats.skip_regions, on_gpu, "seed {seed}: regions on the GPU");
        assert!(cpu == gpu, "seed {seed} vars {vars:?}: the GPU prover's messages, point and finals are the CPU prover's");
    }
}

/// Wall time of the whole skip zerocheck on one region of 2^20 rows, CPU and in a GPU scope, and
/// the scope's kernel times (`DSIG_SLAB_TRACE=1` adds the phases).
/// `cargo test -p dsig-slab --features vulkan --lib skip::tests::gpu_time -- --ignored --nocapture`
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "measurement"]
fn gpu_time() {
    use crate::gpu::{GpuService, try_with_gpu};
    let service = GpuService::start().expect("a Vulkan device for the GPU prover");
    let d = domain();
    let mut rng = SplitMix64::new(5);
    let v = 20usize;
    let tau = tau_of(d, v, &mut rng);
    let alpha = ext(&mut rng);
    let (a, b) = (rows(&mut rng, WORDS << v), rows(&mut rng, WORDS << v));
    let prove_once = || {
        let regions = vec![SkipRegion { a: dsig_field::arena::copied(&a), b: dsig_field::arena::copied(&b) }];
        let mut tp = BinTranscript::new(b"skip-gpu-time");
        let mut tx = Tx::plain(&mut tp);
        prove(&tau, alpha, regions, b"skip", b"rows", &mut tx).0
    };
    for _ in 0..3 {
        let t = std::time::Instant::now();
        let cpu = prove_once();
        let cpu_ms = t.elapsed().as_secs_f64() * 1e3;
        let t = std::time::Instant::now();
        let (gpu, stats) = try_with_gpu(&service.client(), prove_once).expect("a GPU scope");
        let gpu_ms = t.elapsed().as_secs_f64() * 1e3;
        assert!(cpu == gpu, "the GPU prover's messages are the CPU prover's");
        println!(
            "skip zerocheck 2^{v} rows: CPU {cpu_ms:.1} ms, GPU scope {gpu_ms:.1} ms (products kernel {:.2} ms, row-round kernels {:.2} ms), threads {}",
            stats.skip_gpu_kernel_ms,
            stats.zerocheck_gpu_kernel_ms,
            par::threads()
        );
    }
}
