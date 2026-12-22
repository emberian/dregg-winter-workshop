// SPDX-License-Identifier: AGPL-3.0-or-later
//! The slab kernels written for both challenge fields (`shaders/include/bx_width.glsl`) at
//! `GF(2^320)` and `GF(2^192)`, each against the host: a dense session on words, a zerocheck
//! region's rounds, the lookup row sum-check and the lane fold.
//!
//! Without a Vulkan device with subgroup-32 compute every test skips, unless
//! `DSIG_VULKAN_REQUIRE_GPU` is set.

use dsig_binfield::poly::{WordBitMap, eq_table, fold};
use dsig_binfield::{BinExt, BinExt192, ChallengeField, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::pointer_link::GpuPointerLinkRowSumcheck;
use dsig_vulkan::sumcheck::GpuDenseSumcheck;
use dsig_vulkan::wiring::BlockWords;
use dsig_vulkan::zerocheck::GpuZerocheck;

fn gpu(test: &str) -> Option<Device> {
    match Device::open() {
        Ok(dev) if dev.info().has_subgroup_size_control_32 => Some(dev),
        other => {
            assert!(std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none(), "{test}: a GPU is required");
            eprintln!("{test}: skipped ({})", other.err().map_or("no subgroup-32 compute".to_string(), |e| e.to_string()));
            None
        }
    }
}

fn ext<E: ChallengeField>(rng: &mut SplitMix64) -> E {
    let limbs: Vec<GF2_64> = (0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect();
    E::from_words(&limbs)
}

fn word(rng: &mut SplitMix64, i: usize) -> u64 {
    match i % 7 {
        0 => 0,
        1 => u64::MAX,
        2 => 1 << (i % 64),
        _ => rng.next_u64(),
    }
}

fn dense_on_words<E: ChallengeField>(dev: &Device) {
    let mut rng = SplitMix64::new(0xd3_05e0 ^ E::WORDS as u64);
    for (log_n, thresh) in [(6usize, 4usize), (13, 1024), (17, 1024)] {
        let n = 1usize << log_n;
        let eq6: [E; 64] = core::array::from_fn(|_| ext(&mut rng));
        let w: Vec<E> = (0..n).map(|_| ext(&mut rng)).collect();
        let words: Vec<u64> = (0..n).map(|i| word(&mut rng, i)).collect();
        let map = WordBitMap::new(&eq6);
        let (mut w_cpu, mut m_cpu): (Vec<E>, Vec<E>) = (w.clone(), words.iter().map(|&x| map.eval(x)).collect());
        let mut session = GpuDenseSumcheck::start_c02_on_words_with_threshold(dev, &w, &words, &eq6, thresh).unwrap();
        for round in 0..log_n {
            let [c0, _, c2] = session.round_pair_products().unwrap();
            assert_eq!([c0, c2], dsig_binfield::ext::pair_products_c02(&w_cpu, &m_cpu), "{} words: log_n={log_n} round={round}", E::WORDS);
            let r: E = ext(&mut rng);
            session.bind_checked(r).unwrap();
            w_cpu = fold(&w_cpu, r);
            m_cpu = fold(&m_cpu, r);
        }
        assert_eq!(session.final_wm(), Some((w_cpu[0], m_cpu[0])), "{} words: final log_n={log_n}", E::WORDS);
    }
}

fn zerocheck_rounds<E: ChallengeField>(dev: &Device) {
    let mut rng = SplitMix64::new(0x2e40 ^ E::WORDS as u64);
    let sums = |t: &[Vec<E>; 3], tau: &[E]| -> ([E; 2], Vec<E>, Vec<E>) {
        let k = tau.len().min(12);
        let (lo, hi) = (eq_table(&tau[..k]), eq_table(&tau[k..]));
        let mut out = [E::ZERO; 2];
        for p in 0..t[0].len() / 2 {
            let e = lo[p % lo.len()] * hi[p / lo.len()];
            let c0 = t[2].get(2 * p).copied().unwrap_or(E::ZERO);
            out[0] += e * (t[0][2 * p] * t[1][2 * p] + c0);
            out[1] += e * ((t[0][2 * p] + t[0][2 * p + 1]) * (t[1][2 * p] + t[1][2 * p + 1]));
        }
        (out, lo, hi)
    };
    for (vars, with_c) in [(7usize, true), (11, false), (15, true), (18, true)] {
        let n = 1usize << vars;
        let eq6: [E; 64] = core::array::from_fn(|_| ext(&mut rng));
        let a: Vec<u64> = (0..n).map(|i| word(&mut rng, i)).collect();
        let b: Vec<u64> = (0..n).map(|i| word(&mut rng, i + 3)).collect();
        let c: Vec<u64> = if with_c { (0..n).map(|i| word(&mut rng, i + 5)).collect() } else { Vec::new() };
        let map = WordBitMap::new(&eq6);
        let mut t: [Vec<E>; 3] = [&a, &b, &c].map(|w| w.iter().map(|&x| map.eval(x)).collect());
        let tau: Vec<E> = (0..vars).map(|_| ext(&mut rng)).collect();
        let mut z = GpuZerocheck::start_words(dev, &a, &b, &c, &eq6).unwrap();
        let (want, lo, hi) = sums(&t, &tau[1..]);
        assert_eq!(z.sums(&lo, &hi).unwrap(), want, "{} words: vars={vars} first sums", E::WORDS);
        for round in 0..vars - 2 {
            let r: E = ext(&mut rng);
            for side in t.iter_mut().filter(|x| !x.is_empty()) {
                *side = fold(side, r);
            }
            let has_next = t[0].len() >= 4;
            let (want, lo, hi) = sums(&t, &tau[round + 2..]);
            let got = z.bind(r, has_next.then_some((&lo[..], &hi[..]))).unwrap();
            if has_next {
                assert_eq!(got, Some(want), "{} words: vars={vars} round={round}", E::WORDS);
            }
        }
        assert_eq!(z.download().unwrap(), t, "{} words: vars={vars} tables", E::WORDS);
    }
}

fn pointer_link_rows<E: ChallengeField>(dev: &Device) {
    let mut rng = SplitMix64::new(0x504c ^ E::WORDS as u64);
    for &(vars, d, en_all_one, zero_tau_round) in &[(12usize, 1usize, true, false), (12, 1, false, true), (13, 2, false, false), (14, 3, false, true)] {
        let rows = 1usize << vars;
        let mut tau: Vec<E> = (0..vars).map(|_| ext(&mut rng)).collect();
        if zero_tau_round {
            tau[1] = E::ZERO;
        }
        let rs: Vec<E> = (0..vars).map(|_| ext(&mut rng)).collect();
        let mut v: Vec<E> = (0..rows).map(|_| ext(&mut rng)).collect();
        let mut ch: Vec<Vec<E>> = (0..d).map(|_| (0..rows).map(|_| ext(&mut rng)).collect()).collect();
        let mut mi: Vec<Vec<E>> = (0..d).map(|_| (0..rows).map(|_| ext(&mut rng)).collect()).collect();
        let mut en: Vec<E> = if en_all_one { vec![E::ONE; rows] } else { (0..rows).map(|i| if i % 3 == 0 { E::ZERO } else { ext(&mut rng) }).collect() };
        let mut sess = GpuPointerLinkRowSumcheck::start_with_threshold(dev, &v, &ch, &mi, if en_all_one { None } else { Some(&en) }, &tau[1..], 512).unwrap();
        let at = |x0: E, x1: E, u: usize| match u {
            0 => x0,
            1 => x1,
            _ => x0 + (x0 + x1).mul_node(u as u64),
        };
        let mut round = 0usize;
        let tail = loop {
            let need_u1 = round == 0 || tau[round] == E::ZERO;
            let (gpu_e, gpu_m) = sess.take_round_eval();
            let eq = eq_table(&tau[round + 1..]);
            let pairs = v.len() / 2;
            for i in 0..d {
                let mut want = [E::ZERO; 3];
                for j in 0..pairs {
                    let (c0, c1, m0, m1) = (ch[i][2 * j], ch[i][2 * j + 1], mi[i][2 * j], mi[i][2 * j + 1]);
                    want[0] += eq[j] * c0 * m0;
                    want[1] += eq[j] * c1 * m1;
                    want[2] += eq[j] * (c0 + c1) * (m0 + m1);
                }
                assert_eq!(gpu_m[i], want, "{} words: m_acc[{i}] vars={vars} d={d} round={round}", E::WORDS);
            }
            for u in 0..=d + 1 {
                if u == 1 && !need_u1 {
                    continue;
                }
                let mut want = E::ZERO;
                for j in 0..pairs {
                    let mut prod = E::ONE;
                    for c in &ch {
                        prod *= at(c[2 * j], c[2 * j + 1], u);
                    }
                    want += eq[j] * at(en[2 * j], en[2 * j + 1], u) * (prod + at(v[2 * j], v[2 * j + 1], u));
                }
                assert_eq!(gpu_e[u], want, "{} words: e_acc[{u}] vars={vars} d={d} round={round}", E::WORDS);
            }
            let r = rs[round];
            v = fold(&v, r);
            en = fold(&en, r);
            ch.iter_mut().for_each(|c| *c = fold(c, r));
            mi.iter_mut().for_each(|m| *m = fold(m, r));
            let next_rest = if round + 2 <= vars { &tau[round + 2..] } else { &[] };
            let next_need_u1 = round + 1 < vars && tau[round + 1] == E::ZERO;
            round += 1;
            if let Some(tail) = sess.bind_and_advance(r, next_rest, next_need_u1).unwrap() {
                break tail;
            }
        };
        assert_eq!((tail.v_scaled, tail.chunks, tail.mirrors), (v.clone(), ch.clone(), mi.clone()), "{} words: tail vars={vars} d={d}", E::WORDS);
        if !en_all_one {
            assert_eq!(tail.en, Some(en.clone()), "{} words: en tail vars={vars}", E::WORDS);
        }
    }
}

fn lane_fold<E: ChallengeField>(dev: &Device) {
    let mut rng = SplitMix64::new(0xf01d ^ E::WORDS as u64);
    for (slot_words, n) in [(1usize, 1usize), (1, 64), (3, 65), (4, 200), (64, 129), (5, 1000)] {
        let words: Vec<u64> = (0..slot_words * n).map(|k| word(&mut rng, k)).collect();
        let eq: Vec<E> = (0..n).map(|_| ext(&mut rng)).collect();
        let mut want = vec![E::ZERO; 64 * slot_words];
        for (i, &e) in eq.iter().enumerate() {
            for (p, o) in want.iter_mut().enumerate() {
                if words[i * slot_words + p / 64] >> (p % 64) & 1 == 1 {
                    *o += e;
                }
            }
        }
        let (got, _) = dsig_vulkan::skip::fold_slots(dev, BlockWords::Host(&words), slot_words, &eq).unwrap();
        assert_eq!(got, want, "{} words: {n} blocks of {slot_words}", E::WORDS);
    }
}

#[test]
fn dense_sessions_on_words_have_the_cpu_messages_at_320() {
    let Some(dev) = gpu("dense_on_words") else { return };
    dense_on_words::<BinExt>(&dev);
}

#[test]
fn zerocheck_rounds_have_the_cpu_sums_at_320() {
    let Some(dev) = gpu("zerocheck_rounds") else { return };
    zerocheck_rounds::<BinExt>(&dev);
}

#[test]
fn lookup_row_rounds_have_the_cpu_evaluations_at_320() {
    let Some(dev) = gpu("lookup_rows") else { return };
    pointer_link_rows::<BinExt>(&dev);
}

#[test]
fn lane_folds_have_the_cpu_sums_at_both_fields() {
    let Some(dev) = gpu("lane_fold") else { return };
    lane_fold::<BinExt>(&dev);
    lane_fold::<BinExt192>(&dev);
}

// The windowed-table product kernels at GF(2^192). Every lane past the first `32 W + 24` of a
// dispatch of `W` workgroups loses its store on the RX 6750 XT (AMDVLK and RADV alike), so
// `dsig_slab::gpu::products_on_device` keeps these sessions on the host until these pass.

#[test]
fn dense_sessions_on_words_have_the_cpu_messages_at_192() {
    let Some(dev) = gpu("dense_on_words_192") else { return };
    dense_on_words::<BinExt192>(&dev);
}

#[test]
fn zerocheck_rounds_have_the_cpu_sums_at_192() {
    let Some(dev) = gpu("zerocheck_rounds_192") else { return };
    zerocheck_rounds::<BinExt192>(&dev);
}

#[test]
fn lookup_row_rounds_have_the_cpu_evaluations_at_192() {
    let Some(dev) = gpu("lookup_rows_192") else { return };
    pointer_link_rows::<BinExt192>(&dev);
}

#[test]
fn products_and_pair_products_have_the_cpu_values_at_320() {
    let Some(dev) = gpu("products") else { return };
    products::<BinExt>(&dev);
}

#[test]
fn products_and_pair_products_have_the_cpu_values_at_192() {
    let Some(dev) = gpu("products_192") else { return };
    products::<BinExt192>(&dev);
}

fn products<E: ChallengeField>(dev: &Device) {
    let mut rng = SplitMix64::new(13 ^ E::WORDS as u64);
    for n in [1usize, 31, 128, 1000, 4096] {
        let a: Vec<E> = (0..n).map(|_| ext(&mut rng)).collect();
        let b: Vec<E> = (0..n).map(|_| ext(&mut rng)).collect();
        let got = dev.binext_mul_batch(&a, &b).unwrap();
        let want: Vec<E> = a.iter().zip(&b).map(|(x, y)| *x * *y).collect();
        assert_eq!(got, want, "{} words, {n} products", E::WORDS);
        if n >= 2 && n % 2 == 0 {
            let mut sums = [E::ZERO; 3];
            for p in 0..n / 2 {
                let (w0, w1, m0, m1) = (a[2 * p], a[2 * p + 1], b[2 * p], b[2 * p + 1]);
                sums[0] += w0 * m0;
                sums[1] += w1 * m1;
                sums[2] += (w0 + w1) * (m0 + m1);
            }
            assert_eq!(dev.binext_pair_products(&a, &b).unwrap(), sums, "{} words, {n} entries' pair products", E::WORDS);
        }
    }
}
