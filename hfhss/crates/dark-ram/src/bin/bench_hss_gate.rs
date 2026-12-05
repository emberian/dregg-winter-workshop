//! Cost of the HSS gates of a garbled RAM from HSS: per homomorphic multiplication and per HGate, single
//! thread and multithreaded, with the protocol ideal (exact operation counts) and the physical floor (those
//! operations at this box's measured single-operation times).
//!
//! `bench_hss_gate [--n-log 12,14] [--paillier 2048,3072] [--reps R] [--key-bits K] [--skip-paillier]`
//!
//! Threads for the multithreaded rows come from rayon (`RAYON_NUM_THREADS`).

use dark_ram::hss::ahmac::AhmacPd;
use dark_ram::hss::bks::{Hss, MemShare, OpCount};
use dark_ram::hss::hgate::{eval_public, garble_public, Gate, PrivateCtx, Setup};
use dark_ram::hss::paillier::PaillierHss;
use dark_ram::hss::prf::LocalPrf;
use dark_ram::hss::ring::{sample_uniform, PublicPrg, Rns, SecretRng, P61, Q62A, Q62B};
use num_bigint::{BigUint, RandBigInt};
use rand::SeedableRng;
use rayon::prelude::*;
use std::hint::black_box;
use std::time::Instant;

fn time_per<F: FnMut()>(reps: usize, mut f: F) -> f64 {
    f();
    let t = Instant::now();
    for _ in 0..reps {
        f();
    }
    t.elapsed().as_secs_f64() / reps as f64
}

/// Throughput time per item for `batch` independent items run on the rayon pool.
fn time_par<F: Fn(usize) + Sync>(batch: usize, reps: usize, f: F) -> f64 {
    (0..batch).into_par_iter().for_each(&f);
    let t = Instant::now();
    for _ in 0..reps {
        (0..batch).into_par_iter().for_each(&f);
    }
    t.elapsed().as_secs_f64() / (reps * batch) as f64
}

/// This box's single-operation times at ring degree `n`.
struct Rates {
    ntt: f64,
    pmul: f64,
    prg_word: f64,
    round2: f64,
    round3: f64,
}

fn measure_rates(n: usize, reps: usize) -> Rates {
    let rns3 = Rns::new(n, &[P61, Q62A, Q62B]);
    let rns2 = Rns::new(n, &[P61, Q62A]);
    let mut rng = SecretRng::seed_from_u64(1);
    let mut a = sample_uniform(&mut rng, &rns3);
    let b = sample_uniform(&mut rng, &rns3);
    let ntt_one = &rns3.ntt[1];
    let fwd = time_per(reps * 8, || ntt_one.forward(black_box(&mut a[n..2 * n])));
    let inv = time_per(reps * 8, || ntt_one.inverse(black_box(&mut a[n..2 * n])));
    let mut acc = rns3.zero();
    let pm = time_per(reps * 8, || rns3.mul_acc(black_box(&mut acc), &a, &b)) / (3 * n) as f64;
    let prg = PublicPrg::new([7; 16]);
    let mut off = rns3.zero();
    let mut id = 0u64;
    let prg_word = time_per(reps * 8, || {
        id += 1;
        prg.fill(&rns3, id, 1, black_box(&mut off))
    }) / (3 * n) as f64;
    let mut out = vec![0u64; n];
    let round3 = time_per(reps * 8, || rns3.round_to_p(black_box(&a), &mut out)) / n as f64;
    let a2 = sample_uniform(&mut rng, &rns2);
    let round2 = time_per(reps * 8, || rns2.round_to_p(black_box(&a2), &mut out)) / n as f64;
    Rates { ntt: (fwd + inv) / 2.0, pmul: pm, prg_word, round2, round3 }
}

fn floor_of(c: &OpCount, r: &Rates) -> f64 {
    let round = if c.round_limbs == 3 { r.round3 } else { r.round2 };
    c.ntt as f64 * r.ntt + c.pmul as f64 * r.pmul + c.prg_words as f64 * r.prg_word + c.round_coeffs as f64 * round
}

fn us(x: f64) -> String {
    if x >= 1e-3 {
        format!("{:.3} ms", x * 1e3)
    } else {
        format!("{:.2} us", x * 1e6)
    }
}

fn ideal_str(c: &[&OpCount]) -> String {
    c.iter()
        .filter(|c| c.ntt + c.pmul > 0)
        .map(|c| format!("{} NTT + {} pmul + {} prg + {} round(L={})", c.ntt, c.pmul, c.prg_words, c.round_coeffs, c.round_limbs))
        .collect::<Vec<_>>()
        .join(" ; ")
}

struct Row {
    what: String,
    n: String,
    ideal: String,
    floor: f64,
    st: f64,
    mt: f64,
}

fn print_rows(rows: &[Row], threads: usize) {
    println!("| operation | size | protocol ideal (per party) | floor (1 thread) | measured 1 thread | measured {threads} threads (per item) | measured / floor |");
    println!("|---|---|---|---|---|---|---|");
    for r in rows {
        println!("| {} | {} | {} | {} | {} | {} | {:.2} |", r.what, r.n, r.ideal, us(r.floor), us(r.st), us(r.mt), r.st / r.floor);
    }
}

fn rlwe_rows(log_n: u32, reps: usize, key_bits: usize, threads: usize, rows: &mut Vec<Row>) {
    let n = 1usize << log_n;
    let rates = measure_rates(n, reps);
    println!(
        "rates N=2^{log_n}: NTT {} (61/62-bit, radix-2 Montgomery), pmul {:.2} ns/residue, prg {:.2} ns/word, round {:.2} ns/coeff (L=2), {:.2} ns/coeff (L=3)",
        us(rates.ntt),
        rates.pmul * 1e9,
        rates.prg_word * 1e9,
        rates.round2 * 1e9,
        rates.round3 * 1e9
    );
    let st = Setup::new(n, key_bits, 5);
    let batch = 4 * threads;
    let size = format!("N=2^{log_n}");

    // 1. BKS19 Mult(input, memory), one party.
    let hss: &Hss = &st.hss;
    let mut rng = SecretRng::seed_from_u64(9);
    let hsk = hss.secret(&st.sk.s);
    let mut x = vec![0i64; n];
    x[0] = 1;
    let ct = hss.encode_input(&hsk, &x, &mut rng);
    let (mg, _me) = hss.deal_memory(&hsk, &x, &mut rng);
    let c = hss.mul_count();
    let mut id = 0u64;
    let t1 = time_per(reps, || {
        id += 1;
        black_box(hss.mul(&ct, &mg, id));
    });
    let tm = time_par(batch, reps.max(2) / 2, |i| {
        black_box(hss.mul(&ct, &mg, 1 << 40 | i as u64));
    });
    rows.push(Row { what: "HSS Mult(input, memory) [BKS19, log q=123]".into(), n: size.clone(), ideal: ideal_str(&[&c]), floor: floor_of(&c, &rates), st: t1, mt: tm });

    // 2. aHMAC product, evaluator, including the two operand NTTs.
    let pd: &AhmacPd = &st.pd;
    let (_k1, t1v) = pd.auth(&st.sk, 1, &mut rng);
    let (_k2, t2v) = pd.auth(&st.sk, 1, &mut rng);
    let c = pd.mul_count(Some((1, 1))) + pd.to_ntt_count().times(2);
    let ta = time_per(reps, || {
        let (a, b) = (pd.to_ntt(&t1v), pd.to_ntt(&t2v));
        black_box(pd.eval_tag_mul(&a, &b, 1, 1, 7));
    });
    let tam = time_par(batch, reps.max(2) / 2, |i| {
        let (a, b) = (pd.to_ntt(&t1v), pd.to_ntt(&t2v));
        black_box(pd.eval_tag_mul(&a, &b, 1, 1, i as u64));
    });
    rows.push(Row { what: "aHMAC EvalTag product incl. operand NTTs [log q=185]".into(), n: size.clone(), ideal: ideal_str(&[&c]), floor: floor_of(&c, &rates), st: ta, mt: tam });

    // 3. Privacy-free HGate, AND2 and MIX4, evaluator and garbler.
    for (name, gate) in [("AND2", Gate::and2()), ("MIX4", Gate::mix4())] {
        let k = gate.arity;
        let bits: Vec<u8> = (0..k).map(|i| (i & 1) as u8).collect();
        let auth: Vec<(Vec<u64>, Vec<u64>)> = bits.iter().map(|&b| pd.auth(&st.sk, b, &mut rng)).collect();
        let tags: Vec<&[u64]> = auth.iter().map(|a| a.1.as_slice()).collect();
        let keys: Vec<&[u64]> = auth.iter().map(|a| a.0.as_slice()).collect();
        let (_, _, ce) = eval_public(pd, &st.one.1, &tags, &bits, &gate, 1);
        let te = time_per(reps, || {
            black_box(eval_public(pd, &st.one.1, &tags, &bits, &gate, 1));
        });
        let tem = time_par(batch, reps.max(2) / 2, |i| {
            black_box(eval_public(pd, &st.one.1, &tags, &bits, &gate, i as u64));
        });
        rows.push(Row { what: format!("privacy-free HGate {name}, evaluator"), n: size.clone(), ideal: ideal_str(&[&ce]), floor: floor_of(&ce, &rates), st: te, mt: tem });
        let (_, cg) = garble_public(pd, &st.one.0, &keys, &gate, 1);
        let tg = time_per(reps, || {
            black_box(garble_public(pd, &st.one.0, &keys, &gate, 1));
        });
        let tgm = time_par(batch, reps.max(2) / 2, |i| {
            black_box(garble_public(pd, &st.one.0, &keys, &gate, i as u64));
        });
        rows.push(Row { what: format!("privacy-free HGate {name}, garbler"), n: size.clone(), ideal: ideal_str(&[&cg]), floor: floor_of(&cg, &rates), st: tg, mt: tgm });
    }

    // 4. The PRF character inside the HSS (one mask bit applied to a memory value).
    let ctx: PrivateCtx = st.ctx();
    let c = LocalPrf::mul_chi_count(hss);
    let mm = MemShare { v: mg.v.clone(), sv: mg.sv.clone() };
    let tc = time_per(reps.max(2) / 2, || {
        black_box(st.prf.mul_chi(hss, &st.prf_pd, &mm, 3, 1 << 50));
    });
    let tcm = time_par(batch, 2, |i| {
        black_box(st.prf.mul_chi(hss, &st.prf_pd, &mm, 3 + i as u64, 1 << 51 | (8 * i as u64)));
    });
    rows.push(Row { what: "PRF mask inside HSS: M * (-1)^PRF(id), 5 Mults".into(), n: size.clone(), ideal: ideal_str(&[&c]), floor: floor_of(&c, &rates), st: tc, mt: tcm });

    // 5. Private HGate AND2, garbler and evaluator.
    let gate = Gate::and2();
    let xbar = [1u8, 0];
    let auth: Vec<(Vec<u64>, Vec<u64>)> = xbar.iter().map(|&b| pd.auth(&st.sk, b, &mut rng)).collect();
    let (_, msg, ca, ch) = ctx.garble(&st.one.0, &[&auth[0].0, &auth[1].0], &gate, &[1, 2], 3, 1);
    let tg = time_per(reps.max(4) / 4, || {
        black_box(ctx.garble(&st.one.0, &[&auth[0].0, &auth[1].0], &gate, &[1, 2], 3, 1));
    });
    let tgm = time_par(batch, 2, |i| {
        black_box(ctx.garble(&st.one.0, &[&auth[0].0, &auth[1].0], &gate, &[1, 2], 3, 1 + i as u64));
    });
    rows.push(Row { what: format!("private HGate AND2, garbler ({} HSS Mults)", PrivateCtx::hss_muls(2)), n: size.clone(), ideal: ideal_str(&[&ca, &ch]), floor: floor_of(&ca, &rates) + floor_of(&ch, &rates), st: tg, mt: tgm });
    let (_, _, ca, ch) = ctx.eval(&st.one.1, &[&auth[0].1, &auth[1].1], &xbar, &gate, &[1, 2], 3, 1, msg);
    let te = time_per(reps.max(4) / 4, || {
        black_box(ctx.eval(&st.one.1, &[&auth[0].1, &auth[1].1], &xbar, &gate, &[1, 2], 3, 1, msg));
    });
    let tem = time_par(batch, 2, |i| {
        black_box(ctx.eval(&st.one.1, &[&auth[0].1, &auth[1].1], &xbar, &gate, &[1, 2], 3, 1 + i as u64, msg));
    });
    rows.push(Row { what: "private HGate AND2, evaluator".into(), n: size.clone(), ideal: ideal_str(&[&ca, &ch]), floor: floor_of(&ca, &rates) + floor_of(&ch, &rates), st: te, mt: tem });

    // Sizes.
    let lp = (P61 as f64).log2();
    let lqh = hss.rns.log2_q();
    let lqa = pd.rns.log2_q();
    println!(
        "sizes N=2^{log_n} (packed bits): wire tag/key {:.1} KB; HSS input encoding (4 x R_q, log q {:.0}) {:.1} KB; aHMAC public data (3 x R_q, log q {:.0}) {:.1} KB; PRF public data {:.1} KB per key bit; message: 0 bits (privacy-free), 1 bit (private)",
        n as f64 * lp / 8192.0,
        lqh,
        4.0 * n as f64 * lqh / 8192.0,
        lqa,
        3.0 * n as f64 * lqa / 8192.0,
        8.0 * n as f64 * lqh / 8192.0
    );
}

fn paillier_rows(bits: u64, reps: usize, threads: usize, rows: &mut Vec<Row>) {
    let mut rng = rand_chacha::ChaCha20Rng::seed_from_u64(bits);
    let (hss, sk, [ek0, ek1]) = PaillierHss::setup(bits, 40, &mut rng);
    let ix = hss.input(&BigUint::from(3u32), &mut rng);
    let iy = hss.input(&BigUint::from(5u32), &mut rng);
    let my0 = hss.convert_input(&ek0, 0, &iy, 0);
    let _my1 = hss.convert_input(&ek1, 1, &iy, 0);
    let ebits = hss.exponent_bits(&my0);
    // Single-operation times: one modexp mod N^2 with an exponent of `ebits` bits, one DDLog.
    let e = rng.gen_biguint(ebits);
    let tpow = time_per(reps, || {
        black_box(ix.x.modpow(&e, &hss.n2));
    });
    let tdd = time_per(reps * 4, || {
        black_box(hss.ddlog(&ix.x));
    });
    let k = (hss.ell + 1) as f64;
    let floor = k * (tpow + tdd);
    let ideal = format!("{} modexp mod N^2 (exp {} bits) + {} DDLog; ell={}", hss.ell + 1, ebits, hss.ell + 1, hss.ell);
    let t1 = time_per(reps, || {
        black_box(hss.mul(&ek0, &ix, &my0, 1));
    });
    let batch = 2 * threads;
    let tm = time_par(batch, 2, |i| {
        black_box(hss.mul(&ek0, &ix, &my0, 1 + i as u64));
    });
    rows.push(Row { what: "Paillier HSS Mult, evaluator (no factorization)".into(), n: format!("|N|={bits}"), ideal, floor, st: t1, mt: tm });
    let pp = &sk;
    let p2 = &sk.p * &sk.p;
    let ep = rng.gen_biguint(p2.bits());
    let base_p = &ix.x % &p2;
    let thalf = time_per(reps, || {
        black_box(base_p.modpow(&ep, &p2));
    });
    let floor_crt = k * (2.0 * thalf + tdd);
    let tcrt = time_per(reps, || {
        black_box(hss.mul_crt(pp, &ek0, &ix, &my0, 1));
    });
    let tcm = time_par(batch, 2, |i| {
        black_box(hss.mul_crt(pp, &ek0, &ix, &my0, 1 + i as u64));
    });
    rows.push(Row {
        what: "Paillier HSS Mult, key holder (CRT mod P^2, Q^2)".into(),
        n: format!("|N|={bits}"),
        ideal: format!("{} x 2 modexps mod P^2 (exp {} bits) + {} DDLog", hss.ell + 1, p2.bits(), hss.ell + 1),
        floor: floor_crt,
        st: tcrt,
        mt: tcm,
    });
    println!(
        "sizes |N|={bits}: input encoding (ell+1 = {} ciphertexts mod N^2) {:.2} KB; memory share {} values over Z; modexp {} , DDLog {}",
        hss.ell + 1,
        hss.input_bytes() as f64 / 1024.0,
        hss.ell + 1,
        us(tpow),
        us(tdd)
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |flag: &str| args.iter().position(|a| a == flag).and_then(|i| args.get(i + 1)).cloned();
    let n_logs: Vec<u32> = get("--n-log").unwrap_or("12,14".into()).split(',').map(|s| s.parse().unwrap()).collect();
    let pail: Vec<u64> = get("--paillier").unwrap_or("2048,3072".into()).split(',').map(|s| s.parse().unwrap()).collect();
    let reps: usize = get("--reps").map_or(8, |s| s.parse().unwrap());
    let key_bits: usize = get("--key-bits").map_or(64, |s| s.parse().unwrap());
    let threads = rayon::current_num_threads();
    println!("bench_hss_gate: reps={reps} threads={threads} prf key bits={key_bits}");
    let mut rows = Vec::new();
    for &l in &n_logs {
        rlwe_rows(l, reps, key_bits, threads, &mut rows);
    }
    if !args.iter().any(|a| a == "--skip-paillier") {
        for &b in &pail {
            paillier_rows(b, reps.clamp(2, 4), threads, &mut rows);
        }
    }
    print_rows(&rows, threads);
}
