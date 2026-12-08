// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-call cost of delegating `X W` (public weight, private `int8` input) on the real layer-0 weights of Ternary
//! Bonsai 2.5 27B, by two constructions in this crate on the same box, weights, input and thread count:
//!
//! * `mlwe5`: the five-plane `Q5` Matrix-LWE path (`bonsai_ternary_pouw`): 3-custodian encryption, the miner's
//!   five residue-plane GEMMs, CRT and quotient lift, the public settlement `settle_q5_lift`, and the distributed
//!   decryption with joint rounding into `Fp61` shares. Keygen and the hints `S_p W` are one-time. Mining (tickets,
//!   commitments, tile proofs) is not run: both paths are measured as dark matmuls only.
//! * `lpn`: `lpn_mask`. The custodians' masks and corrections are input-independent and timed as `offline`; the
//!   online steps are masking, the miner's one GEMM, settlement by secret probes, and unmasking.
//!
//! Both outputs are compared with the exact integer `X W_int`; the binary aborts on any difference.
//!
//! Usage: `lpn_delegate_bench [--t 1,4,16,48] [--lq 12] [--threads N] [--reps 3] [--json PATH]`
//! (`BONSAI27B_DIR` holds `layer0_real.safetensors`).

use dark_pouw::bonsai_ternary_pouw::{
    distributed_decrypt5, lift_quotient, primes5, settle_q5_lift, BonsaiPacked, Crt5, Dec5Plan, Hint5, IntWeight, Mlwe5Key, Q5,
};
use dark_pouw::limb_gemm::{gemm_at_w, transpose};
use dark_pouw::lpn_mask::{
    miner_product, reconstruct, share_input, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint, P31,
};
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::xof::SeedSource;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use hfhss_benches::P61;
use std::path::PathBuf;
use std::time::Instant;

const D: usize = 5120;
const I: usize = 17408;
const LAYER: &str = "language_model.model.layers.0.";

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn load(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize, lq: u32) -> Result<IntWeight, String> {
    let rd = |s: &str| sh.read_raw(&format!("{LAYER}{name}.{s}"));
    let u32s = |b: Vec<u8>| b.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect::<Vec<_>>();
    let u16s = |b: Vec<u8>| b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>();
    let (words, scales, biases) = (u32s(rd("weight")?), u16s(rd("scales")?), u16s(rd("biases")?));
    let (codes, sc) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
    Ok(IntWeight::from_ternary(name, &codes, &sc, rows, cols, lq))
}

/// Rounded Gaussian `int8` input clipped to `[-127, 127]` (`sigma` chosen by the caller), deterministic.
fn input(t: usize, k: usize, sigma: f64, seed: u64) -> Vec<i8> {
    let mut s = seed | 1;
    let mut u = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        ((s >> 11) as f64 + 0.5) / (1u64 << 53) as f64
    };
    (0..t * k)
        .map(|_| {
            let g = (-2.0 * u().ln()).sqrt() * (2.0 * std::f64::consts::PI * u()).cos();
            (g * sigma).round().clamp(-127.0, 127.0) as i8
        })
        .collect()
}

/// The exact integer `X W_int` by plain `i64` loops (not the `gemm_at_w` kernel both paths use).
fn exact(x: &[i8], t: usize, w: &IntWeight) -> Vec<i64> {
    let (k, n) = (w.k, w.n);
    par_map(t, |i| {
        let mut row = vec![0i64; n];
        for kk in 0..k {
            let xv = x[i * k + kk] as i64;
            for (o, &wv) in row.iter_mut().zip(&w.w[kk * n..(kk + 1) * n]) {
                *o += xv * wv as i64;
            }
        }
        row
    })
    .concat()
}

#[derive(Default)]
struct Stages(Vec<(String, Vec<f64>)>);

impl Stages {
    fn add(&mut self, name: &str, v: f64) {
        if let Some(e) = self.0.iter_mut().find(|e| e.0 == name) {
            e.1.push(v);
        } else {
            self.0.push((name.to_string(), vec![v]));
        }
    }
    fn json(&self) -> String {
        let body: Vec<String> = self.0.iter().map(|(k, v)| format!("\"{k}\": {:.3}", median(v.clone()))).collect();
        format!("{{{}}}", body.join(", "))
    }
    fn get(&self, name: &str) -> f64 {
        self.0.iter().find(|e| e.0 == name).map(|e| median(e.1.clone())).unwrap_or_else(|| panic!("no stage {name}"))
    }
}

fn run_mlwe5(w: &IntWeight, key: &Mlwe5Key, hints: &[Hint5; 3], planes_w: &[Vec<u8>], x: &[i8], t: usize, st: &mut Stages) -> Result<(), String> {
    let (k, n) = (w.k, w.n);
    let primes = primes5();
    let plan = Dec5Plan::for_weight(w, t * n);
    let seeds = SeedSource::OsEntropy;
    let shares: Vec<[i128; 3]> = x
        .iter()
        .enumerate()
        .map(|(i, &v)| {
            let a = ((i as i128).wrapping_mul(0x5851_f42d_4c95_7f2d) >> 20) & ((1 << 40) - 1);
            let b = ((i as i128).wrapping_mul(0x1405_7b7e_f767_814f) >> 22) & ((1 << 40) - 1);
            [v as i128 - a - b, a, b]
        })
        .collect();
    let t0 = Instant::now();
    let (ct, party_ms) = key.encrypt_3custodian_shares(&shares, t, &plan.jr, &seeds).map_err(|e| format!("{e:?}"))?;
    st.add("online_encrypt_3custodians", ms(t0));
    st.add("online_encrypt_max_custodian", party_ms.iter().cloned().fold(0.0, f64::max));
    let t1 = Instant::now();
    let (bp, m_pad) = ct.planes_for_miner(1, &primes);
    assert_eq!(m_pad, t);
    let prods: Vec<Vec<u32>> = bp
        .iter()
        .zip(planes_w)
        .zip(&primes)
        .map(|((b, wp), pr)| {
            let bt: Vec<i32> = transpose(&b.iter().map(|&v| v as i32).collect::<Vec<_>>(), t, k);
            let c: Vec<i32> = gemm_at_w(&bt, t, k, wp, n);
            c.into_iter().map(|v| (v as u32) % pr.p).collect()
        })
        .collect();
    let crt = Crt5::new();
    let y5: Vec<i64> = par_map(t * n, |i| crt.reconstruct_centered(&[prods[0][i], prods[1][i], prods[2][i], prods[3][i], prods[4][i]]));
    st.add("online_miner_planes_crt", ms(t1));
    let t2 = Instant::now();
    let b_c = ct.centered();
    let z = lift_quotient(&b_c, t, w, &y5);
    st.add("online_miner_lift", ms(t2));
    let t3 = Instant::now();
    let settled = settle_q5_lift(&b_c, w, &y5, &z, t, &[0u8; 32]).ok_or("mlwe5 settlement rejected an honest product")?;
    st.add("online_settle", ms(t3));
    let t4 = Instant::now();
    let (out, dec_ms, round_ms) = distributed_decrypt5(&ct, hints, &settled, w, &plan, &seeds).map_err(|e| format!("{e:?}"))?;
    st.add("online_decrypt_3custodians", ms(t4));
    st.add("online_decrypt_max_custodian", dec_ms.iter().cloned().fold(0.0, f64::max) + round_ms);
    let want = exact(x, t, w);
    let got: Vec<i64> = out
        .iter()
        .map(|s| {
            let v = ((s[0] as u128 + s[1] as u128 + s[2] as u128) % P61 as u128) as u64;
            if v > P61 / 2 { v as i64 - P61 as i64 } else { v as i64 }
        })
        .collect();
    if got != want {
        return Err(format!("mlwe5 output differs from X W at {} entries", got.iter().zip(&want).filter(|(a, b)| a != b).count()));
    }
    Ok(())
}

struct LpnSetup {
    pubm: LpnPublic,
    hint: LpnWeightHint,
    key: LpnSettleKey,
    cust: Vec<LpnCustodian>,
}

fn run_lpn(w: &IntWeight, s: &LpnSetup, x: &[i8], t: usize, st: &mut Stages) -> Result<(), String> {
    let t0 = Instant::now();
    let mut off_max = 0f64;
    let mut off = Vec::new();
    for c in &s.cust {
        let tc = Instant::now();
        off.push(c.offline(&s.pubm, &s.hint, t).map_err(|e| format!("{e:?}"))?);
        off_max = off_max.max(ms(tc));
    }
    st.add("offline_3custodians", ms(t0));
    st.add("offline_max_custodian", off_max);
    let t1 = Instant::now();
    let si = share_input(x, &SeedSource::OsEntropy);
    let mut msgs = Vec::new();
    let mut corr = Vec::new();
    for (o, xc) in off.into_iter().zip(&si.shares) {
        let (m, c) = o.mask(&si.call, xc);
        msgs.push(m);
        corr.push(c);
    }
    st.add("online_mask_3custodians", ms(t1));
    let t2 = Instant::now();
    let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t, w);
    st.add("online_miner_gemm", ms(t2));
    let t3 = Instant::now();
    let parts: Vec<_> = msgs.iter().map(|m| s.key.partial(m)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
    let settled = s.key.settle([&parts[0], &parts[1], &parts[2]], y, t).map_err(|e| format!("lpn settlement rejected an honest product: {e:?}"))?;
    st.add("online_settle", ms(t3));
    let t4 = Instant::now();
    let shares: Vec<Vec<u32>> = corr.into_iter().map(|c| c.unmask(&settled)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
    st.add("online_unmask_3custodians", ms(t4));
    let got = reconstruct([&shares[0], &shares[1], &shares[2]]);
    let want = exact(x, t, w);
    if got != want {
        return Err(format!("lpn output differs from X W at {} entries", got.iter().zip(&want).filter(|(a, b)| a != b).count()));
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let ts: Vec<usize> = arg("--t").unwrap_or_else(|| "1,4,16,48".into()).split(',').map(|s| s.trim().parse().unwrap()).collect();
    let lq: u32 = arg("--lq").map(|s| s.parse().unwrap()).unwrap_or(12);
    let reps: usize = arg("--reps").map(|s| s.parse().unwrap()).unwrap_or(3);
    assert!(reps >= 1, "--reps must be at least 1");
    if let Some(n) = arg("--threads") {
        set_num_threads(n.parse().unwrap());
    }
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).map_err(|_| "set BONSAI27B_DIR".to_string())?;
    let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let tl = Instant::now();
    let gate = load(&sh, "mlp.gate_proj", I, D, lq)?;
    let up = load(&sh, "mlp.up_proj", I, D, lq)?;
    let w_gu = IntWeight::hstack("gate|up", &[&gate, &up]);
    let w_d = load(&sh, "mlp.down_proj", D, I, lq)?;
    println!("lpn_delegate_bench: threads {}, lq {lq}, loaded in {:.0} ms", num_threads(), ms(tl));

    let mut runs = Vec::new();
    let mut one_time = Vec::new();
    for w in [&w_gu, &w_d] {
        let (k, n) = (w.k, w.n);
        let tm = Instant::now();
        let key5 = Mlwe5Key::keygen_3custodian(k, &SeedSource::OsEntropy);
        let hints5: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key5, p, w));
        let planes_w = w.residue_planes(&primes5());
        let mlwe5_setup_ms = ms(tm);
        let tp = Instant::now();
        let params = LpnParams::deployed(k);
        let pubm = LpnPublic::generate(params, &SeedSource::OsEntropy.draw(b"lpn-bench/L"));
        let hint = LpnWeightHint::precompute(&pubm, std::sync::Arc::new(w.clone())).map_err(|e| format!("{e:?}"))?;
        let lpn_hint_ms = ms(tp);
        let tk = Instant::now();
        let key = LpnSettleKey::generate(&hint, &SeedSource::OsEntropy);
        let lpn_key_ms = ms(tk);
        let cust = (0..3).map(|c| LpnCustodian::new(c, &SeedSource::OsEntropy)).collect();
        let setup = LpnSetup { pubm, hint, key, cust };
        println!(
            "{}: K {k} N {n} | mlwe5 keygen+hints+planes {mlwe5_setup_ms:.0} ms ({:.1} MB hints) | lpn n1 {} t {} L^T W {lpn_hint_ms:.0} ms ({:.1} MB), probes {lpn_key_ms:.0} ms",
            w.name, hints5.iter().map(Hint5::bytes).sum::<usize>() as f64 / 1e6, params.n1, params.t, setup.hint.bytes() as f64 / 1e6
        );
        one_time.push(format!(
            "{{\"weight\": \"{}\", \"k\": {k}, \"n\": {n}, \"mlwe5_keygen_hints_planes_ms\": {mlwe5_setup_ms:.1}, \"mlwe5_hint_bytes\": {}, \"lpn_n1\": {}, \"lpn_t\": {}, \"lpn_dual_log2\": {:.2}, \"lpn_ltw_ms\": {lpn_hint_ms:.1}, \"lpn_ltw_bytes\": {}, \"lpn_probe_key_ms\": {lpn_key_ms:.1}, \"col_l1_max\": {}, \"wmax\": {}}}",
            w.name, hints5.iter().map(Hint5::bytes).sum::<usize>(), params.n1, params.t, params.dual_log2(), setup.hint.bytes(), w.col_l1_max, w.wmax
        ));
        for &t in &ts {
            let plan = Dec5Plan::for_weight(w, t * n);
            // Largest sigma (<= 32) whose clipped Gaussian input keeps every row inside the mlwe5 message window.
            let sigma = (0.8 * plan.x_l2_max / (k as f64).sqrt()).min(32.0);
            let x = input(t, k, sigma, 0x1234_5678 ^ (t as u64) << 20 ^ k as u64);
            let xmax = x.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
            let (mut s5, mut sl) = (Stages::default(), Stages::default());
            run_mlwe5(w, &key5, &hints5, &planes_w, &x, t, &mut Stages::default())?;
            run_lpn(w, &setup, &x, t, &mut Stages::default())?;
            for _ in 0..reps {
                run_mlwe5(w, &key5, &hints5, &planes_w, &x, t, &mut s5)?;
                run_lpn(w, &setup, &x, t, &mut sl)?;
            }
            let on5: f64 = ["online_encrypt_3custodians", "online_miner_planes_crt", "online_miner_lift", "online_settle", "online_decrypt_3custodians"].iter().map(|s| s5.get(s)).sum();
            let onl: f64 = ["online_mask_3custodians", "online_miner_gemm", "online_settle", "online_unmask_3custodians"].iter().map(|s| sl.get(s)).sum();
            let offl = sl.get("offline_3custodians");
            let offl_max = sl.get("offline_max_custodian");
            println!(
                "  T {t:>3} (sigma {sigma:.1}, max|x| {xmax}): mlwe5 online {on5:8.2} ms (settle {:7.2}) | lpn online {onl:8.2} ms + offline {offl:8.2} ms (max custodian {offl_max:7.2}) | both exact",
                s5.get("online_settle")
            );
            let bytes5 = format!(
                "{{\"to_miner\": {}, \"from_miner_y5_z\": {}}}",
                40 + 5 * t * k,
                5 * t * n + 4 * t * n
            );
            let bytesl = format!("{{\"to_miner\": {}, \"from_miner\": {}}}", 3 * 4 * t * k, 4 * t * n);
            runs.push(format!(
                "{{\"weight\": \"{}\", \"t\": {t}, \"sigma\": {sigma:.2}, \"x_abs_max\": {xmax}, \"exact_both\": true, \"mlwe5\": {{\"stages_ms\": {}, \"online_ms\": {on5:.3}, \"bytes\": {bytes5}}}, \"lpn\": {{\"stages_ms\": {}, \"online_ms\": {onl:.3}, \"offline_ms\": {offl:.3}, \"bytes\": {bytesl}}}}}",
                w.name, s5.json(), sl.json()
            ));
        }
    }
    if let Some(path) = arg("--json") {
        let json = format!(
            "{{\n  \"benchmark\": \"lpn_delegate_bench\",\n  \"model\": \"Ternary-Bonsai-2.5-27B layer 0 SwiGLU projections (real weights)\",\n  \"threads\": {},\n  \"lq\": {lq},\n  \"reps\": {reps},\n  \"p_lpn\": {P31},\n  \"q5\": {Q5},\n  \"stat\": \"median of reps after one warm-up; every rep checked exact against X W_int\",\n  \"one_time\": [\n    {}\n  ],\n  \"runs\": [\n    {}\n  ]\n}}\n",
            num_threads(), one_time.join(",\n    "), runs.join(",\n    ")
        );
        std::fs::write(&path, json).map_err(|e| format!("write {path}: {e}"))?;
        println!("wrote {path}");
    }
    Ok(())
}
