// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Dark-path cost of stock-checkpoint weight encodings against the ternary baseline, on the same box, shapes, input
//! and thread count: the real layer-0 SwiGLU projections of Ternary Bonsai 2.5 27B (`[gate | up]`, `K = 5120`,
//! `N = 34816`; `down`, `K = 17408`, `N = 5120`), delegated through `lpn_mask` (`X W` for a public weight and a
//! private `int8` input, three custodians) in three encodings of the same matrix:
//!
//! * `ternary`: [`IntWeight::from_ternary`] at `lq = 12`, the baseline the dark path uses today;
//! * `rot_int8`: the dequantized weight rotated offline (`W R`, `R = D H_1024` blockwise, the transform that
//!   `spikes/quarot_static_int8.py` measures for accuracy) and quantized per output channel to `int8`: one plane;
//! * `rot_w16`: the same rotated weight per output channel to `[-32512, 32512]`, as two stacked base-255 digit planes
//!   ([`DigitWeight`], `lpn_digits`): one mask and one upload, twice the columns for the miner and the corrections.
//!
//! The custodian-side online rotation of the activation shares (each custodian on its own `Fp61` share, no
//! communication) is timed separately as `rotate_3custodians`, the sum of the three custodians' times, each over its
//! rows in parallel. In the field it is the unnormalized `x -> x D H`
//! ([`signed_fwht_fp61`]); the `1 / sqrt(1024) = 2^-5` of the orthonormal `R` folds into the static scale of the
//! following `int8` conversion, a shift. Not timed (common to every encoding): the
//! conversion of the rotated `Fp61` activation shares to `int8` shares modulo `M31` (a truncation and a range
//! check) and the lift of the outputs back to `Fp61`.
//!
//! Every run is compared with the exact integer `X W` of its encoding (for `rot_w16`, the wide product by plain
//! `i64` loops, against [`DigitWeight::combine`]); the binary aborts on any difference.
//!
//! Usage: `stock_lpn_bench [--t 1,16] [--threads N] [--reps 3] [--json PATH]` (`BONSAI27B_DIR` holds
//! `layer0_real.safetensors`).

use dark_pouw::bonsai_ternary_pouw::{signed_fwht_f32, signed_fwht_fp61, BonsaiPacked, IntWeight, GROUP, HADAMARD_BLOCK};
use dark_pouw::lpn_digits::{digit_abs_max, DigitWeight};
use dark_pouw::lpn_mask::{
    miner_product, reconstruct, share_input, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint,
};
use dark_pouw::par::{num_threads, par_chunks_mut, par_map, set_num_threads};
use dark_pouw::xof::SeedSource;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use hfhss_benches::P61;
use std::path::PathBuf;
use std::sync::Arc;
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

/// `(codes N x K, group scales)` of one Bonsai projection.
fn load_ternary(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize) -> Result<(Vec<i8>, Vec<f32>), String> {
    let rd = |s: &str| sh.read_raw(&format!("{LAYER}{name}.{s}"));
    let u32s = |b: Vec<u8>| b.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect::<Vec<_>>();
    let u16s = |b: Vec<u8>| b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>();
    let (words, scales, biases) = (u32s(rd("weight")?), u16s(rd("scales")?), u16s(rd("biases")?));
    BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()
}

/// Rows of `W R` (`N x K`, f32) for the dequantized Bonsai weight, `R = diag(signs) H_1024 / 32` blockwise.
fn rotated_rows(codes: &[i8], scales: &[f32], n: usize, k: usize, signs: &[i8]) -> Vec<f32> {
    let groups = k / GROUP;
    par_map(n, |r| {
        let mut row: Vec<f32> = (0..k).map(|c| codes[r * k + c] as f32 * scales[r * groups + c / GROUP]).collect();
        signed_fwht_f32(&mut row, signs, HADAMARD_BLOCK);
        row
    })
    .concat()
}

/// Per-output-channel symmetric quantization of `N x K` rows to `[-lim, lim]`, input-major `K x N` `i32`.
fn quantize_rows(rows: &[f32], n: usize, k: usize, lim: i32) -> (Vec<i32>, Vec<f32>) {
    let per: Vec<(Vec<i32>, f32)> = par_map(n, |r| {
        let row = &rows[r * k..(r + 1) * k];
        let s = row.iter().fold(0f32, |m, v| m.max(v.abs())).max(1e-30) / lim as f32;
        (row.iter().map(|&v| (v / s).round().clamp(-lim as f32, lim as f32) as i32).collect(), s)
    });
    let mut w = vec![0i32; k * n];
    for (r, (q, _)) in per.iter().enumerate() {
        for (c, &v) in q.iter().enumerate() {
            w[c * n + r] = v;
        }
    }
    (w, per.into_iter().map(|p| p.1).collect())
}

/// Uniform `int8` input, `-128` included.
fn input(t: usize, k: usize, seed: u64) -> Vec<i8> {
    let mut s = seed | 1;
    (0..t * k)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            ((s >> 20) % 256) as i32 - 128
        })
        .map(|v| v as i8)
        .collect()
}

/// Exact `X W` for an input-major `K x N` integer weight, plain `i64` loops.
fn exact_wide(x: &[i8], t: usize, k: usize, n: usize, w: &[i32]) -> Vec<i64> {
    par_map(t, |i| {
        let mut row = vec![0i64; n];
        for kk in 0..k {
            let xv = x[i * k + kk] as i64;
            for (o, &wv) in row.iter_mut().zip(&w[kk * n..(kk + 1) * n]) {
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

struct Setup {
    pubm: LpnPublic,
    hint: LpnWeightHint,
    key: LpnSettleKey,
    cust: Vec<LpnCustodian>,
}

/// One delegated product; returns the reconstructed stacked output.
fn run_lpn(s: &Setup, x: &[i8], t: usize, st: &mut Stages) -> Result<Vec<i64>, String> {
    let t0 = Instant::now();
    let mut off = Vec::new();
    for c in &s.cust {
        off.push(c.offline(&s.pubm, &s.hint, t).map_err(|e| format!("{e:?}"))?);
    }
    st.add("offline_3custodians", ms(t0));
    let t1 = Instant::now();
    let si = share_input(x, &SeedSource::OsEntropy);
    let (msgs, corr): (Vec<_>, Vec<_>) = off.into_iter().zip(&si.shares).map(|(o, xc)| o.mask(&si.call, xc)).unzip();
    st.add("online_mask_3custodians", ms(t1));
    let t2 = Instant::now();
    let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t, s.hint.weight());
    st.add("online_miner_gemm", ms(t2));
    let t3 = Instant::now();
    let parts: Vec<_> = msgs.iter().map(|m| s.key.partial(m)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
    let settled = s.key.settle([&parts[0], &parts[1], &parts[2]], y, t).map_err(|e| format!("honest product rejected: {e:?}"))?;
    st.add("online_settle", ms(t3));
    let t4 = Instant::now();
    let shares: Vec<Vec<u32>> = corr.into_iter().map(|c| c.unmask(&settled)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
    st.add("online_unmask_3custodians", ms(t4));
    Ok(reconstruct([&shares[0], &shares[1], &shares[2]]))
}

/// Each custodian's local rotation of its `T x K` `Fp61` activation share.
fn time_rotation(t: usize, k: usize, signs: &[i8], st: &mut Stages) {
    let mut s = 0x9e37_79b9_7f4a_7c15u64 ^ (t * k) as u64;
    let mut shares: Vec<Vec<u64>> = (0..3)
        .map(|_| {
            (0..t * k)
                .map(|_| {
                    s ^= s << 13;
                    s ^= s >> 7;
                    s ^= s << 17;
                    s % P61
                })
                .collect()
        })
        .collect();
    let signs_row: Vec<i8> = signs.to_vec();
    // Each custodian is its own machine with the bench's thread count; its rows are independent, so they run in
    // parallel, as the GEMMs do. The three custodians are timed one after another and summed.
    let t0 = Instant::now();
    for sh in shares.iter_mut() {
        par_chunks_mut(sh, k, |_, row| signed_fwht_fp61(row, &signs_row, HADAMARD_BLOCK));
        std::hint::black_box(&*sh);
    }
    st.add("rotate_3custodians", ms(t0));
}

fn signs_for(k: usize, seed: u64) -> Vec<i8> {
    let mut s = seed | 1;
    (0..k)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            if s >> 63 == 1 { -1 } else { 1 }
        })
        .collect()
}

fn int_weight_from_i32(name: &str, k: usize, n: usize, w: &[i32], col_scale: Vec<f32>) -> IntWeight {
    // One plane: `DigitWeight` with `D = 1` refuses any entry outside `[-127, 127]`.
    let dw = DigitWeight::from_wide(name, k, n, w, col_scale, 1).expect("int8 entries");
    dw.stacked
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let ts: Vec<usize> = arg("--t").unwrap_or_else(|| "1,16".into()).split(',').map(|s| s.trim().parse().unwrap()).collect();
    let reps: usize = arg("--reps").map(|s| s.parse().unwrap()).unwrap_or(3);
    assert!(reps >= 1);
    if let Some(n) = arg("--threads") {
        set_num_threads(n.parse().unwrap());
    }
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).map_err(|_| "set BONSAI27B_DIR".to_string())?;
    let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let tl = Instant::now();
    let (gc, gs) = load_ternary(&sh, "mlp.gate_proj", I, D)?;
    let (uc, us) = load_ternary(&sh, "mlp.up_proj", I, D)?;
    let (dc, dsc) = load_ternary(&sh, "mlp.down_proj", D, I)?;
    println!("stock_lpn_bench: threads {}, loaded in {:.0} ms", num_threads(), ms(tl));

    // `[gate | up]` reads one activation; one rotation sign vector per input width.
    let sg = signs_for(D, 0x51);
    let sd = signs_for(I, 0x52);
    let mut gu_codes = gc.clone();
    gu_codes.extend_from_slice(&uc);
    let mut gu_scales = gs.clone();
    gu_scales.extend_from_slice(&us);
    let projections: Vec<(&str, usize, usize, Vec<i8>, Vec<f32>, Vec<i8>)> =
        vec![("gate|up", D, 2 * I, gu_codes, gu_scales, sg), ("down", I, D, dc, dsc, sd)];

    let mut one_time = Vec::new();
    let mut runs = Vec::new();
    for (pname, k, n, codes, scales, signs) in &projections {
        let (k, n) = (*k, *n);
        let tern = IntWeight::from_ternary(&format!("{pname}/ternary"), codes, scales, n, k, 12);
        let rows = rotated_rows(codes, scales, n, k, signs);
        let (w8, s8) = quantize_rows(&rows, n, k, 127);
        let rot8 = int_weight_from_i32(&format!("{pname}/rot_int8"), k, n, &w8, s8);
        let lim16 = digit_abs_max(2) as i32;
        let (w16, s16) = quantize_rows(&rows, n, k, lim16);
        drop(rows);
        let dw16 = DigitWeight::from_wide(&format!("{pname}/rot_w16"), k, n, &w16, s16, 2).map_err(|e| format!("{e:?}"))?;
        let encodings: Vec<(&str, IntWeight, Option<&DigitWeight>)> =
            vec![("ternary", tern, None), ("rot_int8", rot8, None), ("rot_w16", dw16.stacked.clone(), Some(&dw16))];
        for (ename, w, digits) in encodings {
            let tp = Instant::now();
            let params = LpnParams::deployed(k);
            let pubm = LpnPublic::generate(params, &SeedSource::OsEntropy.draw(b"stock-lpn-bench/L"));
            let wa = Arc::new(w);
            let hint = LpnWeightHint::precompute(&pubm, wa.clone()).map_err(|e| format!("{pname}/{ename}: {e:?}"))?;
            let hint_ms = ms(tp);
            let key = LpnSettleKey::generate(&hint, &SeedSource::OsEntropy);
            let cust = (0..3).map(|c| LpnCustodian::new(c, &SeedSource::OsEntropy)).collect();
            let setup = Setup { pubm, hint, key, cust };
            let bound_log2 = ((128 * wa.col_l1_max) as f64).log2();
            println!(
                "{pname}/{ename}: K {k} N {n} stacked N {} | 128 max ||W_j||_1 = 2^{bound_log2:.2} (M31/2 = 2^30) | L^T W {hint_ms:.0} ms ({:.1} MB)",
                wa.n, setup.hint.bytes() as f64 / 1e6
            );
            one_time.push(format!(
                "{{\"projection\": \"{pname}\", \"encoding\": \"{ename}\", \"k\": {k}, \"n\": {n}, \"stacked_n\": {}, \"lpn_t\": {}, \"ltw_ms\": {hint_ms:.1}, \"ltw_bytes\": {}, \"bound_log2\": {bound_log2:.3}, \"wmax\": {}}}",
                wa.n, params.t, setup.hint.bytes(), wa.wmax
            ));
            for &t in &ts {
                let x = input(t, k, 0xabcd ^ (t as u64) << 24 ^ k as u64);
                let want: Vec<i64> = match digits {
                    None => {
                        let wi: Vec<i32> = wa.w.iter().map(|&v| v as i32).collect();
                        exact_wide(&x, t, k, wa.n, &wi)
                    }
                    Some(_) => exact_wide(&x, t, k, n, &w16),
                };
                let check = |got: Vec<i64>| -> Result<(), String> {
                    let got = match digits {
                        None => got,
                        Some(dw) => dw.combine(&got),
                    };
                    if got != want {
                        return Err(format!("{pname}/{ename} T {t}: output differs from X W at {} entries", got.iter().zip(&want).filter(|(a, b)| a != b).count()));
                    }
                    Ok(())
                };
                check(run_lpn(&setup, &x, t, &mut Stages::default())?)?;
                let mut st = Stages::default();
                for _ in 0..reps {
                    check(run_lpn(&setup, &x, t, &mut st)?)?;
                    time_rotation(t, k, signs, &mut st);
                }
                let online: f64 = ["online_mask_3custodians", "online_miner_gemm", "online_settle", "online_unmask_3custodians"].iter().map(|s| st.get(s)).sum();
                let rot = st.get("rotate_3custodians");
                let off = st.get("offline_3custodians");
                println!("  T {t:>3}: online {online:9.2} ms (miner {:8.2}) + rotate {rot:6.3} ms | offline {off:9.2} ms | exact", st.get("online_miner_gemm"));
                runs.push(format!(
                    "{{\"projection\": \"{pname}\", \"encoding\": \"{ename}\", \"t\": {t}, \"exact\": true, \"stages_ms\": {}, \"online_ms\": {online:.3}, \"offline_ms\": {off:.3}, \"bytes\": {{\"to_miner\": {}, \"from_miner\": {}}}}}",
                    st.json(), 3 * 4 * t * k, 4 * t * wa.n
                ));
            }
        }
    }
    if let Some(path) = arg("--json") {
        let json = format!(
            "{{\n  \"benchmark\": \"stock_lpn_bench\",\n  \"model\": \"Ternary-Bonsai-2.5-27B layer 0 SwiGLU projections (real weights): ternary, rotated int8, rotated 16-bit digit planes\",\n  \"threads\": {},\n  \"reps\": {reps},\n  \"stat\": \"median of reps after one warm-up; every rep checked exact against X W of its encoding\",\n  \"one_time\": [\n    {}\n  ],\n  \"runs\": [\n    {}\n  ]\n}}\n",
            num_threads(), one_time.join(",\n    "), runs.join(",\n    ")
        );
        std::fs::write(&path, json).map_err(|e| format!("write {path}: {e}"))?;
        println!("wrote {path}");
    }
    Ok(())
}
