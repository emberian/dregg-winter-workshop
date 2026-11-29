//! Mode B: `out_proj` outsourced to a miner OS process as a five-plane `Q5` Matrix-LWE `Dark-PoUW` job.
//!
//! Per custodian `p` (all over real sockets):
//! 1. shares of the rotated activation (`Fp61`, `2^25`) -> integer shares mod `Q5` of two limbs (`2^fb` and a
//!    4-bit residual, stacked as `2T` rows; [`Party::trunc_mod`] with `out_mod = Q5`);
//! 2. its own body share `B_p = A S_p + Delta x_p + e_p mod Q5` under its own ternary key share `S_p` and noise
//!    seed (`A` from a public seed), sent to the miner, which sums the three bodies into the ciphertext;
//! 3. the miner mines and publicly settles the job (`mine_and_settle5`: winning-tile proof, quotient lift,
//!    dual-prime Freivalds) and returns the active rows `Y5`;
//! 4. `u_p = -A U_p` (`U_p = S_p W_int`, offline hint), custodian 0 adds `Y5 + offset`: shares mod `Q5` of
//!    `Delta (X W_int) + E W_int + offset`, rounded jointly by [`Party::trunc_mod`] (`q = Q5`, `shift = log2 Delta`)
//!    into `Fp61` shares of `X W_int`, then the public per-column scale.

use super::model::TernaryProj;
use super::mpc::*;
use super::net::*;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use dark_nonlin::turboshake::turboshake256;
use dark_pouw::bonsai_ternary_pouw::*;
use dark_pouw::compact_mlwe::{noise_stream, sample_noise};
use dark_pouw::par::par_map;
use dark_pouw::xof::Digest;
use std::time::Instant;

pub const LQ: u32 = 12;

pub fn public_seed_a() -> Digest {
    let mut d = [0u8; 32];
    turboshake256(b"bonsai27b-3proc/mode-b/seed_a/v1", 0x1F, &mut d);
    d
}

pub struct ModeBCustodian {
    pub w: IntWeight,
    s_p: Vec<i8>,
    hint: Vec<i32>,
    pub plan: Dec5Plan,
    pub fb: u32,
    seed_e: Digest,
    cs_int: Vec<u64>,
    pub offline_ms: f64,
    pub hint_bytes: usize,
}

const FCS_TOTAL: u32 = 50;
/// Bits of the low limb of the outsourced activation.
pub const LIMB_BITS: u32 = 4;

impl ModeBCustodian {
    pub fn new(p: &Party, proj: &TernaryProj, fb: u32, t: usize) -> Self {
        let t0 = Instant::now();
        let w = IntWeight::from_ternary("out_proj", &proj.codes, &proj.scales, proj.rows, proj.cols, LQ);
        let (k, n) = (w.k, w.n);
        let mut ks = p.own_stream("mode-b/key-share");
        // Ternary share coordinates: -1 / +1 w.p. 1/6 each.
        let s_p: Vec<i8> = (0..D_LWE5 * k).map(|_| match ks.below(6) { 0 => -1, 1 => 1, _ => 0 }).collect();
        let mut seed_e = [0u8; 32];
        seed_e.copy_from_slice(&[ks.block(), ks.block()].concat());
        // Hint U_p = S_p W_int (D_LWE5 x N): row d adds or subtracts the K-rows of W_int selected by S_p[d, .].
        let hint: Vec<i32> = par_map(D_LWE5, |d| {
            let mut row = vec![0i32; n];
            for kk in 0..k {
                let s = s_p[d * k + kk];
                if s != 0 {
                    let wr = &w.w[kk * n..(kk + 1) * n];
                    if s > 0 {
                        for (r, &x) in row.iter_mut().zip(wr) {
                            *r += x as i32;
                        }
                    } else {
                        for (r, &x) in row.iter_mut().zip(wr) {
                            *r -= x as i32;
                        }
                    }
                }
            }
            row
        })
        .concat();
        let plan = Dec5Plan::for_weight(&w, 2 * t * n);
        let fcs = FCS_TOTAL - fb - LIMB_BITS;
        let cs_int = w.col_scale.iter().map(|&c| fp_from_i128((c as f64 * (2f64).powi(fcs as i32)).round() as i128)).collect();
        let hint_bytes = 4 * hint.len();
        Self { w, s_p, hint, plan, fb, seed_e, cs_int, offline_ms: t0.elapsed().as_secs_f64() * 1e3, hint_bytes }
    }

    /// `gr`: authenticated shares of the rotated `gated` activation at `2^25` (`t x K`). Returns authenticated `attn`
    /// shares at `2^24`.
    ///
    /// The limbs `X` are verified truncations (authenticated, range-checked). Conversion to `Z_Q5`, encryption, mining
    /// and the decryption shares run on values. Decryption is then exact and authenticated: the decrypted phase
    /// `u = Delta (m + bias) + e'` (`e' in (0, Delta/2)` by the plan's noise bound) becomes authenticated `Fp61`
    /// shares, a verified floor gives `m + bias + c` (carry `c in {0, 1}`), the remainder plus `Delta/4` floored by
    /// `Delta/4` lands in `{1, 2, 3}` (`c = 0`) or `{-3, -2, -1}` (`c = 1`), and a degree-5 interpolation polynomial
    /// (power tuple) returns `c`. Finally `Y = m` is checked against `X` by a Freivalds zero test `Y r = X (W_int r)`
    /// per row (`W_int` is public to the custodians), with `r` from a commit-then-reveal coin toss made before
    /// decryption, and range-checked against the message window. Any deviation in conversion, encryption, mining,
    /// decryption or the carry recovery gives `Y != X W_int` over the integers (both below `p61 / 2`) and passes with
    /// probability `<= 1 / p61` per row.
    pub fn run(&mut self, p: &mut Party, gr: &Au, t: usize) -> Au {
        let (k, n) = (self.w.k, self.w.n);
        assert_eq!(gr.len(), t * k);
        let jr = self.plan.jr;
        // 1. Two limbs, stacked as 2t ciphertext rows: X = round(gated_rot * 2^(fb + 4)) = 16 X_hi + X_lo with
        //    X_hi = round(X / 16) - c (row L2 bounded by calibration at 2^fb) and X_lo in [-8, 24] (row L2 <= 24 sqrt(K)
        //    for every input), so both rows meet the Cauchy-Schwarz message bound of the decryption plan.
        assert!(self.plan.x_l2_max >= 24.0 * (k as f64).sqrt(), "low limb exceeds the message bound");
        let fx = self.fb + LIMB_BITS;
        let xf = p.trunc_v(gr, 25 + 4, 25 - fx, true, None); // |gated_rot| < 16
        let hi = p.trunc_v(&xf, fx + 4 + 1, LIMB_BITS, true, None);
        let lo = Au { v: (0..xf.len()).map(|i| fp61_sub(xf.v[i], fp61_mul(hi.v[i], 1 << LIMB_BITS))).collect(), m: (0..xf.len()).map(|i| fp61_sub(xf.m[i], fp61_mul(hi.m[i], 1 << LIMB_BITS))).collect() };
        let mut stack = hi;
        stack.extend(&lo);
        let off = 1u64 << (fx + 5);
        let xq = p.trunc_mod(&stack.v, P61, off, 0, false, fx + 6, off, None, Q5);
        let coin = p.coin_commit("mode-b/freivalds");
        let t_rows = 2 * t;
        // 2. body share
        let seed_a = public_seed_a();
        let a = expand_a5(&seed_a, 0, t_rows);
        let delta = jr.delta() as i128;
        let me = p.id;
        let s_p = &self.s_p;
        let seed_e = self.seed_e;
        let rows: Vec<Vec<u64>> = par_map(t_rows, |r| {
            let mut acc = vec![0i64; k];
            for d in 0..D_LWE5 {
                let av = a[r * D_LWE5 + d] as i64;
                let sr = &s_p[d * k..(d + 1) * k];
                for (x, &s) in acc.iter_mut().zip(sr) {
                    *x += av * s as i64;
                }
            }
            let mut st = noise_stream(&seed_e, me, &seed_a, 0, r);
            (0..k)
                .map(|c| {
                    let e = sample_noise(&mut st) as i128;
                    (acc[c] as i128 + delta * xq[r * k + c] as i128 + e).rem_euclid(Q5 as i128) as u64
                })
                .collect()
        });
        let mut body: Vec<u64> = rows.concat();
        if p.fire("modeb_body") {
            body[0] = (body[0] + (1 << 20)) % Q5;
        }
        let miner = p.net.miner.as_mut().expect("miner link");
        let tm = Instant::now();
        miner.send(&enc_w(&body, 5)).expect("miner send");
        let y5 = dec_w(&miner.recv().expect("miner recv"), 5);
        let wait_ms = tm.elapsed().as_secs_f64() * 1e3;
        assert_eq!(y5.len(), t_rows * n);
        p.net.stats.entry("mode_b_miner_wait".into()).or_default().ms += wait_ms;
        // 4. joint decryption
        let (a_lo, a_hi): (Vec<i64>, Vec<i64>) = (a.iter().map(|&v| (v & ((1 << 20) - 1)) as i64).collect(), a.iter().map(|&v| (v >> 20) as i64).collect());
        let hint = &self.hint;
        let u: Vec<u64> = par_map(t_rows, |r| {
            let (mut lo, mut hi) = (vec![0i64; n], vec![0i64; n]);
            for d in 0..D_LWE5 {
                let (al, ah) = (a_lo[r * D_LWE5 + d], a_hi[r * D_LWE5 + d]);
                let hr = &hint[d * n..(d + 1) * n];
                for j in 0..n {
                    lo[j] += al * hr[j] as i64;
                    hi[j] += ah * hr[j] as i64;
                }
            }
            (0..n)
                .map(|j| {
                    let au = (hi[j] as i128) * (1i128 << 20) + lo[j] as i128;
                    let mut v = (-au).rem_euclid(Q5 as i128) as u64;
                    if me == 0 {
                        v = ((v as u128 + y5[r * n + j] as u128 + jr.offset() as u128) % Q5 as u128) as u64;
                    }
                    v
                })
                .collect::<Vec<u64>>()
        })
        .concat();
        let mut u = u;
        if p.fire("modeb_dec") {
            u[0] = (u[0] + (1 << (jr.delta_bits + 4))) % Q5;
        }
        // Exact decryption on authenticated shares.
        let db = jr.delta_bits;
        let delta = 1u64 << db;
        let ui = p.trunc_mod(&u, Q5, 0, 0, false, 40, 0, None, P61); // Fp61 shares of u in [0, H5)
        let ua = p.auth3(&ui);
        let y1 = p.trunc_v(&ua, 40, db, false, None); // m + bias + c
        let rem = Au { v: (0..ua.len()).map(|i| fp61_sub(ua.v[i], fp61_mul(delta, y1.v[i]))).collect(), m: (0..ua.len()).map(|i| fp61_sub(ua.m[i], fp61_mul(delta, y1.m[i]))).collect() };
        let rem = p.add_const(&rem, delta / 4);
        let g = p.trunc_v(&rem, db + 1, db - 2, false, None); // {1,2,3} if c = 0, {-3,-2,-1} if c = 1
        let carry_poly = interp_coeffs(&[(1, 0), (2, 0), (3, 0), (-1, 1), (-2, 1), (-3, 1)]);
        let cbit = p.poly_eval(&g, &carry_poly, "carry_tuple");
        let xw = Au { v: vsub(&y1.v, &cbit.v), m: vsub(&y1.m, &cbit.m) };
        let xw = p.add_const(&xw, fp_from_i128(-(jr.m_bias as i128)));
        // Freivalds: Y r = X (W_int r), one MAC-only zero test per row.
        let rv = p.coin_reveal(coin, n);
        if p.checks.freivalds {
            let wr: Vec<u64> = (0..k).map(|kk| (0..n).fold(0u64, |acc, j| fp61_add(acc, fp61_mul(fp_from_i128(self.w.w[kk * n + j] as i128), rv[j])))).collect();
            let dot = |v: &[u64], r: &[u64]| v.iter().zip(r).fold(0u64, |acc, (&a, &b)| fp61_add(acc, fp61_mul(a, b)));
            let mut diff = Au::zeros(t_rows);
            for row in 0..t_rows {
                diff.v[row] = fp61_sub(dot(&xw.v[row * n..(row + 1) * n], &rv), dot(&stack.v[row * k..(row + 1) * k], &wr));
                diff.m[row] = fp61_sub(dot(&xw.m[row * n..(row + 1) * n], &rv), dot(&stack.m[row * k..(row + 1) * k], &wr));
            }
            p.zero_test(&diff);
        }
        // Decryption message window: |Y| <= msg_abs_max.
        let mm = self.plan.msg_abs_max as u64;
        let kw = 64 - (2 * mm + 1).leading_zeros();
        let shifted = p.add_const(&xw, mm);
        p.range_check(&shifted, kw);
        // 5. X W_int = 16 (X_hi W_int) + X_lo W_int at 2^(fb + 4); per-column scale; back to 2^24.
        let comb = |x: &[u64]| -> Vec<u64> { (0..t * n).map(|i| fp61_mul(fp61_add(fp61_mul(x[i], 1 << LIMB_BITS), x[t * n + i]), self.cs_int[i % n])).collect() };
        let scaled = Au { v: comb(&xw.v), m: comb(&xw.m) };
        p.trunc_v(&scaled, FCS_TOTAL + 6, FCS_TOTAL - 24, true, None)
    }
}

/// The miner process: receives the three body shares, mines and settles, returns `Y5`.
pub fn miner_main(dir: &std::path::Path, model_dir: &std::path::Path, threads: usize) -> Result<(), String> {
    use std::os::unix::net::UnixListener;
    dark_pouw::par::set_num_threads(threads);
    let l = UnixListener::bind(dir.join("miner.sock")).map_err(|e| e.to_string())?;
    let tl = Instant::now();
    let sh = hfhss_benches::qwen35_bridge::SafetensorsShard::open(&model_dir.join("layer0_real.safetensors"))?;
    let proj = TernaryProj::load(&sh, "linear_attn.out_proj", super::model::D, super::model::VAL_DIM)?;
    let w = IntWeight::from_ternary("out_proj", &proj.codes, &proj.scales, proj.rows, proj.cols, LQ);
    let planes = w.residue_planes(&primes5());
    let offline_ms = tl.elapsed().as_secs_f64() * 1e3;
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = l.accept().map_err(|e| e.to_string())?;
        let mut lk = Link::new(s).map_err(|e| e.to_string())?;
        let id = lk.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(lk);
    }
    let mut links: Vec<Link> = links.into_iter().map(|x| x.unwrap()).collect();
    let bodies: Vec<Vec<u64>> = links.iter_mut().map(|lk| dec_w(&lk.recv().expect("body"), 5)).collect();
    let tj = Instant::now();
    let k = w.k;
    let t = bodies[0].len() / k;
    let b_body: Vec<u64> = (0..t * k).map(|i| bodies.iter().fold(0u128, |s, b| s + b[i] as u128) as u64 % Q5).collect();
    let ct = Mlwe5Ct { t_tok: t, k, seed_a: public_seed_a(), batch: 0, b_body };
    let out = mine_and_settle5(&ct, &w, &planes, 1);
    let y5: Vec<u64> = out.settled.value().iter().map(|&v| v.rem_euclid(Q5 as i64) as u64).collect();
    let job_ms = tj.elapsed().as_secs_f64() * 1e3;
    for lk in links.iter_mut() {
        lk.send(&enc_w(&y5, 5)).map_err(|e| e.to_string())?;
    }
    let st = &out.stats;
    let json = format!(
        "{{\"projection\":\"out_proj\",\"dims_m_k_n\":[{},{},{}],\"t_tok\":{t},\"offline_load_planes_ms\":{offline_ms:.1},\"job_ms\":{job_ms:.1},\
\"mine_ms\":{:.1},\"solve_wall_ms\":{:.1},\"nonces_tried\":{},\"winners\":{},\"prove_tile_ms\":{:.2},\"verify_tile_ms\":{:.2},\"proof_cbor_bytes\":{},\
\"crt5_ms\":{:.2},\"lift_ms\":{:.2},\"settle_ms\":{:.2},\"settle_ok\":{},\"upload_bytes_per_custodian\":{},\"download_y5_bytes_per_custodian\":{},\
\"link_bytes\":[{}]}}",
        st.dims.0, st.dims.1, st.dims.2, st.mine_ms, st.solve_wall_ms, st.nonces_tried, st.winners, st.prove_tile_ms, st.verify_tile_ms, st.proof_cbor_bytes,
        st.crt5_ms, st.lift_ms, st.settle_ms, st.settle_ok, 8 + 5 * t * k, 8 + 5 * t * w.n,
        links.iter().map(|l| format!("{{\"sent\":{},\"recv\":{}}}", l.sent, l.recv)).collect::<Vec<_>>().join(","),
    );
    std::fs::write(dir.join("miner_stats.json"), json).map_err(|e| e.to_string())?;
    Ok(())
}
