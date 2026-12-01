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
use super::mpc::coheld5::{active_plan, encode_settle_claim, ModeBActive};
use super::mpc::*;
use super::net::*;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use dark_nonlin::turboshake::turboshake256;
use dark_pouw::bonsai_ternary_pouw::*;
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
    pub plan: Dec5Plan,
    pub fb: u32,
    active: ModeBActive,
    cs_int: Vec<u64>,
    cs_int_i128: Vec<i128>,
    pub offline_ms: f64,
    pub hint_bytes: usize,
    pub fingerprint_bytes: usize,
}

const FCS_TOTAL: u32 = 50;
/// Bits of the low limb of the outsourced activation.
pub const LIMB_BITS: u32 = 4;

impl ModeBCustodian {
    pub fn new(p: &mut Party, proj: &TernaryProj, fb: u32, t: usize) -> Self {
        let t0 = Instant::now();
        let w = IntWeight::from_ternary("out_proj", &proj.codes, &proj.scales, proj.rows, proj.cols, LQ);
        let n = w.n;
        // Key share from the pair seeds, hint U_p = S_p W_int and the fingerprints of the two co-held components.
        let active = ModeBActive::new(p, &w);
        let plan = active_plan(&w, 2 * t * n);
        let fcs = FCS_TOTAL - fb - LIMB_BITS;
        let cs_int_i128: Vec<i128> = w.col_scale.iter().map(|&c| (c as f64 * (2f64).powi(fcs as i32)).round() as i128).collect();
        let cs_int = cs_int_i128.iter().map(|&v| fp_from_i128(v)).collect();
        let (hint_bytes, fingerprint_bytes) = (4 * active.hint.len(), active.fingerprint_bytes);
        Self { w, plan, fb, active, cs_int, cs_int_i128, offline_ms: t0.elapsed().as_secs_f64() * 1e3, hint_bytes, fingerprint_bytes }
    }

    /// `gr`: authenticated shares of the rotated `gated` activation at `2^25` (`t x K`). Returns authenticated `attn`
    /// shares at `2^24`.
    ///
    /// The limbs `X` are verified truncations (authenticated, range-checked). Conversion to `Z_Q5`, encryption, mining
    /// and the decryption shares run on values. Decryption is then exact and authenticated: the decrypted phase
    /// `u = Delta (m + bias) + e'` (`e' in (0, Delta/2)` by the plan's noise bound) becomes authenticated `Fp61`
    /// shares, a verified floor gives `m + bias + c` (carry `c in {0, 1}`), the remainder plus `Delta/4` floored by
    /// `Delta/4` lands in `{1, 2, 3}` (`c = 0`) or `{-3, -2, -1}` (`c = 1`), and a degree-5 interpolation polynomial
    /// (power tuple) returns `c`. Finally `Y = m` is checked against `X` by a Freivalds zero test `Y r_j = X (W_int r_j)`
    /// per row (`W_int` is public to the custodians), with `r` from a commit-then-reveal coin toss made before
    /// decryption, and range-checked against the message window. Any deviation in conversion, encryption, mining,
    /// decryption or the carry recovery gives `Y != X W_int` over the integers (both below `p61 / 2`) and passes with
    /// probability `<= 1 / p61^2` per row (two independent probes).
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
        // 2. Message components, checked against the authenticated limbs before any body share exists.
        let seed_a = public_seed_a();
        let ctx = self.active.next_batch(p, t_rows, &seed_a);
        let a = expand_a5(&seed_a, ctx.batch, t_rows);
        let (x_mine, x_held) = self.active.message_components(p, &ctx, &stack, &xq);
        // 3. Body shares (fingerprint-checked by both co-holders), ciphertext from checked shares, miner settlement.
        let tm = Instant::now();
        let prod = self.active.encrypt_and_settle(p, &ctx, &a, jr.delta(), &self.w, &x_mine, &x_held);
        p.net.stats.entry("mode_b_miner_wait".into()).or_default().ms += tm.elapsed().as_secs_f64() * 1e3;
        // 4. Checked partial decryptions, then the authenticated phase from public and pair-known values only.
        let db = jr.delta_bits;
        let delta = 1u64 << db;
        let ua = self.active.decrypt_phase(p, &ctx, &a, &prod, &jr);
        let y1 = p.trunc_v(&ua, 40, db, false, None); // m + bias + c
        let rem = Au { v: (0..ua.len()).map(|i| fp61_sub(ua.v[i], fp61_mul(delta, y1.v[i]))).collect(), m: (0..ua.len()).map(|i| fp61_sub(ua.m[i], fp61_mul(delta, y1.m[i]))).collect() };
        let rem = p.add_const(&rem, delta / 4);
        let g = p.trunc_v(&rem, db + 1, db - 2, false, None); // {1,2,3} if c = 0, {-3,-2,-1} if c = 1
        let carry_poly = interp_coeffs(&[(1, 0), (2, 0), (3, 0), (-1, 1), (-2, 1), (-3, 1)]);
        let cbit = p.poly_eval(&g, &carry_poly, "carry_tuple");
        let xw = Au { v: vsub(&y1.v, &cbit.v), m: vsub(&y1.m, &cbit.m) };
        let xw = p.add_const(&xw, fp_from_i128(-(jr.m_bias as i128)));
        // Freivalds: Y r_j = X (W_int r_j) for two independent coin-tossed probes r_1, r_2, one MAC-only zero test per
        // row and probe: a wrong row passes both with probability <= 1/p61^2.
        const PROBES: usize = 2;
        let rv = p.coin_reveal(coin, PROBES * n);
        if p.checks.freivalds {
            let dot = |v: &[u64], r: &[u64]| v.iter().zip(r).fold(0u64, |acc, (&a, &b)| fp61_add(acc, fp61_mul(a, b)));
            let mut diff = Au::zeros(PROBES * t_rows);
            for j in 0..PROBES {
                let r = &rv[j * n..(j + 1) * n];
                let wr: Vec<u64> = (0..k).map(|kk| (0..n).fold(0u64, |acc, c| fp61_add(acc, fp61_mul(fp_from_i128(self.w.w[kk * n + c] as i128), r[c])))).collect();
                for row in 0..t_rows {
                    diff.v[j * t_rows + row] = fp61_sub(dot(&xw.v[row * n..(row + 1) * n], r), dot(&stack.v[row * k..(row + 1) * k], &wr));
                    diff.m[j * t_rows + row] = fp61_sub(dot(&xw.m[row * n..(row + 1) * n], r), dot(&stack.m[row * k..(row + 1) * k], &wr));
                }
            }
            p.zero_test(&diff);
        }
        // Decryption message window: |Y| <= msg_abs_max (a range check, so `--weaken range` turns it off too).
        if p.checks.range {
            let mm = self.plan.msg_abs_max as u64;
            let kw = 64 - (2 * mm + 1).leading_zeros();
            let shifted = p.add_const(&xw, mm);
            p.range_check(&shifted, kw);
        }
        // 5. X W_int = 16 (X_hi W_int) + X_lo W_int at 2^(fb + 4); per-column scale; back to 2^24.
        let comb = |x: &[u64]| -> Vec<u64> { (0..t * n).map(|i| fp61_mul(fp61_add(fp61_mul(x[i], 1 << LIMB_BITS), x[t * n + i]), self.cs_int[i % n])).collect() };
        let scaled = Au { v: comb(&xw.v), m: comb(&xw.m) };
        p.trunc_v(&scaled, FCS_TOTAL + 6, FCS_TOTAL - 24, true, None)
    }

    /// Two-plane (`Zm`) Mode B: same actively-secure Matrix-LWE `out_proj` outsourcing, using wrap-free two-plane
    /// `trunc_rns` (`80 B/elem`, zero dealer) and `F = 0` `spline_rns` wrap/carry tables end to end.
    pub fn run_zm(&mut self, p: &mut Party, gr: &super::mpc::ring::Aw<super::mpc::ring::Zm>, t: usize) -> super::mpc::ring::Aw<super::mpc::ring::Zm> {
        use super::mpc::ring::{Arith, Aw, Zm};
        use super::mpc::rnsgates::Au2;
        use super::mpc::rnsspline::PointCheck;
        use dark_nonlin::rns_trunc::{m61_add, m61_from_i128, m61_mul, m61_sub};
        use dark_nonlin::vec_spline3pc::VecSplineTable;
        let (k, n) = (self.w.k, self.w.n);
        assert_eq!(gr.len(), t * k);
        let jr = self.plan.jr;
        assert!(self.plan.x_l2_max >= 24.0 * (k as f64).sqrt(), "low limb exceeds the message bound");
        let fx = self.fb + LIMB_BITS;
        let gr2 = gr.to_au2();
        let xf = p.trunc_rns(&gr2, 25 + 4, 25 - fx, None);
        let hi = p.trunc_rns(&xf, fx + 4 + 1, LIMB_BITS, None);
        let lo = Au2 {
            p: Au {
                v: (0..xf.len()).map(|i| fp61_sub(xf.p.v[i], fp61_mul(hi.p.v[i], 1 << LIMB_BITS))).collect(),
                m: (0..xf.len()).map(|i| fp61_sub(xf.p.m[i], fp61_mul(hi.p.m[i], 1 << LIMB_BITS))).collect(),
            },
            q: Au {
                v: (0..xf.len()).map(|i| m61_sub(xf.q.v[i], m61_mul(hi.q.v[i], 1 << LIMB_BITS))).collect(),
                m: (0..xf.len()).map(|i| m61_sub(xf.q.m[i], m61_mul(hi.q.m[i], 1 << LIMB_BITS))).collect(),
            },
        };
        let mut stack = hi;
        stack.p.extend(&lo.p);
        stack.q.extend(&lo.q);
        let off = 1u64 << (fx + 5);
        let xq = p.trunc_mod(&stack.p.v, P61, off, 0, false, fx + 6, off, None, Q5);
        let coin = p.coin_commit("mode-b/freivalds");
        let t_rows = 2 * t;
        let seed_a = public_seed_a();
        let ctx = self.active.next_batch(p, t_rows, &seed_a);
        let a = expand_a5(&seed_a, ctx.batch, t_rows);
        let (x_mine, x_held) = self.active.message_components_zm(p, &ctx, &stack, &xq);
        let tm = Instant::now();
        let prod = self.active.encrypt_and_settle(p, &ctx, &a, jr.delta(), &self.w, &x_mine, &x_held);
        p.net.stats.entry("mode_b_miner_wait".into()).or_default().ms += tm.elapsed().as_secs_f64() * 1e3;
        let db = jr.delta_bits;
        assert!(db >= 4, "modeb run_zm: delta_bits {db} < 4");
        let delta = 1u64 << db;
        let ua = self.active.decrypt_phase_zm(p, &ctx, &a, &prod, &jr);
        let y1 = p.trunc_rns(&ua, 40, db, None);
        let rem = Au2 {
            p: Au {
                v: (0..ua.len()).map(|i| fp61_sub(ua.p.v[i], fp61_mul(delta, y1.p.v[i]))).collect(),
                m: (0..ua.len()).map(|i| fp61_sub(ua.p.m[i], fp61_mul(delta, y1.p.m[i]))).collect(),
            },
            q: Au {
                v: (0..ua.len()).map(|i| m61_sub(ua.q.v[i], m61_mul(delta, y1.q.v[i]))).collect(),
                m: (0..ua.len()).map(|i| m61_sub(ua.q.m[i], m61_mul(delta, y1.q.m[i]))).collect(),
            },
        };
        let carry_tab = [VecSplineTable {
            k_bits: 6,
            frac_bits: 0,
            degree: 0,
            out_bits: 0,
            x_min: -24.0,
            width: 64.0,
            c: vec![(0..64).map(|b| if b < 14 { 3 } else if b < 22 { 2 } else if b < 30 { 1 } else { 0 }).collect()],
        }];
        let carry_spec = SplineSpec { tables: &carry_tab, tab_of: None, in_frac: db - 3, val_bits: db + 2 };
        let c_plus1 = p.spline_rns(&carry_spec, &rem, PointCheck::Hint);
        let cbit = p.add_const2(&c_plus1, -1);
        let xw_raw = Au2 {
            p: Au { v: vsub(&y1.p.v, &cbit.p.v), m: vsub(&y1.p.m, &cbit.p.m) },
            q: Au {
                v: y1.q.v.iter().zip(&cbit.q.v).map(|(&a, &b)| m61_sub(a, b)).collect(),
                m: y1.q.m.iter().zip(&cbit.q.m).map(|(&a, &b)| m61_sub(a, b)).collect(),
            },
        };
        let xw = p.add_const2(&xw_raw, -(jr.m_bias as i128));
        // Freivalds in both planes (Zm).
        const PROBES: usize = 2;
        let rv = p.coin_reveal(coin, PROBES * n);
        if p.checks.freivalds {
            let xw_z: Aw<Zm> = (&xw).into();
            let stack_z: Aw<Zm> = (&stack).into();
            let dot_z = |v: &[(u64, u64)], r: &[(u64, u64)]| v.iter().zip(r).fold((0u64, 0u64), |acc, (&a, &b)| Zm::add(acc, Zm::mul(a, b)));
            let mut diff = Aw::<Zm>::zeros(PROBES * t_rows);
            for j in 0..PROBES {
                let r: Vec<(u64, u64)> = rv[j * n..(j + 1) * n].iter().map(|&v| Zm::from_i128(v as i128)).collect();
                let wr: Vec<(u64, u64)> = (0..k).map(|kk| (0..n).fold((0u64, 0u64), |acc, c| Zm::add(acc, Zm::mul(Zm::from_i128(self.w.w[kk * n + c] as i128), r[c])))).collect();
                for row in 0..t_rows {
                    diff.v[j * t_rows + row] = Zm::sub(dot_z(&xw_z.v[row * n..(row + 1) * n], &r), dot_z(&stack_z.v[row * k..(row + 1) * k], &wr));
                    diff.m[j * t_rows + row] = Zm::sub(dot_z(&xw_z.m[row * n..(row + 1) * n], &r), dot_z(&stack_z.m[row * k..(row + 1) * k], &wr));
                }
            }
            p.zero_test_r::<Zm>(&diff);
        }
        if p.checks.range {
            let mm = self.plan.msg_abs_max as i128;
            let kw = 64 - (2 * mm as u64 + 1).leading_zeros();
            let shifted = p.add_const2(&xw, mm);
            p.range_check_rns(&shifted, kw);
        }
        let cs_q: Vec<u64> = self.cs_int_i128.iter().map(|&v| m61_from_i128(v)).collect();
        let comb_p = |x: &[u64]| -> Vec<u64> { (0..t * n).map(|i| fp61_mul(fp61_add(fp61_mul(x[i], 1 << LIMB_BITS), x[t * n + i]), self.cs_int[i % n])).collect() };
        let comb_q = |x: &[u64]| -> Vec<u64> { (0..t * n).map(|i| m61_mul(m61_add(m61_mul(x[i], 1 << LIMB_BITS), x[t * n + i]), cs_q[i % n])).collect() };
        let scaled = Au2 {
            p: Au { v: comb_p(&xw.p.v), m: comb_p(&xw.p.m) },
            q: Au { v: comb_q(&xw.q.v), m: comb_q(&xw.q.m) },
        };
        let out = p.trunc_rns(&scaled, FCS_TOTAL + 6, FCS_TOTAL - 24, None);
        (&out).into()
    }
}

/// The miner process: receives the three body shares, mines and settles, returns `Y5`.
pub fn miner_main(dir: &std::path::Path, model_dir: &std::path::Path, threads: usize, tamper_miner: bool) -> Result<(), String> {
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
    let mut y5 = out.settled.value().clone();
    if tamper_miner {
        // A product off by one in one entry, with the honest lift: the custodians' settlement must reject it.
        y5[0] += 1;
        eprintln!("miner: TAMPER modeb_miner");
    }
    let claim = encode_settle_claim(&y5, &out.z, &out.header.root);
    let job_ms = tj.elapsed().as_secs_f64() * 1e3;
    for lk in links.iter_mut() {
        lk.send(&claim).map_err(|e| e.to_string())?;
    }
    let st = &out.stats;
    let json = format!(
        "{{\"projection\":\"out_proj\",\"tamper_fired\":{tamper_miner},\"dims_m_k_n\":[{},{},{}],\"t_tok\":{t},\"offline_load_planes_ms\":{offline_ms:.1},\"job_ms\":{job_ms:.1},\
\"mine_ms\":{:.1},\"solve_wall_ms\":{:.1},\"nonces_tried\":{},\"winners\":{},\"prove_tile_ms\":{:.2},\"verify_tile_ms\":{:.2},\"proof_cbor_bytes\":{},\
\"crt5_ms\":{:.2},\"lift_ms\":{:.2},\"settle_ms\":{:.2},\"settle_ok\":{},\"upload_bytes_per_custodian\":{},\"download_y5_lift_bytes_per_custodian\":{},\
\"link_bytes\":[{}]}}",
        st.dims.0, st.dims.1, st.dims.2, st.mine_ms, st.solve_wall_ms, st.nonces_tried, st.winners, st.prove_tile_ms, st.verify_tile_ms, st.proof_cbor_bytes,
        st.crt5_ms, st.lift_ms, st.settle_ms, st.settle_ok, 8 + 5 * t * k, 8 + 12 * t * w.n + 32,
        links.iter().map(|l| format!("{{\"sent\":{},\"recv\":{}}}", l.sent, l.recv)).collect::<Vec<_>>().join(","),
    );
    std::fs::write(dir.join("miner_stats.json"), json).map_err(|e| e.to_string())?;
    Ok(())
}
