// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Sizes and timings of the fingerprint checks of `dark_pouw::coheld5` at given dimensions.
//!
//! ```text
//! bench_fhe_active [--k 6144] [--n 5120] [--t 96] [--threads N] [--out FILE]
//! ```

use dark_fhe_active::coheld::{self, hint, BatchCtx, DecCtx, Fingerprint, FpKey, HeldKey, TAU};
use dark_fhe_active::decrypt::ActivePlan;
use dark_fhe_active::zq::{self, D_LWE5};
use dark_pouw::bonsai_ternary_pouw::{expand_a5, IntWeight, GROUP};
use dark_pouw::proof_freivalds::weight_digest_i8;
use std::time::Instant;

fn ms<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t0 = Instant::now();
    let v = f();
    (v, t0.elapsed().as_secs_f64() * 1e3)
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    let get = |name: &str| argv.iter().position(|a| a == name).and_then(|i| argv.get(i + 1)).cloned();
    let num = |name: &str, default: usize| get(name).map_or(default, |v| v.parse().expect("number"));
    let (k, n, t) = (num("--k", 6144), num("--n", 5120), num("--t", 96));
    let threads = num("--threads", std::thread::available_parallelism().map_or(1, |v| v.get()));
    dark_pouw::par::set_num_threads(threads);
    let seed = |b: u8| [b; 32];

    // Owner 0's key share from its two pair seeds (8 and 14), as `coheld5` derives it.
    let s = coheld::key_share(&coheld::key_component(&seed(8), 0, &seed(10), k), &coheld::key_component(&seed(14), 0, &seed(10), k));
    let mut out = format!("{{\"dims_k_n_t\":[{k},{n},{t}],\"threads\":{threads}");
    {
        assert!(k % GROUP == 0, "the toy weight needs K to be a multiple of {GROUP}");
        let mut stw = zq::stream(&seed(7), b"bench-weight", &[]);
        let codes: Vec<i8> = (0..n * k).map(|_| stw.next_mod(3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * k / GROUP).map(|_| 0.01 * (0.85 + 0.3 * stw.next_mod(1000) as f32 / 1000.0)).collect();
        let w = IntWeight::from_ternary("bench", &codes, &scales, n, k, 12);
        let plan = ActivePlan::for_weight(&w, t * n, 1 << 10).expect("plan");
        let w_digest = weight_digest_i8(&w.w, w.k, w.n);
        let pair = seed(8);
        let (held, key_comp_ms) = ms(|| HeldKey::derive(&pair, 0, 1, &seed(10), k));
        let key = FpKey::derive(&seed(9), 0, &seed(10), &w_digest, k, n);
        let (fp, fp_ms) = ms(|| Fingerprint::build(&held, &key, &w));
        let (hint_u, hint_ms) = ms(|| hint(&s, &w));
        let ctx = BatchCtx { key_id: seed(10), seed_a: seed(11), batch: 0, t };
        let dctx = DecCtx { batch: ctx, ct_digest: seed(12), w_digest };
        let a = expand_a5(&ctx.seed_a, 0, t);
        let x: Vec<u64> = zq::uniform_rows(&seed(13), b"x", &[], t, k);
        let e0 = coheld::noise_component(&pair, &ctx, 0, k);
        let e1 = coheld::noise_component(&seed(14), &ctx, 0, k);
        let (pi0, pi1) = (coheld::body_mask(&pair, &ctx, 0, k), coheld::body_mask(&seed(14), &ctx, 1, k));
        let (body, body_ms) = ms(|| coheld::body_share(0, &ctx, &a, &s, k, plan.jr.delta(), &x, [&e0, &e1], [&pi0, &pi1]));
        let (bh, body_half_ms) = ms(|| coheld::body_half(&fp, &key, &a, t, plan.jr.delta(), Some(&x), &e0, &pi0));
        let (tag, body_tag_ms) = ms(|| zq::matmul(&body.body, t, k, &key.eta, TAU));
        assert_eq!((tag.len(), bh.len()), (t * TAU, t * TAU));
        let m0 = coheld::mask_component(&pair, &dctx, 0, n);
        let m1 = coheld::mask_component(&seed(14), &dctx, 0, n);
        let (pd, partial_ms) = ms(|| coheld::partial_dec(0, &dctx, &a, &hint_u, n, [&m0, &m1]));
        let (dh, dec_half_ms) = ms(|| coheld::dec_half(&fp, &key, &a, t, &m0));
        let (dtag, dec_tag_ms) = ms(|| zq::matmul(&pd.d, t, n, &key.xi, TAU));
        assert_eq!((dtag.len(), dh.len()), (t * TAU, t * TAU));
        out += &format!(
            ",\n\"offline\":{{\"coholder_key_component_ms\":{key_comp_ms:.1},\"coholder_fingerprints_ms\":{fp_ms:.1},\"fingerprint_bytes\":{},\"owner_hint_ms\":{hint_ms:.1},\"owner_hint_bytes\":{},\"key_component_bytes_if_stored_as_trits\":{}}},\n\"online\":{{\"delta_bits\":{},\"flood_bound\":{},\"fail_log2\":{:.1},\"owner_body_share_ms\":{body_ms:.1},\"coholder_body_half_ms\":{body_half_ms:.1},\"coholder_body_tag_ms\":{body_tag_ms:.1},\"owner_partial_decryption_ms\":{partial_ms:.1},\"coholder_partial_half_ms\":{dec_half_ms:.1},\"coholder_partial_tag_ms\":{dec_tag_ms:.1},\"body_share_bytes\":{},\"partial_decryption_bytes\":{},\"half_bytes\":{}}}",
            fp.bytes(),
            4 * hint_u.len(),
            D_LWE5 * k,
            plan.jr.delta_bits,
            plan.flood_bound,
            plan.fail_log2,
            5 * body.body.len(),
            5 * pd.d.len(),
            5 * t * TAU,
        );
    }
    out += "}\n";
    match get("--out") {
        Some(path) => std::fs::write(&path, out).expect("write --out"),
        None => print!("{out}"),
    }
}
