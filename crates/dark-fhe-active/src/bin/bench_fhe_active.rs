// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Sizes and timings of the key-share proof and of the fingerprint checks at given dimensions.
//!
//! ```text
//! bench_fhe_active [--k 6144] [--n 5120] [--t 96] [--threads N] [--skip-online] [--out FILE]
//! ```

use dark_fhe_active::coheld::{self, BatchCtx, DecCtx, Fingerprint, FpKey, HeldKey, TAU};
use dark_fhe_active::decrypt::{hint, ActivePlan};
use dark_fhe_active::wf::{self, WfParams, KEY_ROWS};
use dark_fhe_active::wire;
use dark_fhe_active::zq::{self, D_LWE5};
use dark_pouw::bonsai_ternary_pouw::{expand_a5, IntWeight, Mlwe5Key, GROUP};
use dark_pouw::proof_freivalds::weight_digest_i8;
use dsig_lattice_pcs::params::COMMIT_WIRE_BYTES;
use dsig_lattice_pcs::prover::AkitaProof;
use dsig_lattice_pcs::ring64::RING_WIRE_BYTES;
use std::time::Instant;

fn ms<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t0 = Instant::now();
    let v = f();
    (v, t0.elapsed().as_secs_f64() * 1e3)
}

fn opening_breakdown(p: &AkitaProof) -> String {
    let lab = &p.labrador;
    let lab_commits = lab.initial_blocks.len() + lab.rounds.iter().map(|r| r.next_blocks.as_ref().map_or(0, Vec::len)).sum::<usize>();
    let lab_cross: usize = lab.rounds.iter().map(|r| r.laurent_cross.iter().map(Vec::len).sum::<usize>()).sum();
    format!(
        "{{\"total\":{},\"sumcheck_and_tier_evals\":{},\"fold_commitments\":{},\"eval_rings\":{},\"labrador_rounds\":{},\"labrador_commitments\":{},\"labrador_cross_terms\":{},\"labrador_final_witness\":{}}}",
        p.wire_bytes(),
        p.wire_bytes() - 6 * COMMIT_WIRE_BYTES - 9 * RING_WIRE_BYTES - lab.wire_bytes(),
        6 * COMMIT_WIRE_BYTES,
        9 * RING_WIRE_BYTES,
        lab.rounds.len(),
        lab_commits * COMMIT_WIRE_BYTES,
        lab_cross * RING_WIRE_BYTES,
        lab.final_witness.len(),
    )
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    let get = |name: &str| argv.iter().position(|a| a == name).and_then(|i| argv.get(i + 1)).cloned();
    let num = |name: &str, default: usize| get(name).map_or(default, |v| v.parse().expect("number"));
    let (k, n, t) = (num("--k", 6144), num("--n", 5120), num("--t", 96));
    let threads = num("--threads", std::thread::available_parallelism().map_or(1, |v| v.get()));
    dark_pouw::par::set_num_threads(threads);
    let seed = |b: u8| [b; 32];

    let (params, setup_ms) = ms(|| WfParams::setup(k, &seed(1)).expect("supported K"));
    let s = Mlwe5Key::keygen_share(k, 0, &seed(2));
    let e = wf::sample_key_error(&seed(3), 0, k);
    let (st, commit_ms) = ms(|| wf::commit_key(&params, 0, &s, &seed(4)).unwrap());
    let ((ks, pf), prove_ms) = ms(|| wf::prove_key_share(&params, &st, &s, &e, &seed(5), &seed(6)).unwrap());
    let (res, verify_ms) = ms(|| wf::verify_key_share(&params, &seed(5), &ks, &pf));
    assert_eq!(res, Ok(()));
    let proof_bytes = wire::keygen_proof_bytes(&pf);
    assert_eq!(wire::keygen_proof_from(&proof_bytes).as_ref(), Some(&pf));
    let key_share_bytes = wire::key_share_bytes(&ks).len();
    let mut out = format!(
        "{{\"dims_k_n_t\":[{k},{n},{t}],\"threads\":{threads},\"key_rows\":{KEY_ROWS},\"column_vars\":[{},{}],\n\"keygen\":{{\"pcs_setup_ms\":{setup_ms:.1},\"commit_s_ms\":{commit_ms:.1},\"prove_ms\":{prove_ms:.1},\"verify_ms\":{verify_ms:.1},\"proof_bytes\":{},\"key_share_bytes\":{key_share_bytes},\"witness_dependent_field_elements_outside_pcs\":{},\n\"opening_s\":{},\n\"opening_ez\":{}}}",
        params.s_params.shape.num_vars,
        params.ez_params.shape.num_vars,
        proof_bytes.len(),
        pf.leaked_field_elements(),
        opening_breakdown(&pf.open_s),
        opening_breakdown(&pf.open_ez),
    );
    drop((st, pf, params));

    if !argv.iter().any(|a| a == "--skip-online") {
        assert!(k % GROUP == 0, "the toy weight needs K to be a multiple of {GROUP}");
        let mut stw = zq::stream(&seed(7), b"bench-weight", &[]);
        let codes: Vec<i8> = (0..n * k).map(|_| stw.next_mod(3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * k / GROUP).map(|_| 0.01 * (0.85 + 0.3 * stw.next_mod(1000) as f32 / 1000.0)).collect();
        let w = IntWeight::from_ternary("bench", &codes, &scales, n, k, 12);
        let plan = ActivePlan::for_weight(&w, t * n, 1 << 10).expect("plan");
        let w_digest = weight_digest_i8(&w.w, w.k, w.n);
        let pair = seed(8);
        let held = HeldKey { owner: 0, holder: 1, k, s: coheld::derived_key_component(&pair, 0, k), e: coheld::derived_error_component(&pair, 0, k) };
        let (half, key_half_ms) = ms(|| held.key_share_half(&wf::expand_key_a(&seed(5))));
        drop(half);
        let key = FpKey::derive(&seed(9), 0, &seed(10), &w_digest, k, n);
        let (fp, fp_ms) = ms(|| Fingerprint::build(&held, &key, &w));
        let (hint_u, hint_ms) = ms(|| hint(&s, &w));
        let ctx = BatchCtx { key_id: seed(10), seed_a: seed(11), batch: 0, t };
        let dctx = DecCtx { batch: ctx, ct_digest: seed(12), w_digest };
        let a = expand_a5(&ctx.seed_a, 0, t);
        let x: Vec<u64> = zq::uniform_rows(&seed(13), b"x", &[], t, k);
        let zero_x = vec![0u64; t * k];
        let e0 = coheld::noise_component(&pair, &ctx, 0, k);
        let e1 = coheld::noise_component(&seed(14), &ctx, 0, k);
        let (body, body_ms) = ms(|| coheld::body_share(0, &ctx, &a, &s, k, plan.jr.delta(), [&x, &zero_x], [&e0, &e1]));
        let (bh, body_half_ms) = ms(|| coheld::body_half(&fp, &key, &a, t, plan.jr.delta(), &x, &e0));
        let (tag, body_tag_ms) = ms(|| zq::matmul(&body.body, t, k, &key.eta, TAU));
        assert_eq!((tag.len(), bh.len()), (t * TAU, t * TAU));
        let m0 = coheld::mask_component(&pair, &dctx, 0, n);
        let m1 = coheld::mask_component(&seed(14), &dctx, 0, n);
        let (pd, partial_ms) = ms(|| coheld::partial_dec(0, &dctx, &a, &hint_u, n, [&m0, &m1]));
        let (dh, dec_half_ms) = ms(|| coheld::dec_half(&fp, &key, &a, t, &m0));
        let (dtag, dec_tag_ms) = ms(|| zq::matmul(&pd.d, t, n, &key.xi, TAU));
        assert_eq!((dtag.len(), dh.len()), (t * TAU, t * TAU));
        out += &format!(
            ",\n\"offline\":{{\"coholder_key_share_half_ms\":{key_half_ms:.1},\"coholder_fingerprints_ms\":{fp_ms:.1},\"fingerprint_bytes\":{},\"owner_hint_ms\":{hint_ms:.1},\"owner_hint_bytes\":{},\"key_component_bytes\":{}}},\n\"online\":{{\"delta_bits\":{},\"flood_bound\":{},\"fail_log2\":{:.1},\"owner_body_share_ms\":{body_ms:.1},\"coholder_body_half_ms\":{body_half_ms:.1},\"coholder_body_tag_ms\":{body_tag_ms:.1},\"owner_partial_decryption_ms\":{partial_ms:.1},\"coholder_partial_half_ms\":{dec_half_ms:.1},\"coholder_partial_tag_ms\":{dec_tag_ms:.1},\"body_share_bytes\":{},\"partial_decryption_bytes\":{},\"half_bytes\":{}}}",
            fp.bytes(),
            4 * hint_u.len(),
            5 * (D_LWE5 + KEY_ROWS) * k,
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
