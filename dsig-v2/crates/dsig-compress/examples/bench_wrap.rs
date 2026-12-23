//! Sizes and times of the `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail wrap against
//! `BinPcs` on the same permutations, with the three claims of the leanXMSS aggregate. The wrap is
//! measured at both `Ring71` tiers: `Standard128` is the one a 128-bit `BinPcs` target is wrapped
//! at and the one to set beside the `BinPcs` rows printed here; `Everyday80` is the 80-bit class.
//!
//! `RUSTFLAGS="-C target-cpu=native" cargo run --release -p dsig-compress --example bench_wrap [log2 instances ...]`

use std::time::Instant;

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinPcsError, BinTarget, BinTranscript};
use dsig_compress::{BinClaim, SecurityTier, WrapError, WrapParams, WrappedProof, prove_wrapped, verify_wrapped};
use dsig_field::keccak::State;
use dsig_field::par;
use dsig_keccak_gkr::{GkrError, Variant, prove_committed_with, verify_committed_with};
use dsig_lattice_pcs::fold_rel::BridgeMaskClaim;
use dsig_lattice_pcs::outer_lab::{HCommitMsg, TCommitMsg};
use dsig_lattice_pcs::params::ColumnKind;
use dsig_lattice_pcs::ring71::{RING71_WIRE_BYTES, root_hermite_delta0_ring71};
use dsig_lattice_pcs::verifier::verify_open_linear_with_mask;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn kib(bytes: usize) -> f64 {
    bytes as f64 / 1024.0
}

fn main() {
    let logs: Vec<usize> = std::env::args().skip(1).filter_map(|s| s.parse().ok()).collect();
    let logs = if logs.is_empty() { vec![8, 9, 10] } else { logs };
    println!("threads={}", par::threads());
    for log_b in logs {
        let instances = 1usize << log_b;
        let mut x = 0x243f_6a88_85a3_08d3u64 ^ log_b as u64;
        let inputs: Vec<State> = (0..instances)
            .map(|_| {
                core::array::from_fn(|_| {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    x
                })
            })
            .collect();

        // BinPcs reference.
        for target in [BinTarget::Qrom128, BinTarget::Classical128] {
            let t0 = Instant::now();
            let mut extra_v = None;
            let (_, proof, ()) = prove_committed_with(
                Variant::Keccak24,
                &inputs,
                target,
                dsig_binfield::Destination::Chain,
                &mut BinTranscript::new(b"bench"),
                |t, words, _| {
                    let z = t.challenge_exts(12 + log_b);
                    let v = mle_eval_bits(words, &z);
                    t.absorb_ext(b"extra", &[v]);
                    extra_v = Some(v);
                    Ok::<_, BinPcsError>((vec![(z, v)], ()))
                },
            )
            .unwrap();
            let prove_ms = ms(t0);
            let extra_v = extra_v.unwrap();
            let mut best = f64::MAX;
            for _ in 0..5 {
                let t0 = Instant::now();
                verify_committed_with(
                    Variant::Keccak24,
                    instances,
                    target,
                    dsig_binfield::Destination::Chain,
                    &proof.commitment,
                    &proof,
                    &mut BinTranscript::new(b"bench"),
                    |t| {
                        let z = t.challenge_exts(12 + log_b);
                        t.absorb_ext(b"extra", &[extra_v]);
                        Ok::<_, GkrError>(vec![(z, extra_v)])
                    },
                )
                .unwrap();
                best = best.min(ms(t0));
            }
            println!(
                "2^{log_b} perms  BinPcs {target:?}: gkr {:.1} + commitment and opening {:.1} = {:.1} KiB; prove {prove_ms:.0} ms, verify {best:.1} ms (best of 5)",
                kib(proof.gkr_size_bytes()),
                kib(50 + proof.pcs.to_bytes().len()),
                kib(proof.to_bytes().len()),
            );
        }

        for (tier, checkpointed) in [
            (SecurityTier::Standard128, false),
            (SecurityTier::Standard128, true),
            (SecurityTier::Everyday80, false),
            (SecurityTier::Everyday80, true),
        ] {
            let build = || {
                if checkpointed {
                    WrapParams::checkpointed_with_tier(instances, tier)
                } else {
                    WrapParams::with_tier(instances, tier)
                }
            };
            let t0 = Instant::now();
            let params = build().unwrap();
            let setup_cold_ms = ms(t0);
            let t0 = Instant::now();
            let _cached = build().unwrap();
            let setup_cached_ms = ms(t0);

            let t0 = Instant::now();
            let mut extra_claim: Option<BinClaim> = None;
            let (_, proof, ()) =
                prove_wrapped(&params, params.variant, &inputs, &mut BinTranscript::new(b"bench"), |t, words, _| {
                    let z = t.challenge_exts(params.io_vars);
                    let v = mle_eval_bits(words, &z);
                    t.absorb_ext(b"extra", &[v]);
                    extra_claim = Some((z.clone(), v));
                    Ok::<_, WrapError>((vec![(z, v)], ()))
                })
                .unwrap();
            let prove_ms = ms(t0);
            let (_, extra_v) = extra_claim.unwrap();
            let bytes = proof.to_bytes(&params);
            let sizes = proof.bytes(&params);
            let t0 = Instant::now();
            let decoded = WrappedProof::from_bytes(&params, sizes.gkr, &bytes).unwrap();
            let decode_ms = ms(t0);

            let mut best = f64::MAX;
            for _ in 0..5 {
                let t0 = Instant::now();
                verify_wrapped(&params, params.variant, &decoded, &mut BinTranscript::new(b"bench"), |t| {
                    let z = t.challenge_exts(params.io_vars);
                    t.absorb_ext(b"extra", &[extra_v]);
                    Ok::<_, WrapError>(vec![(z, extra_v)])
                })
                .unwrap();
                best = best.min(ms(t0));
            }
            println!(
                "2^{log_b} perms  Ring71-wrap {tier:?}{} (l1={}, l2={}): root {:.1} + batch {:.1} + bridge {:.1} + opening {:.1} = OUTER {:.1} KiB (+ gkr {:.1} = total {:.1} KiB); setup {setup_cold_ms:.0}/{setup_cached_ms:.3} ms, prove {prove_ms:.0} ms, decode {decode_ms:.1} ms, verify {best:.1} ms",
                if checkpointed { ", 12L GKR" } else { "" },
                params.bridge_l1,
                params.bridge_l2(),
                kib(sizes.root),
                kib(sizes.batch),
                kib(sizes.bridge),
                kib(sizes.opening),
                kib(sizes.outer()),
                kib(sizes.gkr),
                kib(sizes.total()),
            );

            if !checkpointed {
                let mut t = BinTranscript::new(b"bench");
                t.absorb_header(b"dsig-compress/params", &params.descriptor());
                let root_bytes = decoded.root.to_wire_bytes();
                let t0 = Instant::now();
                let claims = dsig_keccak_gkr::verify(Variant::Keccak24, instances, &root_bytes, &decoded.gkr, &mut t).unwrap();
                let gkr_ms = ms(t0);
                let (mut out_pt, mut in_pt) = (claims[0].point.clone(), claims[1].point.clone());
                out_pt.push(BinExt::ONE);
                in_pt.push(BinExt::ZERO);
                let z = t.challenge_exts(params.bit_vars);
                t.absorb_ext(b"extra", &[extra_v]);
                let claims: Vec<BinClaim> = vec![(out_pt, claims[0].value), (in_pt, claims[1].value), (z, extra_v)];
                let t0 = Instant::now();
                let (point, value) = dsig_compress::verify_claim_batch(&claims, &decoded.batch, &mut t).unwrap();
                let batch_ms = ms(t0);
                let t0 = Instant::now();
                let form = dsig_compress::verify_bridge(&point, value, params.bridge_l1, &decoded.bridge, &mut t).unwrap();
                let bridge_ms = ms(t0);
                let mc = BridgeMaskClaim { eta_powers: &form.eta_powers, mask_eval: form.mask_eval };
                let t0 = Instant::now();
                verify_open_linear_with_mask(
                    &params.outerlab,
                    &decoded.root,
                    &form,
                    form.value,
                    ColumnKind::Bit,
                    None,
                    Some(mc),
                    &decoded.opening,
                    &mut t,
                )
                .unwrap();
                let open_ms = ms(t0);
                let s = &params.outerlab.shape;
                let (plan, _) = params.outerlab.lab_for(ColumnKind::Bit);
                let d0_b = root_hermite_delta0_ring71(s.beta_b_sq, s.kappa_0);
                let d0_a = root_hermite_delta0_ring71(s.beta_a_sq, s.kappa_1);
                println!(
                    "           stages: gkr {gkr_ms:.1} + batch {batch_ms:.1} + bridge parity {bridge_ms:.1} + lattice opening (including bridge weight) {open_ms:.1} ms"
                );
                let o = &decoded.opening;
                let fb_b = if o.fastbool_proj.is_some() {
                    dsig_lattice_pcs::fastbool::FASTBOOL_PROJ_WIRE_BYTES
                } else {
                    0
                };
                let sc_b = fb_b + o.sumcheck_msgs.wire_bytes() + 40 + 17;
                let row_b = o.row_evals.len() * 40;
                let uv_b = o.u_v.len() * RING71_WIRE_BYTES;
                let mut lab_t_b = 0usize;
                let mut lab_h_b = 0usize;
                let mut lab_jl_b = 0usize;
                for r in &o.outer_lab.rounds {
                    lab_t_b += match &r.t_msg {
                        TCommitMsg::Outer(c) => c.len() * RING71_WIRE_BYTES,
                        TCommitMsg::Direct(cs) => cs.iter().map(Vec::len).sum::<usize>() * RING71_WIRE_BYTES,
                    };
                    lab_h_b += match &r.h_msg {
                        HCommitMsg::Outer(c) => c.len() * RING71_WIRE_BYTES,
                        HCommitMsg::Direct(hs) => hs.len() * RING71_WIRE_BYTES,
                    };
                    lab_jl_b += r.jl.projection.len() + 3 * RING71_WIRE_BYTES;
                }
                let fin_b = o.outer_lab.final_witness.len();
                println!(
                    "           opening: sumcheck {:.1} + row_evals {:.1} + u_v {:.1} + lab[t {:.1} + h {:.1} + jl {:.1} + fin {:.1}] KiB | shape={}x{} k0={}(d0={d0_b:.4}) k1={}(d0={d0_a:.4}) lab_rounds={}",
                    kib(sc_b),
                    kib(row_b),
                    kib(uv_b),
                    kib(lab_t_b),
                    kib(lab_h_b),
                    kib(lab_jl_b),
                    kib(fin_b),
                    s.m_rows,
                    s.n_col,
                    s.kappa_0,
                    s.kappa_1,
                    plan.rounds.len(),
                );
            }
        }
    }
}
