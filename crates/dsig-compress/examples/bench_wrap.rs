//! Sizes and times of the wrapped committed `Keccak-GKR` against the `BinPcs` one, on the same
//! permutations, with the three claims the leanXMSS aggregate opens (two GKR boundaries and one
//! further claim standing in for the wiring claim).
//!
//! `cargo run --release -p dsig-compress --example bench_wrap [log2 instances ...]` (default
//! `8 9 10`: the tables of a 1, 2 and 5 signature aggregate). `DSIG_THREADS` sets the worker
//! threads. The inputs are pseudorandom; sizes and times do not depend on them.

use std::time::Instant;

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinPcsError, BinTarget, BinTranscript};
use dsig_compress::{BinClaim, WrapError, WrapParams, WrappedProof, prove_wrapped, verify_wrapped};
use dsig_field::keccak::State;
use dsig_field::par;
use dsig_keccak_gkr::{GkrError, Variant, prove_committed_with, verify_committed_with};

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

        // BinPcs reference, both targets.
        for target in [BinTarget::Qrom128, BinTarget::Classical128] {
            let t0 = Instant::now();
            let mut extra_v = None;
            let (_, proof, ()) = prove_committed_with(Variant::Keccak24, &inputs, target, &mut BinTranscript::new(b"bench"), |t, words, _| {
                let z = t.challenge_exts(12 + log_b);
                let v = mle_eval_bits(words, &z);
                t.absorb_ext(b"extra", &[v]);
                extra_v = Some(v);
                Ok::<_, BinPcsError>((vec![(z, v)], ()))
            })
            .unwrap();
            let prove_ms = ms(t0);
            let extra_v = extra_v.unwrap();
            let mut best = f64::MAX;
            for _ in 0..5 {
                let t0 = Instant::now();
                verify_committed_with(Variant::Keccak24, instances, target, &proof.commitment, &proof, &mut BinTranscript::new(b"bench"), |t| {
                    let z = t.challenge_exts(12 + log_b);
                    t.absorb_ext(b"extra", &[extra_v]);
                    Ok::<_, GkrError>(vec![(z, extra_v)])
                })
                .unwrap();
                best = best.min(ms(t0));
            }
            println!(
                "2^{log_b} perms  BinPcs {target:?}: gkr {:.1} + commitment and opening {:.1} = {:.1} KiB; prove {prove_ms:.0} ms, verify {best:.1} ms (best of 5)",
                kib(proof.gkr.proof_size_bytes()),
                kib(50 + proof.pcs.to_bytes().len()),
                kib(proof.to_bytes().len()),
            );
        }

        // The wrap, over the 24-layer and the 12-layer checkpointed GKR.
        for checkpointed in [false, true] {
            let t0 = Instant::now();
            let params = if checkpointed { WrapParams::checkpointed(instances) } else { WrapParams::new(instances) }.unwrap();
            let setup_ms = ms(t0);
            let t0 = Instant::now();
            let mut extra_claim: Option<BinClaim> = None;
            let (_, proof, ()) = prove_wrapped(&params, params.variant, &inputs, &mut BinTranscript::new(b"bench"), |t, words, _| {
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
                "2^{log_b} perms  wrap{} (bridge l1={}, l2={}): root {:.1} + gkr {:.1} + batch {:.1} + bridge {:.1} + opening {:.1} = {:.1} KiB; setup {setup_ms:.0} ms, prove {prove_ms:.0} ms, decode {decode_ms:.1} ms, verify {best:.1} ms (best of 5)",
                if checkpointed { ", 12-layer GKR" } else { "" },
                params.bridge_l1,
                params.bridge_l2(),
                kib(sizes.root),
                kib(sizes.gkr),
                kib(sizes.batch),
                kib(sizes.bridge),
                kib(sizes.opening),
                kib(sizes.total()),
            );
            // The verifier's stages, timed one by one on the same transcript (single run), for the
            // 24-layer layout.
            if !checkpointed {
                use dsig_binfield::BinExt;
                use dsig_lattice_pcs::params::ColumnKind;
                use dsig_lattice_pcs::verifier::verify_open_linear;
                let mut t = BinTranscript::new(b"bench");
                t.absorb(b"dsig-compress/params", &params.descriptor());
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
                let (point, value) = dsig_compress::verify_batch(&claims, &decoded.batch, &mut t).unwrap();
                let batch_ms = ms(t0);
                let t0 = Instant::now();
                let form = dsig_compress::verify_bridge(&point, value, params.bridge_l1, &decoded.bridge, &mut t).unwrap();
                let bridge_ms = ms(t0);
                let mut weight_ms = 0.0;
                let t0 = Instant::now();
                verify_open_linear(
                    &params.akita,
                    &decoded.root,
                    |z| {
                        let t1 = Instant::now();
                        let w = form.weight_at(z);
                        weight_ms = ms(t1);
                        w
                    },
                    form.value,
                    ColumnKind::Bit,
                    None,
                    &decoded.opening,
                    t.inner_mut(),
                )
                .unwrap();
                let open_ms = ms(t0) - weight_ms;
                println!(
                    "           verifier stages: gkr {gkr_ms:.1} + batch {batch_ms:.1} + bridge parity {bridge_ms:.1} + bridge weight {weight_ms:.1} + lattice opening {open_ms:.1} ms; LaBRADOR witness {} rings",
                    params.akita.shape.labrador_witness_len(ColumnKind::Bit),
                );
            }
            let o = &decoded.opening;
            let lab = &o.labrador;
            let commits = lab.initial_blocks.len() + lab.rounds.iter().map(|r| r.next_blocks.as_ref().map_or(0, Vec::len)).sum::<usize>();
            let cross: usize = lab.rounds.iter().map(|r| r.laurent_cross.iter().map(Vec::len).sum::<usize>()).sum();
            println!(
                "           opening: sumcheck {:.1} + tier evaluations {:.1} + 9 eval rings {:.1} + LaBRADOR [{} block commitments {:.1} + {} cross terms {:.1} + final witness {:.1}] KiB; {} LaBRADOR rounds",
                kib((o.sumcheck_msgs.len() * 3 + 1) * 40 + 17),
                kib((o.tier0_e4.len() + o.tier1_e4.iter().map(Vec::len).sum::<usize>()) * 160),
                kib(9 * 488),
                commits,
                kib(commits * 5856),
                cross,
                kib(cross * 488),
                kib(lab.final_witness.len()),
                lab.rounds.len(),
            );
        }
    }
}
