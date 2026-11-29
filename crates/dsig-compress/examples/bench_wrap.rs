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

        // The wrap.
        let t0 = Instant::now();
        let params = WrapParams::new(instances).unwrap();
        let setup_ms = ms(t0);
        let t0 = Instant::now();
        let mut extra_claim: Option<BinClaim> = None;
        let (_, proof, ()) = prove_wrapped(&params, Variant::Keccak24, &inputs, &mut BinTranscript::new(b"bench"), |t, words, _| {
            let z = t.challenge_exts(params.bit_vars);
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
            verify_wrapped(&params, Variant::Keccak24, &decoded, &mut BinTranscript::new(b"bench"), |t| {
                let z = t.challenge_exts(params.bit_vars);
                t.absorb_ext(b"extra", &[extra_v]);
                Ok::<_, WrapError>(vec![(z, extra_v)])
            })
            .unwrap();
            best = best.min(ms(t0));
        }
        println!(
            "2^{log_b} perms  wrap (bridge l1={}, l2={}): root {:.1} + gkr {:.1} + batch {:.1} + bridge {:.1} + opening {:.1} = {:.1} KiB; setup {setup_ms:.0} ms, prove {prove_ms:.0} ms, decode {decode_ms:.1} ms, verify {best:.1} ms (best of 5)",
            params.bridge_l1,
            params.bridge_l2(),
            kib(sizes.root),
            kib(sizes.gkr),
            kib(sizes.batch),
            kib(sizes.bridge),
            kib(sizes.opening),
            kib(sizes.total()),
        );
        let o = &decoded.opening;
        let lab = &o.labrador;
        let commits = lab.initial_blocks.len() + lab.rounds.iter().map(|r| r.next_blocks.as_ref().map_or(0, Vec::len)).sum::<usize>();
        let cross: usize = lab.rounds.iter().map(|r| r.laurent_cross.iter().map(Vec::len).sum::<usize>()).sum();
        println!(
            "           opening: sumcheck {:.1} + tier evaluations {:.1} + 6 fold commitments {:.1} + 9 eval rings {:.1} + LaBRADOR [{} block commitments {:.1} + {} cross terms {:.1} + final witness {:.1}] KiB; {} LaBRADOR rounds",
            kib((o.sumcheck_msgs.len() * 3 + 1) * 40 + 17),
            kib((o.tier0_e4.len() + o.tier1_e4.iter().map(Vec::len).sum::<usize>()) * 160),
            kib(6 * 5856),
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
