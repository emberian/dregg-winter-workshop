//! Release benchmark of Binary-Tower `Keccak-f[1600]` GKR + 1-bit-per-bit `TurboSHAKE256` `BinPcs`
//! on 500 `sphincs` post-quantum signatures (`257,500` permutations, padded to `262,144 = 2^18`).

use std::time::Instant;

use dsig_agg::batch::trace_sphincs_batch;
use dsig_agg::envelope::{BoundEnvelope, EnvelopeClaim, sphincs_batch_vk};
use dsig_agg::sphincs::{self, Message, PublicKey, Signature};
use dsig_agg::threshold::ThresholdSigner;
use dsig_binfield::{BinPcsParams, BinTarget, BinTranscript};
use dsig_field::keccak::hash_leaf;
use dsig_field::par;
use dsig_keccak_gkr::{Variant, prove_committed, verify_committed_with_target};

fn build_fixtures(count: usize) -> (Vec<(PublicKey, Message)>, Vec<Signature>) {
    let seed = [42u8; 32];
    let coins: [u8; 160] = core::array::from_fn(|i| (i * 37 + 9) as u8);
    let threshold = ThresholdSigner::deal(&seed, &coins);
    let pk = threshold.public_key;

    let unique = count.clamp(1, 44);
    let mut msgs: Vec<Message> = (1..=unique)
        .map(|i| {
            let mut m = [0u8; 32];
            m[24..].copy_from_slice(&(i as u64).to_be_bytes());
            m
        })
        .collect();
    msgs.sort_unstable();

    let sig0 = threshold.sign(&msgs[0]);
    let rest_sigs: Vec<Signature> = par::map_range(unique - 1, 1, |k| sphincs::sign(&seed, &msgs[k + 1]));
    let mut uniq_sigs = Vec::with_capacity(unique);
    uniq_sigs.push(sig0);
    uniq_sigs.extend(rest_sigs);

    let entries = (0..count).map(|i| (pk, msgs[i % unique])).collect();
    let sigs = (0..count).map(|i| uniq_sigs[i % unique].clone()).collect();
    (entries, sigs)
}

fn main() {
    let count: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(500);
    println!("threads={} signatures={count}", par::threads());

    let t_setup = Instant::now();
    let (entries, sigs) = build_fixtures(count);
    println!("fixture_sign_s={:.3}", t_setup.elapsed().as_secs_f64());

    let t_trace = Instant::now();
    let inputs = trace_sphincs_batch(&entries, &sigs).expect("all signatures verify");
    let trace_s = t_trace.elapsed().as_secs_f64();
    let active_perms = count * sphincs::VERIFY_PERMUTATIONS;
    let padded_perms = inputs.len();
    let bit_vars = 11 + padded_perms.trailing_zeros() as usize + 1;
    let committed_bits = 1u64 << bit_vars;
    let committed_gf64_words = committed_bits / 64;
    println!(
        "active_perms={active_perms} padded_perms={padded_perms} trace_s={trace_s:.4} committed_bits={committed_bits} (2^{bit_vars}) committed_gf64_words={committed_gf64_words} ({:.1} MiB)",
        (committed_gf64_words * 8) as f64 / (1024.0 * 1024.0)
    );

    let anchor = hash_leaf(b"dsig-v2/bench-anchor");
    let vk = sphincs_batch_vk();
    let env = BoundEnvelope {
        anchor,
        vk_digest: vk,
        claim: EnvelopeClaim::SphincsBatch { boundary_root: [0u8; 50], entries },
        proof_bytes: Vec::new(),
    };
    let binding = env.binding_digest();

    for (label, target) in [
        ("QROM-128 (t=2^64, CDHZ25+CPO)", BinTarget::Qrom128),
        ("Classical-128 (t=2^64, ROM)", BinTarget::Classical128),
    ] {
        let pcs_params = BinPcsParams::new(bit_vars, 2, 3, target).unwrap();
        let mut tp = BinTranscript::new(b"dsig-v2/sphincs-keccak-batch/v1");
        tp.absorb_digest(b"envelope-binding", &binding);

        let t0 = Instant::now();
        let (_, proof) = prove_committed(Variant::Keccak24, &inputs, target, &mut tp).unwrap();
        let prove_s = t0.elapsed().as_secs_f64();

        let wire = proof.to_bytes();
        let gkr_kib = proof.gkr.proof_size_bytes() as f64 / 1024.0;
        let pcs_kib = proof.pcs.to_bytes().len() as f64 / 1024.0;
        let total_kib = wire.len() as f64 / 1024.0;

        let mut tv = BinTranscript::new(b"dsig-v2/sphincs-keccak-batch/v1");
        tv.absorb_digest(b"envelope-binding", &binding);
        let t1 = Instant::now();
        verify_committed_with_target(Variant::Keccak24, padded_perms, target, &proof.commitment, &proof, &mut tv)
            .expect("verifies");
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        println!(
            "target=\"{label}\" queries={} rbr_bits={:.2} qrom_bits={:.2} classical_bits={:.2} prove_s={prove_s:.3} ({:.0} active_perms/s, {:.0} padded_perms/s) verify_ms={verify_ms:.2} gkr_kib={gkr_kib:.2} pcs_kib={pcs_kib:.2} total_proof_kib={total_kib:.2} ({} B)",
            pcs_params.queries,
            pcs_params.rbr_bits,
            pcs_params.qrom_bits,
            pcs_params.classical_bits,
            active_perms as f64 / prove_s,
            padded_perms as f64 / prove_s,
            wire.len()
        );
    }
}
