// SPDX-License-Identifier: AGPL-3.0-or-later
//! Times one confidential 64-bit transfer of `dsig_lattice_pcs::conf_transfer`: key generation,
//! the sender's proof, the check, and the sizes on the wire. `DSIG_THREADS` sets the threads.
use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::conf_transfer::{
    COUNT_BITS, MSG_SHIFT, NOISE_BITS, TransferCrs, TransferParams, apply_transfer, delta, encrypt, keygen,
    prove_transfer, verify_transfer,
};
use dsig_lattice_pcs::ring71::SecurityTier;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn main() {
    let runs: usize = std::env::var("RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(9).max(1);
    println!("threads={} runs={runs}", dsig_field::par::threads());
    for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
        let t0 = Instant::now();
        let params = TransferParams::new(tier).expect("parameters");
        let crs = TransferCrs::setup(&params, [0x51; 32]);
        let setup = t0.elapsed();
        let sh = params.shape();
        println!(
            "tier={tier:?} rank={} witness_rings={} binary_rings={} log2_delta={:.2} msg_shift={MSG_SHIFT} noise_bits={NOISE_BITS} count_bits={COUNT_BITS}",
            params.rank(),
            sh.s_rings,
            sh.cb_rings.len(),
            (delta() as f64).log2(),
        );
        println!(
            "  witness_bound={} key_bound={} fresh_noise_bound={} (2^{:.2}) max_credits={} setup={setup:?}",
            params.witness_bound(),
            params.key_bound(),
            params.fresh_noise_bound(),
            (params.fresh_noise_bound() as f64).log2(),
            params.max_credits(),
        );
        let mut rng = XofRng::from_seed([0x77; 32]);
        let (sk_a, pk_a) = keygen(&params, &crs, &mut rng);
        let (sk_b, pk_b) = keygen(&params, &crs, &mut rng);
        let start_a = 0xfedc_ba98_7654_3210u64;
        let start_b = 0x0000_0000_dead_beefu64;
        let mut a = encrypt(&params, &crs, &pk_a, start_a, &mut rng);
        let mut b = encrypt(&params, &crs, &pk_b, start_b, &mut rng);
        let amount = 0x0123_4567_89ab_cdefu64;

        let (mut prove_ms, mut verify_ms) = (Vec::new(), Vec::new());
        let mut last = None;
        let mut attempts = (0u32, 0u32, 0u32);
        for _ in 0..runs {
            let mut tr = Transcript::new(b"bench-conf-transfer");
            let t = Instant::now();
            let (tx, stats) =
                prove_transfer(&params, &crs, &sk_a, &pk_a, &pk_b, &a, amount, &mut tr, &mut rng).expect("proof");
            prove_ms.push(t.elapsed().as_secs_f64() * 1e3);
            attempts.0 += stats.proj_restarts;
            attempts.1 += stats.zbar_rejections;
            attempts.2 += stats.opening_rejections;
            let mut tr = Transcript::new(b"bench-conf-transfer");
            let t = Instant::now();
            assert!(verify_transfer(&params, &crs, &pk_a, &pk_b, a.ciphertext(), &tx, &mut tr));
            verify_ms.push(t.elapsed().as_secs_f64() * 1e3);
            last = Some(tx);
        }
        let tx = last.unwrap();
        let (ct_bytes, proof_bytes) = tx.wire_bytes(&params);
        let mut tr = Transcript::new(b"bench-conf-transfer");
        assert!(apply_transfer(&params, &crs, &pk_a, &pk_b, &mut a, &mut b, &tx, &mut tr));
        assert_eq!(a.balance(&sk_a).unwrap(), (start_a - amount) as u128);
        assert_eq!(b.balance(&sk_b).unwrap(), (start_b + amount) as u128);
        println!(
            "  prove_ms median={:.2} min={:.2} max={:.2}  verify_ms median={:.2} min={:.2}",
            median(prove_ms.clone()),
            prove_ms.iter().cloned().fold(f64::MAX, f64::min),
            prove_ms.iter().cloned().fold(0.0, f64::max),
            median(verify_ms.clone()),
            verify_ms.iter().cloned().fold(f64::MAX, f64::min),
        );
        println!(
            "  proof_bytes={proof_bytes} ({:.1} KiB) ciphertext_bytes={ct_bytes} ({:.1} KiB) restarts(proj,zbar,opening)={attempts:?} over {runs} runs",
            proof_bytes as f64 / 1024.0,
            ct_bytes as f64 / 1024.0,
        );
    }
}
