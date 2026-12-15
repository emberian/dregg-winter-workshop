//! Benchmark for private HVZK cross-characteristic bit-vector opening.
//! Pass one or more log sizes to measure the work-balanced split alone.
//! With no arguments compare both splits at `N in {2^16, 2^20}`.

use std::time::Instant;

use dsig_binfield::{BinExt, GF2_64};
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, Transcript, poly};
use dsig_ring_switch::{
    RingSwitchClaim, RingSwitchParams, RingSwitchProof, commit_bits, prove_ring_switch,
    verify_ring_switch, verify_ring_switch_piop,
};

fn proof_bytes_len(p: &RingSwitchProof) -> usize {
    let sc_bytes = |s: &dsig_ring_switch::CoupledSumcheckProof| -> usize {
        4 + s.rounds.iter().map(|r| 4 + 40 * r.len()).sum::<usize>() + 4 + 40 * s.libra_limb_evals.len()
    };
    p.aux_commit.to_bytes().len()
        + 40 * 3
        + 4
        + 40 * p.aux_blinded_evals.len()
        + sc_bytes(&p.stage1_sc)
        + sc_bytes(&p.stage2_sc)
        + p.b_whir_proof.to_bytes().len()
        + p.aux_whir_proof.to_bytes().len()
}

fn run_bench(label: &str, params: RingSwitchParams) {
    let log_n = params.log_n;
    let n = 1usize << log_n;
    let mut rng = SplitMix64::new(900 + log_n as u64);
    let bits: Vec<u8> = (0..n).map(|_| (rng.next_u64() & 1) as u8).collect();
    let fp_bits: Vec<Fp> = bits.iter().map(|&b| Fp::new(b as u64)).collect();
    let r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
    let v_p = poly::mle_eval_base(&fp_bits, &r_p);
    let r_bin: Vec<BinExt> = (0..log_n)
        .map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))))
        .collect();
    let eq_u = dsig_binfield::poly::eq_table(&r_bin[..params.l1]);
    let eq_v = dsig_binfield::poly::eq_table(&r_bin[params.l1..]);
    let mut v_bin = BinExt::ZERO;
    for (v, &bv) in eq_v.iter().enumerate() {
        let mut hv = BinExt::ZERO;
        let base = v << params.l1;
        for (u, &au) in eq_u.iter().enumerate() {
            if bits[base + u] != 0 {
                hv ^= au;
            }
        }
        v_bin ^= hv * bv;
    }
    let claim = RingSwitchClaim { r_p, v_p, r_bin, v_bin };

    let mut prng = XofRng::from_seed([77; 32]);
    let t0 = Instant::now();
    let (comm, st) = commit_bits(&params, &bits, &mut prng).unwrap();
    let commit_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t1 = Instant::now();
    let proof =
        prove_ring_switch(&params, &comm, st, &claim, &mut prng, &mut Transcript::new(b"bench"))
            .unwrap();
    let prove_ms = t1.elapsed().as_secs_f64() * 1e3;

    verify_ring_switch(&params, &comm, &claim, &proof, &mut Transcript::new(b"bench")).unwrap();
    let mut piop_times = Vec::with_capacity(7);
    let mut full_times = Vec::with_capacity(7);
    for _ in 0..7 {
        let tp = Instant::now();
        let _ = verify_ring_switch_piop(&params, &comm, &claim, &proof, &mut Transcript::new(b"bench")).unwrap();
        piop_times.push(tp.elapsed().as_secs_f64() * 1e3);

        let tv = Instant::now();
        verify_ring_switch(&params, &comm, &claim, &proof, &mut Transcript::new(b"bench")).unwrap();
        full_times.push(tv.elapsed().as_secs_f64() * 1e3);
    }
    piop_times.sort_by(|a, b| a.total_cmp(b));
    full_times.sort_by(|a, b| a.total_cmp(b));
    let piop_ms = piop_times[3];
    let full_ms = full_times[3];
    let kib = proof_bytes_len(&proof) as f64 / 1024.0;
    println!(
        "{label} N = 2^{log_n} ({} x {}): commit = {commit_ms:.2} ms | prove = {prove_ms:.2} ms | ring_switch_verify = {piop_ms:.3} ms | full_whir_verify = {full_ms:.3} ms | proof = {kib:.1} KiB",
        1usize << params.l1,
        1usize << params.l2
    );
}

fn main() {
    if std::env::args().len() > 1 {
        for arg in std::env::args().skip(1) {
            run_bench("[work-balanced]", RingSwitchParams::new(arg.parse().expect("log_n")).unwrap());
        }
        return;
    }
    for log_n in [16, 20] {
        run_bench("[work-balanced]", RingSwitchParams::new(log_n).unwrap());
        run_bench("[symmetric-half]", RingSwitchParams::symmetric_half(log_n).unwrap());
    }
}
