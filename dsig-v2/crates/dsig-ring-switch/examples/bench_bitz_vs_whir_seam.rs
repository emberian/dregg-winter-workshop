//! Release benchmark: opening an `Ext5` evaluation of a `2^log_n` bit vector through the
//! HVZK `Fp61` WHIR ring-switch (every bit a 61-bit field element in the committed codeword)
//! against the `BitzBridge` (bits committed once at one bit per bit in `BinPcs`).
//!
//! `cargo run --release -p dsig-ring-switch --example bench_bitz_vs_whir_seam [log_n ...]`
//! (default `14 16 18`).
//!
//! "committed codeword" counts the Reed-Solomon codewords the prover Merkle-commits: for the
//! ring-switch the bit column's and the auxiliary WHIR's first-round domains (8 bytes per
//! `Fp61` symbol); for the bridge the data table's and the mask table's `BinPcs` codewords
//! (8 bytes per `GF(2^64)` symbol, 64 bits each). The two are not equally private: the
//! ring-switch is HVZK, the bridge masks only its integer round (see `bitz_bridge` docs).

use std::time::Instant;

use dsig_binfield::pcs::BinPcsParams;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript, poly};
use dsig_ring_switch::bitz_bridge::{self, BitzParams};
use dsig_ring_switch::{RingSwitchClaim, RingSwitchParams, RingSwitchProof, commit_bits, prove_ring_switch, verify_ring_switch};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn ring_switch_proof_bytes(p: &RingSwitchProof) -> usize {
    let sc = |s: &dsig_ring_switch::CoupledSumcheckProof| 40 * (s.rounds.iter().map(Vec::len).sum::<usize>() + s.libra_limb_evals.len());
    p.aux_commit.to_bytes().len()
        + 3 * 40
        + sc(&p.stage1_sc)
        + sc(&p.stage2_sc)
        + 40 * p.aux_blinded_evals.len()
        + p.b_whir_proof.to_bytes().len()
        + p.aux_whir_proof.to_bytes().len()
}

fn binpcs_codeword_bytes(p: &BinPcsParams) -> usize {
    8 << (p.word_vars + p.log_inv_rate)
}

fn run(log_n: usize) {
    let n = 1usize << log_n;
    let mut rng = XofRng::from_seed([log_n as u8; 32]);
    let words: Vec<u64> = (0..n / 64).map(|_| rng.next_u64()).collect();
    let bits: Vec<u8> = (0..n).map(|i| ((words[i / 64] >> (i % 64)) & 1) as u8).collect();
    let r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();

    // Fp61 WHIR ring-switch.
    let rs = RingSwitchParams::new(log_n).expect("ring-switch params");
    let fp_bits: Vec<Fp> = bits.iter().map(|&b| Fp::new(b as u64)).collect();
    let v_p = poly::mle_eval_base(&fp_bits, &r_p);
    let r_bin: Vec<BinExt> = (0..log_n).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
    let v_bin = dsig_binfield::poly::mle_eval_bits(&words, &r_bin);
    let claim = RingSwitchClaim { r_p: r_p.clone(), v_p, r_bin, v_bin };
    let t = Instant::now();
    let (comm, st) = commit_bits(&rs, &bits, &mut rng).expect("commit");
    let proof = prove_ring_switch(&rs, &comm, st, &claim, &mut rng, &mut Transcript::new(b"bench")).expect("prove");
    let rs_prove = ms(t);
    let rs_verify = median(
        (0..5)
            .map(|_| {
                let t = Instant::now();
                verify_ring_switch(&rs, &comm, &claim, &proof, &mut Transcript::new(b"bench")).expect("verify");
                ms(t)
            })
            .collect(),
    );
    let rs_code = 8usize << rs.b_whir.schedule.rounds[0].log_domain;
    let aux_code = 8usize << rs.aux_whir.schedule.rounds[0].log_domain;
    let rs_bytes = comm.0.to_bytes().len() + ring_switch_proof_bytes(&proof);

    // BitzBridge.
    let bp = BitzParams::new(log_n).expect("bitz params");
    let t = Instant::now();
    let (bv, op) = bitz_bridge::commit_and_open(&bp, &words, &r_p, &mut rng).expect("bitz prove");
    let bz_prove = ms(t);
    assert_eq!(bv, v_p);
    let bz_verify = median(
        (0..5)
            .map(|_| {
                let t = Instant::now();
                bitz_bridge::verify_opening(&bp, &r_p, v_p, &op).expect("bitz verify");
                ms(t)
            })
            .collect(),
    );
    let data_code = binpcs_codeword_bytes(&BinPcsParams::qrom_128(log_n).expect("pcs"));
    let mask_code = binpcs_codeword_bytes(&bp.mask_pcs);

    println!(
        "N=2^{log_n}  ring-switch: committed codeword {:.1} KiB (bits {:.1} + aux {:.1}), prove {rs_prove:.1} ms, verify {rs_verify:.2} ms, proof {:.1} KiB",
        (rs_code + aux_code) as f64 / 1024.0,
        rs_code as f64 / 1024.0,
        aux_code as f64 / 1024.0,
        rs_bytes as f64 / 1024.0,
    );
    println!(
        "N=2^{log_n}  bitz-bridge: committed codeword {:.1} KiB (bits {:.1} + masks {:.1}), prove {bz_prove:.1} ms, verify {bz_verify:.2} ms, proof {:.1} KiB  [split 2^{} x 2^{}, kb={} ke={}]",
        (data_code + mask_code) as f64 / 1024.0,
        data_code as f64 / 1024.0,
        mask_code as f64 / 1024.0,
        op.byte_len() as f64 / 1024.0,
        bp.l1_vars,
        bp.l2_vars,
        bp.kb,
        bp.ke,
    );
    println!(
        "N=2^{log_n}  ratio: bit-column codeword {:.1}x smaller; all committed codewords {:.1}x smaller",
        rs_code as f64 / data_code as f64,
        (rs_code + aux_code) as f64 / (data_code + mask_code) as f64,
    );
}

fn main() {
    let sizes: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("log_n")).collect();
    for log_n in if sizes.is_empty() { vec![14, 16, 18] } else { sizes } {
        run(log_n);
    }
}
