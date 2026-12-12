//! The two hiding openings of the slab's zero-knowledge mode on one packed bit table, standalone:
//! ZK-Ligero (`ZkTraceParams`) and coset ZK-BaseFold (`ZkBaseFoldTraceParams`).
//!
//! `cargo run --release -p dsig-binfield --example zk_opening_profile -- <ligero|basefold> <e80|s128>
//! <bit_vars> [blind_words] [num_masks] [runs]` commits a seeded random table of `2^bit_vars` bits
//! (with `blind_words` prefix words and `num_masks` mask slots, as the slab commits them), opens one
//! evaluation claim and two mask queries, verifies, and prints the parameters, the time of each
//! step (least of `runs`), the proof size and Keccak-256 digests of the commitment and the proof.
//! The inputs and every coin come from fixed seeds, so the digests are the same on every machine
//! and at every thread count. `DSIG_PCS_TRACE=1` adds the commit's and the opening's phases.
//!
//! `-- plain <c128|q128> <bit_vars> ..` runs the transparent opening ([`dsig_binfield::pcs`]) on the
//! same table at a security target, one evaluation claim and no mask queries: the cost a hiding
//! opening built on it would start from (`dsig-v2/notes/hiding.md`, section 5).

use std::time::Instant;

use dsig_binfield::pcs::{commit, open, verify};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::zk_basefold::{ZkBaseFoldTraceParams, commit_zk_basefold_trace, open_zk_basefold_trace, verify_zk_basefold_trace};
use dsig_binfield::zk_ligero::{TraceLinearQuery, ZkTraceParams, commit_trace, open_trace, verify_trace};
use dsig_binfield::{BinExt, BinPcsParams, BinTarget, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

fn hex8(b: &[u8]) -> String {
    dsig_field::keccak::keccak256(b)[..8].iter().map(|x| format!("{x:02x}")).collect()
}

struct Input {
    data: Vec<u64>,
    blind: Vec<u64>,
    masks: Vec<BinExt>,
    z: Vec<BinExt>,
    mu: BinExt,
    coeffs: [BinExt; 3],
}

impl Input {
    fn new(bit_vars: usize, blind_words: usize, num_masks: usize) -> Self {
        let mut rng = XofRng::from_seed([0x5a; 32]);
        let data: Vec<u64> = (0..1usize << (bit_vars - 6)).map(|_| rng.next_u64()).collect();
        let blind: Vec<u64> = (0..blind_words).map(|_| rng.next_u64()).collect();
        let masks: Vec<BinExt> = (0..num_masks).map(|_| ext(&mut rng)).collect();
        let z: Vec<BinExt> = (0..bit_vars + 1).map(|_| ext(&mut rng)).collect();
        let mut full_blind = vec![0u64; data.len()];
        full_blind[..blind_words].copy_from_slice(&blind);
        let top = z[bit_vars];
        let mu = ((BinExt::ONE ^ top) * mle_eval_bits(&data, &z[..bit_vars])) ^ (top * mle_eval_bits(&full_blind, &z[..bit_vars]));
        let coeffs = [ext(&mut rng), ext(&mut rng), ext(&mut rng)];
        Self { data, blind, masks, z, mu, coeffs }
    }

    fn queries(&self, p_otp: BinExt) -> Vec<TraceLinearQuery> {
        let [c_p, c0, c1] = self.coeffs;
        let last = self.masks.len() - 1;
        vec![
            TraceLinearQuery { p_otp_coeff: c_p, mask_terms: vec![(0, c0)], value: (c_p * p_otp) ^ (c0 * self.masks[0]) },
            TraceLinearQuery { p_otp_coeff: BinExt::ZERO, mask_terms: vec![(last, c1)], value: c1 * self.masks[last] },
        ]
    }
}

#[derive(Default)]
struct Times {
    params: f64,
    commit: f64,
    open: f64,
    verify: f64,
}

impl Times {
    fn least(&mut self, o: &Times) {
        for (a, b) in [(&mut self.params, o.params), (&mut self.commit, o.commit), (&mut self.open, o.open), (&mut self.verify, o.verify)] {
            if *a == 0.0 || b < *a {
                *a = b;
            }
        }
    }
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn basefold(inp: &Input, bit_vars: usize, profile: BinZkProfile) -> (Times, String, usize, String) {
    let mut tm = Times::default();
    let t0 = Instant::now();
    let params = ZkBaseFoldTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    tm.params = ms(t0);
    let desc = format!(
        "m {} pad_vars {} d0 {} folds {:?} final {} queries {} pow {}",
        params.code_word_vars,
        params.pad_vars,
        params.d0(),
        params.fold_schedule,
        params.final_vars,
        params.queries,
        params.pow_bits
    );
    let mut rng = XofRng::from_seed([0xc0; 32]);
    let t0 = Instant::now();
    let (com, state) = commit_zk_basefold_trace(&params, &inp.data, &inp.blind, &inp.masks, &mut rng).expect("commit");
    tm.commit = ms(t0);
    let p_otp = state.p_otp();
    let extra = inp.queries(p_otp);
    let t0 = Instant::now();
    let proof = open_zk_basefold_trace(state, &inp.z, inp.mu ^ p_otp, &extra, &mut BinTranscript::new(b"zk-opening-profile")).expect("open");
    tm.open = ms(t0);
    let wire = proof.to_bytes();
    let t0 = Instant::now();
    let vparams = ZkBaseFoldTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    verify_zk_basefold_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &extra, &proof, &mut BinTranscript::new(b"zk-opening-profile")).expect("verify");
    tm.verify = ms(t0);
    let mut bad = extra.clone();
    bad[1].value ^= BinExt::ONE;
    assert!(verify_zk_basefold_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &bad, &proof, &mut BinTranscript::new(b"zk-opening-profile")).is_err());
    let digests = format!("commitment {} proof {}", hex8(com.root.as_bytes()), hex8(&wire));
    (tm, desc, wire.len(), digests)
}

fn ligero(inp: &Input, bit_vars: usize, profile: BinZkProfile) -> (Times, String, usize, String) {
    let mut tm = Times::default();
    let t0 = Instant::now();
    let params = ZkTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    tm.params = ms(t0);
    let l = &params.ligero;
    let desc = format!("rows 2^{} cols 2^{} queries {} grind {}", l.log_r, l.log_c, l.queries, l.grind_bits);
    let mut rng = XofRng::from_seed([0xc0; 32]);
    let t0 = Instant::now();
    let (com, state) = commit_trace(&params, &inp.data, &inp.blind, &inp.masks, &mut rng).expect("commit");
    tm.commit = ms(t0);
    let p_otp = state.p_otp();
    let extra = inp.queries(p_otp);
    let t0 = Instant::now();
    let proof = open_trace(state, &inp.z, inp.mu ^ p_otp, &extra, &mut BinTranscript::new(b"zk-opening-profile")).expect("open");
    tm.open = ms(t0);
    let wire = proof.to_bytes();
    let t0 = Instant::now();
    let vparams = ZkTraceParams::new(bit_vars, inp.blind.len(), inp.masks.len(), profile).expect("params");
    verify_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &extra, &proof, &mut BinTranscript::new(b"zk-opening-profile")).expect("verify");
    tm.verify = ms(t0);
    let mut bad = extra.clone();
    bad[1].value ^= BinExt::ONE;
    assert!(verify_trace(&vparams, &com, &inp.z, inp.mu ^ p_otp, &bad, &proof, &mut BinTranscript::new(b"zk-opening-profile")).is_err());
    let digests = format!("commitment {} proof {}", hex8(com.root_bytes()), hex8(&wire));
    (tm, desc, wire.len(), digests)
}

/// The transparent opening of the data table at `target`, one claim.
fn plain(inp: &Input, bit_vars: usize, target: BinTarget) -> (Times, String, usize, String) {
    let mut tm = Times::default();
    let t0 = Instant::now();
    let params = BinPcsParams::for_target(bit_vars, target).expect("params");
    tm.params = ms(t0);
    let desc = format!(
        "rate 1/{} folds {:?} final 2^{} queries {} grind {}",
        1 << params.log_inv_rate,
        params.fold_schedule,
        params.final_vars,
        params.queries,
        params.pow_bits
    );
    let z = &inp.z[..bit_vars];
    let claims = vec![(z.to_vec(), mle_eval_bits(&inp.data, z))];
    let t0 = Instant::now();
    let (com, state) = commit(&params, &inp.data);
    tm.commit = ms(t0);
    let t0 = Instant::now();
    let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"zk-opening-profile")).expect("open");
    tm.open = ms(t0);
    let wire = proof.to_bytes();
    let t0 = Instant::now();
    let vparams = BinPcsParams::for_target(bit_vars, target).expect("params");
    verify(&vparams, &com, &claims, &proof, &mut BinTranscript::new(b"zk-opening-profile")).expect("verify");
    tm.verify = ms(t0);
    let mut bad = claims.clone();
    bad[0].1 ^= BinExt::ONE;
    assert!(verify(&vparams, &com, &bad, &proof, &mut BinTranscript::new(b"zk-opening-profile")).is_err());
    let digests = format!("commitment {} proof {}", hex8(&com.root), hex8(&wire));
    (tm, desc, wire.len(), digests)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage: zk_opening_profile <ligero|basefold> <e80|s128> <bit_vars> [blind_words] [num_masks] [runs]\n       zk_opening_profile plain <c128|q128> <bit_vars> [blind_words] [num_masks] [runs]";
    let backend = args.first().expect(usage).as_str();
    let level = args.get(1).expect(usage).as_str();
    let profile = || match level {
        "e80" => BinZkProfile::Everyday80,
        "s128" => BinZkProfile::Standard128,
        _ => panic!("{usage}"),
    };
    let target = || match level {
        "c128" => BinTarget::Classical128,
        "q128" => BinTarget::Qrom128,
        _ => panic!("{usage}"),
    };
    let num = |i: usize, default: usize| args.get(i).map_or(default, |s| s.parse().expect(usage));
    let (bit_vars, blind_words, num_masks, runs) = (num(2, 0), num(3, 32), num(4, 1090), num(5, 1).max(1));
    let inp = Input::new(bit_vars, blind_words, num_masks);
    let mut best = Times::default();
    let mut seen: Option<(String, usize, String)> = None;
    for _ in 0..runs {
        let (tm, desc, bytes, digests) = match backend {
            "ligero" => ligero(&inp, bit_vars, profile()),
            "basefold" => basefold(&inp, bit_vars, profile()),
            "plain" => plain(&inp, bit_vars, target()),
            _ => panic!("{usage}"),
        };
        if let Some(prev) = &seen {
            assert_eq!(prev, &(desc.clone(), bytes, digests.clone()), "runs differ");
        }
        seen = Some((desc, bytes, digests));
        best.least(&tm);
    }
    let (desc, bytes, digests) = seen.expect("one run");
    let level = if backend == "plain" { format!("{:?}", target()) } else { format!("{:?}", profile()) };
    println!("{backend} {level} bits 2^{bit_vars} blind {blind_words} masks {num_masks}: {desc}");
    println!("  proof {bytes} bytes, {digests}");
    println!(
        "  least of {runs}: params {:.1} ms, commit {:.1} ms, open {:.1} ms, verify {:.1} ms (params included)",
        best.params, best.commit, best.open, best.verify
    );
}
