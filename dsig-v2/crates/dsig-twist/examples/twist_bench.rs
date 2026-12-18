//! Time the committed Twist argument on a random trace and print one JSON object.
//!
//!     cargo run --release -p dsig-twist --example twist_bench -- <log_t> <log_k> <d> [e80|classical|qrom]
//!
//! Phases: `commit` (pack and commit every column), `prove` (the Twist sum-checks), `open` (the
//! batched opening of the claims they leave), `verify` (Twist verifier, then the opening).
//! Thread count follows `DSIG_THREADS`.
//!
//! The harness reports which carryless-multiply backend it measured (`inline`: the build enables
//! `PCLMULQDQ`/`PMULL`; `detected`: found at run time, one call per product; `portable`: no
//! hardware support) and refuses to time `portable` unless given `--allow-portable-clmul`. The
//! sweep builds with `-C target-cpu=native`, so it measures `inline`.

use std::time::Instant;

use dsig_binfield::pcs::{self, BinTarget};
use dsig_field::opcount;
use dsig_field::rng::SplitMix64;
use dsig_twist::layout::{self, CommittedProof};
use dsig_twist::{Cycle, Init, TwistParams, TwistWitness, prove, verify};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize| -> usize { args.get(i).and_then(|s| s.parse().ok()).expect("usage: <log_t> <log_k> <d> [e80|classical|qrom]") };
    let (log_t, log_k, d) = (num(0), num(1), num(2));
    let target = match args.get(3).map(String::as_str).filter(|a| !a.starts_with("--")) {
        None | Some("e80") => BinTarget::Everyday80,
        Some("classical") => BinTarget::Classical128,
        Some("qrom") => BinTarget::Qrom128,
        Some(other) => panic!("unknown target {other}"),
    };
    let params = TwistParams::new(log_k, log_t, d).expect("parameters");
    let clmul = match dsig_binfield::clmul::backend() {
        dsig_binfield::clmul::Backend::Inline => "inline",
        dsig_binfield::clmul::Backend::Detected => "detected",
        dsig_binfield::clmul::Backend::Portable => "portable",
    };
    if clmul == "portable" && !args.iter().any(|a| a == "--allow-portable-clmul") {
        eprintln!("refusing to time the portable carryless multiply (no PCLMULQDQ/PMULL on this host)");
        std::process::exit(2);
    }

    let mut rng = SplitMix64::new(0x7715_7715);
    let mask = (1u64 << log_k) - 1;
    let cycles: Vec<Cycle> = (0..1usize << log_t)
        .map(|_| Cycle { ra: (rng.next_u64() & mask) as u32, wa: (rng.next_u64() & mask) as u32, wv: rng.next_u64() })
        .collect();
    let init = Init::Image((0..1usize << log_k).map(|_| rng.next_u64()).collect());
    let (witness, _) = TwistWitness::execute(&params, &init, &cycles).expect("trace");

    let secs = |t: Instant| t.elapsed().as_secs_f64();
    let t0 = Instant::now();
    let committed = layout::commit(&params, &witness, target, dsig_binfield::Destination::Offchain).expect("commit");
    let commit_s = secs(t0);

    let t0 = Instant::now();
    let ops0 = opcount::snapshot();
    let mut transcript = layout::transcript(committed.commitment());
    let (twist, claims) = prove(&params, &init, &witness, &mut transcript).expect("prove");
    let prove_s = secs(t0);
    // Field multiplications of the Twist prover per cycle (zero unless built with `opcount`).
    let ops1 = opcount::snapshot();
    let per_cycle = |op: opcount::Op| (ops1[op as usize] - ops0[op as usize]) as f64 / (1u64 << log_t) as f64;
    let (ext_mul, ext_scalar_mul) = (per_cycle(opcount::Op::ExtMul), per_cycle(opcount::Op::ExtScalarMul));

    let t0 = Instant::now();
    let opening = committed.open(&claims, &mut transcript).expect("open");
    let open_s = secs(t0);
    let proof = CommittedProof { twist, opening };

    let t0 = Instant::now();
    let mut transcript = layout::transcript(committed.commitment());
    let verified = verify(&params, &init, &proof.twist, &mut transcript).expect("twist verifier");
    let verify_twist_s = secs(t0);
    let table_claims: Vec<_> = verified.iter().map(|c| committed.layout.table_claim(c)).collect();
    pcs::verify(&committed.pcs, committed.commitment(), &table_claims, &proof.opening, &mut transcript).expect("opening");
    let verify_s = secs(t0);

    println!(
        "{{\"log_t\":{log_t},\"log_k\":{log_k},\"d\":{d},\"digits\":{:?},\"target\":\"{}\",\"clmul\":\"{clmul}\",\"threads\":{},\
         \"bits_per_cycle\":{},\"table_bit_vars\":{},\"claims\":{},\
         \"commit_s\":{commit_s:.4},\"prove_s\":{prove_s:.4},\"open_s\":{open_s:.4},\
         \"verify_s\":{verify_s:.5},\"verify_twist_s\":{verify_twist_s:.5},\
         \"twist_proof_bytes\":{},\"opening_bytes\":{},\"proof_bytes\":{},\
         \"opcount\":{},\"prove_ext_mul_per_cycle\":{ext_mul:.1},\"prove_ext_scalar_mul_per_cycle\":{ext_scalar_mul:.1}}}",
        params.digits,
        match target {
            BinTarget::Qrom128 => "qrom",
            BinTarget::Classical128 => "classical",
            _ => "e80",
        },
        dsig_field::par::threads(),
        params.bits_per_cycle(),
        committed.layout.bit_vars,
        claims.len(),
        proof.twist.to_bytes().len(),
        proof.opening.to_bytes().len(),
        proof.size_bytes(),
        opcount::ENABLED,
    );
}
