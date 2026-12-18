//! Time the committed Twist argument on random traces and print one JSON object per shape.
//!
//!     TWIST_SHAPES="16,20,5;18,20,5" TWIST_TARGET=e80 \
//!       cargo test --profile measure -p dsig-twist --test twist_bench -- --ignored --nocapture
//!
//! A shape is `log_t,log_k,d` (`T = 2^log_t` cycles, `K = 2^log_k` cells, `d` address digits);
//! `TWIST_TARGET` is `e80` (default), `classical` or `qrom`. With `TWIST_SHARED=1` a cycle is one
//! access ([`TwistParams::shared`]): it stores a random word to one random cell (every cycle a
//! store, the prover's worst case), and the read values and address bits it leaves as external
//! claims are checked against the trace untimed. Otherwise a cycle reads one random cell and
//! writes another. Phases: `commit` (pack and commit
//! every column), `prove` (the Twist sum-checks), `open` (the batched opening of the claims they
//! leave), `verify` (Twist verifier, then the opening). Thread count follows `DSIG_THREADS`; a
//! bench-core figure is `DSIG_THREADS=1` under `bench-mode exec`. Built with `--features opcount`
//! it reports the prover's `GF(2^320)` products per cycle.
//!
//! The harness reports which carryless-multiply backend it measured (`inline`, `detected` or
//! `portable`) and refuses to time `portable`.

use std::time::Instant;

use dsig_binfield::pcs::{self, BinTarget};
use dsig_field::opcount;
use dsig_field::rng::SplitMix64;
use dsig_twist::layout::{self, CommittedProof};
use dsig_twist::{Cycle, Init, TwistParams, TwistWitness, claim_holds, prove, verify};

#[test]
#[ignore = "measurement; shapes from TWIST_SHAPES"]
fn twist_prices_on_shapes() {
    let shapes = std::env::var("TWIST_SHAPES").unwrap_or_else(|_| "16,20,5".into());
    let target = std::env::var("TWIST_TARGET").ok();
    for shape in shapes.split(';').filter(|s| !s.is_empty()) {
        let n: Vec<usize> = shape.split(',').map(|x| x.trim().parse().expect("log_t,log_k,d")).collect();
        run_shape(n[0], n[1], n[2], target.as_deref());
    }
}

fn run_shape(log_t: usize, log_k: usize, d: usize, target: Option<&str>) {
    let target = match target {
        None | Some("e80") => BinTarget::Everyday80,
        Some("classical") => BinTarget::Classical128,
        Some("qrom") => BinTarget::Qrom128,
        Some(other) => panic!("unknown target {other}"),
    };
    let shared = std::env::var("TWIST_SHARED").is_ok_and(|v| v == "1");
    let params = TwistParams::new(log_k, log_t, d).expect("parameters");
    let params = if shared { params.with_shared_address() } else { params };
    let clmul = match dsig_binfield::clmul::backend() {
        dsig_binfield::clmul::Backend::Inline => "inline",
        dsig_binfield::clmul::Backend::Detected => "detected",
        dsig_binfield::clmul::Backend::Portable => "portable",
    };
    assert_ne!(clmul, "portable", "refusing to time the portable carryless multiply (no PCLMULQDQ/PMULL on this host)");

    let mut rng = SplitMix64::new(0x7715_7715);
    let mask = (1u64 << log_k) - 1;
    let cycles: Vec<Cycle> = (0..1usize << log_t)
        .map(|_| {
            let (ra, wa) = ((rng.next_u64() & mask) as u32, (rng.next_u64() & mask) as u32);
            Cycle { ra, wa: if shared { ra } else { wa }, wv: rng.next_u64() }
        })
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

    let (claims, external) = committed.layout.split_external(claims);
    assert!(external.iter().all(|c| claim_holds(&params, &witness, c)), "external claims hold on the trace");
    let t0 = Instant::now();
    let opening = committed.open(&claims, &mut transcript).expect("open");
    let open_s = secs(t0);
    let proof = CommittedProof { twist, opening };

    let t0 = Instant::now();
    let mut transcript = layout::transcript(committed.commitment());
    let verified = verify(&params, &init, &proof.twist, &mut transcript).expect("twist verifier");
    let verify_twist_s = secs(t0);
    let (verified, verified_external) = committed.layout.split_external(verified);
    assert_eq!(verified_external, external);
    let table_claims: Vec<_> = verified.iter().map(|c| committed.layout.table_claim(c)).collect();
    pcs::verify(&committed.pcs, committed.commitment(), &table_claims, &proof.opening, &mut transcript).expect("opening");
    let verify_s = secs(t0);

    println!(
        "{{\"log_t\":{log_t},\"log_k\":{log_k},\"d\":{d},\"shared\":{shared},\"external_claims\":{},\"digits\":{:?},\"target\":\"{}\",\"clmul\":\"{clmul}\",\"threads\":{},\
         \"bits_per_cycle\":{},\"table_bit_vars\":{},\"claims\":{},\
         \"commit_s\":{commit_s:.4},\"prove_s\":{prove_s:.4},\"open_s\":{open_s:.4},\
         \"verify_s\":{verify_s:.5},\"verify_twist_s\":{verify_twist_s:.5},\
         \"twist_proof_bytes\":{},\"opening_bytes\":{},\"proof_bytes\":{},\
         \"opcount\":{},\"prove_ext_mul_per_cycle\":{ext_mul:.1},\"prove_ext_scalar_mul_per_cycle\":{ext_scalar_mul:.1}}}",
        external.len(),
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
