//! Time the committed Twist argument on random traces and print one JSON object per shape.
//!
//!     TWIST_SHAPES="16,20,5;18,20,5" TWIST_TARGET=e80 \
//!       cargo test --profile measure -p dsig-twist --test twist_bench -- --ignored --nocapture
//!
//! A shape is `log_t,log_k,d` (`T = 2^log_t` cycles, `K = 2^log_k` cells, `d` address digits);
//! `TWIST_TARGET` is `e80` (default), `classical` or `qrom`. With `TWIST_SHARED=1` a cycle is one
//! access ([`TwistParams::shared`]): it stores a random word to one random cell (every cycle a
//! store, the prover's worst case), and the read values and address bits it leaves as external
//! claims are checked against the trace untimed; `TWIST_FIELD=192` draws its challenges in
//! `GF(2^192)` (Everyday80's field) instead of `GF(2^320)`; `TWIST_PORTS=nu` (with `TWIST_SHARED=1`)
//! makes every cycle a port storing `2^nu` consecutive words at a random base. Otherwise a cycle reads one random cell and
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
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField};
use dsig_twist::layout::{self, Argument};
use dsig_twist::{ColumnClaim, Cycle, Init, PortOp, SharedProof, TwistParams, TwistProof, TwistWitness, claim_holds, prove_shared, verify_shared};

/// The argument in a challenge field: two addresses per cycle only in `GF(2^320)`, one in
/// either field.
trait Argue: ChallengeField {
    fn prove(params: &TwistParams, init: &Init, w: &TwistWitness, t: &mut BinTranscript) -> (Vec<u8>, Vec<ColumnClaim<Self>>);
    fn verify(params: &TwistParams, init: &Init, proof: &[u8], t: &mut BinTranscript) -> Vec<ColumnClaim<Self>>;
}

impl Argue for BinExt {
    fn prove(params: &TwistParams, init: &Init, w: &TwistWitness, t: &mut BinTranscript) -> (Vec<u8>, Vec<ColumnClaim>) {
        let (proof, claims) = layout::prove_argument(params, init, w, t).expect("prove");
        (proof.to_bytes(), claims)
    }
    fn verify(params: &TwistParams, init: &Init, proof: &[u8], t: &mut BinTranscript) -> Vec<ColumnClaim> {
        let proof = if params.shared {
            Argument::Shared(SharedProof::from_bytes(params, proof).expect("proof bytes"))
        } else {
            Argument::Separate(TwistProof::from_bytes(params, proof).expect("proof bytes"))
        };
        layout::verify_argument(params, init, &proof, t).expect("twist verifier")
    }
}

impl Argue for BinExt192 {
    fn prove(params: &TwistParams, init: &Init, w: &TwistWitness, t: &mut BinTranscript) -> (Vec<u8>, Vec<ColumnClaim<Self>>) {
        let (proof, claims) = prove_shared::<Self>(params, init, w, t).expect("prove (192-bit challenges need TWIST_SHARED=1)");
        (proof.to_bytes(), claims)
    }
    fn verify(params: &TwistParams, init: &Init, proof: &[u8], t: &mut BinTranscript) -> Vec<ColumnClaim<Self>> {
        let proof = SharedProof::<Self>::from_bytes(params, proof).expect("proof bytes");
        verify_shared(params, init, &proof, t).expect("twist verifier")
    }
}

#[test]
#[ignore = "measurement; shapes from TWIST_SHAPES"]
fn twist_prices_on_shapes() {
    let shapes = std::env::var("TWIST_SHAPES").unwrap_or_else(|_| "16,20,5".into());
    let target = std::env::var("TWIST_TARGET").ok();
    let field = std::env::var("TWIST_FIELD").unwrap_or_else(|_| "320".into());
    for shape in shapes.split(';').filter(|s| !s.is_empty()) {
        let n: Vec<usize> = shape.split(',').map(|x| x.trim().parse().expect("log_t,log_k,d")).collect();
        match field.as_str() {
            "320" => run_shape::<BinExt>(n[0], n[1], n[2], target.as_deref()),
            "192" => run_shape::<BinExt192>(n[0], n[1], n[2], target.as_deref()),
            other => panic!("TWIST_FIELD is 320 or 192, not {other}"),
        }
    }
}

fn run_shape<F: Argue>(log_t: usize, log_k: usize, d: usize, target: Option<&str>) {
    let target = match target {
        None | Some("e80") => BinTarget::Everyday80,
        Some("classical") => BinTarget::Classical128,
        Some("qrom") => BinTarget::Qrom128,
        Some(other) => panic!("unknown target {other}"),
    };
    let shared = std::env::var("TWIST_SHARED").is_ok_and(|v| v == "1");
    let params = TwistParams::new(log_k, log_t, d).expect("parameters");
    let ports: usize = std::env::var("TWIST_PORTS").ok().map_or(0, |v| v.parse().expect("TWIST_PORTS"));
    let params = if shared { params.with_ports(ports) } else { params };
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
    let n = params.port_words();
    let (witness, _) = if n > 1 {
        let ports: Vec<PortOp> = cycles
            .iter()
            .map(|c| PortOp { base: c.ra.min((1u32 << log_k) - n as u32), writes: (0..n).map(|l| c.wv ^ l as u64).collect() })
            .collect();
        TwistWitness::execute_ports(&params, &init, &ports)
    } else {
        TwistWitness::execute(&params, &init, &cycles)
    }
    .expect("trace");

    let secs = |t: Instant| t.elapsed().as_secs_f64();
    let t0 = Instant::now();
    let committed = layout::commit(&params, &witness, target, dsig_binfield::Destination::Offchain).expect("commit");
    let commit_s = secs(t0);

    let t0 = Instant::now();
    let ops0 = opcount::snapshot();
    let mut transcript = layout::transcript(committed.commitment());
    let (twist, claims) = F::prove(&params, &init, &witness, &mut transcript);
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

    let t0 = Instant::now();
    let mut transcript = layout::transcript(committed.commitment());
    let verified = F::verify(&params, &init, &twist, &mut transcript);
    let verify_twist_s = secs(t0);
    let (verified, verified_external) = committed.layout.split_external(verified);
    assert_eq!(verified_external, external);
    let table_claims: Vec<_> = verified.iter().map(|c| committed.layout.table_claim(c)).collect();
    pcs::verify(&committed.pcs, committed.commitment(), &table_claims, &opening, &mut transcript).expect("opening");
    let verify_s = secs(t0);

    println!(
        "{{\"log_t\":{log_t},\"log_k\":{log_k},\"d\":{d},\"shared\":{shared},\"port_words\":{n},\"field_bits\":{},\"external_claims\":{},\"digits\":{:?},\"target\":\"{}\",\"clmul\":\"{clmul}\",\"threads\":{},\
         \"bits_per_cycle\":{},\"table_bit_vars\":{},\"claims\":{},\
         \"commit_s\":{commit_s:.4},\"prove_s\":{prove_s:.4},\"open_s\":{open_s:.4},\
         \"verify_s\":{verify_s:.5},\"verify_twist_s\":{verify_twist_s:.5},\
         \"twist_proof_bytes\":{},\"opening_bytes\":{},\"proof_bytes\":{},\
         \"opcount\":{},\"prove_ext_mul_per_cycle\":{ext_mul:.1},\"prove_ext_scalar_mul_per_cycle\":{ext_scalar_mul:.1}}}",
        F::BITS,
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
        twist.len(),
        opening.to_bytes().len(),
        twist.len() + opening.to_bytes().len(),
        opcount::ENABLED,
    );
}
