//! The opening alone (commit, open, verify, proof bytes) at the two challenge fields: `GF(2^192)`
//! ([`BinExt192`]) and `GF(2^320)` ([`BinExt`]), on the shipped Everyday80 rows
//! (`pcs_plan::plan(bit_vars, Everyday80, dest)`). The commitment is `GF(2^64)` only and the same
//! at both; the opening and its verifier run in the field. The rows are the ones the 320-bit
//! accounting chose: the same shape, queries and grinding at both widths, so the comparison is of
//! the field alone.
//!
//!     cargo run --profile measure -p dsig-binfield --example field192_opening -- \
//!         <192|320|both> <offchain|chain|both> <reps> <bit_vars>...
//!
//! One line per (size, destination, width): the least wall time of each phase over `reps` runs
//! after one untimed run, the user instructions of each phase in the last run (Linux perf
//! counter, `dsig_field::traffic::instructions`; zero elsewhere), the proof's bytes and the first
//! 8 bytes of its Keccak-256 (`DSIG_CLMUL=portable` must print the same digest as the widest tier).
//! One claim on a pseudorandom table.

use std::time::Instant;

use dsig_binfield::pcs::{self, BinPcsProof};
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinExt192, BinPcsParams, BinTarget, BinTranscript, ChallengeField};
use dsig_field::traffic::instructions;

/// A pseudorandom table of `2^bit_vars` bits.
fn table(bit_vars: usize) -> Vec<u64> {
    let mut x = 0x243f_6a88_85a3_08d3u64;
    (0..1usize << (bit_vars - 6))
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        })
        .collect()
}

struct Row {
    commit: (f64, u64),
    open: (f64, u64),
    verify: (f64, u64),
    bytes: usize,
    digest: [u8; 8],
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn run<E: ChallengeField>(params: &BinPcsParams, words: &[u64], reps: usize) -> Row {
    let mut tc = BinTranscript::new(b"field192/claims");
    let z: Vec<E> = tc.challenge_fields(params.bit_vars);
    let claims = vec![(z.clone(), mle_eval_bits(words, &z))];
    let (mut c, mut o, mut v) = ((f64::MAX, 0), (f64::MAX, 0), (f64::MAX, 0));
    let mut last: Option<BinPcsProof<E>> = None;
    for rep in 0..=reps {
        let (i, t) = (instructions(), Instant::now());
        let (commitment, state) = pcs::commit(params, words);
        let ci = (ms(t), instructions() - i);
        let (i, t) = (instructions(), Instant::now());
        let proof = pcs::open(params, &state, &claims, &mut BinTranscript::new(b"field192/open")).expect("open");
        let oi = (ms(t), instructions() - i);
        drop(state);
        let (i, t) = (instructions(), Instant::now());
        pcs::verify(params, &commitment, &claims, &proof, &mut BinTranscript::new(b"field192/open")).expect("verify");
        let vi = (ms(t), instructions() - i);
        if rep > 0 || reps == 0 {
            c = (c.0.min(ci.0), ci.1);
            o = (o.0.min(oi.0), oi.1);
            v = (v.0.min(vi.0), vi.1);
        }
        last = Some(proof);
    }
    let bytes = last.expect("one run").to_bytes();
    let digest = dsig_field::keccak::keccak256(&bytes)[..8].try_into().expect("8 bytes");
    Row { commit: c, open: o, verify: v, bytes: bytes.len(), digest }
}

fn main() {
    measure(&std::env::args().skip(1).collect::<Vec<_>>());
}

/// The same run from a test harness (the integrator builds examples as test binaries):
/// `FIELD192_ARGS="both both 3 24 28" <binary> --ignored --exact measure_from_env --nocapture`.
#[test]
#[ignore]
fn measure_from_env() {
    let args = std::env::var("FIELD192_ARGS").expect("FIELD192_ARGS");
    measure(&args.split_whitespace().map(String::from).collect::<Vec<_>>());
}

fn measure(args: &[String]) {
    assert!(args.len() >= 4, "usage: <192|320|both> <offchain|chain|both> <reps> <bit_vars>...");
    let widths: &[usize] = match args[0].as_str() {
        "192" => &[192],
        "320" => &[320],
        "both" => &[192, 320],
        w => panic!("width {w}"),
    };
    let dests: &[Destination] = match args[1].as_str() {
        "offchain" => &[Destination::Offchain],
        "chain" => &[Destination::Chain],
        "both" => &[Destination::Offchain, Destination::Chain],
        d => panic!("destination {d}"),
    };
    let reps: usize = args[2].parse().expect("reps");
    println!(
        "# field192_opening (prototype): threads={} clmul={} reps={reps}",
        dsig_field::par::threads(),
        std::env::var("DSIG_CLMUL").unwrap_or_else(|_| dsig_binfield::clmul::clmul_tiers()[0].to_string())
    );
    println!("size\tdest\twidth\tshape\tqueries\tcommit_ms\topen_ms\tverify_ms\tcommit_instr\topen_instr\tverify_instr\tbytes\tdigest");
    for n in &args[3..] {
        let n: usize = n.parse().expect("bit_vars");
        let words = table(n);
        for &dest in dests {
            let params = BinPcsParams::for_destination(n, BinTarget::Everyday80, dest).expect("an Everyday80 row");
            for &w in widths {
                let r = if w == 192 { run::<BinExt192>(&params, &words, reps) } else { run::<BinExt>(&params, &words, reps) };
                let folds: Vec<String> = params.fold_schedule.iter().map(|k| k.to_string()).collect();
                println!(
                    "2^{n}\t{dest:?}\t{w}\t{}:{}:{}:{}\t{}\t{:.2}\t{:.2}\t{:.3}\t{}\t{}\t{}\t{}\t{}",
                    params.log_inv_rate,
                    folds.join(","),
                    params.final_vars,
                    params.pow_bits,
                    params.queries,
                    r.commit.0,
                    r.open.0,
                    r.verify.0,
                    r.commit.1,
                    r.open.1,
                    r.verify.1,
                    r.bytes,
                    r.digest.iter().map(|b| format!("{b:02x}")).collect::<String>(),
                );
            }
        }
    }
}
