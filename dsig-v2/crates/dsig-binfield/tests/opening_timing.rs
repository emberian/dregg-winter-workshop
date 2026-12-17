//! The prover and verifier of the transparent opening timed at the rows the Lean cost model emits.
//!
//! `lean/Dsig/Cost/Calibrate.lean` pins the rows (`calibrationRows`, one `binpcs ...` line each,
//! the fewest-bytes schedules at every rate from 1/2 to 1/64). This test builds each row's
//! parameters (checking the query count against Lean's), commits a random table, opens one claim
//! and verifies it, and prints one tab-separated line per row: the row, commit, open and verify
//! milliseconds (least of `CALIB_REPS` runs, default 3) and the proof's bytes. Run it on one
//! isolated core (`DSIG_THREADS=1`); the model's prices are calibrated from its output.

use std::time::Instant;

use dsig_binfield::pcs::{commit, open, verify};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinPcsParams, BinTarget, BinTranscript, GF2_64};
use dsig_field::rng::SplitMix64;

const LEAN: &str = include_str!("../../../lean/Dsig/Cost/Calibrate.lean");

fn field<'a>(line: &'a str, key: &str) -> &'a str {
    line.split_whitespace()
        .find_map(|kv| kv.strip_prefix(key).and_then(|r| r.strip_prefix('=')))
        .unwrap_or_else(|| panic!("{key} in {line}"))
}

fn least<T>(reps: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut best = f64::INFINITY;
    let mut out = None;
    for _ in 0..reps {
        let t = Instant::now();
        let v = f();
        best = best.min(t.elapsed().as_secs_f64() * 1e3);
        out = Some(v);
    }
    (best, out.unwrap())
}

#[test]
#[ignore = "measurement: run on one isolated core"]
fn opening_time_at_the_calibration_rows() {
    let reps: usize = std::env::var("CALIB_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    let lines: Vec<&str> =
        LEAN.lines().map(|l| l.trim().trim_start_matches("info: ")).filter(|l| l.starts_with("binpcs ")).collect();
    assert!(!lines.is_empty());
    println!("calib\tn\ttarget\trate\tfolds\tfinal\tpow\tq\tcommit_ms\topen_ms\tverify_ms\tbytes");
    let mut rng = SplitMix64::new(0xCA11_B8A7);
    for line in lines {
        let n: usize = field(line, "n").parse().unwrap();
        let target = match field(line, "target") {
            "c" => BinTarget::Classical128,
            _ => BinTarget::Qrom128,
        };
        let folds: Vec<usize> = field(line, "folds").split(',').map(|x| x.parse().unwrap()).collect();
        let params = BinPcsParams::new_with_schedule(
            n,
            field(line, "rate").parse().unwrap(),
            folds,
            field(line, "final").parse().unwrap(),
            target,
            field(line, "pow").parse().unwrap(),
        )
        .unwrap();
        assert_eq!(params.queries, field(line, "q").parse::<usize>().unwrap(), "{line}");
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt> = (0..n).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
        let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
        let (commit_ms, (comm, state)) = least(reps, || commit(&params, &words));
        let (open_ms, proof) =
            least(reps, || open(&params, &state, &claims, &mut BinTranscript::new(b"opening-timing")).unwrap());
        let (verify_ms, ()) =
            least(reps, || verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(b"opening-timing")).unwrap());
        println!(
            "calib\t{n}\t{}\t{}\t{}\t{}\t{}\t{}\t{commit_ms:.2}\t{open_ms:.2}\t{verify_ms:.3}\t{}",
            field(line, "target"),
            field(line, "rate"),
            field(line, "folds"),
            field(line, "final"),
            field(line, "pow"),
            params.queries,
            proof.to_bytes().len()
        );
    }
}
