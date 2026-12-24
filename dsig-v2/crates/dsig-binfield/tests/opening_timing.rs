//! The prover and verifier of the transparent opening timed at the rows the Lean cost model emits.
//!
//! `lean/Dsig/Cost/Calibrate.lean` pins the rows (`calibrationRows`, one `binpcs ...` line each,
//! the fewest-bytes schedules at every rate from 1/2 to 1/64). This test builds each row's
//! parameters (checking the query count against Lean's), commits a random table, opens one claim
//! and verifies it, and prints one tab-separated line per row: the row, commit, open and verify
//! milliseconds (least of `CALIB_REPS` runs, default 3) and the proof's bytes. Run it on one
//! isolated core (`DSIG_THREADS=1`); the model's prices are calibrated from its output.
//!
//! `CALIB_ROWS=<file>` measures the `binpcs ...` lines of that file instead (any row the Lean
//! chooser prints: `cost-model best <lo> <hi> c|q <logInvRate> <pow...>`), so a prediction can be
//! held to a measurement at any admissible row, grinding included.
//!
//! Counts that do not depend on the box: built with `--features opcount`, each row also prints an
//! `ops` line per phase (field products by kind, carry-less products, Keccak permutations, per
//! run). `CALIB_STOP=setup|commit|open` ends every row after that phase, so that
//! `perf stat -e instructions:u` over one-row runs stopped at successive phases gives each phase's
//! instruction count as a difference.
//!
//! `CALIB_CLAIMS=<k>` opens `k` claims at independent random points (default one).
//!
//! A `plan n=<bits> target=<code> dest=chain|offchain` line measures the row the opening deploys at
//! that size, tier and destination (`BinPcsParams::for_destination`), so a price per committed bit
//! can be read at the shipped rows of every tier.

use std::time::Instant;

use dsig_binfield::pcs::{commit, open, verify};
use dsig_binfield::merkle::DigestWidth;
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinPcsParams, BinTarget, BinTranscript, GF2_64};
use dsig_field::opcount;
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
    let claim_count: usize = std::env::var("CALIB_CLAIMS").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let source = match std::env::var("CALIB_ROWS") {
        Ok(path) => std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("CALIB_ROWS {path}: {e}")),
        Err(_) => LEAN.to_string(),
    };
    let lines: Vec<&str> =
        source.lines().map(|l| l.trim().trim_start_matches("info: ")).filter(|l| l.starts_with("binpcs ") || l.starts_with("plan ")).collect();
    assert!(!lines.is_empty());
    // `CALIB_DIGEST=32|40|48` measures every row at that digest width instead of its tier's, which it may not be narrower than.
    let digest = std::env::var("CALIB_DIGEST").ok().map(|s| {
        DigestWidth::of_bytes(s.parse().expect("CALIB_DIGEST bytes")).expect("CALIB_DIGEST is 32, 40 or 48")
    });
    println!("calib\tn\ttarget\trate\tfolds\tfinal\tpow\tq\tcommit_ms\topen_ms\tverify_ms\tbytes\tnonce\tdigest");
    let mut rng = SplitMix64::new(0xCA11_B8A7);
    for line in lines {
        let n: usize = field(line, "n").parse().unwrap();
        let target = match field(line, "target") {
            "c" => BinTarget::Classical128,
            "q" => BinTarget::Qrom128,
            "q148" => BinTarget::Qrom148,
            "common128" => BinTarget::Common128,
            "e80" => BinTarget::Everyday80,
            t => panic!("unknown target {t}: {line}"),
        };
        let params = if line.starts_with("plan ") {
            let dest = match field(line, "dest") {
                "chain" => dsig_binfield::Destination::Chain,
                "offchain" => dsig_binfield::Destination::Offchain,
                d => panic!("unknown destination {d}: {line}"),
            };
            BinPcsParams::for_destination(n, target, dest).unwrap_or_else(|e| panic!("{line}: {e:?}"))
        } else {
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
            params
        };
        let params = match digest {
            Some(w) => params.with_digest_width(w),
            None => params,
        };
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let claims: Vec<_> = (0..claim_count)
            .map(|_| {
                let z: Vec<BinExt> = (0..n).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
                let v = mle_eval_bits(&words, &z);
                (z, v)
            })
            .collect();
        let stop = std::env::var("CALIB_STOP").unwrap_or_default();
        if stop == "setup" {
            continue;
        }
        let ops = |phase: &str, before: [u64; opcount::OPS.len()]| {
            if opcount::ENABLED {
                let after = opcount::snapshot();
                let per_run: Vec<String> = (0..opcount::OPS.len())
                    .map(|i| format!("{:?}={}", opcount::OPS[i], (after[i] - before[i]) / reps as u64))
                    .collect();
                println!("ops\t{line}\tphase={phase}\t{}", per_run.join("\t"));
            }
        };
        let before = opcount::snapshot();
        let (commit_ms, (comm, state)) = least(reps, || commit(&params, &words));
        ops("commit", before);
        if stop == "commit" {
            continue;
        }
        let before = opcount::snapshot();
        let (open_ms, proof) =
            least(reps, || open(&params, &state, &claims, &mut BinTranscript::new(b"opening-timing")).unwrap());
        ops("open", before);
        if stop == "open" {
            continue;
        }
        let before = opcount::snapshot();
        let (verify_ms, ()) =
            least(reps, || verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(b"opening-timing")).unwrap());
        ops("verify", before);
        println!(
            "calib\t{n}\t{}\t{}\t{}\t{}\t{}\t{}\t{commit_ms:.2}\t{open_ms:.2}\t{verify_ms:.3}\t{}\t{}\t{}",
            field(line, "target"),
            params.log_inv_rate,
            params.fold_schedule.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(","),
            params.final_vars,
            params.pow_bits,
            params.queries,
            proof.to_bytes().len(),
            proof.pow_nonce,
            params.digest_width().bytes()
        );
    }
}
