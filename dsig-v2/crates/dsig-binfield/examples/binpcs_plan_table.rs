//! The measurements of the plan table: Rust times the shapes, Lean chooses among them.
//!
//!     cargo run --release -p dsig-binfield --example binpcs_plan_table -- <mode> ...
//!
//! * `time <bit_vars> <c|q> <reps> <shape>...`: commit, open and verify one claim under each shape
//!   (`rate:folds:final:pow`, `legacy`, or `plan` for the table row); the least time over `reps`
//!   runs and the proof bytes.
//! * `grind <trials> <bits>...`: mean and largest wall time of the opening's nonce search.
//! * `measure <shapes> <reps>`: the measurement table the plan table's rule reads, as TSV on stdout:
//!   the times of every shape listed in the file `<shapes>`, which
//!   `cost-model plan-table-shapes <n_lo> <n_hi>` (`dsig-v2/lean`) writes (per size and target the
//!   legacy shape and the byte-optimal shape of each rate without grinding), then the grinding
//!   times. The table in the tree, `examples/binpcs_plan_table.tsv`, was taken on the build box
//!   (`DSIG_THREADS=8`, `-C target-cpu=native`).
//!
//! The rule and the generation of the table (`src/pcs_plan_rows.rs` and
//! `lean/Dsig/ConcreteSecurity/BinPcsShipped.lean`) are Lean: `cost-model plan-table-write`
//! (`Dsig.Cost.PlanTable`), and so are the expected proof bytes (`Dsig.Cost.Opening`).

use std::time::Instant;

use dsig_binfield::pcs;
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinPcsParams, BinTarget, BinTranscript};
use dsig_field::par;

/// The grinding levels the rule considers (`Dsig.Cost.PlanTable.powLevels`).
const POW_LEVELS: &[u32] = &[0, 8, 12, 16, 18, 20, 22, 24];

fn target_of(s: &str) -> BinTarget {
    match s {
        "c" => BinTarget::Classical128,
        "q" => BinTarget::Qrom128,
        t => panic!("target {t}"),
    }
}

fn target_code(t: BinTarget) -> &'static str {
    match t {
        BinTarget::Classical128 => "c",
        BinTarget::Qrom128 => "q",
        _ => unreachable!("no plan for the comparison target"),
    }
}

/// The shape before the table: rate 1/4, uniform fold 3, final 6, no grinding.
fn legacy(bit_vars: usize, target: BinTarget) -> BinPcsParams {
    BinPcsParams::new(bit_vars, 2, 3, target).expect("legacy shape")
}

fn shape(p: &BinPcsParams) -> String {
    let folds: Vec<String> = p.fold_schedule.iter().map(|k| k.to_string()).collect();
    format!("{}:{}:{}:{}", p.log_inv_rate, folds.join(","), p.final_vars, p.pow_bits)
}

fn parse_shape(s: &str, bit_vars: usize, target: BinTarget) -> BinPcsParams {
    match s {
        "legacy" => return legacy(bit_vars, target),
        "plan" => return BinPcsParams::for_target(bit_vars, target).expect("plan row"),
        _ => {}
    }
    let parts: Vec<&str> = s.split(':').collect();
    let [rate, folds, fin, pow] = parts.as_slice() else { panic!("shape rate:folds:final:pow, got {s}") };
    let folds: Vec<usize> = folds.split(',').map(|x| x.parse().expect("fold")).collect();
    BinPcsParams::new_with_schedule(bit_vars, rate.parse().unwrap(), folds, fin.parse().unwrap(), target, pow.parse().unwrap())
        .unwrap_or_else(|e| panic!("{s}: {e:?}"))
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

struct Timing {
    bytes: usize,
    commit: f64,
    open: f64,
    verify: f64,
}

/// One pseudorandom table of `2^bit_vars` bits and one claim on it.
fn table(bit_vars: usize) -> (Vec<u64>, Vec<(Vec<dsig_binfield::BinExt>, dsig_binfield::BinExt)>) {
    let mut x = 0x243f_6a88_85a3_08d3u64;
    let words: Vec<u64> = (0..1usize << (bit_vars - 6))
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        })
        .collect();
    let mut tc = BinTranscript::new(b"binpcs-plan/claims");
    let z = tc.challenge_exts(bit_vars);
    let claims = vec![(z.clone(), mle_eval_bits(&words, &z))];
    (words, claims)
}

/// The least commit, open and verify times over `reps` runs. The verifier, whose single run is
/// a few milliseconds, is timed [`VERIFY_REPS`] times per proof. One untimed run first.
fn time_shape(params: &BinPcsParams, words: &[u64], claims: &[(Vec<dsig_binfield::BinExt>, dsig_binfield::BinExt)], reps: usize) -> Timing {
    let (mut c_ms, mut o_ms, mut v_ms) = (f64::MAX, f64::MAX, f64::MAX);
    let mut bytes = 0;
    for rep in 0..=reps {
        let t = Instant::now();
        let (commitment, state) = pcs::commit(params, words);
        let c = ms(t);
        let label = format!("binpcs-plan/{rep}");
        let t = Instant::now();
        let proof = pcs::open(params, &state, claims, &mut BinTranscript::new(label.as_bytes())).expect("open");
        let o = ms(t);
        drop(state);
        let mut v = f64::MAX;
        for _ in 0..VERIFY_REPS {
            let t = Instant::now();
            pcs::verify(params, &commitment, claims, &proof, &mut BinTranscript::new(label.as_bytes())).expect("verify");
            v = v.min(ms(t));
        }
        bytes = proof.to_bytes().len();
        if rep > 0 {
            (c_ms, o_ms, v_ms) = (c_ms.min(c), o_ms.min(o), v_ms.min(v));
        }
    }
    Timing { bytes, commit: c_ms, open: o_ms, verify: v_ms }
}

/// Verifier runs per proof in [`time_shape`].
const VERIFY_REPS: usize = 9;

fn time(args: &[String]) {
    let bit_vars: usize = args[0].parse().unwrap();
    let target = target_of(&args[1]);
    let reps: usize = args[2].parse().unwrap();
    let (words, claims) = table(bit_vars);
    println!("threads={} bit_vars={bit_vars} target={target:?} reps={reps}", par::threads());
    println!("shape                         q  trees    bytes  commit_ms  open_ms  verify_ms");
    for s in &args[3..] {
        let p = parse_shape(s, bit_vars, target);
        let t = time_shape(&p, &words, &claims, reps);
        println!(
            "{:<28} {:>3} {:>5} {:>8} {:>10.1} {:>8.1} {:>10.2}",
            shape(&p),
            p.queries,
            p.fold_schedule.len(),
            t.bytes,
            t.commit,
            t.open,
            t.verify
        );
    }
}

fn grind_times(trials: usize, bits: u32) -> (f64, f64) {
    let (mut sum, mut max) = (0.0f64, 0.0f64);
    for i in 0..trials {
        let mut t = BinTranscript::new(b"binpcs-plan/grind");
        t.absorb_word(b"trial", i as u64);
        let start = Instant::now();
        std::hint::black_box(t.find_pow_nonce(b"binpcs/pow", bits, None));
        let e = ms(start);
        sum += e;
        max = max.max(e);
    }
    (sum / trials as f64, max)
}

fn grind(args: &[String]) {
    let trials: usize = args[0].parse().unwrap();
    println!("threads={} trials={trials}", par::threads());
    println!("bits   mean_ms    max_ms");
    for b in &args[1..] {
        let (mean, max) = grind_times(trials, b.parse().unwrap());
        println!("{b:>4} {mean:>9.2} {max:>9.2}");
    }
}

/// `measure <shapes> <reps>`: every line `size target label rate:folds:final:pow` of the file
/// `<shapes>` (`cost-model plan-table-shapes`), timed in order; one table per size.
fn measure(args: &[String]) {
    let (path, reps): (&str, usize) = (&args[0], args[1].parse().unwrap());
    let list = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    println!("# binpcs_plan_table measure {path} {reps}: threads={}", par::threads());
    println!("# size\tbit_vars\ttarget\tlabel\tshape\tqueries\tbytes\tcommit_ms\topen_ms\tverify_ms");
    let mut current: Option<(usize, Vec<u64>, Vec<(Vec<dsig_binfield::BinExt>, dsig_binfield::BinExt)>)> = None;
    for line in list.lines().filter(|l| !l.trim().is_empty()) {
        let f: Vec<&str> = line.split('\t').collect();
        let [n, t, label, s] = f.as_slice() else { panic!("shape line: {line}") };
        let n: usize = n.parse().unwrap();
        let target = target_of(t);
        if current.as_ref().is_none_or(|c| c.0 != n) {
            let (words, claims) = table(n);
            current = Some((n, words, claims));
        }
        let (_, words, claims) = current.as_ref().unwrap();
        let p = parse_shape(s, n, target);
        let t = time_shape(&p, words, claims, reps);
        println!(
            "size\t{n}\t{}\t{label}\t{}\t{}\t{}\t{:.2}\t{:.2}\t{:.3}",
            target_code(target),
            shape(&p),
            p.queries,
            t.bytes,
            t.commit,
            t.open,
            t.verify
        );
    }
    for &bits in POW_LEVELS.iter().filter(|&&b| b > 0) {
        let (mean, max) = grind_times(64, bits);
        println!("grind\t{bits}\t{mean:.2}\t{max:.2}");
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("time") => time(&args[1..]),
        Some("grind") => grind(&args[1..]),
        Some("measure") => measure(&args[1..]),
        _ => panic!("usage: binpcs_plan_table time|grind|measure ..."),
    }
}
